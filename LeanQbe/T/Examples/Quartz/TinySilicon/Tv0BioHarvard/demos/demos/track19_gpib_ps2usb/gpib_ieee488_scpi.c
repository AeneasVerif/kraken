// =============================================================================
// Track 19 Deliverable 2: Authentic IEEE-488.1 / 488.2 GPIB SCPI Instrument
//                         (Pass-5D Feature C: 1-Cycle Native BIO-9/10/11!)
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz (20.833 ns/cyc)
//
// Pinout (bootPort = 2'b10 1-bit SPI Flash on uo[0,1,3]/ui[0], ALL uio free!):
//   - uio[7:0]  = DIO[8:1] (IEEE-488 active-low 8-bit parallel data bus: ~byte,
//                 bidirectional via bioDir, bioInSrc=1, ZERO bus contention!)
//   - uo_out[5] = BIO-9  (BIO9_BIT  = 1<<8)  = DAV_OUT#  (active-low Talker DAV#)
//   - uo_out[6] = BIO-10 (BIO10_BIT = 1<<9)  = NRFD_OUT# (active-low Listener NRFD#)
//   - uo_out[7] = BIO-11 (BIO11_BIT = 1<<10) = NDAC_OUT# (active-low Listener NDAC#)
//   - ui_in[1]  = ATN#      (active-low Attention: 0=Bus Command, 1=Data)
//   - ui_in[2]  = DAV_BUS#  (wired-AND tb_dav_n  & uo_out[5])
//   - ui_in[3]  = NRFD_BUS# (wired-AND tb_nrfd_n & uo_out[6])
//   - ui_in[4]  = NDAC_BUS# (wired-AND tb_ndac_n & uo_out[7])
//   - ui_in[5]  = EOI#      (active-low End-Or-Identify on last command byte)
//   - uo_out[4] = HW UART TX (uoFunc = 1: 0x55 armed/warm, 0xAA PASS via crt0)
//
// IEEE-488.1 / 488.2 SCPI Instrument Flow (Primary Address = 5):
//   1. UNL (0x3F), MLA5 (0x25) with ATN#=0 -> Listen "*IDN?\n" with EOI#=0 on '\n'
//      (deliberately holds NRFD#=0 for 400 cyc on byte 2 to prove Listener pacing!)
//   2. UNL (0x3F), MTA5 (0x45) with ATN#=0 -> Talk "TV0BIO-HARVARD,1264FF\n"
//      using full 3-wire interlocked Source handshake (tolerates Controller 400-cyc
//      NRFD#=0 and 400-cyc NDAC#=0 stretches with 0 protocol or contention errors!)
//   3. UNT (0x5F) with ATN#=0 -> release DIO tri-state & DAV#=1 -> return 0 (0xAA)
//
// I-Cache Architecture (STRICT <= 512 B = 4 x 128 B direct-mapped, QSPI_PREF_DIS=1):
//   - Line 0 (.text.hot.0 <= 128 B): gpib_acceptor_rx() (3-wire Listener/Cmd RX)
//   - Line 1 (.text.hot.1 <= 128 B): gpib_talker_tx_burst() (3-wire Talker TX)
//   - Line 2 (.text.hot.2 <= 128 B): gpib_listen_scpi() (Listen "*IDN?\n" + stretch)
//   - Line 3 (.text.hot.3 <= 128 B): gpib_run_session() (2-pass self-warm + ATN FSM)
//   -> ZERO Flash fetches (hot_flash_txns == 0) across Listen, Talk & UNT!
// =============================================================================
#include "tv0bio.h"

#define GPIB_ADDR     5u
#define GPIB_UNL      0x3Fu
#define GPIB_UNT      0x5Fu
#define GPIB_MLA      (0x20u | GPIB_ADDR)  // 0x25
#define GPIB_MTA      (0x40u | GPIB_ADDR)  // 0x45

// ui_in[5:1] bit masks as observed via bio_read_ui() (uiSync2[7:0])
#define UI_ATN_BIT    (1u << 1)
#define UI_DAV_BIT    (1u << 2)
#define UI_NRFD_BIT   (1u << 3)
#define UI_NDAC_BIT   (1u << 4)
#define UI_EOI_BIT    (1u << 5)

// Unmasked BIO-9/10/11 combinations in bioOut[10:8] = {NDAC#(10), NRFD#(9), DAV#(8)}
#define HS_IDLE       (BIO11_BIT | BIO10_BIT | BIO9_BIT) // 0x700: DAV#=1, NRFD#=1, NDAC#=1
#define HS_ANRS       (BIO9_BIT)                         // 0x100: DAV#=1, NRFD#=0, NDAC#=0
#define HS_ACRS       (BIO10_BIT | BIO9_BIT)             // 0x300: DAV#=1, NRFD#=1, NDAC#=0
#define HS_AWNS       (BIO11_BIT | BIO9_BIT)             // 0x500: DAV#=1, NRFD#=0, NDAC#=1
#define HS_TALK_DAV   (BIO11_BIT | BIO10_BIT | 0xFFu)    // 0x6FF: bio_clr -> DAV#=0 only!

// Listener NRFD#=0 slow-listener pacing stretch (cycles)
#ifndef GPIB_LISTENER_STRETCH_CYC
#define GPIB_LISTENER_STRETCH_CYC 400u
#endif

// D-TCM-resident Hot State at 0x2000_0000 (ZERO Flash data reads during Listen/Talk!)
typedef struct {
  uint8_t  rx_cmd[16];     // +0x00 (4B-aligned for word compare of "*IDN?\n"!)
  uint32_t exp_w0;         // +0x10 = 0x4E44492A ("*IDN")
  uint32_t exp_w1;         // +0x14 = 0x00000A3F ("?\n")
  uint8_t  idn_inv[22];    // +0x18 = ~("TV0BIO-HARVARD,1264FF\n") (active-low DIO!)
} GpibHotState;

__attribute__((section(".data.hot"), used))
static GpibHotState g_gpib = {
  .rx_cmd  = { 0u },
  .exp_w0  = 0x4E44492Au,
  .exp_w1  = 0x00000A3Fu,
  .idn_inv = {
    (uint8_t)~'T', (uint8_t)~'V', (uint8_t)~'0', (uint8_t)~'B',
    (uint8_t)~'I', (uint8_t)~'O', (uint8_t)~'-', (uint8_t)~'H',
    (uint8_t)~'A', (uint8_t)~'R', (uint8_t)~'V', (uint8_t)~'A',
    (uint8_t)~'R', (uint8_t)~'D', (uint8_t)~',', (uint8_t)~'1',
    (uint8_t)~'2', (uint8_t)~'6', (uint8_t)~'4', (uint8_t)~'F',
    (uint8_t)~'F', (uint8_t)~'\n'
  },
};

// =============================================================================
// .text.hot Line 0 (<= 128 B): IEEE-488.1 3-Wire Interlocked Acceptor Handshake
//   Returns {eoi_active[9], atn_n[8], byte[7:0]} (0 on live==0 warm-up pass).
// =============================================================================
__attribute__((section(".text.hot.0"), noinline, aligned(128)))
static uint32_t gpib_acceptor_rx(uint32_t stretch_cyc, uint32_t live) {
  if (!live) return 0u;
  if (stretch_cyc != 0u) {
    delay_cycles(stretch_cyc);
  }
  while ((bio_read_ui() & UI_DAV_BIT) == 0u) {}
  bio_write(HS_ACRS); // Ready For Data: NRFD#=1, NDAC#=0, DAV#=1
  while ((bio_read_ui() & UI_DAV_BIT) != 0u) {}
  bio_write(HS_ANRS); // Busy latching:  NRFD#=0, NDAC#=0, DAV#=1
  uint32_t raw   = bio_read_in24();
  uint32_t byte  = (~raw) & 0xFFu;
  uint32_t atn_n = (raw >> 9) & 1u;     // ui_in[1]: 0=Command, 1=Data
  uint32_t eoi   = (~(raw >> 13)) & 1u; // ui_in[5]: 1 when EOI# asserted LOW
  bio_write(HS_AWNS); // Data Accepted:  NRFD#=0, NDAC#=1, DAV#=1
  while ((bio_read_ui() & UI_DAV_BIT) == 0u) {}
  bio_write(HS_ANRS); // Cycle complete: NRFD#=0, NDAC#=0, DAV#=1
  return byte | (atn_n << 8) | (eoi << 9);
}

// =============================================================================
// .text.hot Line 1 (<= 128 B): IEEE-488.1 3-Wire Interlocked Source (Talker) Burst
// =============================================================================
__attribute__((section(".text.hot.1"), noinline, aligned(128)))
static void gpib_talker_tx_burst(uint32_t pkt, uint32_t ok) {
  if (pkt != GPIB_MTA || !ok) return;
  while ((bio_read_ui() & UI_ATN_BIT) == 0u) {}
  for (uint32_t i = 0u; i < 22u; i++) {
    bio_write(HS_IDLE | (uint32_t)g_gpib.idn_inv[i]); // Release NRFD#/NDAC#/DAV#=1 + load ~byte!
    __asm__ volatile(".word 0x0ff00c13" ::: "memory"); // bio_set_dir(0xFF): drive DIO[7:0]!
    // Wait for ALL listeners ready: NRFD_BUS#(bit 11)==1 && NDAC_BUS#(bit 12)==0!
    while (((bio_read_in24() >> 11) & 3u) != 1u) {}
    __asm__ volatile(".word 0x6ff00b93" ::: "memory"); // bio_clr(0x6FF): assert BIO-9 DAV#=0!
    while ((bio_read_ui() & UI_NDAC_BIT) == 0u) {}
    __asm__ volatile(".word 0x10000b13" ::: "memory"); // bio_set(0x100): deassert BIO-9 DAV#=1!
    while ((bio_read_ui() & UI_NDAC_BIT) != 0u) {}
  }
  __asm__ volatile(".word 0x00000c13" ::: "memory");   // bio_set_dir(0x00): tri-state DIO!
  while ((bio_read_ui() & UI_ATN_BIT) != 0u) {}
  __asm__ volatile(".word 0x10000a93" ::: "memory");   // bio_write(0x100): ANRS for UNT (0x5F)!
}

// =============================================================================
// .text.hot Line 2 (<= 128 B): Listen Data Burst + Slow-Listener NRFD# Stretch
// =============================================================================
__attribute__((section(".text.hot.2"), noinline, aligned(128)))
static uint32_t gpib_listen_scpi(uint32_t pkt) {
  if (pkt != GPIB_MLA) return 0u;
  uint32_t n = 0u;
  for (;;) {
    uint32_t rx = gpib_acceptor_rx((n == 2u) ? GPIB_LISTENER_STRETCH_CYC : 0u, 1u);
    if ((rx & 0x100u) == 0u) return 0u;
    if (n < 15u) g_gpib.rx_cmd[n++] = (uint8_t)rx;
    if ((rx & 0x200u) != 0u) {
      const uint32_t *w = (const uint32_t *)g_gpib.rx_cmd;
      return (n == 6u && w[0] == g_gpib.exp_w0 && (w[1] & 0xFFFFu) == g_gpib.exp_w1);
    }
  }
}

// =============================================================================
// .text.hot Line 3 (<= 128 B): Self-Warming IEEE-488.1 Command & Session FSM
//   Pass 0 (live=0) warms Lines 0, 1, 2, 3 via the exact same call sites!
//   Pass 1 (live=1) emits UART 0x55 and runs UNL/MLA/*IDN?/UNL/MTA/IDN/UNT!
// =============================================================================
__attribute__((section(".text.hot.3"), noinline, aligned(128)))
static uint32_t gpib_run_session(void) {
  uint32_t idn_ok = 0u;
  for (uint32_t live = 0u; live < 2u; live++) {
    if (live) {
      UART_DATA = 0x55u;
      while ((bio_read_ui() & UI_ATN_BIT) != 0u) {}
      bio_write(HS_ANRS);
    }
    for (;;) {
      uint32_t pkt = gpib_acceptor_rx(0u, live);
      idn_ok |= gpib_listen_scpi(pkt);
      gpib_talker_tx_burst(pkt, idn_ok);
      if (!live || pkt == GPIB_UNT) break;
    }
  }
  return idn_ok;
}

int main(void) {
  // 1. Verify bootPort == 2'b10 (1-bit SPI Flash freeing ALL uio[7:0] + BIO-9/10/11!)
  if (tv_boot_port() != 2u) return 1;

  // 2. Glitch-free GPIB init: pre-load DAV#=1, NRFD#=1, NDAC#=1 & bioDir=0 BEFORE IO_CFG!
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u);
  bio_write(HS_IDLE); // 0x700: DAV#=1, NRFD#=1, NDAC#=1

  // Enable BIO[7:0]->uio[7:0], bioInSrc=1 (DIO in x21[7:0], ui_in in x21[15:8]!),
  // BIO-9 (uo[5]=DAV#), Pass-5D C IO_CFG_BIO_HI_EN (uo[6]=NRFD#, uo[7]=NDAC#), uoFunc=1 (UART TX)
  IO_CFG = io_cfg_make_p5d(1u, 0xFFu, 1u, 0u, 0u, 1u, 0u, 0u, 0u, 1u);
  if ((IO_CFG & IO_CFG_BIO_HI_EN) == 0u) return 2;
  delay_cycles(4u);

  // 3. Disable I-Cache sequential prefetcher and execute full IEEE-488 SCPI session!
  uint32_t saved_qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  uint32_t ok = gpib_run_session();

  // Wait for Controller to deassert ATN#=1 after UNT, then release bus idle HIGH
  while ((bio_read_ui() & UI_ATN_BIT) == 0u) {}
  bio_write(HS_IDLE);

  qspi_exit_realtime(saved_qcfg);

  // 4. Double-check SCPI "*IDN?\n" reception & return 0 (crt0 emits UART 0xAA!)
  if (!ok) return 3;
  if (g_gpib.rx_cmd[0] != '*' || g_gpib.rx_cmd[1] != 'I' || g_gpib.rx_cmd[2] != 'D' ||
      g_gpib.rx_cmd[3] != 'N' || g_gpib.rx_cmd[4] != '?' || g_gpib.rx_cmd[5] != '\n') {
    return 4;
  }

  return 0;
}
