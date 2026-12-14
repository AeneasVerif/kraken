// =============================================================================
// Track 16 Demo 1: Full Bidirectional 8-Bit Intel 8080 Read+Write Parallel Bus
//                  Flagship Showcase of Pass-5D Feature C (IO_CFG_BIO_HI_EN)
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz (20.833 ns/cyc)
//
// Pinout (bootPort = 2'b10 1-bit SPI Flash frees ALL 8 uio[7:0] + BIO-9..11!):
//   uio[7:0]  = Bidirectional 8-bit parallel data bus D[7:0]
//               (bioDir = 0xFF on WRITE, bioDir = 0x00 on READ!)
//   uo_out[5] = BIO-9  (BIO9_BIT  = 1<<8)  = WR# (active-low write strobe)
//   uo_out[6] = BIO-10 (BIO10_BIT = 1<<9)  = RD# (active-low read strobe)
//   uo_out[7] = BIO-11 (BIO11_BIT = 1<<10) = A0  (0=Command/Addr, 1=Data)
//   uo_out[4] = HW UART TX (uoFunc = 1, 8N1, baudDiv = 8 -> telemetry + 0xAA)
//   uo_out[0,1,3] / ui_in[0] = 1-bit SPI Flash (CS0#, SCK, MOSI, MISO)
//
// Protocol Sequence (verified against behavioral 8080 Controller + 64B SRAM):
//   1. CMD 0x04 (Read Device ID): A0=0 WR# 0x04 -> bioDir=0x00 -> A0=1 RD# x3
//      -> reads 3-byte ID [0x54, 0x56, 0x5D] ("TV]" = Pass-5D!)
//   2. CMD 0x2C (32B Burst Write): A0=0 WR# 0x2C + addr 0x10 -> A0=1 stream
//      32 bytes via 1-cycle x21/x22 BIO-9 strobes (RD# held HIGH!)
//   3. CMD 0x2E (32B Burst Readback): A0=0 WR# 0x2E + addr 0x10 -> bioDir=0x00
//      -> A0=1 burst-read 32 bytes via BIO-10 RD# -> Zbkc CLMUL CRC-16 verify!
//
// I-Cache Architecture (512 B = 4 x 128 B direct-mapped, QSPI_PREF_DIS=1):
//   - All 4 wire routines live in .text.hot (<= 512 B, each aligned(128) <= 128 B)
//   - Self-warming 2-pass (live=0 dry-run -> live=1 active) inside bus8080_run_all
//     guarantees ZERO Flash transactions (hot_flash_txns == 0) across all 3 cmds!
// =============================================================================
#include "tv0bio.h"

// Control bit combinations on unmasked bioOut[10:8] = {A0(10), RD#(9), WR#(8)}
#define BUS_IDLE_CMD   (BIO10_BIT | BIO9_BIT)              // 0x300: A0=0, RD#=1, WR#=1
#define BUS_IDLE_DATA  (BIO11_BIT | BIO10_BIT | BIO9_BIT)  // 0x700: A0=1, RD#=1, WR#=1
#define BUS_WR_CMD     (BIO10_BIT)                         // 0x200: A0=0, RD#=1, WR#=0
#define BUS_WR_DATA    (BIO11_BIT | BIO10_BIT)             // 0x600: A0=1, RD#=1, WR#=0
#define BUS_RD_KEEP    (BIO11_BIT | BIO9_BIT | 0xFFu)      // 0x5FF: clear RD# only (A0=1, WR#=1)
#define BUS_CMD_KEEP   (BIO10_BIT | BIO9_BIT | 0xFFu)      // 0x3FF: clear A0 only  (RD#=1, WR#=1)

// 32-byte test payload (8 x 32-bit LE words in D-TCM = 32 B static, exercising all bit patterns)
static const uint32_t tx_init_words[8] = {
  0x5D565401u, 0xDEADBEEFu, 0xCAFEBABEu, 0x12345678u,
  0x9ABCDEF0u, 0xA55A3CC3u, 0x0FF0F00Fu, 0x79CE0842u
};

static uint32_t tx_buf[8];
static uint8_t  rx_buf[32];
static uint8_t  id_buf[4];

// =============================================================================
// .text.hot Line 0 (<= 128 B): Command 0x04 — Read 3-Byte Device ID ("TV]")
// =============================================================================
__attribute__((section(".text.hot.0"), noinline, aligned(128)))
static void bus8080_read_id(uint8_t *id_out, uint32_t live) {
  if (!live) return;
  // Write CMD 0x04 with A0=0, RD#=1, WR#=0 -> WR#=1
  bio_set_dir(0xFFu);
  bio_write(BUS_WR_CMD | 0x04u);
  __asm__ volatile("nop; nop" ::: "memory");
  bio_set(BIO9_BIT);
  __asm__ volatile("nop" ::: "memory");

  // Turnaround: release D[7:0] (bioDir=0x00) BEFORE asserting RD#=0!
  bio_set_dir(0x00u);
  bio_set(BIO11_BIT); // A0=1, RD#=1, WR#=1
  __asm__ volatile("nop; nop" ::: "memory");

  // Strobe RD# (BIO-10) 3x to read [0x54, 0x56, 0x5D]
  for (uint32_t i = 0u; i < 3u; i++) {
    bio_clr(BUS_RD_KEEP); // RD#=0, WR#=1, A0=1
    __asm__ volatile("nop; nop; nop; nop" ::: "memory"); // 2-FF uioSync2 + margin
    id_out[i] = (uint8_t)bio_read_in();
    bio_set(BIO10_BIT);   // RD#=1 -> controller advances ID pointer
    __asm__ volatile("nop; nop" ::: "memory");
  }

  // Return to idle A0=0, RD#=1, WR#=1, then re-enable write drivers
  bio_clr(BUS_CMD_KEEP);
  bio_set_dir(0xFFu);
}

// =============================================================================
// .text.hot Line 1 (<= 128 B): Command 0x2C — 32-Byte Burst SRAM Write (BIO-9)
//   Uses single-cycle `ori x21, reg, 0x600` (A0=1, RD#=1, WR#=0, D=byte) +
//   `addi x22, x0, 0x100` (WR#=1) -> RD# is architecturally HIGH every cycle!
// =============================================================================
__attribute__((section(".text.hot.1"), noinline, aligned(128)))
static void bus8080_burst_write(uint8_t addr, const uint32_t *words,
                                uint32_t nwords, uint32_t live) {
  if (!live) return;
  // CMD 0x2C (A0=0)
  bio_write(BUS_WR_CMD | 0x2Cu);
  __asm__ volatile("nop" ::: "memory");
  bio_set(BIO9_BIT);
  // Start Address (A0=0)
  bio_write(BUS_WR_CMD | (uint32_t)addr);
  __asm__ volatile("nop" ::: "memory");
  bio_set(BIO9_BIT);
  // Switch A0=1 while WR#=1, RD#=1
  bio_set(BIO11_BIT);

  __asm__ volatile(
    ".p2align 2\n"
    "1:\n"
    "lw     a2, 0(%0)\n"        // 2B c.lw: fetch 4 bytes from D-TCM
    "addi   %0, %0, 4\n"        // 2B c.addi: pairs with c.lw (0 straddle!)
    "srli   a3, a2, 8\n"        // 4B aligned
    "srli   a4, a2, 16\n"       // 4B aligned
    "srli   a5, a2, 24\n"       // 4B aligned
    "zext.b a2, a2\n"           // 2B Zcb
    "zext.b a3, a3\n"           // 2B Zcb
    "zext.b a4, a4\n"           // 2B Zcb
    "addi   %1, %1, -1\n"       // 2B c.addi -> pairs with zext.b a4!
    // Byte 0: ori x21, a2, 0x600 (A0=1,RD#=1,WR#=0,D=a2); addi x22, x0, 0x100 (WR#=1)
    ".word (0x600 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0x100 << 20) | (0  << 15) | (0 << 12) | (22 << 7) | 0x13\n"
    // Byte 1: ori x21, a3, 0x600; addi x22, x0, 0x100
    ".word (0x600 << 20) | (13 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0x100 << 20) | (0  << 15) | (0 << 12) | (22 << 7) | 0x13\n"
    // Byte 2: ori x21, a4, 0x600; addi x22, x0, 0x100
    ".word (0x600 << 20) | (14 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0x100 << 20) | (0  << 15) | (0 << 12) | (22 << 7) | 0x13\n"
    // Byte 3: ori x21, a5, 0x600; addi x22, x0, 0x100
    ".word (0x600 << 20) | (15 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0x100 << 20) | (0  << 15) | (0 << 12) | (22 << 7) | 0x13\n"
    "bnez   %1, 1b\n"
    : "+r"(words), "+r"(nwords)
    :
    : "a2", "a3", "a4", "a5", "memory"
  );
  bio_clr(BUS_CMD_KEEP); // A0=0, RD#=1, WR#=1
}

// =============================================================================
// .text.hot Line 2 (<= 128 B): Command 0x2E — 32-Byte Burst SRAM Read (BIO-10)
//   Guarantees bioDir=0x00 BEFORE RD# falls and throughout every RD# LOW pulse!
// =============================================================================
__attribute__((section(".text.hot.2"), noinline, aligned(128)))
static void bus8080_burst_read(uint8_t addr, uint8_t *dst,
                               uint32_t nbytes, uint32_t live) {
  if (!live) return;
  // CMD 0x2E (A0=0)
  bio_write(BUS_WR_CMD | 0x2Eu);
  __asm__ volatile("nop" ::: "memory");
  bio_set(BIO9_BIT);
  // Start Address (A0=0)
  bio_write(BUS_WR_CMD | (uint32_t)addr);
  __asm__ volatile("nop" ::: "memory");
  bio_set(BIO9_BIT);

  // Turnaround: release D[7:0] (bioDir=0x00) BEFORE asserting RD#=0!
  bio_set_dir(0x00u);
  bio_set(BIO11_BIT); // A0=1, RD#=1, WR#=1
  __asm__ volatile("nop; nop" ::: "memory");

  __asm__ volatile(
    ".p2align 2\n"
    "1:\n"
    // RD#=0 (keep A0=1, WR#=1): addi x23, x0, 0x5FF
    ".word (0x5FF << 20) | (0  << 15) | (0 << 12) | (23 << 7) | 0x13\n"
    "nop\n"                     // 2B: wait for external SRAM + 2-FF uioSync2
    "nop\n"                     // 2B
    "addi   %0, %0, 1\n"        // 2B: overlap pointer advance during RD# wait!
    "addi   %1, %1, -1\n"       // 2B: overlap loop count during RD# wait!
    // Sample D[7:0] from uioSync2: add a2, x21, x0
    ".word (0 << 25) | (0 << 20) | (21 << 15) | (0 << 12) | (12 << 7) | 0x33\n"
    // RD#=1: addi x22, x0, 0x200 (TB advances SRAM read pointer on rising edge!)
    ".word (0x200 << 20) | (0  << 15) | (0 << 12) | (22 << 7) | 0x13\n"
    "sb     a2, -1(%0)\n"       // 4B: store read byte to D-TCM while RD#=1
    "bnez   %1, 1b\n"           // 2B: loop while RD#=1
    : "+r"(dst), "+r"(nbytes)
    :
    : "a2", "memory"
  );
  bio_clr(BUS_CMD_KEEP); // A0=0, RD#=1, WR#=1 (keep bioDir=0x00 safe Hi-Z)
}

// =============================================================================
// .text.hot Line 3 (<= 128 B): Self-Warming 2-Pass Orchestrator (0 Flash Miss!)
//   Pass 0 (live=0) fills all 4 I-Cache lines (0..3) without pulsing WR#/RD#.
//   Pass 1 (live=1) executes CMD 0x04 -> CMD 0x2C (32B) -> CMD 0x2E (32B) with
//   ZERO mid-session Flash fetches (hot_flash_txns == 0)!
// =============================================================================
__attribute__((section(".text.hot.3"), noinline, aligned(128)))
static void bus8080_run_all(const uint32_t *tx_words, uint8_t *rx_bytes,
                            uint8_t *id_bytes) {
  for (uint32_t live = 0u; live < 2u; live++) {
    bus8080_read_id(id_bytes, live);
    bus8080_burst_write(0x10u, tx_words, 8u, live);
    bus8080_burst_read(0x10u, rx_bytes, 32u, live);
  }
}

int main(void) {
  // 1. Verify bootPort == 2'b10 (1-bit SPI Flash freeing ALL uio[7:0] + BIO-9..11)
  if (tv_boot_port() != 2u) return 1;

  // Copy payload into D-TCM so burst write NEVER touches Flash .rodata!
  for (uint32_t i = 0u; i < 8u; i++) {
    tx_buf[i] = tx_init_words[i];
  }
  tv_memset(rx_buf, 0u, sizeof(rx_buf));
  tv_memset(id_buf, 0u, sizeof(id_buf));

  // 2. Glitch-free 8080 bus init: pre-load WR#=1, RD#=1, A0=0 BEFORE enabling IO_CFG!
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u);
  bio_write(BUS_IDLE_CMD); // 0x300: WR#=1, RD#=1, A0=0

  // Enable BIO[7:0] -> uio[7:0], bioInSrc=1 (uioSync2), BIO-9 (uo[5]=WR#),
  // BIO-10/11 via Pass-5D IO_CFG_BIO_HI_EN (uo[6]=RD#, uo[7]=A0), uoFunc=1 (UART TX)
  IO_CFG = io_cfg_make_p5d(1u, 0xFFu, 1u, 0u, 0u, 1u, 0u, 0u, 0u, 1u);
  if ((IO_CFG & IO_CFG_BIO_HI_EN) == 0u) return 2;
  delay_cycles(4u);

  // 3. Disable I-Cache sequential prefetcher and execute full 3-cmd session!
  uint32_t saved_qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  bus8080_run_all(tx_buf, rx_buf, id_buf);
  roi_stop();

  qspi_exit_realtime(saved_qcfg);

  // 4. Verify 3-byte Device ID == [0x54, 0x56, 0x5D] ("TV]" = Pass-5D!)
  if (id_buf[0] != 0x54u || id_buf[1] != 0x56u || id_buf[2] != 0x5Du) return 3;

  // 5. Verify bit-exact 32-byte readback + Zbkc CLMUL CRC-16!
  const uint8_t *tx_bytes = (const uint8_t *)tx_buf;
  for (uint32_t i = 0u; i < 32u; i++) {
    if (rx_buf[i] != tx_bytes[i]) return 4;
  }
  uint16_t tx_crc = tv_usb_crc16_clmul(tx_bytes, 32u);
  uint16_t rx_crc = tv_usb_crc16_clmul(rx_buf, 32u);
  if (tx_crc != rx_crc) return 5;

  // 6. Report verified Device ID & CLMUL CRC-16 telemetry over HW UART TX
  uart_tx_byte(0xA1u);
  uart_tx_byte(id_buf[0]);
  uart_tx_byte(id_buf[1]);
  uart_tx_byte(id_buf[2]);
  uart_tx_byte((uint8_t)(rx_crc & 0xFFu));
  uart_tx_byte((uint8_t)((rx_crc >> 8) & 0xFFu));
  uart_tx_flush();

  return 0; // crt0.S emits UART 0xAA PASS!
}
