// =============================================================================
// Track 20 Deliverable 1: Automotive SAE J2716 SENT + LIN 2.2 Transceiver
// Target: Locked 1,264-FF TV0Bio-Harvard (Pass-5D), 48.0 MHz, bootPort = 2'b00
//
// Pinout (bootPort = 2'b00, Stock TT QSPI Flash PMOD on uio[5:0], ui_in = 8'h00):
//   uio[5:0]  = Stock TT QSPI Flash (4x Quad 0xEB XIP, qspi_eb > 0!)
//   uio[6]    = SAE J2716 SENT single-wire bidirectional sensor line
//               (Part A1: DUT TX @ 3.000 us/tick; Part A2: auto-calibrating RX
//                at +2.78% clock drift via Pass-5D D1 edgeSrcUio=1 QWAIT_UI_EDGE!)
//   uio[7]    = LIN 2.2 single-wire open-drain automotive bus
//               (od_errs == 0! bioOut[7] ALWAYS 0; pull LOW via bioDir[7]=1!)
//   uo_out[0] = SENT hot-loop ROI (hot_flash_txns == 0!)
//   uo_out[1] = LIN  hot-loop ROI (hot_flash_txns == 0!)
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> telemetry + crt0 0xAA on PASS)
//
// ISA Acceleration & Budget (.text.hot <= 512 B, dtcm_static <= 512 B, 0 PSRAM):
//   - SAE J2716 2010 CRC-4 (poly 0x1D, seed 0x5, trailing 0 nibble) in TWO
//     Zbkc CLMUL instructions (clmulh + clmul, Barrett MU32 = 0x1A3468D1)!
//   - LIN 2.2 Protected Identifier P0/P1 parity via Zbb CPOP (rv_cpop)!
// =============================================================================
#include "tv0bio.h"

#define SENT_PIN       0x40u   // uio[6]
#define LIN_PIN        0x80u   // uio[7]
#define SENT_ROI_BIT   0x01u   // uo_out[0]
#define LIN_ROI_BIT    0x02u   // uo_out[1]

#define SENT_TICK_CYC  144u    // Exact 3.000 us/tick @ 48.0 MHz
#define SENT_LOW_TICKS 5u      // Exact 5-tick (15.0 us = 720 cyc) LOW pulse
#define SENT_SYNC_TKS  56u     // Exact 56-tick (168.0 us = 8064 cyc) Sync/Cal
#define SENT_PAUSE_TKS 24u     // Valid Pause pulse (12..768 ticks)

#ifndef LIN_BIT_CYC
#define LIN_BIT_CYC    2500u   // Exact 19.200 kbps @ 48.0 MHz (sim override: 96u)
#endif

// D-TCM working context (72 B static, zero Flash reads inside hot ROIs!)
typedef struct {
  uint16_t sent_cyc[10];       // +0x00: Part A1 TX cycle intervals (ticks * 144)
  uint8_t  lin_tx[8];          // +0x14: Part B LIN TX bytes
  uint8_t  lin_rx[8];          // +0x1C: Part B LIN RX bytes
  uint32_t sent_dt[9];         // +0x24: Part A2 RX falling-to-falling intervals
} AutoCtx;

static AutoCtx g_ctx;

// Always-inline cycle-deadline helpers (leaf-safe, exact 4-cyc poll grid!)
static inline __attribute__((always_inline)) void spin_until_hot(uint32_t target) {
  __asm__ volatile(
    "1: .word 0x000a02b3\n"    // add t0, x20, x0 (bio_cycle)
    "sub  t0, t0, %0\n"
    "bltz t0, 1b\n"
    :: "r"(target) : "t0"
  );
}

// Fused cycle-deadline + open-drain bio_set_dir() -> 0-cycle edge skew!
static inline __attribute__((always_inline)) void spin_dir_hot(uint32_t target, uint32_t dir) {
  register uint32_t d __asm__("a0") = dir;
  __asm__ volatile(
    "1: .word 0x000a02b3\n"    // add t0, x20, x0 (bio_cycle)
    "sub  t0, t0, %0\n"
    "bltz t0, 1b\n"
    ".word 0x00050c33\n"       // add x24, a0, x0 (bio_set_dir) immediately!
    :: "r"(target), "r"(d) : "t0", "memory"
  );
}

// =============================================================================
// SAE J2716 (2010 Recommended) CRC-4 via Zbkc CLMUL (2 instructions, 0 LUT!)
//   Poly = x^4 + x^3 + x^2 + 1 (0x1D), Seed = 0x5, 6 data nibbles + trailing 0
//   MU32 = floor(x^32 / 0x1D) in GF(2)[x] = 0x1A3468D1
// =============================================================================
static uint8_t sent_crc4_clmul(const uint8_t nib[6]) {
  uint32_t x = (0x5u << 28) |
               (((uint32_t)nib[0] & 0xFu) << 24) |
               (((uint32_t)nib[1] & 0xFu) << 20) |
               (((uint32_t)nib[2] & 0xFu) << 16) |
               (((uint32_t)nib[3] & 0xFu) << 12) |
               (((uint32_t)nib[4] & 0xFu) << 8)  |
               (((uint32_t)nib[5] & 0xFu) << 4);
  uint32_t q = rv_clmulh(x, 0x1A3468D1u);
  return (uint8_t)(rv_clmul(q, 0x1Du) & 0xFu);
}

// =============================================================================
// LIN 2.2 Protected Identifier (PID) P0/P1 Parity via Zbb CPOP
//   P0 = ID0 ^ ID1 ^ ID2 ^ ID4          (mask 0x17)
//   P1 = ~(ID1 ^ ID3 ^ ID4 ^ ID5)       (mask 0x3A)
// =============================================================================
static uint8_t lin_make_pid(uint8_t id6) {
  uint32_t id = (uint32_t)id6 & 0x3Fu;
  uint32_t p0 = rv_cpop(id & 0x17u) & 1u;
  uint32_t p1 = (rv_cpop(id & 0x3Au) ^ 1u) & 1u;
  return (uint8_t)(id | (p0 << 6) | (p1 << 7));
}

// LIN 2.2 Enhanced Checksum: ~(carry_add(PID + d[0..len-1]))
static uint8_t lin_enhanced_csum(uint8_t pid, const uint8_t *d, uint32_t len) {
  uint32_t s = pid;
  for (uint32_t i = 0u; i < len; i++) {
    s += (uint32_t)d[i];
    if (s >= 256u) s -= 255u;
  }
  return (uint8_t)((~s) & 0xFFu);
}

// =============================================================================
// HOT KERNEL (.text.hot <= 512 B, <= 4 direct-mapped 128 B I-Cache lines):
//   op = 0: Part A1 SAE J2716 SENT TX on open-drain uio[6] (uo_out[0] ROI)
//   op = 1: Part A2 SAE J2716 SENT RX on uio[6] via D1 QWAIT_UI_EDGE (uo_out[0] ROI)
//   op = 2: Part B  LIN 2.2 Break+Delim+TX + optional D1 RX on open-drain uio[7]
//           (uo_out[1] ROI, bioOut[7] == 0 ALWAYS -> od_errs == 0!)
//
// Pre-warm guarantee: before raising ROI (uo_out[0] or uo_out[1]), entry executes
// an explicit hop touching EVERY 128 B I-Cache line in .text.hot -> hot_flash_txns == 0!
// =============================================================================
__attribute__((section(".text.hot"), noinline, minsize))
static int auto_bus_hot(uint32_t op, AutoCtx *ctx, uint32_t lens, uint32_t bit_cyc) {
  // Touch all occupied 128 B I-Cache lines BEFORE raising any ROI pin!
  // With QSPI_PREF_DIS set, CPU stalls until each fill completes -> idle at .Lwarm_done!
  __asm__ volatile("j .Lwarm_h1\n .Lwarm_done:\n" ::: "memory");

  int rc = 0;

  if (op == 0u) {
    // PART A1: SAE J2716 SENT TX on uio[6] (exact 144 cyc/tick = 3.000 us/tick)
    bio_write(SENT_ROI_BIT);                  // uo_out[0]=1, bioOut[7:6]=00!
    uint32_t t = bio_cycle() + 48u;
    for (uint32_t i = 0u; i < 10u; i++) {
      spin_dir_hot(t, SENT_PIN);              // Falling edge: pull uio[6] LOW
      spin_dir_hot(t + (SENT_LOW_TICKS * SENT_TICK_CYC), 0x00u); // Rising edge @ +5 ticks
      t += (uint32_t)ctx->sent_cyc[i];
    }
    spin_until_hot(t);
  } else if (op == 1u) {
    // PART A2: Auto-Calibrating SENT RX on uio[6] via Pass-5D D1 QWAIT_UI_EDGE!
    bio_write(SENT_ROI_BIT);                  // uo_out[0]=1, bioOut[7:6]=00!
    bio_qwait(QWAIT_UI_EDGE);                 // Lock onto F0 (Sync falling edge)
    uint32_t t_prev = bio_cycle();
    if ((bio_read_in() & SENT_PIN) != 0u) { rc = -1; goto exit_hot; }

    __asm__ volatile("j 1f\n .Lwarm_h1:\n j .Lwarm_h2\n 1:\n" ::: "memory");

    for (uint32_t i = 0u; i < 9u; i++) {
      bio_qwait(QWAIT_UI_RISE);               // Wait for 5-tick LOW pulse rising edge
      __asm__ volatile("nop" ::: "memory");   // Ensure uiPrev latches HIGH
      bio_qwait(QWAIT_UI_EDGE);               // Wait for next falling edge
      uint32_t t_now = bio_cycle();
      if ((bio_read_in() & SENT_PIN) != 0u) { rc = -1; goto exit_hot; }
      ctx->sent_dt[i] = t_now - t_prev;
      t_prev = t_now;
    }
    bio_qwait(QWAIT_UI_RISE);                 // Wait for Pause pulse to release HIGH
  } else {
    // PART B: LIN 2.2 Open-Drain Master TX + Optional D1 Slave RX on uio[7]
    //   lens = (rx_len << 8) | tx_len
    uint32_t tx_len = lens & 0xFFu;
    uint32_t rx_len = lens >> 8;
    bio_write(LIN_ROI_BIT);                   // uo_out[1]=1, bioOut[7:6]=00!
    uint32_t t = bio_cycle() + 48u;

    // 13-bit Sync Break LOW + 2-bit Break Delimiter HIGH
    spin_dir_hot(t, LIN_PIN);
    t += 13u * bit_cyc;
    spin_dir_hot(t, 0x00u);
    t += 2u * bit_cyc;

    __asm__ volatile("j 1f\n .Lwarm_h2:\n j .Lwarm_h3\n 1:\n" ::: "memory");

    // Transmit tx_len bytes in 8N1 LSB-first (open-drain on uio[7])
    for (uint32_t i = 0u; i < tx_len; i++) {
      uint32_t frame = ((uint32_t)ctx->lin_tx[i] << 1) | 0x200u;
      for (uint32_t b = 0u; b < 10u; b++) {
        uint32_t dir = (frame & 1u) ? 0x00u : LIN_PIN;
        spin_dir_hot(t, dir);
        frame >>= 1;
        t += bit_cyc;
      }
    }
    spin_until_hot(t);                        // Complete final Stop bit HIGH!

    // Optional Slave Response RX via Pass-5D D1 QWAIT_UI_EDGE on uio[7]!
    for (uint32_t i = 0u; i < rx_len; i++) {
      bio_qwait(QWAIT_UI_EDGE);               // Start bit falling edge (1 -> 0)
      uint32_t ts = bio_cycle();
      if ((bio_read_in() & LIN_PIN) != 0u) { rc = -1; goto exit_hot; }
      ts += bit_cyc + (bit_cyc >> 1);         // +1.5 bit (center of D0)
      uint32_t val = 0u;
      for (uint32_t b = 0u; b < 8u; b++) {
        spin_until_hot(ts);
        val |= ((bio_read_in() >> 7) & 1u) << b;
        ts += bit_cyc;
      }
      spin_until_hot(ts);                     // +9.5 bit (center of Stop bit)
      if ((bio_read_in() & LIN_PIN) == 0u) { rc = -1; goto exit_hot; }
      ctx->lin_rx[i] = (uint8_t)val;
    }
  }

exit_hot:
  bio_set_dir(0x00u);                         // Release both open-drain lines HIGH
  bio_write(0x00u);                           // Drop ROI pins BEFORE cold ret!
  __asm__ volatile("j 1f\n .Lwarm_h3:\n j .Lwarm_done\n 1:\n nop; nop; nop; nop\n" ::: "memory");
  return rc;
}

int main(void) {
  // Strictly enforce Stock-TT-PMOD bootPort == 2'b00 (Quad 0xEB Flash on uio[5:0])
  if (tv_boot_port() != 0u) return 1;

  // Open-drain invariant BEFORE unlocking uio[7:6]:
  //   bioOut = 0x00 ALWAYS on [7:6], bioDir = 0x00 (Hi-Z, external pull-ups HIGH!)
  bio_set_mask(0xFFu);
  bio_write(0x00u);
  bio_set_dir(0x00u);

  // Pass-5D B + D1 pinmux:
  //   uoFunc=1 (HW UART TX uo_out[4]), uioBioEn=0xC0 (unlock uio[7:6]),
  //   bioInSrc=1 (x21[7:0]=uioSync2), edgeSrcUio=1 (D1 QWAIT on uio[7:6], 0 jumpers!)
  IO_CFG = io_cfg_make_p5d(1u, 0xC0u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  delay_cycles(8u);

  uint32_t qsaved = qspi_enter_realtime();

  // ===========================================================================
  // PART A1: SAE J2716 SENT Sensor TX (exact 3.000 us/tick = 144 cyc/tick)
  //   Status = 0x3, Ch1 = 0xA5C ([0xA,0x5,0xC]), Ch2 = 0x37E (LSN [0xE,0x7,0x3])
  // ===========================================================================
  uint8_t tx_nibs[6] = { 0xAu, 0x5u, 0xCu, 0xEu, 0x7u, 0x3u };
  uint8_t tx_crc = sent_crc4_clmul(tx_nibs);

  g_ctx.sent_cyc[0] = SENT_SYNC_TKS * SENT_TICK_CYC;
  g_ctx.sent_cyc[1] = (12u + 0x3u) * SENT_TICK_CYC;
  for (uint32_t i = 0u; i < 6u; i++) {
    g_ctx.sent_cyc[2u + i] = (uint16_t)((12u + tx_nibs[i]) * SENT_TICK_CYC);
  }
  g_ctx.sent_cyc[8] = (uint16_t)((12u + tx_crc) * SENT_TICK_CYC);
  g_ctx.sent_cyc[9] = SENT_PAUSE_TKS * SENT_TICK_CYC;

  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  if (auto_bus_hot(0u, &g_ctx, 0u, 0u) != 0) return 2;

  delay_cycles(256u);

  // ===========================================================================
  // PART A2: Auto-Calibrating SAE J2716 SENT RX (+2.78% sensor clock skew!)
  //   Expects Ch1 = 0x7B4 ([0x7,0xB,0x4]), Ch2 = 0x91D (LSN [0xD,0x1,0x9])
  // ===========================================================================
  wfe_arm_pin_wait_timeout(SENT_PIN, 200000u);
  if (auto_bus_hot(1u, &g_ctx, 0u, 0u) != 0) return 3;

  // Auto-calibrate tick period from 56-tick Sync/Calibration pulse (g_ctx.sent_dt[0])
  uint32_t dt_sync = g_ctx.sent_dt[0];
  if (dt_sync < 6000u || dt_sync > 10500u) return 4;

  uint8_t rx_nibs[8]; // [0]=Status, [1..6]=Data[0..5], [7]=CRC
  for (uint32_t i = 0u; i < 8u; i++) {
    uint32_t tks = (SENT_SYNC_TKS * g_ctx.sent_dt[1u + i] + (dt_sync >> 1)) / dt_sync;
    if (tks < 12u || tks > 27u) return 5;
    rx_nibs[i] = (uint8_t)(tks - 12u);
  }

  // Verify SAE J2716 2010 CRC-4 on received 6 data nibbles via Zbkc CLMUL!
  uint8_t calc_rx_crc = sent_crc4_clmul(&rx_nibs[1]);
  if (calc_rx_crc != rx_nibs[7]) return 6;

  uint16_t rx_ch1 = ((uint16_t)rx_nibs[1] << 8) | ((uint16_t)rx_nibs[2] << 4) | (uint16_t)rx_nibs[3];
  uint16_t rx_ch2 = ((uint16_t)rx_nibs[6] << 8) | ((uint16_t)rx_nibs[5] << 4) | (uint16_t)rx_nibs[4];
  if (rx_ch1 != 0x7B4u || rx_ch2 != 0x91Du) return 7;

  delay_cycles(256u);

  // ===========================================================================
  // PART B — Transaction 1: LIN 2.2 Master Header (ID=0x15) -> Slave Response
  // ===========================================================================
  uint8_t pid1 = lin_make_pid(0x15u);         // PID = 0x55 via Zbb CPOP!
  g_ctx.lin_tx[0] = 0x55u;                    // LIN Sync byte
  g_ctx.lin_tx[1] = pid1;                     // Protected Identifier

  wfe_arm_pin_wait_timeout(LIN_PIN, 128u * LIN_BIT_CYC);
  if (auto_bus_hot(2u, &g_ctx, (5u << 8) | 2u, LIN_BIT_CYC) != 0) return 8;

  // Verify Slave Response [0x12, 0x64, 0x54, 0x56] + LIN 2.2 Enhanced Checksum
  if (g_ctx.lin_rx[0] != 0x12u || g_ctx.lin_rx[1] != 0x64u ||
      g_ctx.lin_rx[2] != 0x54u || g_ctx.lin_rx[3] != 0x56u) return 9;
  if (lin_enhanced_csum(pid1, g_ctx.lin_rx, 4u) != g_ctx.lin_rx[4]) return 10;

  delay_cycles(4u * LIN_BIT_CYC);

  // ===========================================================================
  // PART B — Transaction 2: LIN 2.2 Master Write Frame (ID=0x2A)
  // ===========================================================================
  uint8_t pid2 = lin_make_pid(0x2Au);         // PID = 0x6A via Zbb CPOP!
  g_ctx.lin_tx[0] = 0x55u;
  g_ctx.lin_tx[1] = pid2;
  g_ctx.lin_tx[2] = 0xCAu;
  g_ctx.lin_tx[3] = 0xFEu;
  g_ctx.lin_tx[4] = 0xBAu;
  g_ctx.lin_tx[5] = 0xBEu;
  g_ctx.lin_tx[6] = lin_enhanced_csum(pid2, &g_ctx.lin_tx[2], 4u);

  if (auto_bus_hot(2u, &g_ctx, 7u, LIN_BIT_CYC) != 0) return 11;

  qspi_exit_realtime(qsaved);

  // Report decoded Part A2 SENT [Ch1, Ch2] over HW UART TX before crt0 0xAA!
  uart_tx_byte(0xA2u);
  uart_tx_byte((uint8_t)(rx_ch1 >> 4));
  uart_tx_byte((uint8_t)(((rx_ch1 & 0xFu) << 4) | (rx_ch2 >> 8)));
  uart_tx_byte((uint8_t)(rx_ch2 & 0xFFu));
  return 0;
}
