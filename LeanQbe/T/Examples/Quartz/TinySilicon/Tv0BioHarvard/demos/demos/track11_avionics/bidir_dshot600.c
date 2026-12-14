// =============================================================================
// Track 11 Demo 2: Bidirectional DShot600 (Betaflight / Bluejay EDT Protocol)
//                  Inverted 600 kbps DShot TX -> Half-Duplex Turnaround ->
//                  750 kbps (5/4 x 600 kbps) 21-Bit GCR (5b/4b + NRZI) eRPM RX
// Target: Locked 1,264-FF TV0Bio-Harvard (Pass-5D), 48.0 MHz, bootPort = 2'b10
//
// Pinout (bootPort = 2'b10, 1-bit SPI Flash on uo_out[3:0]+ui_in[0], uio[7:0] FREE!):
//   uio[0]    = Single-wire half-duplex DShot600 ESC line (pull-up idle HIGH;
//               Pass-5D edgeSrcUio=1 + bioInSrc=1 locks QWAIT_UI_EDGE & x21[0]
//               directly on uio[0] — ZERO external ui_in jumpers!)
//   uo_out[4] = HW UART TX (uoFunc = 1, baudDiv = 8 -> eRPM telemetry + 0xAA PASS)
//
// Exact Betaflight Bidirectional DShot600 Timing @ 48.0 MHz (20.833 ns/cyc):
//   1. Inverted DShot600 TX (600.0 kbps = EXACT 80 cyc/bit = 1666.7 ns, active LOW!):
//      - Bit '0': T0L = EXACT 30 cyc (625.0 ns) LOW  + T0H = 50 cyc (1041.7 ns) HIGH
//      - Bit '1': T1L = EXACT 60 cyc (1250.0 ns) LOW + T1H = 20 cyc ( 416.7 ns) HIGH
//      - Inverted 4-bit CRC: crc = (~(val ^ (val >> 4) ^ (val >> 8))) & 0xF
//   2. Half-Duplex Bus Turnaround:
//      - Release uio[0] (bio_set_dir(0), pull-up holds HIGH), wait ~25-30 us for ESC
//   3. 750.0 kbps GCR 5b/4b + NRZI eRPM Telemetry RX (EXACT 64 cyc/bit = 1.333 us!):
//      - QWAIT_UI_EDGE locks to ESC's falling start edge (bit 0 = '0' LOW!)
//      - Samples 21 wire bits @ exact 64 cyc/bit -> gcr20 = (raw21 ^ (raw21 >> 1)) & 0xFFFFF
//      - Decodes four 5b->4b GCR nibbles -> 16b {eRPM12, inv_crc4} -> verifies inv CRC4
//      - Converts eee:mmmmmmmmm -> eRPM period_us = (m << e)!
// =============================================================================
#include "tv0bio.h"

// Official Betaflight / Bluejay GCR 5b -> 4b decode table (0xFF = invalid 5b code)
static const uint8_t g_gcr_dec[32] = {
  0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu, // 0x00..0x07
  0xFFu, 0x09u, 0x0Au, 0x0Bu, 0xFFu, 0x0Du, 0x0Eu, 0x0Fu, // 0x08..0x0F
  0xFFu, 0xFFu, 0x02u, 0x03u, 0xFFu, 0x05u, 0x06u, 0x07u, // 0x10..0x17
  0xFFu, 0x00u, 0x08u, 0x01u, 0xFFu, 0x04u, 0x0Cu, 0xFFu  // 0x18..0x1F
};

static uint32_t g_tx_msb32[3];
static uint32_t g_rx_raw21[3];

static inline uint16_t bidir_dshot_pack(uint16_t throttle, uint8_t telemetry) {
  uint16_t val = (uint16_t)(((throttle & 0x7FFu) << 1) | (telemetry & 1u));
  uint16_t crc = (uint16_t)((~(val ^ (val >> 4) ^ (val >> 8))) & 0xFu); // INVERTED CRC-4!
  return (uint16_t)((val << 4) | crc);
}

// -----------------------------------------------------------------------------
// Single Self-Warming Hot Engine (.text.hot, <= 256 B = <= 2 I-Cache lines!):
//   Runs ALL 3 full back-to-back Bidirectional DShot600 TX -> Half-Duplex
//   Turnaround -> 750 kbps 21-bit GCR eRPM RX cycles with ZERO Flash CS0# refills!
//   a0 = const uint32_t *tx_msb32 (frames << 16), a1 = uint32_t *rx_raw21, a2 = nframes (3)
//   Pass 0 (s0=0): silent I-Cache warm-up (uio[0] stays hi-Z input, skips QWAIT).
//   Pass 1 (s0=1): drains QSPI_BUSY_BIT, then executes all nframes live on uio[0]!
// -----------------------------------------------------------------------------
__attribute__((naked, noinline, aligned(128), section(".text.hot")))
static void bidir_dshot_run_hot(const uint32_t *tx_msb32 __attribute__((unused)),
                                uint32_t *rx_raw21 __attribute__((unused)),
                                uint32_t nframes __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.addi sp, -16\n"
    "c.swsp s0, 0(sp)\n"
    "c.swsp s1, 4(sp)\n"
    "c.swsp a0, 8(sp)\n"        // save tx_msb32 base
    "c.swsp a1, 12(sp)\n"       // save rx_raw21 base
    "c.mv   s1, a2\n"           // s1 = nframes (3)
    "c.li   s0, 0\n"            // s0 = 0 (Pass 0 silent warm-up)
    "c.li   a2, 1\n"            // Pass 0 runs 1 frame to touch all cache lines

    "0:\n"                      // .Lpass_start
    "c.beqz s0, 05f\n"
    // Pass 1: drain QSPI prefetcher so ZERO Flash CS0# activity occurs during all 3 frames!
    "lui    t0, 0x800\n"
    ".option norvc\n"
    "01:\n"
    "lw     t1, 0x20(t0)\n"
    "andi   t1, t1, 0x400\n"
    "bnez   t1, 01b\n"
    ".option rvc\n"

    "05:\n"                     // .Lframe_loop (a0=tx_ptr, a1=rx_ptr, a2=rem_frames)
    "c.lw   a3, 0(a0)\n"        // a3 = frame16 << 16 (MSB at bit 31)
    "c.addi a0, 4\n"
    "c.li   t0, 1\n"            // x22 set mask (uio[0] = 1 HIGH) & x24 dir=1
    ".option norvc\n"
    "li     t1, 0xFE\n"         // x23 clr keep-mask (uio[0] = 0 LOW)
    // Pre-drive bioOut[0]=1 before enabling bioDir[0]=s0 (1 on live, 0 on silent warm-up!)
    ".word  0x00028B33\n"       // add x22, t0(5), x0  -> bioOut[0] = 1 (idle HIGH)
    ".word  0x00040C33\n"       // add x24, s0(8), x0  -> bioDir[0] = live (1=TX, 0=silent)
    "li     a4, 16\n"           // 16 DShot600 bits (MSB-first)
    // Short idle HIGH setup (12 cyc) before Bit 15 falling edge
    "li     a5, 3\n"
    ".balign 4\n"
    "06:\n"
    ".option rvc\n"
    "c.addi a5, -1\n"
    "c.bnez a5, 06b\n"
    ".option norvc\n"

    // =========================================================================
    // Inverted DShot600 TX (EXACT 80 cyc/bit: T0L=30 cyc, T1L=60 cyc @ 48 MHz!)
    // Aligned on 128B I-Cache line boundary so 1:..2: (74 B) NEVER crosses a
    // cache line boundary — exact RVC instruction match to verified dshot600.c!
    // =========================================================================
    ".option rvc\n"
    ".balign 128\n"
    "1:\n"
    // Pull uio[0] LOW via BIO-Light x23 (clr): add x23, t1(x6), x0
    ".word  0x00030BB3\n"
    "bltz   a3, 2f\n"
    // --- '0' bit LOW: EXACT T0L = 30 cyc (625.0 ns @ 48.0 MHz!) ---
    "slli   a3, a3, 1\n"
    "li     a5, 9\n"
    "10:\n"
    "addi   a5, a5, -1\n"
    "bnez   a5, 10b\n"
    // Release uio[0] HIGH via BIO-Light x22 (set): add x22, t0(x5), x0
    ".word  0x00028B33\n"
    // --- '0' bit HIGH: EXACT T0H = 50 cyc (1041.7 ns -> Tbit = 80 cyc!) ---
    "addi   a4, a4, -1\n"
    "beqz   a4, 3f\n"
    "li     a5, 14\n"
    "nop\n"
    "11:\n"
    "addi   a5, a5, -1\n"
    "bnez   a5, 11b\n"
    "nop\n"
    "j      1b\n"

    ".p2align 2\n"
    "2:\n"
    // --- '1' bit LOW: EXACT T1L = 60 cyc (1250.0 ns @ 48.0 MHz!) ---
    "slli   a3, a3, 1\n"
    "li     a5, 17\n"
    "12:\n"
    "addi   a5, a5, -1\n"
    "bnez   a5, 12b\n"
    "nop; nop; nop; nop\n"
    // Release uio[0] HIGH via BIO-Light x22 (set): add x22, t0(x5), x0
    ".word  0x00028B33\n"
    // --- '1' bit HIGH: EXACT T1H = 20 cyc (416.7 ns -> Tbit = 80 cyc!) ---
    "addi   a4, a4, -1\n"
    "beqz   a4, 3f\n"
    "li     a5, 4\n"
    "nop\n"
    "13:\n"
    "addi   a5, a5, -1\n"
    "bnez   a5, 13b\n"
    "nop; nop\n"
    "j      1b\n"
    ".option norvc\n"

    // =========================================================================
    // Half-Duplex Turnaround: Hold HIGH >= 20 cyc, release uio[0] (bioDir = 0),
    // arm WFE edge directly on uio[0] (Pass-5D edgeSrcUio=1, mask=0x01), & QWAIT!
    // =========================================================================
    ".balign 4\n"
    "3:\n"
    "li     a5, 6\n"            // hold HIGH ~20 cyc so uioSync2[0] settles to 1!
    ".balign 4\n"
    "31:\n"
    ".option rvc\n"
    "c.addi a5, -1\n"
    "c.bnez a5, 31b\n"
    ".option norvc\n"
    ".word  0x00000C33\n"       // add x24, x0, x0 -> RELEASE uio[0] (input w/ pull-up!)

    "li     a3, 0\n"            // raw21 shift accumulator
    "li     a4, 2\n"            // Pass 0 warm-up: 2 RX iterations
    "beqz   s0, 6f\n"           // Pass 0 skips WFE + QWAIT_UI_EDGE!

    // Arm WFE_CFG for uio[0] edge (0x18 clear, 0x10 arm) & sleep in QWAIT_UI_EDGE (0x3)
    "lui    t0, 0x800\n"
    "li     t1, 0x18\n"         // WFE_PIN_MASK(0x01) | WFE_CLEAR_CAUSE
    "sw     t1, 0x10(t0)\n"
    ".option rvc\n"
    "c.addi t1, -8\n"           // 0x10 = WFE_PIN_MASK(0x01)
    ".option norvc\n"
    "sw     t1, 0x10(t0)\n"
    "li     t0, 3\n"            // QWAIT_UI_EDGE (0x3)
    ".word  0x00028A33\n"       // add x20, t0(5), x0 -> wake on ESC falling edge!
    // Center-align to T = +32 cyc (dead center of 64-cycle 750 kbps GCR bit 0!)
    "li     a5, 9\n"
    ".balign 4\n"
    "4:\n"
    ".option rvc\n"
    "c.addi a5, -1\n"
    "c.bnez a5, 4b\n"           // 9 iters = 26 cyc (+ ~5 cyc sync/wake -> T = +31..32 cyc!)
    ".option norvc\n"
    "li     a4, 21\n"           // 21 NRZI wire bits @ 750.0 kbps!

    // =========================================================================
    // 750.0 kbps GCR 5b/4b + NRZI RX (EXACT 64.000 cyc/bit = 1.333 us @ 48 MHz!)
    // =========================================================================
    ".balign 4\n"
    "6:\n"
    ".word  0x000A82B3\n"       // [cyc 0]  add t0, x21, x0 (uioSync2[7:0] in low byte)
    "bexti  t0, t0, 0\n"        // [cyc 1]  extract uio_in[0] (Zbs!)
    "sh1add a3, a3, t0\n"       // [cyc 2]  raw21 = (raw21 << 1) | bit (Zba!)
    ".option rvc\n"
    "c.addi a4, -1\n"           // [cyc 3]  2B
    "c.beqz a4, 8f\n"           // [cyc 4]  2B: done all 21 bits?
    ".option norvc\n"
    "li     a5, 18\n"           // [cyc 5]  18 iters = 17*3 + 2 = 53 cyc (cyc 6..58)
    ".balign 4\n"
    "7:\n"
    ".option rvc\n"
    "c.addi a5, -1\n"           // 2B
    "c.bnez a5, 7b\n"           // 2B
    ".option norvc\n"
    "nop; nop; nop\n"           // [cyc 59..61]
    "j      6b\n"               // [cyc 62..63] -> EXACT 64 cyc/bit!

    ".balign 4\n"
    "8:\n"
    ".option rvc\n"
    "c.sw   a3, 0(a1)\n"        // store captured raw21
    "c.addi a1, 4\n"
    // Wait cleanly for ESC release + inter-frame idle HIGH gap (~4 us = 192 cyc on live)
    "c.beqz s0, 82f\n"
    ".option norvc\n"
    "li     a5, 64\n"
    ".balign 4\n"
    "81:\n"
    ".option rvc\n"
    "c.addi a5, -1\n"
    "c.bnez a5, 81b\n"
    "82:\n"
    "c.addi a2, -1\n"           // rem_frames--
    "c.bnez a2, 05b\n"          // next bidirectional frame!

    // Pass 0 complete -> switch to Pass 1 (live=1) with ALL cache lines hot!
    "c.bnez s0, 9f\n"
    "c.li   s0, 1\n"
    "c.lwsp a0, 8(sp)\n"
    "c.lwsp a1, 12(sp)\n"
    "c.mv   a2, s1\n"           // live runs all nframes (3) back-to-back!
    "c.j    0b\n"

    "9:\n"
    "c.lwsp s0, 0(sp)\n"
    "c.lwsp s1, 4(sp)\n"
    "c.addi sp, 16\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// Cold GCR 5b/4b + NRZI + Inverted CRC-4 decoder
// Returns 0 on success (writes eRPM period in us to *erpm_us_out), non-zero on error!
static int gcr_decode_erpm(uint32_t raw21, uint16_t *erpm_raw_out, uint16_t *erpm_us_out) {
  // Start bit (wire bit 0 = raw21[20]) MUST be 0 (falling start edge)!
  if ((raw21 & (1u << 20)) != 0u) return -1;

  // NRZI XOR decode: 21 wire bits -> 20 GCR bits!
  uint32_t gcr20 = (raw21 ^ (raw21 >> 1)) & 0xFFFFFu;

  // Decode four 5b -> 4b GCR nibbles (MSB nibble first)
  uint32_t pkt16 = 0u;
  for (int i = 3; i >= 0; i--) {
    uint8_t nib = g_gcr_dec[(gcr20 >> (i * 5)) & 0x1Fu];
    if (nib == 0xFFu) return -2;
    pkt16 = (pkt16 << 4) | (uint32_t)nib;
  }

  uint16_t erpm12  = (uint16_t)(pkt16 >> 4);
  uint16_t rx_crc  = (uint16_t)(pkt16 & 0xFu);
  uint16_t exp_crc = (uint16_t)((~(erpm12 ^ (erpm12 >> 4) ^ (erpm12 >> 8))) & 0xFu);
  if (rx_crc != exp_crc) return -3;

  uint32_t exp_s = (uint32_t)(erpm12 >> 9);
  uint32_t mant  = (uint32_t)(erpm12 & 0x1FFu);
  *erpm_raw_out  = erpm12;
  *erpm_us_out   = (uint16_t)(mant << exp_s);
  return 0;
}

int main(void) {
  // bootPort=2'b10: pre-drive bioOut[0]=1 (idle HIGH), keep bioDir[0]=0 (input w/ pull-up),
  // enable BIO-Light on uio[0], bioInSrc=1, Pass-5D edgeSrcUio=1 (zero ui_in jumpers!)
  bio_set_mask(0xFFu);
  bio_write(0x01u);
  bio_set_dir(0x00u);
  IO_CFG = io_cfg_make_p5d(1u, 0x01u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  delay_cycles(8u); // Settle edgeSrcUio synchronizer

  // Stage 3 real Bidirectional DShot600 throttle commands (inverted CRC-4!)
  g_tx_msb32[0] = (uint32_t)bidir_dshot_pack(48u,   0u) << 16; // 0x0609
  g_tx_msb32[1] = (uint32_t)bidir_dshot_pack(1024u, 0u) << 16; // 0x8007
  g_tx_msb32[2] = (uint32_t)bidir_dshot_pack(1800u, 0u) << 16; // 0xE100

  // Pause speculative I-Cache prefetch & drain QSPI before entering .text.hot
  uint32_t qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  bidir_dshot_run_hot(g_tx_msb32, g_rx_raw21, 3u);
  roi_stop();

  qspi_exit_realtime(qcfg);

  // Expected ESC eRPM raw replies: 0x32A (596 us), 0x1A5 (421 us), 0x0E8 (232 us)
  static const uint16_t exp_raw[3] = { 0x32Au, 0x1A5u, 0x0E8u };
  uint16_t erpm_us[3];

  for (uint32_t i = 0u; i < 3u; i++) {
    uint16_t raw12 = 0u, per_us = 0u;
    int rc = gcr_decode_erpm(g_rx_raw21[i], &raw12, &per_us);
    if (rc != 0) return (int)(1u + i);
    if (raw12 != exp_raw[i]) return (int)(4u + i);
    erpm_us[i] = per_us;
  }

  // Emit all 3 decoded eRPM periods (little-endian 16-bit, 6 bytes) over HW UART TX
  // ({0x54,0x02}, {0xA5,0x01}, {0xE8,0x00} -> none collide with 0xAA or 0xF0..0xFF!)
  for (uint32_t i = 0u; i < 3u; i++) {
    uart_tx_byte((uint8_t)(erpm_us[i] & 0xFFu));
    uart_tx_byte((uint8_t)(erpm_us[i] >> 8));
  }
  return 0;
}
