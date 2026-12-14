// =============================================================================
// Track 7 Demo 1: Direct-RF AM Receiver (1.500 MHz, Zbb CPOP IQ) +
//                 Direct-RF NCO 2-FSK Transmitter (1.500 / 2.000 MHz)
// Target: Locked 1,259-FF TV0Bio-Harvard (Pass-5BC), 48.0 MHz, bootPort = 2'b00
//
// Pinout (bootPort = 2'b00, Stock QSPI Flash on uio[7:0], uoFunc = 1):
//   ui_in[0]  = 1-bit oversampled Direct-RF AM comparator input (1.500 MHz carrier)
//   uo_out[0] = Direct-RF NCO 2-FSK RF TX output (1.500 MHz / 2.000 MHz)
//   uo_out[1] = RX hot-loop active marker (TB checks hot_flash_txns == 0 + PWM audio)
//   uo_out[2] = TX hot-loop active marker (TB checks hot_flash_txns == 0 + FSK freqs)
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> telemetry + crt0 0xAA on PASS)
//   uo_out[7] = HW DAC_PWM (DAC_MODE_PWM1 /1 @ 46.875 kHz, 9.84 ENOB demod audio & PA env)
//
// DSP Architecture (100% resident in .text.hot <= 512 B, ZERO hot Flash misses!):
//   Part A — Direct-RF 1-Bit Quadrature IQ AM Demodulator:
//     - Samples ui_in[0] at exact 12.000 Msps (4 cyc/sample via single-cycle
//       `andi t0, x21, 1` + Zba `sh1add` in a 2-sample unrolled zero-straddle loop).
//     - 6 coherent 32-sample blocks per 1024-cycle audio frame (exact 160-cycle
//       inter-block stride = 5.000 RF carrier cycles -> 0-deg LO phase drift!).
//     - 2-instruction Quadrature IQ Mixer + CIC Decimator per 32-sample block:
//         I += rv_cpop(w ^ 0x0F0F0F0Fu) - 16
//         Q += rv_cpop(w ^ 0x3C3C3C3Cu) - 16
//       (12.000 Msps / 8 = 1.500000 MHz exact quadrature LO!)
//     - Branchless Zbb MIN/MAX alpha-max-beta-min envelope detector:
//         env = max(|I|, |Q|) + (min(|I|, |Q|) >> 1)
//       scaled by 12x (`sh1add` + `slli`) and clamped to 1023 (`min`) -> live
//       `DAC_MODE_PWM1` output on uo_out[7], lock-stepped to exact 1024-cycle
//       (46.875 kHz) PWM boundaries via hardware `QWAIT_ALIGN256`!
//   Part B — Direct-RF 32-Bit Phase-Accumulator NCO 2-FSK Transmitter:
//     - Exact 6-cycle/tick (8.000 MHz NCO rate) 32-bit phase accumulator in .text.hot:
//         bit 0 -> phase_inc = 0x30000000 -> 1.500000 MHz exact!
//         bit 1 -> phase_inc = 0x40000000 -> 2.000000 MHz exact!
//     - Branchless Zicond tuning-word select; transmits 16-bit pattern 0xA53C
//       (MSB-first, 320 NCO ticks = 1920 cyc = 40.0 us/symbol = 25.0 kbps) on
//       uo_out[0] while driving PA envelope on uo_out[7] (`DAC_MODE_PWM1`).
// =============================================================================
#include "tv0bio.h"

#define AM_RX_FRAMES       81u          // 81 frames -> 80 complete 1024-cyc (46.875 kHz) PWM periods!
#define FSK_TX_PATTERN     0xA53Cu      // 16-bit FSK payload (8x '0' @ 1.5 MHz, 8x '1' @ 2.0 MHz)
#define FSK_TX_BITS        16u
#define FSK_TICKS_PER_SYM  320u         // 320 * 6 cyc = 1920 cyc = 40.0 us/sym (60 / 80 RF cyc)

// -----------------------------------------------------------------------------
// Part A Hot Kernel (.text.hot, 128B-aligned, naked): 12.000 Msps Zbb CPOP IQ AM RX
//   a0 = n_frames    : number of 1024-cycle (46.875 kHz) audio frames
//   a1 = dac_or_mask : 0x0000 (silent I-Cache warm-up) or 0x1400 (DAC_PWM1 live audio)
// Returns last demodulated envelope level (0..1023) in a0.
// -----------------------------------------------------------------------------
__attribute__((naked, noinline, aligned(128), section(".text.hot")))
static uint32_t sdr_am_rx_hot(uint32_t n_frames __attribute__((unused)),
                              uint32_t dac_or_mask __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option norvc\n"
    "addi   sp, sp, -16\n"
    "sw     s0, 0(sp)\n"
    "sw     s1, 4(sp)\n"
    "sw     a1, 8(sp)\n"            // 8(sp) = dac_or_mask (0x0000 or 0x1400)
    "mv     t2, a0\n"               // t2 = n_frames
    "li     s0, 0x0F0F0F0F\n"       // I-channel 1.500 MHz LO mask (12 Msps / 8)
    "li     s1, 0x3C3C3C3C\n"       // Q-channel 1.500 MHz LO mask (90 deg shifted)
    "lui    a5, 0x800\n"            // a5 = MMIO_BASE (0x0080_0000)

    // Align first frame cleanly to a 256-cycle boundary (0 mod 1024 prepared by caller)
    "li     t0, 2\n"                // QWAIT_ALIGN256
    ".word  0x00028A33\n"           // add x20, t0(5), x0 -> qwait(QWAIT_ALIGN256)

    ".balign 4\n"
    "1:\n"                          // .Lframe_loop (starts at exact 0 mod 1024 + const)
    "li     a3, -96\n"              // I_acc = -6 * 16 (removes DC bias across 6 blocks)
    "li     a4, -96\n"              // Q_acc = -6 * 16
    "li     a2, 6\n"                // 6 coherent 32-sample blocks per 1024-cycle PWM frame

    ".balign 4\n"
    "2:\n"                          // .Lblk_loop (starts every EXACT 160 cyc = 5 RF periods!)
    ".option rvc\n"
    "c.li   a0, 0\n"                // [cyc -2] clear 32-sample shift word (2B)
    "c.li   a1, 16\n"               // [cyc -1] 16 pairs = 32 samples (2B -> 4B pair!)
    ".option norvc\n"

    ".balign 4\n"
    "3:\n"                          // .Lsamp_loop: EXACT 4.000 cyc/sample = 12.000 Msps!
    ".word  0x001AF293\n"           // [cyc 0] andi t0, x21, 1  (read uiSync2[0] directly!)
    "sh1add a0, a0, t0\n"           // [cyc 1] a0 = (a0 << 1) + t0 (Zba!)
    ".option rvc\n"
    "c.addi a1, -1\n"               // [cyc 2] pair counter-- (2B)
    "c.nop\n"                       // [cyc 3] pad to 4 cyc (2B -> 4B pair!)
    ".option norvc\n"
    ".word  0x001AF293\n"           // [cyc 4] andi t0, x21, 1  (second sample of pair!)
    "sh1add a0, a0, t0\n"           // [cyc 5] a0 = (a0 << 1) + t0 (Zba!)
    "bnez   a1, 3b\n"               // [cyc 6..7] taken=2 cyc (8 cyc/pair!), NT=1 cyc (@126)

    // --- 2-Instruction Quadrature IQ Mixer + CIC Decimator (cyc 127..134) ---
    "xor    t0, a0, s0\n"           // [cyc 127] mix with I-LO (0x0F0F0F0F)
    "cpop   t0, t0\n"               // [cyc 128] Zbb CPOP!
    "add    a3, a3, t0\n"           // [cyc 129] I_acc += cpop
    "xor    t0, a0, s1\n"           // [cyc 130] mix with Q-LO (0x3C3C3C3C)
    "cpop   t0, t0\n"               // [cyc 131] Zbb CPOP!
    "add    a4, a4, t0\n"           // [cyc 132] Q_acc += cpop
    "addi   a2, a2, -1\n"           // [cyc 133] blk_cnt--
    "beqz   a2, 5f\n"               // [cyc 134] last block -> envelope (NT=1 cyc)

    // Pad remaining 25 cycles (cyc 135..159) so next block starts at EXACT cyc 160!
    "li     a0, 7\n"                // [cyc 135]
    ".balign 4\n"
    "4:\n"
    ".option rvc\n"
    "c.addi a0, -1\n"               // [2B]
    "c.bnez a0, 4b\n"               // [2B] 7 iters = 6*3 + 2 = 20 cyc (cyc 136..155)
    ".option norvc\n"
    "j      2b\n"                   // [cyc 156..157] -> .Lblk_loop (158,159) -> Sample 0 @ 160!

    // --- Branchless Zbb MIN/MAX Alpha-Max-Beta-Min Envelope + DAC_PWM1 Update ---
    ".balign 4\n"
    "5:\n"                          // .Lblk_done (~cyc 936 of 1024)
    "sub    t0, zero, a3\n"         // -I
    "max    a3, a3, t0\n"           // |I| (Zbb max!)
    "sub    t0, zero, a4\n"         // -Q
    "max    a4, a4, t0\n"           // |Q| (Zbb max!)
    "max    t0, a3, a4\n"           // hi = max(|I|, |Q|) (Zbb max!)
    "min    t1, a3, a4\n"           // lo = min(|I|, |Q|) (Zbb min!)
    "srli   t1, t1, 1\n"            // lo >> 1 (beta = 0.5)
    "add    t0, t0, t1\n"           // env = hi + (lo >> 1)
    "sh1add t0, t0, t0\n"           // 3 * env (Zba sh1add!)
    "slli   t0, t0, 2\n"            // 12 * env (~36..~850 across 0..1023 DAC range)
    "li     t1, 1023\n"
    "min    a0, t0, t1\n"           // a0 = clamped 10-bit [0..1023] (Zbb min!)
    "lw     t1, 8(sp)\n"            // reload dac_or_mask (0x0000 warm-up / 0x1400 live)
    "czero.eqz t0, a0, t1\n"        // Zicond: force 0 if warm-up (dac_or_mask == 0)
    "or     t0, t0, t1\n"           // combine EN|MODE_PWM1|level
    "sw     t0, 0x30(a5)\n"         // write DAC_PWM_CFG (+0x30) in safe LOW tail (~cyc 960)

    "li     t0, 2\n"                // QWAIT_ALIGN256 -> lock-step to exact 1024-cyc wrap!
    "addi   t2, t2, -1\n"           // n_frames--
    ".word  0x00028A33\n"           // add x20, t0(5), x0 -> wait until cycleCnt[7:0] == 0!
    "bnez   t2, 1b\n"               // next 1024-cycle audio frame (0-cycle drift!)

    "lw     s0, 0(sp)\n"
    "lw     s1, 4(sp)\n"
    "addi   sp, sp, 16\n"
    "ret\n"
    ".option pop\n"
  );
}

// -----------------------------------------------------------------------------
// Part B Hot Kernel (.text.hot, naked): 32-Bit Phase-Accumulator NCO 2-FSK RF TX
//   a0 = data_msb (16-bit payload in low 16 bits, transmitted MSB-first)
//   a1 = nbits
//   a2 = ticks_per_sym (exact 6 cycles/tick = 8.000 MHz NCO rate @ 48.0 MHz!)
//       bit 0 -> inc = 0x30000000 -> 1.500000 MHz exact!
//       bit 1 -> inc = 0x40000000 -> 2.000000 MHz exact!
//   Caller sets bioMask=0x00 for silent warm-up or bioMask=0x01 for live TX
//   (so uo_out[2] TX-active marker stays untouched by x21 writes!).
// -----------------------------------------------------------------------------
__attribute__((naked, noinline, aligned(64), section(".text.hot")))
static void sdr_fsk_tx_hot(uint32_t data_msb __attribute__((unused)),
                           uint32_t nbits __attribute__((unused)),
                           uint32_t ticks_per_sym __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option norvc\n"
    "slli   t2, a0, 16\n"           // align 16-bit payload to bits [31:16] (MSB-first)
    "li     a3, 0\n"                // a3 = 32-bit NCO phase accumulator
    "lui    a4, 0x30000\n"          // a4 = inc_0 = 0x30000000 (1.500000 MHz @ 8 MHz NCO)
    "lui    a5, 0x40000\n"          // a5 = inc_1 = 0x40000000 (2.000000 MHz @ 8 MHz NCO)

    ".balign 4\n"
    "1:\n"                          // .Lsym_loop
    "srli   t0, t2, 31\n"           // extract current MSB symbol bit (0 or 1)
    "slli   t2, t2, 1\n"            // shift next symbol bit up
    "czero.nez t1, a4, t0\n"        // Zicond: inc_0 if bit==0 else 0
    "czero.eqz t0, a5, t0\n"        // Zicond: inc_1 if bit==1 else 0
    "or     t1, t1, t0\n"           // t1 = active phase_inc (0x30000000 or 0x40000000)
    "mv     t0, a2\n"               // t0 = ticks_per_sym

    ".balign 4\n"
    "2:\n"                          // .Lnco_loop: EXACT 6 cycles/tick = 8.000 MHz!
    ".option rvc\n"
    "c.add  a3, t1\n"               // [cyc 0] phase += phase_inc (2B)
    "c.addi t0, -1\n"               // [cyc 1] ticks-- (2B -> 4B pair!)
    ".option norvc\n"
    "srli   a0, a3, 31\n"           // [cyc 2] RF square-wave bit = phase[31]
    ".word  0x00050AB3\n"           // [cyc 3] add x21, a0(10), x0 -> uo_out[0] = RF!
    "bnez   t0, 2b\n"               // [cyc 4..5] taken=2 cyc -> EXACT 6 cyc/tick!

    "addi   a1, a1, -1\n"           // nbits--
    "bnez   a1, 1b\n"

    // Return uo_out[0] cleanly LOW at end of FSK burst
    ".word  0x00000AB3\n"           // add x21, x0, x0 -> uo_out[0] = 0
    "ret\n"
    ".option pop\n"
  );
}

int main(void) {
  // Verify bootPort = 2'b00 (Stock Quad QSPI Flash on uio[7:0])
  if (tv_boot_port() != 0u) return 1;

  // Enable uoFunc=1 (UART TX on uo_out[4]), bioInSrc=0 (ui_in[7:0] in x21[7:0]),
  // and DAC_PWM on uo_out[7] (IO_CFG_DAC_PWM_EN)
  IO_CFG = io_cfg_make_ex(1u, 0x00u, 0u, 0u, 1u, 0u, 0u, 0u);
  DAC_PWM_CFG = 0u;
  bio_set_mask(0x07u);
  bio_write(0x00u);

  // Disable speculative I-Cache next-line prefetch during real-time SDR kernels
  uint32_t qcfg = qspi_enter_realtime();

  // =========================================================================
  // PART A: Direct-RF 1-Bit Zbb CPOP Quadrature IQ AM Receiver (1.500 MHz)
  // =========================================================================
  // Pass 0: Silent warm-up of sdr_am_rx_hot (loads all .text.hot lines, DAC off)
  (void)sdr_am_rx_hot(1u, 0u);
  delay_cycles(16u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // Align to just before a 1024-cycle PWM period wrap ([768..960] mod 1024)
  // so sdr_am_rx_hot's initial QWAIT_ALIGN256 lands at EXACT 0 mod 1024!
  while (((bio_cycle() & 0x3FFu) < 768u) || ((bio_cycle() & 0x3FFu) > 960u)) {}

  // Assert uo_out[1] = 1 (rx_hot_active) and run 80 live 46.875 kHz audio frames
  roi_start();
  bio_write(0x02u);
  uint32_t last_env = sdr_am_rx_hot(AM_RX_FRAMES, DAC_PWM_MAKE(1u, DAC_MODE_PWM1, 0u));
  bio_write(0x00u);
  DAC_PWM_CFG = 0u;
  if (last_env == 0u) return 2;

  // =========================================================================
  // PART B: Direct-RF 32-Bit NCO 2-FSK Transmitter (1.500 / 2.000 MHz)
  // =========================================================================
  // Pass 0: Silent warm-up of sdr_fsk_tx_hot with bioMask=0x00
  bio_set_mask(0x00u);
  sdr_fsk_tx_hot(FSK_TX_PATTERN, 1u, 4u);
  delay_cycles(16u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // Drive steady PA envelope on uo_out[7] (75% PWM1) & assert uo_out[2] (tx_hot_active)
  DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, 768u);
  bio_set_mask(0x07u);
  bio_write(0x04u);        // uo_out[2] = 1 (TX active), uo_out[0] = 0
  bio_set_mask(0x01u);     // mask x21 writes to ONLY uo_out[0] (preserves uo_out[2]!)

  // Transmit 16-bit FSK burst 0xA53C (1.500 MHz / 2.000 MHz, ZERO Flash misses!)
  sdr_fsk_tx_hot(FSK_TX_PATTERN, FSK_TX_BITS, FSK_TICKS_PER_SYM);

  // Deassert TX markers and turn off PA envelope
  bio_set_mask(0x07u);
  bio_write(0x00u);
  DAC_PWM_CFG = 0u;
  roi_stop();

  qspi_exit_realtime(qcfg);

  // Emit telemetry markers over HW UART TX before crt0 emits final 0xAA
  uart_tx_byte(0x71u);                         // Track 7 Demo 1 marker
  uart_tx_byte((uint8_t)(FSK_TX_PATTERN >> 8));
  uart_tx_byte((uint8_t)(FSK_TX_PATTERN & 0xFFu));
  return 0;
}
