// =============================================================================
// Track 21 Deliverable 1: Composite NTSC Video (RS-170) & 38.0 kHz NEC IR Remote
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz, bootPort = 2'b00
//
// Pinout (bootPort = 2'b00, Stock TT QSPI Flash on uio[5:0], Pass-5D C bioHiEn=1):
//   uo_out[1:0] = 2-Pin Composite NTSC Video Resistor DAC:
//                   2'b00 = Sync (0.0 V),  2'b01 = Black/Blanking (0.3 V),
//                   2'b10 = Gray (0.65 V), 2'b11 = Peak White (1.0 V)
//   uo_out[2]   = NTSC hot-loop ROI (asserts hot_flash_txns == 0)
//   uo_out[3]   = IR hot-loop ROI   (asserts hot_flash_txns == 0)
//   uo_out[4]   = HW UART TX (uoFunc=1, 8N1 baudDiv=8 -> telemetry + crt0 0xAA)
//   uo_out[7]   = BIO-11 (Pass-5D C): Exact 38.005 kHz (33.3% duty) NEC IR TX
//                 (1,263-cyc period = 421 cyc HIGH / 842 cyc LOW, +0.01% exact!)
//   ui_in[1]    = Demodulated NEC IR RX (active-low TSOP38238-style, locked via
//                 QWAIT_UI_EDGE with edgeSrcUio = 0!)
//
// Protocol & Real-Time Timing @ 48.0 MHz:
//   - Part A1 (NEC IR TX): 32-bit NEC frame (Addr=0x54, ~Addr=0xAB, Cmd=0x12,
//     ~Cmd=0xED) modulated onto BIO-11 at exact 38.005 kHz, 33.3% duty.
//   - Part A2 (NEC IR RX): Edge-locked QWAIT_UI_EDGE decoder on ui_in[1]
//     captures 32-bit NEC frame (Addr=0x64, ~Addr=0x9B, Cmd=0x5D, ~Cmd=0xA2),
//     verifies inverse address & command bytes, and feeds live Cmd=0x5D to NTSC!
//   - Part B (Composite NTSC RS-170): 3 pre-eq half-lines (1,525 cyc, 110 sync),
//     3 VSYNC serration half-lines (1,525 cyc, 1,299 broad sync), 3 post-eq
//     half-lines (1,525 cyc, 110 sync), 2 VBP blanking lines (3,050 cyc), and
//     NTSC_ACTIVE_LINES active scanlines (exact 3,050 cyc = 63.542 us, 0-cyc
//     jitter, 226 HSYNC, 226 BP, 2,526 active gray/white bars encoding 0x5D,
//     72 FP) with ZERO Flash transactions across BOTH IR and NTSC ROIs!
// =============================================================================
#include "tv0bio.h"

// Real-silicon defaults (override via -DIR_TIME_SCALE=16u -DNTSC_ACTIVE_LINES=10u for fast RTL sim)
#ifndef IR_TIME_SCALE
#define IR_TIME_SCALE 1u
#endif

#ifndef NTSC_ACTIVE_LINES
#define NTSC_ACTIVE_LINES 240u
#endif

#ifndef NTSC_VBP_LINES
#define NTSC_VBP_LINES 2u
#endif

// Exact 38.005 kHz NEC IR carrier (48.0 MHz / 1,263 = 38,004.75 Hz, 421/1263 = 33.33%)
// Real silicon (scale=1): 342 AGC pulses (8.98 ms), 22 bit pulses (561.3 us).
// Fast sim (scale=16): 21 AGC pulses (20 consecutive exact 1,263-cyc periods!), 1 bit pulse.
#define IR_AGC_MARK_P        ((342u / IR_TIME_SCALE) ? (342u / IR_TIME_SCALE) : 2u)
#define IR_BIT_MARK_P        ((22u  / IR_TIME_SCALE) ? (22u  / IR_TIME_SCALE) : 1u)
#define IR_AGC_SPACE_C       (216000u / IR_TIME_SCALE)
#define IR_ZERO_SPACE_C      (27000u  / IR_TIME_SCALE)
#define IR_ONE_SPACE_C       (81000u  / IR_TIME_SCALE)
#define IR_BIT_THRESH_C      (54000u  / IR_TIME_SCALE)

#define IR_TX_ADDR           0x54u
#define IR_TX_CMD            0x12u
#define IR_TX_FRAME          ((uint32_t)IR_TX_ADDR | ((uint32_t)(~IR_TX_ADDR & 0xFFu) << 8) | \
                              ((uint32_t)IR_TX_CMD << 16) | ((uint32_t)(~IR_TX_CMD & 0xFFu) << 24))

#define IR_RX_EXP_ADDR       0x64u
#define IR_RX_EXP_CMD        0x5Du

// All hot-loop state lives strictly in D-TCM (0 Flash .rodata reads inside ROIs!)
typedef struct {
  uint32_t tx_frame;      // +0x00: 32-bit NEC frame LSB-first
  uint32_t agc_mark_p;    // +0x04: carrier pulse count for 9.0 ms AGC mark
  uint32_t agc_space_c;   // +0x08: cycles for 4.5 ms AGC space
  uint32_t bit_mark_p;    // +0x0C: carrier pulse count for 562.5 us bit mark
  uint32_t zero_space_c;  // +0x10: cycles for 562.5 us '0' space
  uint32_t one_space_c;   // +0x14: cycles for 1687.5 us '1' space
  uint32_t bit_thresh_c;  // +0x18: RX '0'/'1' space threshold (1125 us)
  uint32_t rx_agc_mark;   // +0x1C: measured RX AGC mark cycles
  uint32_t rx_agc_space;  // +0x20: measured RX AGC space cycles
  uint32_t rx_frame;      // +0x24: decoded 32-bit RX NEC frame
} IrCtx;

typedef struct {
  uint32_t vbp_lines;     // +0x00: VBP blanking line count
  uint32_t total_lines;   // +0x04: vbp_lines + active_lines
  uint8_t  vbp_bars[16];  // +0x08: 12x 0x05 (Black/Blanking) + 4B pad for speculative lbu
  uint8_t  act_bars[16];  // +0x18: 12 active bars (White, Gray, Black, Gray, 8b ir_rx_cmd) + 4B pad
} NtscCfg;

static IrCtx   g_ir;
static NtscCfg g_ntsc[2];

// =============================================================================
// Hot Kernel 1 (.text.hot): Self-Warming NEC IR TX (38.005 kHz on BIO-11) +
//                           Edge-Locked NEC IR RX (QWAIT_UI_EDGE on ui_in[1])
//   a0 = &g_ir
//   Pass 0 (live=0): pre-touches all IR I-Cache lines with uo_out[3]=0, BIO-11=0.
//   Pass 1 (live=1): asserts IR ROI uo_out[3]=1, transmits 32-bit NEC frame at
//                    exact 421 cyc HIGH / 842 cyc LOW = 1,263 cyc (38.005 kHz),
//                    then decodes 32-bit active-low NEC frame on ui_in[1] via
//                    QWAIT_UI_EDGE / QWAIT_UI_RISE with hot_flash_txns == 0!
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void ir_session_hot(IrCtx *ctx __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "addi  sp, sp, -16\n"
    "sw    s0, 0(sp)\n"
    "sw    s1, 4(sp)\n"
    "sw    ra, 8(sp)\n"

    "mv    s0, a0\n"                    // s0 = &g_ir
    "li    s1, 0\n"                     // s1 = 0 (Pass 0 silent pre-warm), 1 (Pass 1 live)
    "j     .Lir_pass\n"

    // -------------------------------------------------------------------------
    // Local helper: emit a1 carrier pulses @ exact 421 HIGH / 842 LOW (1,263 cyc)
    // followed by a2 cycles of LOW space. Preserves s0, s1, a4, a5!
    // -------------------------------------------------------------------------
    ".Lir_burst:\n"
    "beqz  s1, .Lir_burst_ret\n"        // Pass 0 silent warmup (at 0x18e -> .Lir_p_loop at 0x190!)
    ".Lir_p_loop:\n"
    ".word 0x40900a93\n"                // ori x21, x0, 0x409 -> BIO-11=1, IR ROI=1, DAC=Black [T=0]
    "li    a3, 140\n"                   // 1 cyc
    "1:\n"
    "addi  a3, a3, -1\n"                // 1 cyc
    "bnez  a3, 1b\n"                    // 2 tk / 1 nt -> 140*3 - 1 = 419 cyc (HIGH=421 EXACT!)
    ".word 0x00900a93\n"                // ori x21, x0, 0x009 -> BIO-11=0, IR ROI=1 [HIGH=421 cyc EXACT!]
    "addi  a1, a1, -1\n"                // 1 cyc
    "beqz  a1, .Lir_space\n"            // 1 nt / 3 tk
    "li    a3, 278\n"                   // 1 cyc
    "2:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 2b\n"                    // 278*3 - 1 = 833 cyc
    "nop\n"                             // 1 cyc
    "nop\n"                             // 1 cyc
    "bnez  a1, .Lir_p_loop\n"           // 3 tk -> LOW = 1+1+1+1+833+2+3 = 842 cyc (1,263 EXACT!)
    ".Lir_space:\n"
    ".word 0x000a0533\n"                // a0 = bio_cycle()
    "add   a2, a2, a0\n"                // a2 = target end of space
    "addi  a3, a2, -264\n"              // QWAIT_ALIGN256 sleep threshold
    "30:\n"
    ".word 0x000a0533\n"                // a0 = bio_cycle()
    "sub   a0, a0, a3\n"
    "bgez  a0, 3f\n"
    ".word 0x00200a13\n"                // QWAIT_ALIGN256 (low-power sleep during long IR space!)
    "j     30b\n"
    "3:\n"
    ".word 0x000a0533\n"                // a0 = bio_cycle()
    "sub   a0, a0, a2\n"
    "bltz  a0, 3b\n"
    ".Lir_burst_ret:\n"
    "ret\n"

    // -------------------------------------------------------------------------
    // Main IR TX + IR RX Session (Pass 0 warms all lines; Pass 1 runs live!)
    // -------------------------------------------------------------------------
    ".Lir_pass:\n"
    "beqz  s1, 4f\n"
    ".word 0x00900a93\n"                // Pass 1: assert IR ROI uo_out[3]=1, DAC=Black(01), BIO-11=0
    "4:\n"
    // 1. NEC AGC Leader Mark (9.0 ms / scale) + Leader Space (4.5 ms / scale)
    "lw    a1, 4(s0)\n"                 // agc_mark_p
    "lw    a2, 8(s0)\n"                 // agc_space_c
    "jal   ra, .Lir_burst\n"

    // 2. 32 Data Bits LSB-first (Addr, ~Addr, Cmd, ~Cmd)
    "lw    a4, 0(s0)\n"                 // tx_frame
    "li    a5, 32\n"
    ".Lir_tx_bit:\n"
    "lw    a1, 12(s0)\n"                // bit_mark_p
    "lw    a2, 16(s0)\n"                // zero_space_c
    "lw    a0, 20(s0)\n"                // one_space_c
    "andi  a3, a4, 1\n"
    "czero.nez a2, a2, a3\n"            // Zicond branchless space select
    "czero.eqz a0, a0, a3\n"
    "or    a2, a2, a0\n"
    "jal   ra, .Lir_burst\n"
    "srli  a4, a4, 1\n"
    "addi  a5, a5, -1\n"
    "bnez  a5, .Lir_tx_bit\n"

    // 3. Final NEC Stop Mark + quiet tail so TB demodulator cleanly ends stop mark
    "lw    a1, 12(s0)\n"                // bit_mark_p
    "li    a2, 1800\n"                  // > 1,263 cyc quiet LOW tail before RX wait
    "jal   ra, .Lir_burst\n"

    // 4. NEC IR RX on ui_in[1] (active-low TSOP38238, locked via QWAIT_UI_EDGE/RISE!)
    "beqz  s1, .Lir_rx_done\n"          // Pass 0 skips blocking QWAIT!
    ".word 0x00300a13\n"                // QWAIT_UI_EDGE: AGC mark falling edge
    ".word 0x000a0533\n"                // a0 = t_agc0
    ".word 0x00b00a13\n"                // QWAIT_UI_RISE: AGC mark rising edge
    ".word 0x000a05b3\n"                // a1 = t_agc1
    "sub   a2, a1, a0\n"
    "sw    a2, 28(s0)\n"                // rx_agc_mark
    ".word 0x00300a13\n"                // QWAIT_UI_EDGE: AGC space end / bit 0 mark fall
    ".word 0x000a0533\n"                // a0 = t_bit0_fall
    "sub   a0, a0, a1\n"
    "sw    a0, 32(s0)\n"                // rx_agc_space

    "li    a4, 0\n"                     // rx_frame accumulator
    "li    a5, 0\n"                     // bit index 0..31
    "lw    t2, 24(s0)\n"                // bit_thresh_c
    "li    a3, 32\n"
    ".Lir_rx_bit:\n"
    ".word 0x00b00a13\n"                // QWAIT_UI_RISE: end of bit mark -> start of space
    ".word 0x000a0533\n"                // a0 = ts
    ".word 0x00300a13\n"                // QWAIT_UI_EDGE: end of space -> next mark fall
    ".word 0x000a05b3\n"                // a1 = te
    "sub   a1, a1, a0\n"                // space_dur = te - ts
    "sltu  a0, t2, a1\n"                // a0 = (space_dur > bit_thresh_c) ? 1 : 0
    "sll   a0, a0, a5\n"
    "or    a4, a4, a0\n"
    "addi  a5, a5, 1\n"
    "bltu  a5, a3, .Lir_rx_bit\n"
    ".word 0x00b00a13\n"                // QWAIT_UI_RISE: end of final stop mark
    "sw    a4, 36(s0)\n"                // rx_frame

    ".Lir_rx_done:\n"
    "bnez  s1, .Lir_exit\n"
    // Pass 0 -> Pass 1: all IR .text.hot lines are now resident in I-Cache!
    "li    s1, 1\n"
    "j     .Lir_pass\n"

    ".Lir_exit:\n"
    ".word 0x00100a93\n"                // drop IR ROI uo_out[3]=0, keep DAC=Black(01), BIO-11=0
    "lw    s0, 0(sp)\n"
    "lw    s1, 4(sp)\n"
    "lw    ra, 8(sp)\n"
    "addi  sp, sp, 16\n"
    "ret\n"
    ".option pop\n"
  );
}

// =============================================================================
// Hot Kernel 2 (.text.hot): Self-Warming Zero-Jitter Composite NTSC RS-170 Engine
//   a0 = &g_ntsc[0] (Pass 0 silent warm-up config; +40 -> g_ntsc[1] live config!)
//   Exact timing @ 48.0 MHz (0-cycle jitter, hot_flash_txns == 0!):
//     - 3 pre-eq half-lines:    1,525 cyc (  110 cyc sync, 1,415 cyc blank)
//     - 3 VSYNC serr half-lines:1,525 cyc (1,299 cyc sync,   226 cyc blank)
//     - 3 post-eq half-lines:   1,525 cyc (  110 cyc sync, 1,415 cyc blank)
//     - 2 VBP blanking lines:   3,050 cyc (  226 HSYNC, 2,824 blanking 2'b01)
//     - N Active scanlines:     3,050 cyc (  226 HSYNC, 226 BP, 2,526 bars, 72 FP)
// =============================================================================
__attribute__((naked, noinline, section(".text.hot")))
static void ntsc_frame_hot(const NtscCfg *cfg __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "addi  sp, sp, -16\n"
    "sw    s0, 0(sp)\n"
    "sw    s1, 4(sp)\n"

    "mv    s0, a0\n"                    // s0 = &g_ntsc[0] (Pass 0 silent warmup)
    "li    a1, 0\n"                     // a1 = 0 (Pass 0: bioMask=0x00), 1 (Pass 1: bioMask=0x0F)

    ".Lntsc_start:\n"
    "lw    t0, 4(s0)\n"                 // t0 = total_lines (VBP + Active)
    // Count s1 = -9..-1 -> 0 (Pass 0 starts at -7: touches EQ & SERR; Pass 1 starts at -9: 3+3+3!)
    // When s1 increments to 0 at end of Post-EQ #3, s1 is ALREADY 0 for .Lfl_loop!
    "li    s1, -7\n"
    "beqz  a1, .Lhl_loop\n"
    "li    s1, -9\n"

    // =========================================================================
    // Half-Line Loop: EXACT 1,525 cycles (EQ: 110/1415, SERR: 1299/226)
    // Taken & fallthrough BOTH execute 4-cycle branch+nop -> 0-cyc transition!
    // =========================================================================
    ".p2align 2\n"
    ".Lhl_pad:\n"
    ".option norvc\n"
    "nop\n"                             // [1 cyc, 4B] matches fallthrough .Lfl_pad nop (4 cyc == 4 cyc!)
    ".option rvc\n"
    ".Lhl_loop:\n"
    ".word 0x00400a93\n"                // [T=0, 1 cyc, 4B-aligned] bio_write(0x04): ROI=1, Sync=2'b00
    "addi  a0, s1, 6\n"                 // [1] s1 in {-6,-5,-4} (idx 3..5) => a0 in {0,1,2}
    "sltiu a0, a0, 3\n"                 // [1] a0 = 1 if SERR (3..5), 0 if EQ (0..2, 6..8)
    "li    a2, 33\n"                    // [1] EQ sync loop count
    "li    a3, 429\n"                   // [1] SERR sync loop count
    "czero.nez a2, a2, a0\n"            // [1]
    "czero.eqz a3, a3, a0\n"            // [1]
    ".option norvc\n"
    "or    a3, a2, a3\n"                // [1, 4B so .word 0x00500a93 below lands on %4==0!]
    ".option rvc\n"
    "bnez  a0, 1f\n"                    // [EQ: 1 nt + 1 nop = 2 cyc; SERR: 3 tk = 3 cyc]
    "nop\n"
    "1:\n"
    "2:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 2b\n"                    // 3*a3 - 1 cyc (EQ=98, SERR=1286)
    "nop\n"
    "nop\n"                             // EQ: 8+2+98+2 = 110 EXACT! SERR: 8+3+1286+2 = 1299 EXACT!
    ".word 0x00500a93\n"                // [T=110/1299, 1 cyc, 4B-aligned] bio_write(0x05): Blank=2'b01
    "li    a2, 467\n"                   // [1] EQ blank loop count
    "li    a3, 71\n"                    // [1] SERR blank loop count
    "czero.nez a2, a2, a0\n"            // [1]
    "czero.eqz a3, a3, a0\n"            // [1]
    "or    a3, a2, a3\n"                // [1, 2B]
    "beqz  a0, 3f\n"                    // [EQ: 3 tk = 3 cyc; SERR: 1 nt + 1 nop = 2 cyc]
    "nop\n"
    "3:\n"
    "4:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 4b\n"                    // 3*a3 - 1 cyc (EQ=1400, SERR=212)
    "addi  s1, s1, 1\n"                 // [1, 2B]
    ".option norvc\n"
    "nop\n"                             // [1, 4B aligns blt to %4==0!]
    ".option rvc\n"
    "blt   s1, zero, .Lhl_pad\n"        // [tk+pad = 4 cyc, nt+pad = 4 cyc -> ALL 9 half-lines EXACT 1,525!]

    // =========================================================================
    // Full Scanline Loop: EXACT 3,050 cycles (0-cycle jitter, VBP & Active!)
    //   T =    0.. 225 : HSYNC (226 cyc, 2'b00)
    //   T =  226.. 451 : Back Porch (226 cyc, 2'b01)
    //   T =  452..2977 : Active Video (2,526 cyc: 12 bars x 210 cyc + 6 cyc)
    //   T = 2978..3049 : Front Porch (72 cyc, 2'b01)
    // =========================================================================
    ".Lfl_pad:\n"
    ".option norvc\n"
    "nop\n"                             // [1 cyc, 4B] shared pad for idx=8 fallthrough & lines 0..10 taken!
    ".option rvc\n"
    ".Lfl_loop:\n"
    ".word 0x00400a93\n"                // [T=0, 1 cyc, 4B-aligned] bio_write(0x04): HSYNC 2'b00
    "lw    a0, 0(s0)\n"                 // [3 -> T=4] vbp_lines
    "sltu  a0, s1, a0\n"                // [1 -> T=5] 1 if VBP, 0 if Active
    "addi  a2, s0, 8\n"                 // [1 -> T=6] &cfg->vbp_bars[0]
    "addi  a4, s0, 24\n"                // [1 -> T=7] &cfg->act_bars[0]
    "czero.eqz a2, a2, a0\n"            // [1 -> T=8]
    "czero.nez a4, a4, a0\n"            // [1 -> T=9]
    "or    a4, a2, a4\n"                // [1 -> T=10] a4 = line bar ptr
    "li    a3, 72\n"                    // [1 -> T=11]
    "5:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 5b\n"                    // 72*3 - 1 = 215 cyc -> T=226 EXACT!

    ".word 0x00500a93\n"                // [T=226, 1 cyc, 4B-aligned] bio_write(0x05): Back Porch 2'b01
    "li    a5, 12\n"                    // [1 -> T=228] 12 bars
    "lbu   a2, 0(a4)\n"                 // [3 -> T=231] preload bar 0
    "addi  a4, a4, 1\n"                 // [1 -> T=232]
    "li    a3, 73\n"                    // [1 -> T=233]
    "6:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 6b\n"                    // 73*3 - 1 = 218 cyc -> T=451
    ".option norvc\n"
    "nop\n"                             // [1 -> T=452 EXACT!, 4B aligns .Lbar_loop to %4==0!]
    ".option rvc\n"

    ".Lbar_loop:\n"
    ".word 0x00060ab3\n"                // [bar T=0, 1 cyc, 4B-aligned] bio_write(bar_color)!
    "lbu   a2, 0(a4)\n"                 // [3 -> 4] preload next bar (safe +4B pad)
    "addi  a4, a4, 1\n"                 // [1 -> 5]
    "li    a3, 67\n"                    // [1 -> 6]
    "7:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 7b\n"                    // 67*3 - 1 = 200 cyc -> 206
    "addi  a5, a5, -1\n"                // [1 -> 207]
    "bnez  a5, .Lbar_loop\n"            // [3 tk -> 210 cyc/bar EXACT! / 2 nt]
    // Exact 5 cyc tail (10B, preserves 4B alignment of FP .word!) -> T=2,978 EXACT!
    "nop; nop; nop; nop; nop\n"         // [5 cyc, 10B -> 2,526 cyc Active EXACT!]

    ".word 0x00500a93\n"                // [T=2978, 1 cyc, 4B-aligned] bio_write(0x05): Front Porch 2'b01
    "li    a3, 22\n"                    // [1 -> T=2980]
    "9:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 9b\n"                    // 22*3 - 1 = 65 cyc -> T=3045
    "addi  s1, s1, 1\n"                 // [1 -> T=3046, 2B lands bltu on %4==0!]
    "bltu  s1, t0, .Lfl_pad\n"          // [tk+pad = 4 cyc -> 3050! nt+nop = 4 cyc -> 3050!]
    ".option norvc\n"
    "nop\n"                             // [1 cyc, 4B] matches .Lfl_pad nop (4 cyc == 4 cyc!)
    ".option rvc\n"
    ".word 0x00100a93\n"                // [T=3050 EXACT!, 4B-aligned] Drop NTSC ROI uo_out[2]=0!

    "bnez  a1, .Lntsc_done\n"
    // Pass 0 -> Pass 1 transition: all NTSC lines 100% resident in I-Cache!
    "li    a1, 1\n"
    "addi  s0, s0, 40\n"                // s0 -> &g_ntsc[1] (sizeof(NtscCfg) == 40)
    "li    a0, 0x0F\n"
    ".word 0x00050cb3\n"                // bio_set_mask(0x0F) -> arm uo_out[3:0]!
    "j     .Lntsc_start\n"

    ".Lntsc_done:\n"
    "lw    s0, 0(sp)\n"
    "lw    s1, 4(sp)\n"
    "addi  sp, sp, 16\n"
    "ret\n"
    ".option pop\n"
  );
}

int main(void) {
  // Confirm bootPort == 2'b00 (Stock TT QSPI Flash on uio[5:0])
  if (tv_boot_port() != 0u) return 1;

  // Configure IO_CFG: uoFunc=1 (BIO[3:0] + UART TX uo_out[4]), uioBioEn=0x00,
  // bioInSrc=0 (ui_in), edgeSrcUio=0 (QWAIT_UI_EDGE on ui_in[1]!), bioHiEn=1 (BIO-11 uo_out[7]!)
  bio_set_mask(0x0Fu);
  bio_write(0x01u);                     // DAC=Black (2'b01), ROIs=0, BIO-11=0
  IO_CFG = io_cfg_make_p5d(1u, 0x00u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 1u);
  delay_cycles(8u);

  // Arm WFE edge detector strictly for ui_in[1] (demodulated IR RX, edgeSrcUio=0)
  wfe_arm_pin_wait(1u << 1);

  // Prepare Part A (IR TX + IR RX) D-TCM context
  g_ir.tx_frame     = IR_TX_FRAME;
  g_ir.agc_mark_p   = IR_AGC_MARK_P;
  g_ir.agc_space_c  = IR_AGC_SPACE_C;
  g_ir.bit_mark_p   = IR_BIT_MARK_P;
  g_ir.zero_space_c = IR_ZERO_SPACE_C;
  g_ir.one_space_c  = IR_ONE_SPACE_C;
  g_ir.bit_thresh_c = IR_BIT_THRESH_C;
  g_ir.rx_agc_mark  = 0u;
  g_ir.rx_agc_space = 0u;
  g_ir.rx_frame     = 0u;

  uint32_t qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // =========================================================================
  // PART A: 38.005 kHz NEC IR TX (BIO-11) + Edge-Locked NEC IR RX (ui_in[1])
  // =========================================================================
  roi_start();
  ir_session_hot(&g_ir);
  roi_stop();

  // Verify decoded 32-bit NEC IR RX frame (Addr=0x64, ~Addr=0x9B, Cmd=0x5D, ~Cmd=0xA2)
  uint32_t rf       = g_ir.rx_frame;
  uint32_t rx_addr  = (rf >>  0) & 0xFFu;
  uint32_t rx_naddr = (rf >>  8) & 0xFFu;
  uint32_t rx_cmd   = (rf >> 16) & 0xFFu;
  uint32_t rx_ncmd  = (rf >> 24) & 0xFFu;
  if (rx_addr != ((~rx_naddr) & 0xFFu)) return 2;
  if (rx_cmd  != ((~rx_ncmd)  & 0xFFu)) return 3;
  if (rx_addr != IR_RX_EXP_ADDR || rx_cmd != IR_RX_EXP_CMD) return 4;

  // Verify AGC leader mark & space durations within +/- 25% of nominal
  uint32_t exp_agc_m = 432000u / IR_TIME_SCALE;
  uint32_t exp_agc_s = 216000u / IR_TIME_SCALE;
  if (g_ir.rx_agc_mark  < (exp_agc_m - (exp_agc_m >> 2)) ||
      g_ir.rx_agc_mark  > (exp_agc_m + (exp_agc_m >> 2))) return 5;
  if (g_ir.rx_agc_space < (exp_agc_s - (exp_agc_s >> 2)) ||
      g_ir.rx_agc_space > (exp_agc_s + (exp_agc_s >> 2))) return 6;

  // =========================================================================
  // PART B: Composite NTSC RS-170 Monochrome Video Encoding Live Cmd = 0x5D
  // =========================================================================
  for (uint32_t p = 0u; p < 2u; p++) {
    g_ntsc[p].vbp_lines   = p ? NTSC_VBP_LINES : 1u;
    g_ntsc[p].total_lines = p ? (NTSC_VBP_LINES + NTSC_ACTIVE_LINES) : 2u;
    for (uint32_t k = 0u; k < 16u; k++) g_ntsc[p].vbp_bars[k] = 0x05u;
    // Reference calibration bars (White=11, Gray=10, Black=01, Gray=10)
    g_ntsc[p].act_bars[0] = 0x07u; // Peak White (2'b11) + ROI
    g_ntsc[p].act_bars[1] = 0x06u; // Gray       (2'b10) + ROI
    g_ntsc[p].act_bars[2] = 0x05u; // Black      (2'b01) + ROI
    g_ntsc[p].act_bars[3] = 0x06u; // Gray       (2'b10) + ROI
    // Bars 4..11: live decoded IR RX command (0x5D) MSB-first (1=White 11, 0=Black 01)
    for (uint32_t b = 0u; b < 8u; b++) {
      uint32_t bit = (rx_cmd >> (7u - b)) & 1u;
      g_ntsc[p].act_bars[4u + b] = bit ? 0x07u : 0x05u;
    }
    for (uint32_t k = 12u; k < 16u; k++) g_ntsc[p].act_bars[k] = 0x05u;
  }

  // Silence external pins during Pass 0 self-warming of ntsc_frame_hot
  bio_set_mask(0x00u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  ntsc_frame_hot(&g_ntsc[0]);
  roi_stop();

  qspi_exit_realtime(qsaved);
  bio_set_mask(0x0Fu);
  bio_write(0x01u);

  // Report decoded IR RX address & command over HW UART TX before crt0 emits 0xAA
  uart_tx_byte(0x21u);
  uart_tx_byte((uint8_t)rx_addr);
  uart_tx_byte((uint8_t)rx_cmd);
  uart_tx_flush();
  return 0;
}
