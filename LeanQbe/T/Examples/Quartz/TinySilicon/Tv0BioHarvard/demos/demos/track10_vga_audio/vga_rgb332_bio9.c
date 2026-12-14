// =============================================================================
// Track 10 Deliverable 1: Direct RGB332 VGA (320x240 @ 60 Hz) via Pass-5D BIO-9 + BIO-11
// Target: TV0Bio-Harvard (Locked 1,264-FF Pass-5D, 48.0 MHz, bootPort=2'b10)
//
// Pinout (bootPort=2'b10: 1-bit SPI Flash on uo_out[0,1,3] & ui_in[0]):
//   uio[7:0]  = Direct 8-bit RGB332 resistor DAC (256 simultaneous colors:
//               R[2:0]=uio[7:5], G[2:0]=uio[4:2], B[1:0]=uio[1:0]; strictly 0x00
//               during all HSYNC, Back Porch, Front Porch, VFP, VSYNC, VBP!)
//   uo_out[5] = HSYNC active-low via BIO-9 (bioOut[8])
//   uo_out[7] = VSYNC active-low via native 1-cycle Pass-5D BIO-11 (bioOut[10],
//               IO_CFG_BIO_HI_EN=1, dacPwmEn=0 — zero MMIO DAC_PWM_CFG writes!)
//   uo_out[4] = HW UART TX (uoFunc=1; crt0 emits 0xAA on PASS)
//
// Real-Time VESA-Compatible Scanline Timing @ 48.0 MHz (0-cycle jitter!):
//   - Scanline period: 1,536 cyc = 6 x 256 cyc = 32.000 us = 31.25 kHz (-0.69% vs VESA 31.47 kHz)
//   - Locked via hardware QWAIT_ALIGN256 (x20=0x2) & QWAIT_ALIGN16 (x20=0x1) with native
//     1-cycle BIO-9 (HSYNC) + BIO-11 (VSYNC) writes via x21 (zero MMIO DAC_PWM writes!).
//   - HSYNC LOW   :   184 cyc ( 3.833 us)
//   - Back Porch  :    48 cyc ( 1.000 us, RGB332 == 0x00)
//   - Active Video: 1,280 cyc (26.667 us):
//       * Zone 0 (top 50%):    8 crisp SMPTE RGB332 Color Bars (160 cyc/bar)
//       * Zone 1 (middle 25%): 160 px @ 8 cyc/px (6.0 MHz) 2D XOR checkerboard/plasma
//       * Zone 2 (bottom 25%): 320 px @ 4 cyc/px (12.0 MHz) full 256-color RGB332 sweep
//   - Front Porch :    24 cyc ( 0.500 us, RGB332 == 0x00)
//   - Self-warming 2-pass .text.hot kernel (<= 512 B, 128B-aligned) -> ZERO Flash
//     transactions (hot_flash_txns == 0) across the entire live video frame!
// =============================================================================
#include "tv0bio.h"

// Default real-silicon VESA 640x480 @ 60 Hz (320x240 pixel-doubled) vertical timing:
//   480 active + 10 VFP + 2 VSYNC + 33 VBP = 525 lines @ 31.25 kHz = 59.52 Hz.
// Override via -DVGA_ACTIVE_LINES=16 -DVGA_VFP_LINES=2 -DVGA_VSYNC_LINES=2 -DVGA_VBP_LINES=2
// for fast cycle-exact RTL & Post-GRT Slow SDF simulation (22 real-time 1,536-cyc lines).
#ifndef VGA_ACTIVE_LINES
#define VGA_ACTIVE_LINES 480u
#endif
#ifndef VGA_VFP_LINES
#define VGA_VFP_LINES 10u
#endif
#ifndef VGA_VSYNC_LINES
#define VGA_VSYNC_LINES 2u
#endif
#ifndef VGA_VBP_LINES
#define VGA_VBP_LINES 33u
#endif

typedef struct {
  uint32_t active_lines;  // +0x00
  uint32_t z0_end;        // +0x04
  uint32_t z1_end;        // +0x08
  uint32_t vsync_start;   // +0x0C
  uint32_t vsync_end;     // +0x10
  uint32_t total_lines;   // +0x14
  uint32_t io_cfg_vga;    // +0x18
  uint8_t  smpte[12];     // +0x1C (8 SMPTE RGB332 colors + 4B pad for speculative lbu)
} VgaCfg;

// Stored in D-TCM (.data, 80 B static total) so live video NEVER reads Flash .rodata!
static VgaCfg g_vga_cfg[2] = {
  // [0] Pass 0: silent 5-line self-warm config touching ALL 3 active zones + VSYNC + blanking
  {
    3u, 1u, 2u, 3u, 4u, 5u,
    0u,
    { 0xFFu, 0xFCu, 0x1Fu, 0x1Cu, 0xE3u, 0xE0u, 0x03u, 0x49u, 0u, 0u, 0u, 0u }
  },
  // [1] Pass 1: live real-time VGA frame config
  {
    VGA_ACTIVE_LINES,
    VGA_ACTIVE_LINES / 2u,
    (VGA_ACTIVE_LINES * 3u) / 4u,
    VGA_ACTIVE_LINES + VGA_VFP_LINES,
    VGA_ACTIVE_LINES + VGA_VFP_LINES + VGA_VSYNC_LINES,
    VGA_ACTIVE_LINES + VGA_VFP_LINES + VGA_VSYNC_LINES + VGA_VBP_LINES,
    0u,
    // 8 classic SMPTE broadcast bars in RGB332:
    // White, Yellow, Cyan, Green, Magenta, Red, Blue, Dark Gray
    { 0xFFu, 0xFCu, 0x1Fu, 0x1Cu, 0xE3u, 0xE0u, 0x03u, 0x49u, 0u, 0u, 0u, 0u }
  }
};

// =============================================================================
// Self-Warming 2-Pass Real-Time VGA Frame Engine (<= 512 B in .text.hot)
//   a0 = &g_vga_cfg[0]
//   Pass 0 (t2=0): bioMask=0, bioDir=0, bio9En=0, bioHiEn=0 -> 100% silent
//                  on external pins, warms ALL .text.hot I-Cache lines!
//   Pass 1 (t2=1): enables HSYNC(BIO-9)=1, VSYNC(BIO-11)=1, uio_oe=0xFF, and
//                  renders all total_lines scanlines at exact 1,536 cyc/line
//                  with 0-cycle jitter and ZERO Flash transactions!
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void vga_render_frame(const VgaCfg *cfg __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option norvc\n"
    // Save callee-saved RV32E regs (s0, s1, ra)
    "addi  sp, sp, -16\n"
    "sw    s0, 0(sp)\n"
    "sw    s1, 4(sp)\n"
    "sw    ra, 8(sp)\n"

    "mv    s0, a0\n"                    // s0 = &g_vga_cfg[0] (Pass 0 warm-up)
    "li    t2, 0\n"                     // t2 = 0 (Pass 0: silent I-Cache warm-up)

    // --- Frame entry (re-entered for Pass 1 with ALL I-Cache lines resident!) ---
    ".Lframe_start:\n"
    "li    t0, 0x400\n"                 // t0 = current BIO-11 VSYNC state (0x400=HIGH, 0x000=LOW)
    "lw    t1, 20(s0)\n"                // t1 = total_lines
    "li    s1, 0\n"                     // s1 = line = 0
    // Pre-sync to a 256-cycle boundary cleanly before line 0
    ".word 0x00200a13\n"                // QWAIT_ALIGN256
    "nop\n"

    // =========================================================================
    // Scanline Loop: EXACT 1,536 cyc = 6 x 256 cyc (0-cycle jitter!)
    //   T =    0.. 183 : HSYNC LOW  (184 cyc = 3.833 us, RGB=0x00)
    //   T =  184.. 231 : Back Porch ( 48 cyc = 1.000 us, RGB=0x00)
    //   T =  232..1511 : Active Vid (1280 cyc = 26.667 us) or Blanking (RGB=0x00)
    //   T = 1512..1535 : Front Porch( 24 cyc = 0.500 us, RGB=0x00)
    // =========================================================================
    ".Lline_loop:\n"
    ".word 0x00200a13\n"                // QWAIT_ALIGN256 -> wake at 256*K
    ".word 0x00028ab3\n"                // add x21, t0, x0 -> HSYNC=0, VSYNC=t0[10], RGB=0x00 [EXACT T=0]

    // Check VSYNC start / end during first cycles of HSYNC LOW (update t0 = BIO11_BIT or 0)
    "lw    a0, 12(s0)\n"                // [3 cyc] vsync_start
    "lw    a1, 16(s0)\n"                // [3 cyc] vsync_end
    "bne   s1, a0, 1f\n"
    "li    t0, 0x000\n"                 // BIO-11 = 0 -> VSYNC active LOW!
    "1:\n"
    "bne   s1, a1, 2f\n"
    "li    t0, 0x400\n"                 // BIO-11 = 1 -> VSYNC idle HIGH!
    "2:\n"
    ".option rvc\n"
    "c.nop; c.nop; c.nop; c.nop\n"      // 4 cyc (8B, 4B-aligned) -> strictly in [17..30]
    ".option norvc\n"
    ".word 0x00100a13\n"                // QWAIT_ALIGN16 -> EXACT T=32!
    ".word 0x00028ab3\n"                // add x21, t0, x0 -> 1-cycle BIO-11 VSYNC update at EXACT T=32!
    // Wait from T=33 to T=164 (strictly in [161..175])
    "li    a3, 43\n"
    "4:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 4b\n"                    // 1 + 42*3 + 2 = 129 cyc -> T=162..164
    ".word 0x00100a13\n"                // QWAIT_ALIGN16 -> EXACT T=176 (11*16)!
    // 8 cycles from T=176 wake -> HSYNC=1 at EXACT T=184!
    ".option rvc\n"
    "c.nop; c.nop; c.nop; c.nop\n"      // 4 cyc (8B, 4B-aligned)
    "c.nop; c.nop; c.nop; c.nop\n"      // 4 cyc (8B, 4B-aligned)
    ".option norvc\n"
    ".word (0x100 << 20) | (5 << 15) | (6 << 12) | (21 << 7) | 0x13\n" // ori x21, t0, 0x100 -> HSYNC=1, VSYNC=t0[10], RGB=0x00 [EXACT T=184]

    // --- Back Porch (T = 184..231, 48 cyc) ---
    "lw    a0, 0(s0)\n"                 // [3 cyc -> T=187] active_lines
    "bgeu  s1, a0, .Lblank_line\n"      // [1 nt / 3 tk] vertical blanking line?
    "lw    a1, 4(s0)\n"                 // [3 cyc -> T=191] z0_end
    "lw    a2, 8(s0)\n"                 // [3 cyc -> T=194] z1_end
    // Precompute Zone 0 ptr (a4, a5=8) & Zone 1 y_mix (a0) during spare Back Porch cycles!
    "addi  a4, s0, 28\n"                // [T=195] &cfg->smpte[0]
    "li    a5, 8\n"                     // [T=196] 8 SMPTE bars
    "slli  a0, s1, 5\n"                 // [T=197] line * 32
    "xor   a0, a0, s1\n"                // [T=198] y_mix = (line * 32) ^ line
    "li    a3, 4\n"                     // [T=199]
    "5:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 5b\n"                    // 1 + 3*3 + 2 = 12 cyc -> T=211 (strictly in [209..223]!)
    ".word 0x00100a13\n"                // QWAIT_ALIGN16 -> EXACT T=224 (14*16)!

    // Dispatch to Active Video Zone (EXACT 8 cyc from T=224 -> first pixel at T=232!)
    // Proven TV0Bio-Harvard BTFNT timing: forward NOT-taken = 1 cyc, forward TAKEN = 3 cyc!
    "bltu  s1, a1, .Lzone0\n"           // [T=224..226 tk (->227) / T=224 nt (->225)]
    "bltu  s1, a2, .Lzone1\n"           // [T=225..227 tk (->228) / T=225 nt (->226)]

    // --- Zone 2 (bottom 25%): 320 px @ 4 cyc/px (12.0 MHz!) full 256-color RGB332 sweep ---
    // Arrives at T=226 (2 cyc past 224). Need 6 cycles to reach EXACT T=232!
    // Pre-decrement a2 by 1 so falling straight through `.Lz2_loop: addi a2, 1` starts at line*16!
    "slli  a2, s1, 4\n"                 // [T=226] start = line * 16
    "addi  a3, a2, 319\n"               // [T=227] last  = start + 319 (320 pixels: 0..319)
    "addi  a2, a2, -1\n"                // [T=228] pre-decrement so +1 hits start at T=232!
    ".option rvc\n"
    "c.nop; c.nop\n"                    // [T=229..230] 2 cyc (4B aligned!)
    ".option norvc\n"
    ".Lz2_loop:\n"
    "addi  a2, a2, 1\n"                 // [T=231 on px 0; cyc 3 of prev px on loop!]
    ".word (0x500 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n" // ori x21, a2, 0x500 (VSYNC=1, HSYNC=1) [EXACT T=232!]
    "bne   a2, a3, .Lz2_loop\n"         // [cyc 1..2 tk -> addi(3) -> ori(4) / cyc 1 nt -> nop(2) -> blank(4)!]
    "nop\n"                             // [cyc 2 of px 319]
    ".word 0x50000a93\n"                // RGB=0x00, HSYNC=1, VSYNC=1 at EXACT T=1512!
    "j     .Lfront_porch\n"

    // --- Zone 0 (top 50%): 8 Crisp SMPTE RGB332 Color Bars (8 x 160 cyc = 1,280 cyc) ---
    // Arrives at T=227 (3 cyc past 224). Need 5 cycles to reach EXACT T=232!
    ".Lzone0:\n"
    "lbu   a2, 0(a4)\n"                 // [T=227..229, 3 cyc] bar 0 color (a4=&smpte[0], a5=8!)
    "addi  a4, a4, 1\n"                 // [T=230]
    ".Lz0_bar:\n"
    "nop\n"                             // [T=231 on bar 0; cyc 159 of prev bar on loop!]
    ".word (0x500 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n" // ori x21, a2, 0x500 (VSYNC=1, HSYNC=1) [cyc 0]
    "lbu   a2, 0(a4)\n"                 // [cyc 1..3, 3 cyc] preload next bar from D-TCM
    "addi  a4, a4, 1\n"                 // [cyc 4]
    "li    a3, 50\n"                    // [cyc 5]
    "6:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 6b\n"                    // [cyc 6..155, 150 cyc]
    "addi  a5, a5, -1\n"                // [cyc 156]
    "bnez  a5, .Lz0_bar\n"              // [cyc 157..158 tk -> nop(159) -> ori(160)! / cyc 157 nt -> nop(158) -> blank(160)!]
    "nop\n"                             // [cyc 158 of bar 7]
    ".word 0x50000a93\n"                // RGB=0x00, HSYNC=1, VSYNC=1 at EXACT T=1512!
    "j     .Lfront_porch\n"

    // --- Zone 1 (middle 25%): 160 px @ 8 cyc/px (6.0 MHz) 2D XOR checkerboard + plasma ---
    // Arrives at T=228 (4 cyc past 224). Need 4 cycles to reach EXACT T=232!
    // Fall straight through `.Lz1_loop: add a2, a2, a3` with a3=0 (adds 0 -> a2=y_mix!) at T=231!
    ".Lzone1:\n"
    "mv    a2, a0\n"                    // [T=228] initial color for x=0 (a0=y_mix preloaded!)
    "li    a3, 0\n"                     // [T=229] x = 0
    "li    a5, 160\n"                   // [T=230] 160 pixels @ 8 cyc/px = 1,280 cyc
    ".Lz1_loop:\n"
    "add   a2, a2, a3\n"                // [T=231 on px 0 (+0); cyc 7 of prev px on loop!]
    ".word (0x500 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n" // ori x21, a2, 0x500 (VSYNC=1, HSYNC=1) [EXACT T=232!]
    "addi  a3, a3, 1\n"                 // [cyc 1] x++
    "slli  a4, a3, 1\n"                 // [cyc 2] 2*x
    "xor   a2, a4, a0\n"                // [cyc 3] 2D XOR pattern
    "addi  a5, a5, -1\n"                // [cyc 4] cnt--
    "bnez  a5, .Lz1_loop\n"             // [cyc 5..6 tk -> add(7) -> ori(8)! / cyc 5 nt -> nop(6) -> blank(8)!]
    "nop\n"                             // [cyc 6 of px 159]
    ".word 0x50000a93\n"                // RGB=0x00, HSYNC=1, VSYNC=1 at EXACT T=1512!
    "j     .Lfront_porch\n"

    // --- Vertical Blanking Lines (VFP / VSYNC / VBP): RGB stays 0x00 all 1,536 cyc ---
    ".Lblank_line:\n"
    // Arrives at T=189. Delay ~1,311 cyc -> lands at T=1500 (strictly in [1281..1534]!)
    "li    a3, 437\n"
    "7:\n"
    "addi  a3, a3, -1\n"
    "bnez  a3, 7b\n"

    // --- Front Porch (T = 1512..1535, 24 cyc, RGB=0x00, HSYNC=1) ---
    ".Lfront_porch:\n"
    "addi  s1, s1, 1\n"
    "bltu  s1, t1, .Lline_loop\n"       // next scanline locks via QWAIT_ALIGN256 at T=1536!

    // Finish final line's 24-cycle Front Porch cleanly to exact T=1536, then disarm uio_oe!
    ".word 0x00200a13\n"                // QWAIT_ALIGN256
    ".word 0x00000c13\n"                // bioDir = 0x00 (no-op in Pass 0; clean frame end in Pass 1!)
    "bnez  t2, .Lvga_done\n"

    // --- Pass 0 -> Pass 1 Transition (ALL .text.hot I-Cache lines 100% resident!) ---
    "li    t2, 1\n"
    "addi  s0, s0, 40\n"                // s0 -> &g_vga_cfg[1] (sizeof(VgaCfg) == 40)
    "li    a0, 0xFF\n"
    ".word (0 << 25) | (0 << 20) | (10 << 15) | (0 << 12) | (25 << 7) | 0x33\n" // bioMask = 0xFF
    ".word 0x50000a93\n"                // bioOut = 0x500 (VSYNC=1, HSYNC=1, RGB=0x00)
    "lui   a1, 0x800\n"                 // a1 = MMIO_BASE (0x00800000)
    "lw    a2, 24(s0)\n"                // io_cfg_vga
    "sw    a2, 0x24(a1)\n"              // IO_CFG = io_cfg_vga (uioBioEn=0xFF, bio9En=1, bioHiEn=1, dacPwmEn=0)
    ".option rvc\n"
    "c.nop; c.nop; c.nop; c.nop\n"      // settle HSYNC=1 & VSYNC=1 before raising uio_oe!
    ".option norvc\n"
    ".word (0 << 25) | (0 << 20) | (10 << 15) | (0 << 12) | (24 << 7) | 0x33\n" // bioDir = 0xFF (TB arms!)
    "j     .Lframe_start\n"

    ".Lvga_done:\n"
    "lw    s0, 0(sp)\n"
    "lw    s1, 4(sp)\n"
    "lw    ra, 8(sp)\n"
    "addi  sp, sp, 16\n"
    "ret\n"
    ".option pop\n"
  );
}

int main(void) {
  // Verify bootPort == 2'b10 (1-bit SPI Flash freeing all uio[7:0] + BIO-9 + Pass-5D BIO-11)
  if (tv_boot_port() != 2u) return 1;

  // Prepare live IO_CFG in D-TCM: uoFunc=1 (UART TX on uo[4]), uioBioEn=0xFF (RGB332),
  // bio9En=1 (HSYNC on uo[5]), bioHiEn=1 (VSYNC on BIO-11 uo[7]), dacPwmEn=0!
  g_vga_cfg[1].io_cfg_vga = io_cfg_make_p5d(1u, 0xFFu, 0u, 0u, 0u, 1u, 0u, 0u, 0u, 1u);

  // Silent initialization for Pass 0 I-Cache warm-up:
  // bioMask=0, bioDir=0, IO_CFG has uioBioEn=0 / bio9En=0 / bioHiEn=0!
  bio_set_mask(0x00u);
  bio_set_dir(0x00u);
  bio_write(BIO11_BIT | BIO9_BIT);
  IO_CFG = io_cfg_make_p5d(1u, 0x00u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u);

  // Pause speculative next-line I-Cache prefetcher so Flash CS0# stays 100% quiet during Pass 1
  uint32_t qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  vga_render_frame(&g_vga_cfg[0]);
  roi_stop();

  // Restore Flash prefetcher and keep RGB=0x00, HSYNC=1, VSYNC=1 cleanly before crt0 UART 0xAA
  qspi_exit_realtime(qsaved);
  bio_write(BIO11_BIT | BIO9_BIT);
  delay_cycles(8u);
  return 0;
}
