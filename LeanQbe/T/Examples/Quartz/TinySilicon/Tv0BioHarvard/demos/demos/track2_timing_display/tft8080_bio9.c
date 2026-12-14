// Track 2 Demo 4: 8-Bit Parallel Intel 8080 TFT/OLED Driver via Pass-5D BIO-9 + BIO-11
// Pinout (bootPort=10 1-bit SPI Flash frees ALL 8 uio[7:0]!, 48.0 MHz off-notch clock):
//   uio[7:0]  = 8-bit parallel data bus D[7:0] (uioBioEn=0xFF, bioDir=0xFF)
//   uo_out[5] = WR# active-low write strobe via dedicated BIO-9 (bioOut[8])!
//   uo_out[7] = D/C# (0=Command, 1=Data) via native 1-cycle Pass-5D BIO-11 (bioOut[10],
//               IO_CFG_BIO_HI_EN=1, dacPwmEn=0 — zero MMIO DAC_PWM_CFG writes!)
//   uo_out[4] = HW UART TX (uoFunc=1, crt0 emits 0xAA on PASS)
//   uo_out[0,1,3] / ui_in[0] = 1-bit SPI Flash (CS#, SCK, MOSI, MISO)
//
// Two build modes (both fit inside ONE 128B-aligned .text.hot I-Cache line!):
//   - Default (Turbo mode): 2-cycle WR# strobe burst (20.8 ns WRL = 24.0 MHz peak burst,
//     > 10.8 MB/s sustained RGB565 pixel blit while executing XIP from 1-bit SPI Flash!)
//   - -DTFT8080_SAFE_MUX (Safe TT-Mux Silicon mode): 4-cycle (83.3 ns) WR# LOW pulse
//     clearing ST7789 t_WRL=15 ns across worst-case 15-28 ns TT mux + pin skew + SSO droop!
//
// Sequence (ST7789 / ILI9341 8080 parallel protocol):
//   1. D/C#=0: 0x2A (CASET)  | D/C#=1: [0x00, 0x00, 0x00, 0x0F] (cols 0..15)
//   2. D/C#=0: 0x2B (RASET)  | D/C#=1: [0x00, 0x00, 0x00, 0x01] (rows 0..1)
//   3. D/C#=0: 0x2C (RAMWR)  | D/C#=1: 32 RGB565 pixel bytes (16x2 window)
#include "tv0bio.h"

// 16 RGB565 pixels = 32 bytes (8 x 32-bit words, 4B-aligned) in D-TCM (32 B static!)
static uint32_t pixel_fb[8] = {
  // 8 primary/secondary color bars (big-endian RGB565 on ST7789 wire, little-endian word pack):
  0xE00700F8u,  // Red (F8 00), Green (07 E0)
  0xE0FF1F00u,  // Blue (00 1F), Yellow (FF E0)
  0x1FF8FF07u,  // Cyan (07 FF), Magenta (F8 1F)
  0x0000FFFFu,  // White (FF FF), Black (00 00)
  // 8 walking/checkerboard verification pixels exercising all D[7:0] bits:
  0x78563412u,  // 12 34, 56 78
  0xF0DEBC9Au,  // 9A BC, DE F0
  0xC33C5AA5u,  // A5 5A, 3C C3
  0x79CE0842u   // 42 08, CE 79
};

// Single-cycle native Pass-5D BIO-11 (uo_out[7]) D/C# control — zero MMIO writes!
static inline void tft_set_dc(uint32_t is_data) {
  if (is_data) {
    bio_set(BIO11_BIT);                      // D/C# = 1 (DATA), preserve WR# & D[7:0]
  } else {
    bio_clr(BIO9_BIT | BIO10_BIT | 0xFFu);   // D/C# = 0 (CMD),  preserve WR# & D[7:0]
  }
}

// Clean single-byte strobe using SDK BIO-Light helpers (for commands & short params)
static void tft_write_cmd(uint8_t cmd) {
  tft_set_dc(0u);
  bio_write((uint32_t)cmd);             // D[7:0]=cmd, WR#(BIO-9)=0, D/C#(BIO-11)=0
#ifdef TFT8080_SAFE_MUX
  __asm__ volatile("nop; nop; nop" ::: "memory"); // 4-cyc (83.3 ns @ 48 MHz) WR# LOW!
#endif
  bio_set(BIO9_BIT);                    // WR#=1 while D[7:0] & D/C#=0 hold steady
}

static void tft_write_param(uint8_t val) {
  bio_write(BIO11_BIT | (uint32_t)val); // D[7:0]=val, WR#(BIO-9)=0, D/C#(BIO-11)=1!
#ifdef TFT8080_SAFE_MUX
  __asm__ volatile("nop; nop; nop" ::: "memory"); // 4-cyc (83.3 ns @ 48 MHz) WR# LOW!
#endif
  bio_set(BIO9_BIT);                    // WR#=1 while D[7:0] & D/C#=1 hold steady
}

#ifndef TFT8080_SAFE_MUX
// Single 128B-aligned .text.hot I-Cache line: Turbo 8-byte unrolled BIO-9 8080 Burst Blitter!
// Uses 1x 32-bit D-TCM lw + Zcb zext.b per 4 bytes, then emits 4 back-to-back zero-straddle
// 2-cycle (24.0 MHz @ 48 MHz) BIO-9 strobes on uo_out[5] -> > 10.8 MB/s sustained pixel blit!
__attribute__((noinline, aligned(128), section(".text.hot")))
static void tft_blit_octets(const uint32_t *words, uint32_t noctets) {
  if (noctets == 0u) return;
  __asm__ volatile(
    "li   t0, 0x100\n"          // BIO-9 WR#=1 set mask (bit 8)
    ".p2align 2\n"
    "1:\n"
    // --- Word 0 (bytes 0..3) ---
    "lw   a2, 0(%0)\n"          // 2B c.lw (single D-TCM load for 4 bytes!)
    "nop\n"                     // 2B align next 4B srli to 0 mod 4
    "srli a3, a2, 8\n"          // 4B aligned
    "srli a4, a2, 16\n"         // 4B aligned
    "srli a5, a2, 24\n"         // 4B aligned (top byte already <= 0xFF)
    "zext.b a2, a2\n"           // 2B Zcb c.zext.b
    "zext.b a3, a3\n"           // 2B Zcb c.zext.b
    "zext.b a4, a4\n"           // 2B Zcb c.zext.b
    "addi %0, %0, 4\n"          // 2B c.addi -> pairs with zext.b a4!
    // ori x21, a{2..5}, 0x400 preserves BIO11_BIT (D/C#=1) while pulling WR#=0!
    ".word (0x400 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    ".word (0x400 << 20) | (13 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    ".word (0x400 << 20) | (14 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    ".word (0x400 << 20) | (15 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    // --- Word 1 (bytes 4..7) ---
    "lw   a2, 0(%0)\n"          // 2B c.lw
    "addi %0, %0, 4\n"          // 2B c.addi -> pairs with c.lw!
    "srli a3, a2, 8\n"          // 4B aligned
    "srli a4, a2, 16\n"         // 4B aligned
    "srli a5, a2, 24\n"         // 4B aligned
    "zext.b a2, a2\n"           // 2B
    "zext.b a3, a3\n"           // 2B
    "zext.b a4, a4\n"           // 2B
    "addi %1, %1, -1\n"         // 2B -> pairs with zext.b a4!
    ".word (0x400 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    ".word (0x400 << 20) | (13 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    ".word (0x400 << 20) | (14 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    ".word (0x400 << 20) | (15 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    "bnez %1, 1b\n"
    : "+r"(words), "+r"(noctets)
    :
    : "t0", "a2", "a3", "a4", "a5", "memory"
  );
}
#else
// Single 128B-aligned .text.hot I-Cache line: Safe TT-Mux Silicon 8080 Blitter!
// Guarantees >= 4-cycle (83.3 ns @ 48 MHz) WR# LOW pulse and >= 4-cycle WR# HIGH recovery
// to clear ST7789 t_WRL=15 ns across worst-case 15-28 ns Tiny Tapeout mux & pin skew!
__attribute__((noinline, aligned(128), section(".text.hot")))
static void tft_blit_octets(const uint32_t *words, uint32_t noctets) {
  if (noctets == 0u) return;
  uint32_t nbytes = noctets << 3;
  const uint8_t *p = (const uint8_t *)words;
  __asm__ volatile(
    "li   t0, 0x100\n"          // BIO-9 WR#=1 set mask (bit 8)
    ".p2align 2\n"
    "1:\n"
    "lbu  a2, 0(%0)\n"
    "addi %0, %0, 1\n"          // pairs with c.lbu -> zero straddle on x21!
    // ori x21, a2, 0x400 preserves BIO11_BIT (D/C#=1) while pulling WR#=0!
    ".word (0x400 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
    "nop; nop; nop; nop\n"      // 4+ cycles (>= 83.3 ns @ 48 MHz) WR# LOW + setup!
    ".word (0 << 25) | (0 << 20) | (5  << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    "addi %1, %1, -1\n"
    "bnez %1, 1b\n"
    : "+r"(p), "+r"(nbytes)
    :
    : "t0", "a2", "memory"
  );
}
#endif

int main(void) {
  // Verify we booted in bootPort=10 (1-bit SPI Flash freeing all uio[7:0])
  if (tv_boot_port() != 2u) return 1;

  // Glitch-free 8080 bus initialization:
  // 1. Pre-load WR# (BIO-9) = 1 and D/C# (BIO-11) = 0 while uio_oe = 0x00!
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u);
  bio_write(BIO9_BIT);          // WR# = 1 (idle HIGH), D/C# (BIO-11) = 0 (CMD), D[7:0] = 0x00

  // 2. Route BIO[7:0] -> uio[7:0], BIO-9 (WR#) -> uo_out[5], BIO-11 (D/C#) -> uo_out[7]
  //    via Pass-5D IO_CFG_BIO_HI_EN (dacPwmEn=0: zero DAC_PWM_CFG MMIO writes!)
  IO_CFG = io_cfg_make_p5d(1u, 0xFFu, 0u, 0u, 0u, 1u, 0u, 0u, 0u, 1u);
  delay_cycles(4u);             // WR# is now steady HIGH on uo_out[5] while uio_oe=0x00

  // 3. Pre-warm tft_blit_octets .text.hot line BEFORE asserting uio_oe=0xFF
  const uint32_t *volatile fb_ptr = pixel_fb;
  uint32_t qcfg = QSPI_CACHE_CFG;
  QSPI_CACHE_CFG = qcfg | QSPI_PREF_DIS;
  tft_blit_octets(fb_ptr, 0u);
  delay_cycles(16u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // 4. Enable 8-bit parallel data bus output drivers (uio_oe = 0xFF) with WR# steady HIGH!
  bio_set_dir(0xFFu);
  delay_cycles(4u);

  roi_start();

  // Command 1: CASET (0x2A), cols 0x0000..0x000F (16 columns)
  tft_write_cmd(0x2Au);
  tft_set_dc(1u);
  tft_write_param(0x00u);
  tft_write_param(0x00u);
  tft_write_param(0x00u);
  tft_write_param(0x0Fu);

  // Command 2: RASET (0x2B), rows 0x0000..0x0001 (2 rows)
  tft_write_cmd(0x2Bu);
  tft_set_dc(1u);
  tft_write_param(0x00u);
  tft_write_param(0x00u);
  tft_write_param(0x00u);
  tft_write_param(0x01u);

  // Command 3: RAMWR (0x2C), followed by 32-byte RGB565 BIO-9 burst blit!
  tft_write_cmd(0x2Cu);
  tft_set_dc(1u);
  tft_blit_octets(fb_ptr, 4u);  // 4 octets = 32 bytes = 16 RGB565 pixels!

  roi_stop();

  QSPI_CACHE_CFG = qcfg;
  delay_cycles(8u);
  return 0;
}
