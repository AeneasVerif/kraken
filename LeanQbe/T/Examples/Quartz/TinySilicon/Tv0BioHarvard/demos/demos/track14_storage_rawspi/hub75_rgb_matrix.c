// Track 14 Deliverable 2: Dual-Scan 32x8 HUB75 RGB LED Matrix (4-bit BCM, 4,096 Colors)
// Flagship showcase of Pass-5D C (`IO_CFG_BIO_HI_EN` — ALL THREE unaliased strobes
// BIO-9, BIO-10, BIO-11 simultaneously on uo_out[5:7]!) at 48.0 MHz, bootPort = 2'b10.
//
// Pinout (bootPort = 2'b10, 1-bit SPI Flash on uo_out[0,1,3] & ui_in[0] frees all uio[7:0]!):
//   uio[5:0]  = {B2, G2, R2, B1, G1, R1} (dual-scan upper rows 0..3 & lower rows 4..7)
//   uio[7:6]  = Row pair address {B, A}  (4 row pairs -> 8 scan rows x 32 cols = 256 RGB LEDs)
//   uo_out[5] = BIO-9  (bit 8,  0x100) = CLK (12.0 MHz peak shift clock!)
//   uo_out[6] = BIO-10 (bit 9,  0x200) = LAT (row latch strobe, strictly while OE#=1!)
//   uo_out[7] = BIO-11 (bit 10, 0x400) = OE# (active-low BCM enable: exact 64/128/256/512 cyc!)
//   uo_out[4] = HW UART TX (uoFunc = 1, 8N1 baudDiv = 8 -> crt0 emits 0xAA PASS)
//
// Shift order: columns x = 0..31 shifted sequentially into 32-stage shift register
// (sr[c] <= sr[c+1]; sr[31] <= rgb_in -> after 32 CLK rising edges, sr[x] holds column x).
// Pattern: Smooth 16-level R/G/B gradients + checkerboard + bright gold "TV" logo (16/16 levels!).
// Self-warming .text.hot (<= 512 B) executes full frame with hot_flash_txns == 0 & ghost_errs == 0!

#include "tv0bio.h"

// 32x8 1-bit "TV" logo bitmap forced into D-TCM (.data.hot, 32 B -> zero Flash data reads!)
static __attribute__((section(".data.hot"))) uint32_t g_tv_glyph[8] = {
  0x00000000u, // ................................
  0x03067F80u, // .......########..##.....##......
  0x03060C00u, // ..........##.....##.....##......
  0x018C0C00u, // ..........##......##...##.......
  0x018C0C00u, // ..........##......##...##.......
  0x00D80C00u, // ..........##.......##.##........
  0x00700C00u, // ..........##........###.........
  0x00000000u  // ................................
};

// 32-byte row-pair bitplane buffer in D-TCM (.bss, 32 B -> total static D-TCM = 64 B!)
static uint8_t g_row_buf[32];

static inline uint32_t hub75_rgb3_bit(uint32_t x, uint32_t y, uint32_t bp, uint32_t glyph_row) {
  uint32_t r, g, b;
  if (rv_bext(glyph_row, x)) {
    r = 15u;
    g = 14u;
    b = 2u;
  } else {
    uint32_t xh = x >> 1;
    r = xh;
    g = (y << 1) | ((x ^ y) & 1u);
    b = (15u - xh) ^ ((y & 1u) ? 3u : 0u);
  }
  return rv_bext(r, bp) | (rv_bext(g, bp) << 1) | (rv_bext(b, bp) << 2);
}

// Self-warming .text.hot HUB75 32x8 4-bit BCM renderer (<= 512 B, hot_flash_txns == 0!):
//   Pass 0 (pass == 0): silent I-Cache warm-up (uio_oe=0, BIO-9/10/11 unrouted, 1 row x 1 bp).
//   Pass 1 (pass == 1): live 4 row pairs x 4 BCM bitplanes (exact 64/128/256/512 cyc OE# LOW!).
__attribute__((noinline, aligned(128), section(".text.hot")))
static void hub75_render_frame(const uint32_t *glyph, uint8_t *row_buf, uint32_t io_cfg_live) {
  for (uint32_t pass = 0u; pass < 2u; pass++) {
    __asm__ volatile("" : "+r"(pass)); // prevent loop peeling so Pass 0 warms all Pass 1 lines!
    uint32_t n_rows = pass ? 4u : 1u;
    uint32_t n_bps  = pass ? 4u : 1u;

    if (pass) {
      // Arm HUB75 pins cleanly INSIDE .text.hot with OE#=1 (BLANKED), LAT=0, CLK=0!
      bio_set_mask(0xFFu);
      bio_write(BIO11_BIT);
      IO_CFG = io_cfg_live;
      __asm__ volatile("nop; nop; nop; nop" ::: "memory");
      bio_set_dir(0xFFu);
    }

    for (uint32_t r = 0u; r < n_rows; r++) {
      uint32_t g1 = glyph[r];
      uint32_t g2 = glyph[r + 4u];
      uint32_t row_bits = r << 6;
      for (uint32_t bp = 0u; bp < n_bps; bp++) {
        for (uint32_t x = 0u; x < 32u; x++) {
          uint32_t p1 = hub75_rgb3_bit(x, r,      bp, g1);
          uint32_t p2 = hub75_rgb3_bit(x, r + 4u, bp, g2);
          row_buf[x] = (uint8_t)(row_bits | p1 | (p2 << 3));
        }

        // Shift 32 columns at 12.0 MHz peak CLK (4 cyc/CLK) while OE#=1 (BLANKED),
        // latch via BIO-10 LAT while OE#=1 (ghost_errs == 0!), then drive BIO-11 OE# LOW
        // for exact 16 * ticks = 64, 128, 256, 512 cycles (1:2:4:8 ratio, 0-cycle jitter!).
        uint32_t ticks = pass ? (4u << bp) : 1u;
        uint8_t *p = row_buf;
        uint8_t *end = row_buf + 32u;
        __asm__ volatile(
          ".option push\n"
          ".option norvc\n"
          "1:\n"
          "lw   a2, 0(%0)\n"
          "addi %0, %0, 4\n"
          "srli a3, a2, 8\n"
          "srli a4, a2, 16\n"
          "srli a5, a2, 24\n"
          "andi a2, a2, 0xFF\n"
          "andi a3, a3, 0xFF\n"
          "andi a4, a4, 0xFF\n"
          // Pixel 0: 4 cyc = 12.0 MHz peak CLK (OE#=1, LAT=0, CLK=0 -> 1)
          ".word (0x400 << 20) | (12 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
          "nop\n"
          ".word 0x10000b13\n"
          "nop\n"
          // Pixel 1: 4 cyc = 12.0 MHz peak CLK
          ".word (0x400 << 20) | (13 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
          "nop\n"
          ".word 0x10000b13\n"
          "nop\n"
          // Pixel 2: 4 cyc = 12.0 MHz peak CLK
          ".word (0x400 << 20) | (14 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
          "nop\n"
          ".word 0x10000b13\n"
          "nop\n"
          // Pixel 3: 4 cyc = 12.0 MHz peak CLK
          ".word (0x400 << 20) | (15 << 15) | (6 << 12) | (21 << 7) | 0x13\n"
          "nop\n"
          ".word 0x10000b13\n"
          "bltu %0, %1, 1b\n"
          // Drop CLK=0 while keeping OE#=1 (BLANKED), LAT=0, and row address stable
          ".word 0x4FF00b93\n"
          "nop\n"
          // Strobe BIO-10 LAT HIGH -> LOW strictly while BIO-11 OE#=1 (zero ghosting!)
          ".word 0x20000b13\n"
          "nop\n"
          ".word 0x4FF00b93\n"
          "nop\n"
          // Exact 0-cycle-jitter BCM OE# LOW window = 16 * ticks (64, 128, 256, 512 cyc!)
          ".word 0x00100a13\n" // QWAIT_ALIGN16
          "nop\n"              // matches final bnez not-taken 1-cyc latency!
          ".word 0x0FF00b93\n" // OE#=0 (LEDs ON!)
          "2:\n"
          "addi %2, %2, -1\n"
          ".word 0x00100a13\n" // QWAIT_ALIGN16 (+16 exact cycles)
          "bnez %2, 2b\n"
          ".word 0x40000b13\n" // OE#=1 (LEDs BLANKED!)
          ".option pop\n"
          : "+r"(p), "+r"(end), "+r"(ticks)
          :
          : "a2", "a3", "a4", "a5", "memory"
        );
      }
    }

    if (pass) {
      // Disarm HUB75 bus cleanly INSIDE .text.hot (OE#=1 BLANKED -> uio_oe=0x00)
      bio_write(BIO11_BIT);
      bio_set_dir(0x00u);
    }
  }
}

int main(void) {
  // Confirm bootPort == 2'b10 (1-bit SPI Flash freeing all uio[7:0] + BIO-9/10/11!)
  if (tv_boot_port() != 2u) return 1;

  // Live Pass-5D C IO_CFG: uoFunc=1 (UART TX uo[4]), uioBioEn=0xFF, bio9En=1 (CLK uo[5]),
  // bioHiEn=1 (LAT uo[6], OE# uo[7]), adcFbEn=0, dacPwmEn=0!
  uint32_t io_cfg_live = io_cfg_make_p5d(1u, 0xFFu, 0u, 0u, 0u, 1u, 0u, 0u, 0u, 1u);

  // Silent initialization before Pass 0 warm-up
  bio_set_mask(0x00u);
  bio_set_dir(0x00u);
  bio_write(BIO11_BIT);
  IO_CFG = io_cfg_make_p5d(1u, 0x00u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u);

  // Pause speculative Flash prefetcher so hot_flash_txns == 0 across the entire live frame!
  uint32_t qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  hub75_render_frame(g_tv_glyph, g_row_buf, io_cfg_live);
  roi_stop();

  // Keep panel blanked (OE#=1) and restore Flash prefetcher before crt0 emits UART 0xAA
  bio_write(BIO11_BIT);
  qspi_exit_realtime(qsaved);
  delay_cycles(8u);
  return 0;
}
