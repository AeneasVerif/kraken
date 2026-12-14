// =============================================================================
// Track 20 Deliverable 2: End-to-End 3.072 MHz PDM Mic -> 32-pt Q15 FFT ->
//                         8080 TFT 16x16 RGB332 Bar-Graph Spectrum Analyzer
// Target: Locked 1,264-FF TV0Bio-Harvard (Pass-5D), 49.152 MHz, bootPort = 2'b10
//
// Pinout (bootPort = 2'b10 1-bit SPI Flash on uo_out[0,1,3] / ui_in[0]):
//   uio[7:0]  = 8080 TFT 8-bit parallel data bus D[7:0] (uioBioEn=0xFF, bioDir=0xFF)
//   uo_out[5] = BIO-9  (bioOut[8])  = TFT_WR#  (active-low 8080 write strobe, idle 1)
//   uo_out[6] = BIO-10 (bioOut[9])  = TFT_D/C# (0 = Command, 1 = Data)
//   uo_out[7] = BIO-11 (bioOut[10]) = PDM_CLK  (exact 3.072 MHz = 49.152 MHz / 16)
//   ui_in[1]  = PDM_DATA (live 3.072 MHz 1-bit Sigma-Delta PDM mic input!)
//   uo_out[4] = HW UART TX (uoFunc=1, crt0 emits 0xAA on PASS)
//
// Strict Hardware Budgets:
//   - .text.hot <= 512 B (both PDM capture & 8080 TFT blit hit 0 Flash misses!)
//   - Static D-TCM <= 512 B (144 B used, ZERO PSRAM!)
//   - ISA: Zbb CPOP (PDM CIC decimation), Zbs BEXTI (PDM pin extract),
//          Zbkb BREV8 (FFT bit-reversal), Hardware M MUL (Q15 butterflies),
//          Zbb MAX/MIN (alpha-max-beta-min magnitude), Zicond CZERO (bar color)!
// =============================================================================
#include "tv0bio.h"

#define PDM_SETTLE_SAMPS 4u
#define FFT_N            32u
#define PDM_TOTAL_WORDS  ((PDM_SETTLE_SAMPS + FFT_N) * 2u) // 72 words = 2,304 PDM clks

// Static D-TCM workspace (144 B total -> 368 B headroom for stack, ZERO PSRAM!)
// Stage 1 aliases re[]+im[] (128 B) as 72-byte popcount buffer; Stage 2 runs
// in-place 32-pt Q15 FFT in re[32]/im[32] and fills bar_h[16]; Stage 3 blits!
typedef struct {
  int16_t re[FFT_N];          // 64 B (Stage 1: pop[0..63]; Stage 2: FFT real)
  int16_t im[FFT_N];          // 64 B (Stage 1: pop[64..71]; Stage 2: FFT imag)
  uint8_t bar_h[FFT_N / 2u];  // 16 B (Stage 2->3: 16 spectrum bar heights 0..15)
} DspCtx;

static DspCtx g_dsp;

// Compact 16-entry Q15 twiddle tables in .rodata (Flash: 64 B, 0 B D-TCM!)
// W_32^k = cos(2*pi*k/32) - j*sin(2*pi*k/32), k = 0..15
static const int16_t TW_COS[16] = {
   32767,  32137,  30273,  27245,  23170,  18204,  12539,   6393,
       0,  -6393, -12539, -18204, -23170, -27245, -30273, -32137
};
static const int16_t TW_SIN[16] = {
       0,   6393,  12539,  18204,  23170,  27245,  30273,  32137,
   32767,  32137,  30273,  27245,  23170,  18204,  12539,   6393
};

// =============================================================================
// HOT KERNEL 1 (.text.hot, 128B-aligned): Exact 3.072 MHz PDM Capture + Zbb CPOP
//   - BIO-11 (uo_out[7]) = PDM_CLK: exact 16 cyc/period (8 HIGH / 8 LOW, 0 jitter!)
//   - BIO-9  (uo_out[5]) = TFT_WR#: stays steady HIGH (1) throughout!
//   - ui_in[1]           = PDM_DATA sampled via x21[1] (bioInSrc=0) + Zbs BEXTI!
//   - Every 32 PDM bits: computes Zbb CPOP(word) (0..32) and stores 1 byte to dst!
//   - Pre-touches its cache line(s) BEFORE the very first PDM_CLK rising edge!
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void pdm_capture_hot(uint8_t *pop_dst __attribute__((unused)),
                            uint32_t nwords __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option norvc\n"
    "j      .Lpdm_warm\n"               // Touch tail of pdm_capture_hot BEFORE PDM_CLK!
    ".Lpdm_go:\n"
    "add    a1, a0, a1\n"               // a1 = end ptr (pop_dst + nwords)
    "li     a2, 0\n"                    // a2 = 32-bit PDM shift register
    "li     a3, 31\n"                   // 31 inner bits + 1 unrolled bit 31 = 32 bits/word
    ".Lpdm_bit:\n"
    "nop\n"                             // [T=15 of prev bit]
    ".word  0x50000a93\n"               // [T=0]  addi x21, x0, 0x500 -> PDM_CLK=1, WR#=1
    ".option rvc\n"
    "c.slli a2, 1\n"                    // [T=1]  shift PDM accumulator
    "c.addi a3, -1\n"                   // [T=2]  bit count--
    ".option norvc\n"
    "nop\n"                             // [T=3]  wait for uiSync2[1]
    ".word  0x000a8733\n"               // [T=4]  add a4, x21, x0 -> read uiSync2[7:0]
    "bexti  a4, a4, 1\n"                // [T=5]  Zbs: extract ui_in[1] (PDM_DATA)
    ".option rvc\n"
    "c.or   a2, a4\n"                   // [T=6]  pack bit into 32-bit word
    "c.nop\n"                           // [T=7]
    ".option norvc\n"
    ".word  0x10000a93\n"               // [T=8]  addi x21, x0, 0x100 -> PDM_CLK=0, WR#=1 (EXACT 8H!)
    ".option rvc\n"
    "c.nop; c.nop; c.nop; c.nop\n"      // [T=9..12]
    ".option norvc\n"
    "bnez   a3, .Lpdm_bit\n"            // [T=13..14 tk -> nop(15) -> clk=1(16)!]
    "nop\n"                             // [T=14 of bit 30]
    // Bit 31 (EXACT 8 HIGH + 8 LOW = 16 cyc while running Zbb CPOP + storing byte!):
    ".word  0x50000a93\n"               // [T=0]  PDM_CLK=1, WR#=1
    ".option rvc\n"
    "c.slli a2, 1\n"                    // [T=1]
    "c.nop\n"                           // [T=2]
    ".option norvc\n"
    "nop\n"                             // [T=3]
    ".word  0x000a8733\n"               // [T=4]  sample uiSync2[1]
    "bexti  a4, a4, 1\n"                // [T=5]  Zbs: extract ui_in[1]
    ".option rvc\n"
    "c.or   a2, a4\n"                   // [T=6]  final bit 31 in a2
    ".option norvc\n"
    "cpop   a4, a2\n"                   // [T=7]  Zbb CPOP: 1-cycle popcount(a2) -> 0..32!
    ".word  0x10000a93\n"               // [T=8]  PDM_CLK=0, WR#=1 (EXACT 8H!)
    "sb     a4, 0(a0)\n"                // [T=9]  store popcount byte to D-TCM!
    "addi   a0, a0, 1\n"                // [T=10] dst++
    "li     a3, 31\n"                   // [T=11] reload bit counter
    "bne    a0, a1, .Lpdm_bit\n"        // [T=12..14 tk -> nop(15) -> clk=1(16)!]
    "nop; nop; nop; nop\n"              // Hold PDM_CLK=0 cleanly before returning to cold code!
    "ret\n"
    ".Lpdm_warm:\n"
    "j      .Lpdm_go\n"
    ".option pop\n"
  );
}

// Always-inline 8080 write strobe helper for tft_blit_bars_hot (WR#=BIO-9, D/C#=BIO-10)
static inline __attribute__((always_inline)) void tft_strobe_hot(uint32_t dc_bit, uint32_t val8) {
  bio_write(dc_bit | (val8 & 0xFFu)); // D[7:0]=val8, WR#=0, D/C#=dc_bit, PDM_CLK=0
  __asm__ volatile("nop; nop; nop" ::: "memory"); // >= 4-cyc WR# LOW pulse!
  bio_set(BIO9_BIT);                  // WR#=1 rising edge latches D[7:0] & D/C#!
}

// =============================================================================
// HOT KERNEL 2 (.text.hot): Zero-Miss 8080 TFT 16x16 RGB332 Bar-Graph GRAM Blit
//   Issues CASET (0x2A: 0..15), PASET (0x2B: 0..15), RAMWR (0x2C), then blits
//   all 256 RGB332 pixels directly from bar_h[16] with hot_flash_txns == 0!
//   Active bar rows (y >= 16 - bar_h[x]): Red 0xE0 (y<4), Yellow 0xFC (y<9),
//   Green 0x1C (y>=9); background = 0x00!
// =============================================================================
__attribute__((noinline, section(".text.hot"), minsize))
static void tft_blit_bars_hot(const uint8_t *bar_h) {
  // Touch ALL cache lines of tft_blit_bars_hot BEFORE the first 8080 WR# strobe!
  __asm__ volatile("j .Ltft_w1\n .Ltft_go:\n" ::: "memory");

  // CASET (0x2A: cols 0..15)
  tft_strobe_hot(0u, 0x2Au);
  tft_strobe_hot(BIO10_BIT, 0x00u);
  tft_strobe_hot(BIO10_BIT, 0x00u);
  tft_strobe_hot(BIO10_BIT, 0x00u);
  tft_strobe_hot(BIO10_BIT, 0x0Fu);

  // PASET (0x2B: rows 0..15)
  tft_strobe_hot(0u, 0x2Bu);
  tft_strobe_hot(BIO10_BIT, 0x00u);
  tft_strobe_hot(BIO10_BIT, 0x00u);
  tft_strobe_hot(BIO10_BIT, 0x00u);
  tft_strobe_hot(BIO10_BIT, 0x0Fu);

  __asm__ volatile("j 1f\n .Ltft_w1:\n j .Ltft_w2\n 1:\n" ::: "memory");

  // RAMWR (0x2C) + 16x16 = 256 RGB332 bar-graph pixels!
  tft_strobe_hot(0u, 0x2Cu);
  for (uint32_t y = 0u; y < 16u; y++) {
    uint32_t col = (y < 4u) ? 0xE0u : ((y < 9u) ? 0xFCu : 0x1Cu);
    for (uint32_t x = 0u; x < 16u; x++) {
      uint32_t on  = ((y + (uint32_t)bar_h[x]) >= 16u) ? 1u : 0u;
      uint32_t pix = rv_czero_eqz(col, on);
      tft_strobe_hot(BIO10_BIT, pix);
    }
  }

  // Hold WR#=1 cleanly BEFORE returning to cold Flash code!
  __asm__ volatile("j 1f\n .Ltft_w2:\n j .Ltft_go\n 1:\n nop; nop; nop; nop\n" ::: "memory");
}

// =============================================================================
// Cold Stage 2: In-Place 32-Point Radix-2 Q15 FFT + Alpha-Max-Beta-Min Bars
// =============================================================================
static int compute_fft32_bars(void) {
  // 1. Convert 64 capture popcount bytes (discarding first 8 settle bytes = 4 samples)
  //    into signed Q15 PCM in g_dsp.re[0..31]! Safe forward in-place scan since
  //    read offset (8 + 2*k) is always strictly ahead of write offset (2*k)!
  const uint8_t *pops = (const uint8_t *)g_dsp.re;
  for (uint32_t k = 0u; k < FFT_N; k++) {
    int32_t ones = (int32_t)pops[8u + (k << 1)] + (int32_t)pops[9u + (k << 1)];
    g_dsp.re[k] = (int16_t)((ones - 32) << 9);
  }
  for (uint32_t k = 0u; k < FFT_N; k++) {
    g_dsp.im[k] = 0;
  }

  // 2. Bit-reversal permutation using Zbkb BREV8!
  for (uint32_t i = 0u; i < FFT_N; i++) {
    uint32_t j = (rv_brev8(i) & 0xFFu) >> 3;
    if (i < j) {
      int16_t tmp = g_dsp.re[i];
      g_dsp.re[i] = g_dsp.re[j];
      g_dsp.re[j] = tmp;
    }
  }

  // 3. Five Radix-2 DIT stages using hardware M MUL & .rodata Q15 twiddles
  //    (>>1 per stage guarantees zero overflow across all 5 stages!)
  uint32_t tw_stride = 16u;
  for (uint32_t half = 1u; half < FFT_N; half <<= 1) {
    uint32_t span = half << 1;
    for (uint32_t grp = 0u; grp < FFT_N; grp += span) {
      for (uint32_t k = 0u; k < half; k++) {
        uint32_t idx = k * tw_stride;
        int32_t wr = (int32_t)TW_COS[idx];
        int32_t wi = -(int32_t)TW_SIN[idx];
        uint32_t p = grp + k;
        uint32_t q = p + half;
        int32_t ur = (int32_t)g_dsp.re[p];
        int32_t ui = (int32_t)g_dsp.im[p];
        int32_t vr = (int32_t)g_dsp.re[q];
        int32_t vi = (int32_t)g_dsp.im[q];
        int32_t tr = (vr * wr - vi * wi) >> 15;
        int32_t ti = (vr * wi + vi * wr) >> 15;
        g_dsp.re[p] = (int16_t)((ur + tr) >> 1);
        g_dsp.im[p] = (int16_t)((ui + ti) >> 1);
        g_dsp.re[q] = (int16_t)((ur - tr) >> 1);
        g_dsp.im[q] = (int16_t)((ui - ti) >> 1);
      }
    }
    tw_stride >>= 1;
  }

  // 4. Compute 16 single-sided magnitudes via alpha-max-beta-min (Zbb MAX/MIN)
  uint32_t mag[16];
  uint32_t max_ac = 0u;
  for (uint32_t k = 0u; k < 16u; k++) {
    int32_t ar = (g_dsp.re[k] < 0) ? -(int32_t)g_dsp.re[k] : (int32_t)g_dsp.re[k];
    int32_t ai = (g_dsp.im[k] < 0) ? -(int32_t)g_dsp.im[k] : (int32_t)g_dsp.im[k];
    int32_t mx = rv_max(ar, ai);
    int32_t mn = rv_min(ar, ai);
    uint32_t m = (uint32_t)(mx + (mn >> 1));
    mag[k] = m;
    if (k > 0u) max_ac = rv_maxu(max_ac, m);
  }
  if (max_ac < 512u) return -1;

  // 5. Normalize to 0..15 pixel bar heights
  for (uint32_t k = 0u; k < 16u; k++) {
    uint32_t h = (mag[k] * 15u + (max_ac >> 1)) / max_ac;
    g_dsp.bar_h[k] = (uint8_t)rv_minu(h, 15u);
  }
  return 0;
}

int main(void) {
  // Enforce bootPort == 2'b10 (1-bit SPI Flash freeing all uio[7:0]!)
  if (tv_boot_port() != 2u) return 1;

  // Glitch-free initialization:
  //   BIO-9 (WR#) = 1 (idle HIGH), BIO-10 (D/C#) = 0, BIO-11 (PDM_CLK) = 0
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u);
  bio_write(BIO9_BIT);

  // Pass-5D C pinmux:
  //   uoFunc=1 (UART TX uo_out[4]), uioBioEn=0xFF (8080 D[7:0]), bioInSrc=0 (uiSync2),
  //   adcFbEn=0, dacPwmEn=0, bio9En=1 (WR# uo[5]), bioHiEn=1 (D/C# uo[6], PDM_CLK uo[7])
  IO_CFG = io_cfg_make_p5d(1u, 0xFFu, 0u, 0u, 0u, 1u, 0u, 0u, 0u, 1u);
  delay_cycles(4u);
  bio_set_dir(0xFFu);
  delay_cycles(4u);

  // ===========================================================================
  // STAGE 1: Real-Time 3.072 MHz PDM Mic Capture (4 settle + 32 PCM samples)
  // ===========================================================================
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  pdm_capture_hot((uint8_t *)g_dsp.re, PDM_TOTAL_WORDS);
  qspi_exit_realtime(qsaved);

  // ===========================================================================
  // STAGE 2: 32-Point Radix-2 Q15 FFT + Alpha-Max-Beta-Min Bar Heights
  // ===========================================================================
  if (compute_fft32_bars() != 0) return 2;

  // ===========================================================================
  // STAGE 3: 8080 TFT 16x16 RGB332 Bar-Graph Spectrogram GRAM Blit (0 misses!)
  // ===========================================================================
  qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  tft_blit_bars_hot(g_dsp.bar_h);
  qspi_exit_realtime(qsaved);

  delay_cycles(8u);
  return 0; // crt0 emits UART 0xAA!
}
