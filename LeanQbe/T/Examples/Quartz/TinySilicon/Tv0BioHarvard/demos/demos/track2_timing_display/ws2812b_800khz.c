// Track 2 Demo 1: Exact 800 kHz WS2812B ("NeoPixel") Driver on Locked Pass-5BC
// Pinout (bootPort=00, 48.0 MHz off-resonance clock, 20.833 ns/cyc):
//   uo_out[0] = WS2812B DIN (driven via single-cycle BIO-Light x22/x23)
//   uo_out[4] = HW UART TX (uoFunc=1, crt0 emits 0xAA on PASS)
//
// Drives 4 RGB LEDs = 12 bytes = 96 bits MSB-first:
//   LED0: A5 3C FF | LED1: 00 81 5A | LED2: 12 34 56 | LED3: FE 01 C3
// Followed by a >= 50 us (2600 cyc = 54.2 us) WS2812B reset/latch low period.
//
// Exact Pass-5BC timing @ 48.0 MHz (48 MHz / 800 kHz = EXACT 60 cyc = 1250.0 ns!):
//   '0' bit: T0H = 20 cyc (416.7 ns), T0L = 40 cyc (833.3 ns) -> T_bit = 60 cyc (1250.0 ns)
//   '1' bit: T1H = 38 cyc (791.7 ns), T1L = 22 cyc (458.3 ns) -> T_bit = 60 cyc (1250.0 ns)
// Entire bit-bang kernel fits inside ONE 128B-aligned .text.hot I-Cache line (0 refills!).
#include "tv0bio.h"

// 4 RGB LEDs = 12 bytes = 96 bits packed MSB-first in D-TCM (12 B static):
static uint32_t led_words[3] = {
  0xA53CFF00u,
  0x815A1234u,
  0x56FE01C3u
};

// Single 128B-aligned .text.hot I-Cache line: pre-load all 3 words into registers before
// bit 0 -> ZERO memory loads and ZERO I-Cache refills across all 96 bits!
__attribute__((noinline, aligned(128), section(".text.hot")))
static void ws2812_send_96(const uint32_t *words, uint32_t nwords) {
  if (nwords == 0u) return;
  __asm__ volatile(
    "li   t0, 1\n"              // x22 set mask: uo_out[0] = 1
    "li   t1, 0xFE\n"           // x23 clr keep-mask: uo_out[0] = 0
    "lw   a2, 0(%0)\n"          // preload word 0
    "lw   a4, 4(%0)\n"          // preload word 1
    "lw   a5, 8(%0)\n"          // preload word 2
    "li   a3, 32\n"             // 32 bits per word
    ".p2align 2\n"
    "1:\n"
    // Drive uo_out[0] = 1 via BIO-Light x22 (set): add x22, t0(x5), x0
    ".word (0 << 25) | (0 << 20) | (5 << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    "bltz a2, 2f\n"
    // --- '0' bit HIGH: T0H = 20 cyc (416.7 ns @ 48 MHz) ---
    "slli a2, a2, 1\n"
    "li   %0, 5\n"
    "10:\n"
    "addi %0, %0, -1\n"
    "bnez %0, 10b\n"
    "nop; nop\n"
    // Drive uo_out[0] = 0 via BIO-Light x23 (clr): add x23, t1(x6), x0
    ".word (0 << 25) | (0 << 20) | (6 << 15) | (0 << 12) | (23 << 7) | 0x33\n"
    // --- '0' bit LOW: T0L = 40 cyc (833.3 ns -> T_bit = 60 cyc = 1250.0 ns!) ---
    "addi a3, a3, -1\n"
    "beqz a3, 4f\n"
    "li   %0, 11\n"
    "nop\n"
    "11:\n"
    "addi %0, %0, -1\n"
    "bnez %0, 11b\n"
    "nop\n"
    "j    1b\n"
    ".p2align 2\n"
    "2:\n"
    // --- '1' bit HIGH: T1H = 38 cyc (791.7 ns @ 48 MHz, ideal 800 ns!) ---
    "slli a2, a2, 1\n"
    "li   %0, 11\n"
    "12:\n"
    "addi %0, %0, -1\n"
    "bnez %0, 12b\n"
    // Drive uo_out[0] = 0 via BIO-Light x23 (clr)
    ".word (0 << 25) | (0 << 20) | (6 << 15) | (0 << 12) | (23 << 7) | 0x33\n"
    // --- '1' bit LOW: T1L = 22 cyc (458.3 ns -> T_bit = 60 cyc = 1250.0 ns!) ---
    "addi a3, a3, -1\n"
    "beqz a3, 5f\n"
    "li   %0, 5\n"
    "nop\n"
    "13:\n"
    "addi %0, %0, -1\n"
    "bnez %0, 13b\n"
    "j    1b\n"
    // --- Word-wrap padding to match exact T0L=40 / T1L=22 on bits 31 & 63 ---
    "4:\n"
    "li   %0, 8\n"
    "14:\n"
    "addi %0, %0, -1\n"
    "bnez %0, 14b\n"
    "nop; nop\n"
    "j    6f\n"
    "5:\n"
    "li   %0, 3\n"
    "15:\n"
    "addi %0, %0, -1\n"
    "bnez %0, 15b\n"
    "6:\n"
    "mv   a2, a4\n"
    "mv   a4, a5\n"
    "li   a3, 32\n"
    "addi %1, %1, -1\n"
    "bnez %1, 1b\n"
    : "+r"(words), "+r"(nwords)
    :
    : "t0", "t1", "a2", "a3", "a4", "a5", "memory"
  );
}

int main(void) {
  bio_write(0u);
  const uint32_t *volatile p = led_words;

  // Disable next-line prefetch during real-time bit-bang, pre-warm 128B line, and drain QSPI
  uint32_t qcfg = QSPI_CACHE_CFG;
  QSPI_CACHE_CFG = qcfg | QSPI_PREF_DIS;
  ws2812_send_96(p, 0u);
  delay_cycles(16u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  ws2812_send_96(p, 3u);
  roi_stop();

  QSPI_CACHE_CFG = qcfg;

  // Hold DIN LOW for >= 50 us (2600 cyc = 54.2 us @ 48 MHz) to latch all 4 WS2812B LEDs
  delay_cycles(2600u);
  return 0;
}
