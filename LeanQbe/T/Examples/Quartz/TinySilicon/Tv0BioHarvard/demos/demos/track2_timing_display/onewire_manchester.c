// Track 2 Demo 2: 1-Wire DS18B20 Master + Wire-Level IEEE 802.3 Manchester TX/RX
// Pinout (bootPort=00, 48.0 MHz off-resonance clock, 20.833 ns/cyc):
//   uo_out[0] = 1-Wire DQ_out (open-drain)
//   uo_out[1] = 1-Wire DQ_oe  (1=drive low, 0=release to pull-up)
//   ui_in[0]  = 1-Wire DQ_in  (open-drain bus state)
//   uo_out[2] = IEEE 802.3 Manchester TX (20 cyc/half-bit = 1.20 Mbps @ 48 MHz)
//   ui_in[2]  = IEEE 802.3 Manchester RX (20 cyc/half-bit = 1.20 Mbps @ 48 MHz)
//   uo_out[4] = HW UART TX (uoFunc=1; echoes telemetry bytes + crt0 0xAA on PASS)
//
// Part A: DS18B20 Reset + Presence Detect + 0xCC Skip ROM + 0xBE Read Scratchpad
//         + 2-byte temperature readback (0x5A, 0xA5 -> 16-bit word 0xA55A).
// Part B: 1-cycle Zbkb ZIP (manchester_encode16) -> shifts all 32 Manchester half-bits
//         of 0xA55A onto uo_out[2] at exact 20 cyc/half-bit; then receives live
//         Manchester reply 0x3CC3 on ui_in[2] (synced via BIO-Light QWAIT_UI_RISE)
//         and decodes in 1 cycle with Zbkb UNZIP (manchester_decode16)!
#include "tv0bio.h"

// Real Maxim DS18B20 datasheet reset low pulse = 480.0 us (23040 cycles @ 48.0 MHz).
// Override with -DOW_RESET_LOW_CYC=540u for fast RTL simulation!
#ifndef OW_RESET_LOW_CYC
#define OW_RESET_LOW_CYC 23040u
#endif

// Single 128B-aligned I-Cache line: 1-Wire open-drain slot primitive
// Guarantees ZERO I-Cache refills while DQ is pulled low or sampled.
__attribute__((noinline, aligned(128), section(".text.hot")))
static uint32_t ow_slot(uint32_t low_cyc, uint32_t samp_cyc, uint32_t tail_cyc) {
  if (low_cyc == 0u) return 0u;  // pre-warm I-Cache line without touching bus
  uint32_t t0 = bio_cycle();
  bio_write(0x02u);              // DQ_oe=1, DQ_out=0 (pull bus low)
  while ((bio_cycle() - t0) < low_cyc) {}
  bio_write(0x01u);              // DQ_oe=0, DQ_out=1 (release bus)
  t0 = bio_cycle();
  while ((bio_cycle() - t0) < samp_cyc) {}
  uint32_t v = bio_read_in() & 1u;
  t0 = bio_cycle();
  while ((bio_cycle() - t0) < tail_cyc) {}
  return v;
}

static void ow_write_byte(uint8_t b) {
  for (int i = 0; i < 8; i++) {
    if ((b >> i) & 1u) ow_slot(35u, 10u, 140u);
    else               ow_slot(140u, 10u, 40u);
  }
}

static uint8_t ow_read_byte(void) {
  uint8_t v = 0;
  for (int i = 0; i < 8; i++) {
    if (ow_slot(20u, 55u, 110u)) v |= (uint8_t)(1u << i);
  }
  return v;
}

// Single 128B-aligned I-Cache line: exact 20 cyc/half-bit (1.25 Mbps) Manchester TX
// Drives uo_out[2] with LSB-first 32 Manchester half-bits while holding DQ released (bit0=1).
__attribute__((noinline, aligned(128), section(".text.hot")))
static void manchester_tx_32(uint32_t enc, uint32_t nbits) {
  if (nbits == 0u) return;
  __asm__ volatile(
    "li   t1, 1\n"                // idle word: DQ_out=1, DQ_oe=0, MANCH_TX=0
    ".p2align 2\n"
    "1:\n"
    "andi t0, %0, 1\n"            // 4B +0x00 (1 cyc): extract LSB half-bit
    "slli t0, t0, 2\n"            // 2B +0x04 (1 cyc): place on uo_out[2]
    "nop\n"                       // 2B +0x06 (1 cyc): align ori & x21 to 0 mod 4!
    "ori  t0, t0, 1\n"            // 4B +0x08 (1 cyc): keep DQ_out=1, DQ_oe=0
    // bio_write(t0): add x21, t0(x5), x0 (4B +0x0C, 1 cyc -> pin updates!)
    ".word (0 << 25) | (0 << 20) | (5 << 15) | (0 << 12) | (21 << 7) | 0x33\n"
    "srli %0, %0, 1\n"            // 2B +0x10 (1 cyc)
    "li   a2, 3\n"                // 2B +0x12 (1 cyc)
    "2:\n"
    "addi a2, a2, -1\n"           // 2B +0x14 (0 mod 4!)
    "bnez a2, 2b\n"               // 2B +0x16 (2 mod 4 -> 3 iters = 2*3+2 = 8 cyc)
    "nop; nop\n"                  // 4B +0x18 (2 cyc)
    "addi %1, %1, -1\n"           // 2B +0x1C (1 cyc)
    "bnez %1, 1b\n"               // 2B +0x1E (taken: 2 cyc -> exact 20 cyc/half-bit!)
    // Hold 32nd half-bit for full 20 cyc before returning uo_out[2] to idle 0
    "nop; nop; nop; nop; nop\n"
    // bio_write(t1): add x21, t1(x6), x0
    ".word (0 << 25) | (0 << 20) | (6 << 15) | (0 << 12) | (21 << 7) | 0x33\n"
    : "+r"(enc), "+r"(nbits)
    :
    : "t0", "t1", "a2", "memory"
  );
}

// Single 128B-aligned I-Cache line: exact 20 cyc/half-bit (1.25 Mbps) Manchester RX
// Uses BIO-Light QWAIT_UI_RISE (0xB) on ui_in[2] to lock onto 2-half-bit sync preamble (1, 0),
// waits 50 cyc to land dead-center in half-bit 0, then samples 32 half-bits at 20 cyc/half-bit.
__attribute__((noinline, aligned(128), section(".text.hot")))
static uint32_t manchester_rx_32(uint32_t run) {
  if (run == 0u) return 0u;
  uint32_t out = 0u;
  __asm__ volatile(
    "li   t0, 11\n"               // QWAIT_UI_RISE (0xB)
    // bio_qwait(QWAIT_UI_RISE): add x20, t0(x5), x0
    ".word (0 << 25) | (0 << 20) | (5 << 15) | (0 << 12) | (20 << 7) | 0x33\n"
    // Woke on exact uiSync2[2] rising edge (T=0 of 40-cyc sync preamble '1','0').
    // Wait ~48 cyc so first x21 sample lands at T=50 (dead center of half-bit 0!)
    "li   a2, 15\n"               // 2B
    "li   %0, 0\n"                // 2B -> aligns 1: to 0 mod 4!
    "1:\n"
    "addi a2, a2, -1\n"           // 2B (0 mod 4!)
    "bnez a2, 1b\n"               // 2B (2 mod 4 -> 14*3 + 2 = 44 cyc)
    "li   a1, 32\n"               // 4B: 32 half-bits
    ".p2align 2\n"
    "2:\n"
    // t0 = bio_read_in24(): add t0(x5), x21(21), x0 (4B +0x00, 1 cyc)
    ".word (0 << 25) | (0 << 20) | (21 << 15) | (0 << 12) | (5 << 7) | 0x33\n"
    "srli t0, t0, 2\n"            // 4B +0x04 (1 cyc): ui_in[2] -> bit 0
    "andi t0, t0, 1\n"            // 4B +0x08 (1 cyc)
    "slli t0, t0, 31\n"           // 2B +0x0C (1 cyc): place at MSB
    "srli %0, %0, 1\n"            // 2B +0x0E (1 cyc): shift previous bits down
    "or   %0, %0, t0\n"           // 4B +0x10 (1 cyc): insert newest half-bit at MSB
    "li   a2, 3\n"                // 2B +0x14 (1 cyc)
    "nop\n"                       // 2B +0x16 (1 cyc -> aligns 3: to 0 mod 4!)
    "3:\n"
    "addi a2, a2, -1\n"           // 2B +0x18 (0 mod 4!)
    "bnez a2, 3b\n"               // 2B +0x1A (2 mod 4 -> 2*3+2 = 8 cyc)
    "nop\n"                       // 2B +0x1C (1 cyc)
    "addi a1, a1, -1\n"           // 2B +0x1E (1 cyc)
    "bnez a1, 2b\n"               // 2B +0x20 (taken: 2 cyc -> exact 20 cyc/sample!)
    : "=r"(out)
    :
    : "t0", "a1", "a2", "memory"
  );
  return out;
}

int main(void) {
  bio_write(0x01u); // Release 1-Wire DQ idle HIGH, MANCH_TX idle LOW

  // Pre-warm 1-Wire physical-layer I-Cache line and drain prefetch
  ow_slot(0u, 0u, 0u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  delay_cycles(40u);

  roi_start();

  // --- Part A: DS18B20 1-Wire Master ---
  // 1. Reset pulse (OW_RESET_LOW_CYC: 23040u=480.0us real silicon, 540u fast sim),
  //    sample presence at +180 cyc (expect 0), tail 360 cyc
  if (ow_slot(OW_RESET_LOW_CYC, 180u, 360u) != 0u) return 1;

  // 2. Send 0xCC (Skip ROM) then 0xBE (Read Scratchpad)
  ow_write_byte(0xCCu);
  ow_write_byte(0xBEu);

  // 3. Read full 9-byte DS18B20 scratchpad & verify real Dallas CRC-8 via Zbkc CLMUL!
  uint8_t scratch[9];
  for (uint32_t i = 0; i < 9u; i++) {
    scratch[i] = ow_read_byte();
  }
  uint8_t calc_crc = tv_ow_crc8_clmul(scratch, 8u);
  if (calc_crc != scratch[8] || tv_ow_crc8_clmul(scratch, 9u) != 0u) return 5;
  uint8_t t_lo = scratch[0];
  uint8_t t_hi = scratch[1];
  if (t_lo != 0x5Au || t_hi != 0xA5u) return 2;

  // --- Part B: IEEE 802.3 Manchester TX (Zbkb ZIP) & RX (Zbkb UNZIP) ---
  uint16_t tx_word = (uint16_t)t_lo | ((uint16_t)t_hi << 8); // 0xA55A
  uint32_t tx_enc  = manchester_encode16(tx_word);            // 1-cycle Zbkb ZIP!

  // Pre-warm Manchester TX line with prefetch disabled -> 0 jitter!
  uint32_t qcfg = QSPI_CACHE_CFG;
  QSPI_CACHE_CFG = qcfg | QSPI_PREF_DIS;
  manchester_tx_32(0u, 0u);
  delay_cycles(16u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // Shift all 32 Manchester half-bits onto uo_out[2] at exact 20 cyc/half-bit (1.25 Mbps)
  manchester_tx_32(tx_enc, 32u);

  // Arm WFE rising-edge wake on ui_in[2] and pre-warm Manchester RX line
  wfe_arm_pin_wait(0x04u);
  (void)manchester_rx_32(0u);
  delay_cycles(16u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // Sample 32 live Manchester half-bits on ui_in[2] and decode in 1 cycle via Zbkb UNZIP!
  uint32_t rx_enc = manchester_rx_32(1u);
  QSPI_CACHE_CFG = qcfg;
  uint16_t rx_word = 0u;
  if (manchester_decode16(rx_enc, &rx_word) != 0) return 3;
  if (rx_word != 0x3CC3u) return 4;

  roi_stop();

  // Emit decoded telemetry over HW UART TX before crt0 emits 0xAA
  uart_tx_byte(t_lo);
  uart_tx_byte(t_hi);
  uart_tx_byte((uint8_t)(rx_word & 0xFFu));
  uart_tx_byte((uint8_t)(rx_word >> 8));
  uart_tx_byte(calc_crc);
  return 0;
}
