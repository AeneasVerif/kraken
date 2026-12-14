// Track 2 Demo 3: Exact DShot600 (600 kbps) Digital ESC Protocol Driver
// Pinout (bootPort=00, 48.0 MHz off-resonance clock, 20.833 ns/cyc):
//   uo_out[0] = DShot600 signal (driven via BIO-Light x20/x22/x23)
//   uo_out[4] = HW UART TX (uoFunc=1, crt0 emits 0xAA on PASS)
//
// DShot600 Spec @ 48.0 MHz (48 MHz / 600 kbps = EXACT 80 cyc/bit = 1666.7 ns!):
//   Bit period T_bit = 1666.7 ns -> EXACT 80 cyc (0.00% rounding error!)
//   '1' bit    T1H   = 1250.0 ns (75.0%) -> EXACT 60 cyc, T1L = 20 cyc (416.7 ns)
//   '0' bit    T0H   =  625.0 ns (37.5%) -> EXACT 30 cyc, T0L = 50 cyc (1041.7 ns)
//
// 16-bit Frame (MSB-first): [15:5]=11b throttle, [4]=telemetry, [3:0]=CRC4
//   CRC4 = (val ^ (val >> 4) ^ (val >> 8)) & 0xF, val = (throttle << 1) | telemetry
//
// Emits 4 distinct DShot600 frames back-to-back with BIO-Light x20-paced gaps:
//   Frame 0: (thr=   0, tel=0) -> 0x0000
//   Frame 1: (thr=  48, tel=1) -> 0x0617
//   Frame 2: (thr=1024, tel=0) -> 0x8008
//   Frame 3: (thr=2047, tel=1) -> 0xFFFF
#include "tv0bio.h"

static inline uint16_t dshot_pack(uint16_t throttle, uint8_t telemetry) {
  uint16_t val = (uint16_t)(((throttle & 0x7FFu) << 1) | (telemetry & 1u));
  uint16_t crc = (uint16_t)((val ^ (val >> 4) ^ (val >> 8)) & 0xFu);
  return (uint16_t)((val << 4) | crc);
}

// Single 128B-aligned .text.hot I-Cache line: exact 600.0 kbps DShot600 16-bit frame emitter
// frame_msb32 = (uint32_t)frame16 << 16 (MSB at bit 31).
__attribute__((noinline, aligned(128), section(".text.hot")))
static void dshot600_send_frame(uint32_t frame_msb32, uint32_t nbits) {
  if (nbits == 0u) return;
  __asm__ volatile(
    "li   t0, 1\n"              // x22 set mask: uo_out[0] = 1
    "li   t1, 0xFE\n"           // x23 clr keep-mask: uo_out[0] = 0
    ".p2align 2\n"
    "1:\n"
    // uo_out[0] = 1 via BIO-Light x22 (set): add x22, t0(x5), x0
    ".word (0 << 25) | (0 << 20) | (5 << 15) | (0 << 12) | (22 << 7) | 0x33\n"
    "bltz %0, 2f\n"
    // --- '0' bit HIGH: EXACT T0H = 30 cyc (625.0 ns @ 48 MHz!) ---
    "slli %0, %0, 1\n"
    "li   a2, 9\n"
    "10:\n"
    "addi a2, a2, -1\n"
    "bnez a2, 10b\n"
    // uo_out[0] = 0 via BIO-Light x23 (clr): add x23, t1(x6), x0
    ".word (0 << 25) | (0 << 20) | (6 << 15) | (0 << 12) | (23 << 7) | 0x33\n"
    // --- '0' bit LOW: EXACT T0L = 50 cyc (1041.7 ns -> T_bit = 80 cyc = 1666.7 ns!) ---
    "addi %1, %1, -1\n"
    "beqz %1, 3f\n"
    "li   a2, 14\n"
    "nop\n"
    "11:\n"
    "addi a2, a2, -1\n"
    "bnez a2, 11b\n"
    "nop\n"
    "j    1b\n"
    ".p2align 2\n"
    "2:\n"
    // --- '1' bit HIGH: EXACT T1H = 60 cyc (1250.0 ns @ 48 MHz!) ---
    "slli %0, %0, 1\n"
    "li   a2, 17\n"
    "12:\n"
    "addi a2, a2, -1\n"
    "bnez a2, 12b\n"
    "nop; nop; nop; nop\n"
    // uo_out[0] = 0 via BIO-Light x23 (clr)
    ".word (0 << 25) | (0 << 20) | (6 << 15) | (0 << 12) | (23 << 7) | 0x33\n"
    // --- '1' bit LOW: EXACT T1L = 20 cyc (416.7 ns -> T_bit = 80 cyc = 1666.7 ns!) ---
    "addi %1, %1, -1\n"
    "beqz %1, 3f\n"
    "li   a2, 4\n"
    "nop\n"
    "13:\n"
    "addi a2, a2, -1\n"
    "bnez a2, 13b\n"
    "nop; nop\n"
    "j    1b\n"
    "3:\n"
    : "+r"(frame_msb32), "+r"(nbits)
    :
    : "t0", "t1", "a2", "memory"
  );
}

int main(void) {
  bio_write(0u);

  // Build all 4 DShot600 frames in D-TCM before transmission
  uint16_t frames[4];
  frames[0] = dshot_pack(0u,    0u);
  frames[1] = dshot_pack(48u,   1u);
  frames[2] = dshot_pack(1024u, 0u);
  frames[3] = dshot_pack(2047u, 1u);

  // Disable next-line prefetch during real-time emission, pre-warm 128B line, drain QSPI
  uint32_t qcfg = QSPI_CACHE_CFG;
  QSPI_CACHE_CFG = qcfg | QSPI_PREF_DIS;
  dshot600_send_frame(0u, 0u);
  delay_cycles(16u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  // Emit 4 consecutive frames with BIO-Light x20 (bio_cycle) paced >= 7.3 us (350 cyc) gaps
  for (int i = 0; i < 4; i++) {
    dshot600_send_frame((uint32_t)frames[i] << 16, 16u);
    uint32_t t_gap = bio_cycle();
    while ((bio_cycle() - t_gap) < 350u) {}
  }
  roi_stop();

  QSPI_CACHE_CFG = qcfg;

  // Hold idle LOW for >= 6.25 us (300 cyc @ 48 MHz) after final frame
  delay_cycles(300u);
  return 0;
}
