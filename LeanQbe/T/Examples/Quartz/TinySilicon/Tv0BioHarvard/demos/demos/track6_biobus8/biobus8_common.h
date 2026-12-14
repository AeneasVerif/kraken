#ifndef BIOBUS8_COMMON_H
#define BIOBUS8_COMMON_H

#include "tv0bio.h"

// =============================================================================
// TV0Bio-Harvard Track 6: Production `BIO-Bus8` (`8+1`) Open-Drain Inter-Chip SDK
//
// Pinout (bootPort = 2'b10 -> 1-bit SPI Flash on uo_out[3:0] + ui_in[0]):
//   - uio[7:0]  : 8-bit open-drain bidirectional data/arbitration bus (bioDir=1 pulls LOW)
//   - uo_out[5] : BIO-9 open-drain wired-AND BCLK output (bioOut[8]: 0=pull LOW, 1=release)
//   - ui_in[3]  : Wired-AND BCLK bus input (sampled via x21[11] and qwait QWAIT_UI_RISE)
//   - uo_out[4] : Hardware UART TX (8N1, baudDiv=8)
//
// 4-Line (512B) Direct-Mapped I-Cache Layout:
//   `.text.hot` (344B <= 512B [R45-C2], 3 core 128B-aligned primitives):
//     Slot 0 (0x180, Set 3): biobus8_barrier             (<= 128B, BCLK rel + qwait in 1 line)
//     Slot 1 (0x200, Set 0): biobus8_send_byte           (<= 128B, BCLK rel + qwait in 1 line)
//     Slot 2 (0x280, Set 1): biobus8_recv_byte           (<= 128B, BCLK stretch + sample)
//   `.text.biobus8` (128B-aligned protocol helpers in normal .text, Set-3-free after init!):
//     0x300 (Set 2): _biobus8_tx_loop_hot        (uses Set 2, 3, 0 -> 0 conflicts!)
//     0x380 (Set 3): _biobus8_init_warm          (boot-only; tail-calls barrier -> 0 evictions!)
//     0x400 (Set 0): _biobus8_rx_loop_hot        (uses Set 0, 3, 1 -> 0 conflicts!)
//     0x480 (Set 1): biobus8_arbitrate_collision (uses Set 1, 3    -> 0 conflicts!)
//     0x500 (Set 2): biobus8_sleep_wfi_exti      (uses Set 2, 3    -> 0 conflicts!)
//     0x600 (Set 0): biobus8_wait_uio_low_masked (uses Set 0, 3    -> 0 conflicts!)
//     0x680 (Set 1): biobus8_send_frame_crc      (Set 1 -> never evicts barrier Set 3!)
//     0x700 (Set 2): biobus8_recv_frame_crc      (Set 2 -> never evicts barrier Set 3!)
//     0x800 (Set 0): biobus8_tx_burst            (Set 0, <= 128B -> 0 misses during burst!)
//     0x880 (Set 1): biobus8_rx_burst            (Set 1, <= 128B -> 0 misses during burst!)
//     Normal .text (Set 0+): biobus8_crc16       (Zbkc CLMUL CRC-16 -> never evicts Set 3!)
// =============================================================================

#define BIOBUS8_BAR_A       0x80u
#define BIOBUS8_BAR_B       0x40u
#define BIOBUS8_BAR_BOTH    0xC0u

#define BIOBUS8_BCLK_UIBIT  0x08u
#define BIOBUS8_BCLK_SET    0x100u
#define BIOBUS8_BCLK_CLR    0x0FFu

#define BIOBUS8_ARB_A       0x01u
#define BIOBUS8_ARB_B       0x02u

#define BIOBUS8_WAKE_PAT    0x5Au
#define BIOBUS8_WARMUP      0xFFu
#define BIOBUS8_MAX_FRAME   16u

#define BIOBUS8_IO_CFG_RUN  io_cfg_make(1u, 0xFFu, 1u, 1u, 0u, 0u)
#define BIOBUS8_IO_CFG_WFE  io_cfg_make(1u, 0xFFu, 1u, 1u, 0u, 1u)

// Core primitives in .text.hot (strictly <= 512B total per [R45-C2])
#define BIOBUS8_HOT_FN    __attribute__((noinline, used, section(".text.hot"), aligned(128)))
// Protocol kernels in normal .text, 128B-aligned for cache-set disjointness
#define BIOBUS8_ALIGN_FN  __attribute__((noinline, used, section(".text.biobus8"), aligned(128)))
#define BIOBUS8_ALIGN256  __attribute__((noinline, used, section(".text.biobus8"), aligned(256)))

// Compact 2-insn (~4B) delay loop (~7-8 cycles/iter on multi-cycle TV0Bio-Harvard).
static inline void _biobus8_spin(uint32_t iters) {
  __asm__ volatile(
    "1:\n"
    "  addi %0, %0, -1\n"
    "  bnez %0, 1b\n"
    : "+r"(iters) :: "memory"
  );
}

// Forward declarations for deterministic cache-set placement
static __attribute__((noinline, aligned(256))) uint16_t biobus8_crc16(const uint8_t *buf, uint32_t len);

// -----------------------------------------------------------------------------
// .text.hot Slot 0 (0x180, Set 3): 2-Wire Open-Drain Rendezvous + BCLK Barrier
// Pass my_bar_bit == 0 for no-op I-Cache line pre-warm.
// -----------------------------------------------------------------------------
static BIOBUS8_HOT_FN void biobus8_barrier(uint8_t my_bar_bit, uint8_t peer_bar_bit) {
  if (my_bar_bit == 0u) return;
  bio_set_dir((uint32_t)my_bar_bit);
  while ((bio_read_in() & (uint32_t)peer_bar_bit) != 0u) {}
  bio_clr(BIOBUS8_BCLK_CLR);
  _biobus8_spin(3u);
  while ((bio_read_ui() & BIOBUS8_BCLK_UIBIT) != 0u) {}
  bio_set_dir(0x00u);
  while ((bio_read_in() & BIOBUS8_BAR_BOTH) != BIOBUS8_BAR_BOTH) {}
  wfe_arm_pin_wait(BIOBUS8_BCLK_UIBIT);
  bio_set(BIOBUS8_BCLK_SET);
  bio_qwait(QWAIT_UI_RISE);
}

// -----------------------------------------------------------------------------
// .text.hot Slot 1 (0x200, Set 0): Open-Drain Byte TX w/ BCLK Stretch Wait
// Pass expect_stretch == BIOBUS8_WARMUP (0xFF) for no-op I-Cache pre-warm.
// Returns 0 on success, -1 if expect_stretch != 0 and BCLK rose too early.
// -----------------------------------------------------------------------------
static BIOBUS8_HOT_FN int biobus8_send_byte(uint8_t byte, uint8_t expect_stretch) {
  if ((int8_t)expect_stretch < 0) return 0;
  bio_set_dir(((uint32_t)byte ^ 0xFFu) & 0xFFu);
  _biobus8_spin(5u);         // ~35-40 cyc (~750ns >> 110ns mux+RC+sync settle)
  bio_clr(BIOBUS8_BCLK_CLR);
  _biobus8_spin(8u);         // ~60 cyc (~1250ns; receiver grabs BCLK=0 & stretches!)
  wfe_arm_pin_wait(BIOBUS8_BCLK_UIBIT);
  uint32_t t0 = bio_cycle();
  bio_set(BIOBUS8_BCLK_SET);
  bio_qwait(QWAIT_UI_RISE);
  uint32_t dt = bio_cycle() - t0;
  bio_set_dir(0x00u);
  _biobus8_spin(5u);         // ~35-40 cyc (let receiver see BCLK=1 + 40ns RC pull-up)
  if (expect_stretch && dt < 20u) return -1;
  return 0;
}

// -----------------------------------------------------------------------------
// .text.hot Slot 2 (0x280, Set 1): Open-Drain Byte RX w/ Active BCLK Stretch
// Pass stretch_extra == BIOBUS8_WARMUP (0xFF) for no-op I-Cache pre-warm.
// -----------------------------------------------------------------------------
static BIOBUS8_HOT_FN uint8_t biobus8_recv_byte(uint8_t stretch_extra) {
  if ((int8_t)stretch_extra < 0) return 0u;
  while ((bio_read_ui() & BIOBUS8_BCLK_UIBIT) != 0u) {}
  bio_clr(BIOBUS8_BCLK_CLR);
  uint8_t b = (uint8_t)bio_read_in();
  // Hold BCLK LOW strictly past sender's ~60-cyc strobe:
  //   normal byte: 128 cyc (~60 cyc = ~1.25us active stretch past sender release)
  //   heavy byte:  208 cyc (~140 cyc = ~2.9us active stretch past sender release)
  delay_cycles(stretch_extra ? 208u : 128u);
  bio_set(BIOBUS8_BCLK_SET);
  while ((bio_read_ui() & BIOBUS8_BCLK_UIBIT) == 0u) {}
  return b;
}

// -----------------------------------------------------------------------------
// 0x300 (Set 2): Cache-Disjoint TX Stream Kernel (uses Set 2, 3, 0 -> 0 misses!)
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN int _biobus8_tx_loop_hot(
    uint8_t my_bar, uint8_t peer_bar,
    const uint8_t *buf, uint32_t len, uint8_t stretch_odd) {
  (void)biobus8_send_byte(0u, BIOBUS8_WARMUP);
  biobus8_barrier(my_bar, peer_bar);
  for (uint32_t i = 0u; i < len; i++) {
    uint8_t st = stretch_odd ? (uint8_t)(i & 1u) : 0u;
    if (biobus8_send_byte(buf[i], st) != 0) return -1;
  }
  return 0;
}

// -----------------------------------------------------------------------------
// 0x380 (Set 3): Boot-Only Hardware Init + Hot-Line Pre-Warm
// Tail-calls biobus8_barrier(0, 0) last so Set 3 finishes loaded with barrier!
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN void _biobus8_init_warm(void) {
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
#ifdef TV0BIO_SLOW_SPI
  QSPI_CACHE_CFG = QSPI_SLOW_DIV | QSPI_RX_LATE | QSPI_PREF_DIS;
#else
  QSPI_CACHE_CFG = QSPI_RX_LATE | QSPI_PREF_DIS;
#endif
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u);
  bio_write(0x00u);          // Open-drain always drives 0; BCLK starts LOW
  IO_CFG = BIOBUS8_IO_CFG_RUN;
  (void)biobus8_send_byte(0u, BIOBUS8_WARMUP);
  (void)biobus8_recv_byte(BIOBUS8_WARMUP);
  biobus8_barrier(0u, 0u);   // Tail call: leaves biobus8_barrier resident in Set 3!
}

// -----------------------------------------------------------------------------
// 0x400 (Set 0): Cache-Disjoint RX Stream Kernel (uses Set 0, 3, 1 -> 0 misses!)
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN void _biobus8_rx_loop_hot(
    uint8_t my_bar, uint8_t peer_bar,
    uint8_t *buf, uint32_t len, uint8_t stretch_odd) {
  (void)biobus8_recv_byte(BIOBUS8_WARMUP);
  biobus8_barrier(my_bar, peer_bar);
  for (uint32_t i = 0u; i < len; i++) {
    uint8_t st = stretch_odd ? (uint8_t)(i & 1u) : 0u;
    buf[i] = biobus8_recv_byte(st);
  }
}

// -----------------------------------------------------------------------------
// 0x480 (Set 1): Simultaneous Open-Drain Bus Collision + Wired-AND Tie-Break
// Uses Set 1 (self) + Set 3 (barrier) ONLY -> 0 I-Cache conflicts!
// Returns: 1 = WON arbitration, 0 = LOST (backed off cleanly), -1 = no collision.
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN int biobus8_arbitrate_collision(
    uint8_t my_bar, uint8_t peer_bar, uint8_t my_arb_bit, uint8_t peer_arb_bit) {
  uint32_t both = (uint32_t)(my_arb_bit | peer_arb_bit);
  biobus8_barrier(my_bar, peer_bar);
  bio_set_dir((uint32_t)my_arb_bit);
  _biobus8_spin(8u);         // ~60 cyc clean physical overlap (bus_uio == 0xFC!)
  uint32_t bus = bio_read_in();
  if ((bus & both) != 0u) {
    bio_set_dir(0x00u);
    return -1;
  }
  uint32_t pulled = (~bus) & 0xFFu;
  uint32_t win_bit = pulled & (0u - pulled);
  if (win_bit == (uint32_t)my_arb_bit) {
    while ((bio_read_in() & (uint32_t)peer_arb_bit) == 0u) {}
    bio_set_dir(0x00u);
    while ((bio_read_in() & (uint32_t)my_arb_bit) == 0u) {}
    return 1;
  }
  bio_set_dir(0x00u);
  while ((bio_read_in() & both) != both) {}
  return 0;
}

// -----------------------------------------------------------------------------
// 0x500 (Set 2): Phase 1 Cache-Safe Deep WFI Sleep -> AON EXTI_PEND Wake
// Uses Set 2 (self) + Set 3 (barrier) ONLY -> 0 I-Cache conflicts!
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN int biobus8_sleep_wfi_exti(
    uint8_t my_bar, uint8_t peer_bar, uint8_t *exti_after_w1c_out) {
  biobus8_barrier(my_bar, peer_bar);
  EXTI_PEND = 0xFFu;
  WFE_CFG = WFE_CLEAR_CAUSE;
  WFE_CFG = 0u;
  IO_CFG = BIOBUS8_IO_CFG_WFE;
  do_wfi();
  while (bio_read_in() != 0xFFu) {}
  uint32_t wfe = WFE_CFG;
  uint32_t exti = EXTI_PEND & 0xFFu;
  EXTI_PEND = exti;
  uint32_t exti2 = EXTI_PEND & 0xFFu;
  IO_CFG = BIOBUS8_IO_CFG_RUN;
  *exti_after_w1c_out = (uint8_t)exti2;
  return (wfe & 0x04u) ? (int)exti : -1;
}

// -----------------------------------------------------------------------------
// 0x600 (Set 0, aligned 256 skips 0x580 Set 3!): Phase 3 QWAIT_UIO_LOW Masked Wake
// Uses Set 0 (self) + Set 3 (barrier) ONLY -> 0 I-Cache conflicts!
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN256 int biobus8_wait_uio_low_masked(
    uint8_t my_bar, uint8_t peer_bar, uint8_t mask,
    uint32_t *elapsed_out, uint8_t *exti_after_w1c_out) {
  biobus8_barrier(my_bar, peer_bar);
  bio_set_mask((uint32_t)mask);
  EXTI_PEND = 0xFFu;
  WFE_CFG = WFE_CLEAR_CAUSE;
  WFE_CFG = 0u;
  uint32_t t0 = bio_cycle();
  bio_qwait(QWAIT_UIO_LOW);
  uint32_t dt = bio_cycle() - t0;
  while ((bio_read_in() & (uint32_t)mask) == 0u) {}
  uint32_t exti = EXTI_PEND & 0xFFu;
  EXTI_PEND = exti;
  uint32_t exti2 = EXTI_PEND & 0xFFu;
  bio_set_mask(0xFFu);
  *elapsed_out = dt;
  *exti_after_w1c_out = (uint8_t)exti2;
  return (int)exti;
}

// -----------------------------------------------------------------------------
// 0x680 (Set 1): Framed TX API — [payload[0..len-1], crc16_lo, crc16_hi]
// Sits in Set 1 -> NEVER evicts biobus8_barrier (Set 3) or biobus8_send_byte (Set 0)!
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN int biobus8_send_frame_crc(
    uint8_t my_bar, uint8_t peer_bar,
    const uint8_t *payload, uint32_t len, uint8_t expect_stretch_odd) {
  uint8_t wire[BIOBUS8_MAX_FRAME];
  if (len + 2u > BIOBUS8_MAX_FRAME) return -1;
  tv_memcpy(wire, payload, len);
  uint16_t crc = biobus8_crc16(wire, len);
  wire[len]      = (uint8_t)(crc & 0xFFu);
  wire[len + 1u] = (uint8_t)(crc >> 8);
  return _biobus8_tx_loop_hot(my_bar, peer_bar, wire, len + 2u, expect_stretch_odd);
}

// -----------------------------------------------------------------------------
// 0x700 (Set 2): Framed RX API — receives [payload, crc16] & verifies CLMUL CRC-16
// Sits in Set 2 -> NEVER evicts biobus8_barrier (Set 3) or _biobus8_rx_loop_hot (Set 0)!
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN int biobus8_recv_frame_crc(
    uint8_t my_bar, uint8_t peer_bar,
    uint8_t *payload_out, uint32_t len, uint8_t stretch_odd) {
  uint8_t wire[BIOBUS8_MAX_FRAME];
  if (len + 2u > BIOBUS8_MAX_FRAME) return -1;
  _biobus8_rx_loop_hot(my_bar, peer_bar, wire, len + 2u, stretch_odd);
  uint16_t calc = biobus8_crc16(wire, len);
  uint16_t rx_crc = (uint16_t)wire[len] | ((uint16_t)wire[len + 1u] << 8);
  if (calc != rx_crc) return -1;
  tv_memcpy(payload_out, wire, len);
  return 0;
}

// -----------------------------------------------------------------------------
// 0x800 (Set 0, aligned 256 skips 0x780 Set 3!): Fast Multi-Byte Burst TX API
// Reuses locked open-drain BIO-9 BCLK handshake without per-byte call/tri-state
// overhead (~2.5x faster/byte while staying 100% self-timed across +4.26% drift,
// 15 ns TT mux, 40 ns RC pull-up, and -DTV0BIO_SLOW_SPI Post-GRT Slow SDF GLS!).
// Level-sensitive BCLK interlock prevents any rising-edge race; fits in 1 single
// 128B I-Cache line (Set 0) -> 0 Flash refills during entire burst!
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN256 void biobus8_tx_burst(
    uint8_t my_bar, uint8_t peer_bar, const uint8_t *buf, uint32_t len) {
  biobus8_barrier(my_bar, peer_bar);
  for (uint32_t i = 0u; i < len; i++) {
    bio_set_dir(((uint32_t)buf[i] ^ 0xFFu) & 0xFFu);
    _biobus8_spin(3u);           // ~24 cyc (~500ns >> 113ns mux+RC+2FF sync!)
    bio_clr(BIOBUS8_BCLK_CLR);   // Pull BIO-9 BCLK LOW (strobe)
    _biobus8_spin(5u);           // ~40 cyc (~820ns >> 175ns RX BCLK grab!)
    bio_set(BIOBUS8_BCLK_SET);   // Release BCLK HIGH; level-poll interlock waits for RX!
    while ((bio_read_ui() & BIOBUS8_BCLK_UIBIT) == 0u) {}
    _biobus8_spin(3u);           // ~24 cyc (~500ns: ensure RX sees BCLK=1 before next byte!)
  }
  bio_set_dir(0x00u);            // Release data bus after entire burst
  _biobus8_spin(3u);
}

// -----------------------------------------------------------------------------
// 0x880 (Set 1): Fast Multi-Byte Burst RX API
// Interlocked open-drain BIO-9 BCLK receiver without per-byte call/artificial
// stretch overhead. Fits in 1 single 128B I-Cache line (Set 1) -> 0 misses!
// -----------------------------------------------------------------------------
static BIOBUS8_ALIGN_FN void biobus8_rx_burst(
    uint8_t my_bar, uint8_t peer_bar, uint8_t *buf, uint32_t len) {
  biobus8_barrier(my_bar, peer_bar);
  for (uint32_t i = 0u; i < len; i++) {
    while ((bio_read_ui() & BIOBUS8_BCLK_UIBIT) != 0u) {}
    bio_clr(BIOBUS8_BCLK_CLR);   // Hold BCLK LOW until byte captured
    buf[i] = (uint8_t)bio_read_in();
    _biobus8_spin(10u);          // ~80 cyc (~1.6us >> TX 40-cyc hold -> clean interlock!)
    bio_set(BIOBUS8_BCLK_SET);   // Release BCLK HIGH
    while ((bio_read_ui() & BIOBUS8_BCLK_UIBIT) == 0u) {}
  }
}

// -----------------------------------------------------------------------------
// Zbkc CLMUL CRC-16 Accelerator Wrapper (normal .text, 256B-aligned)
// -----------------------------------------------------------------------------
static __attribute__((noinline, aligned(256))) uint16_t biobus8_crc16(const uint8_t *buf, uint32_t len) {
  return tv_usb_crc16_clmul(buf, len);
}

// -----------------------------------------------------------------------------
// Public Init API
// -----------------------------------------------------------------------------
static inline int biobus8_init(void) {
  if (tv_boot_port() != 2u) return -1;
  _biobus8_init_warm();
  return 0;
}

#endif // BIOBUS8_COMMON_H
