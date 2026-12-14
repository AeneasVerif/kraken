// =============================================================================
// Track 1 Demo 1: Pure-Firmware Bit-Banged SW UART TX + Auto-Baud SW UART RX
// =============================================================================
// Hardware: Locked 1,259-FF TV0Bio-Harvard (Pass-5BC) @ 48.0 MHz, bootPort=2'b10
//           (48.0 MHz avoids 50/62.5/75 MHz package LC PDN resonance notches!)
// Pinout:
//   - uio[0]:    SW UART TX (8N1, idle HIGH, cycle-exact via bio_cycle + c.nop vernier)
//   - ui_in[1]:  SW UART RX (8N1, edge-timed via QWAIT_UI_EDGE + bio_cycle)
//   - uo_out[4]: HW UART TX (crt0 status 0xAA + phase sync markers 0x11, 0x12)
// I-Cache Layout (<= 512B .text.hot + <= 512B disjoint aligned TX function):
//   - sw_uart_autobaud_rx: .text.hot (<= 512B), self-warming -> 0 Flash misses
//   - sw_uart_tx_buf:      .text aligned(128) (<= 512B), self-warming -> 0 Flash misses
// =============================================================================
#include "tv0bio.h"

#define SW_UART_ERR_TIMEOUT (-1)
#define SW_UART_ERR_FRAMING (-2)

#ifndef SW_UART_WAIT_TIMEOUT_CYC
#define SW_UART_WAIT_TIMEOUT_CYC 3200u
#endif

static uint8_t rx_buf[8];
static uint8_t tx_buf[8];

// Cycle-exact wait to target cycle using coarse poll + 1-cycle-resolution c.nop sled.
static inline void wait_until_exact(uint32_t target) {
  while ((int32_t)(target - bio_cycle()) > 16) {}
  int32_t rem = (int32_t)(target - bio_cycle()) - 5;
  if (rem < 0) rem = 0;
  if (rem > 15) rem = 15;
  register uint32_t r __asm__("a1") = (uint32_t)rem;
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "slli  t0, %0, 1\n"
    "la    t1, 1f\n"
    "sub   t1, t1, t0\n"
    "jr    t1\n"
    ".balign 2\n"
    "c.nop\n c.nop\n c.nop\n c.nop\n"
    "c.nop\n c.nop\n c.nop\n c.nop\n"
    "c.nop\n c.nop\n c.nop\n c.nop\n"
    "c.nop\n c.nop\n c.nop\n c.nop\n"
    "1:\n"
    ".option pop\n"
    :: "r"(r) : "t0", "t1", "memory"
  );
}

// Single-byte 8N1 SW UART receiver with hardware timeout escape & explicit stop-bit HIGH check!
// Returns 0 on valid byte (stored in *out), SW_UART_ERR_TIMEOUT (-1) on timeout,
// or SW_UART_ERR_FRAMING (-2) if stop bit samples LOW (0)!
static inline int sw_uart_rx_byte(uint8_t *out, uint32_t bit_cyc, uint32_t half_cyc,
                                  uint32_t quarter_cyc, uint32_t is_last,
                                  uint32_t t_arm, uint32_t burst_to, uint32_t live) {
  if (live) bio_qwait(QWAIT_UI_EDGE);
  uint32_t t_start = bio_cycle();
  if (live && ((t_start - t_arm) >= burst_to)) return SW_UART_ERR_TIMEOUT;

  uint32_t sample_t = t_start + bit_cyc + half_cyc;
  uint32_t val = 0;

  for (uint32_t b = 0; b < 8u; b++) {
    while ((int32_t)(bio_cycle() - sample_t) < 0) {}
    uint32_t pin = (bio_read_ui() >> 1) & 1u;
    val |= (pin << b);
    sample_t += bit_cyc;
  }

  *out = (uint8_t)val;

  // Sample Stop bit cleanly inside stop-bit window (9.25 bit times) and enforce HIGH (1)!
  uint32_t stop_samp_t = sample_t - quarter_cyc;
  while ((int32_t)(bio_cycle() - stop_samp_t) < 0) {}
  if (live && ((bio_read_ui() & 0x02u) == 0u)) return SW_UART_ERR_FRAMING;

  if (is_last) {
    uint32_t stop_end_t = sample_t + half_cyc;
    while ((int32_t)(bio_cycle() - stop_end_t) < 0) {}
  }
  return 0;
}

// Self-warming hot Auto-Baud RX function (ONLY function in .text.hot -> <= 512B!).
// pass==0 walks EVERY cache line (including wfe_arm_pin_wait_timeout) without blocking;
// pass==1 emits sync_marker, arms wfe_arm_pin_wait_timeout, captures all 10 edges of 0x55
// + nbytes payload with ZERO I-Cache misses, checks stop-bit HIGH framing on every byte,
// and escapes cleanly on idle disconnected lines!
__attribute__((section(".text.hot"), noinline, aligned(128)))
static int sw_uart_autobaud_rx(uint8_t *dst, uint32_t nbytes, uint8_t sync_marker,
                               uint32_t timeout_cyc) {
  int bit_cyc = 0;

  for (uint32_t pass = 0; pass < 2u; pass++) {
    uint32_t live = pass;
    if (live) {
      uart_tx_byte(sync_marker);
      uint32_t t0 = bio_cycle();
      while ((bio_read_ui() & 0x02u) == 0u) {
        if ((bio_cycle() - t0) > timeout_cyc) return SW_UART_ERR_TIMEOUT;
      }
    }
    // Armed on BOTH passes so WFE timeout setup is 100% warmed before live edges!
    uint32_t t_arm = bio_cycle();
    wfe_arm_pin_wait_timeout(0x02u, timeout_cyc);

    uint32_t t_rise_first = 0;
    uint32_t t_rise_last  = 0;
    uint32_t n_edges = live ? 10u : 2u;
    for (uint32_t e = 0; e < n_edges; e++) {
      if (live) bio_qwait(QWAIT_UI_EDGE);
      uint32_t now = bio_cycle();
      if (live && ((now - t_arm) >= timeout_cyc)) return SW_UART_ERR_TIMEOUT;
      if (e == 1u) t_rise_first = now;
      if (e == 9u) t_rise_last  = now;
    }

    uint32_t bc = live ? ((t_rise_last - t_rise_first + 4u) >> 3) : 4u;
    bit_cyc = (int)bc;
    uint32_t half_cyc = bc >> 1;
    uint32_t quarter_cyc = bc >> 2;
    uint32_t cnt = live ? nbytes : 1u;

    // Re-arm hardware timeout once for the full payload burst (zero inter-byte MMIO overhead!)
    uint32_t burst_to = timeout_cyc + (cnt * bc * 12u);
    if (live) {
      t_arm = bio_cycle();
      wfe_arm_pin_wait_timeout(0x02u, burst_to);
    }

    for (uint32_t idx = 0; idx < cnt; idx++) {
      int rc = sw_uart_rx_byte(&dst[idx], bc, half_cyc, quarter_cyc, (idx + 1u == cnt),
                               t_arm, burst_to, live);
      if (rc < 0) return rc;
    }
  }

  return bit_cyc;
}

// Disjoint-phase self-warming SW UART TX function in regular .text (aligned 128B, <= 512B!).
// Kept outside .text.hot so total .text.hot remains strictly <= 512B!
__attribute__((noinline, aligned(128)))
static void sw_uart_tx_buf(const uint8_t *src, uint32_t len, uint32_t bit_cyc) {
  for (uint32_t pass = 0; pass < 2u; pass++) {
    uint32_t cnt = pass ? len : 1u;
    uint32_t bc  = pass ? bit_cyc : 24u;
    if (!pass) {
      bio_set_mask(0x00u);
    } else {
      bio_set_mask(0xFFu);
      bio_write(0x01u);
    }

    uint32_t next_t = bio_cycle() + (pass ? bit_cyc : 32u);
    for (uint32_t idx = 0; idx < cnt; idx++) {
      uint32_t frame = ((uint32_t)src[idx] << 1) | (1u << 9);
      for (uint32_t b = 0; b < 10u; b++) {
        uint32_t lvl = frame & 1u;
        frame >>= 1;
        wait_until_exact(next_t);
        bio_write(lvl);
        next_t += bc;
      }
    }
    wait_until_exact(next_t);
  }
}

int main(void) {
  // Disable speculative I-Cache prefetcher so 4-line .text.hot never self-evicts!
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  QSPI_CACHE_CFG = (QSPI_CACHE_CFG & ~QSPI_BUSY_BIT) | QSPI_PREF_DIS;

  // Enable BIO-Light on uio[0] while keeping HW UART TX on uo_out[4] (uoFunc=1)
  IO_CFG = io_cfg_make(1u, 0x01u, 0u, 0u, 0u, 0u);
  bio_set_mask(0xFFu);
  bio_write(0x01u);     // SW UART TX idle HIGH on uio[0]
  bio_set_dir(0x01u);   // uio[0] = output

  tx_buf[0] = 'O';
  tx_buf[1] = 'K';
  tx_buf[2] = ':';

  // Run TWO back-to-back auto-baud phases at completely different baud rates!
  //   Phase 1 @ 48.0 MHz: 500,000 bps (96 cyc/bit)
  //   Phase 2 @ 48.0 MHz: 1,000,000 bps (48 cyc/bit)
  for (uint32_t phase = 0; phase < 2u; phase++) {
    int det_cyc = sw_uart_autobaud_rx(rx_buf, 4u, (uint8_t)(0x11u + phase), SW_UART_WAIT_TIMEOUT_CYC);

    if (det_cyc < 35 || det_cyc > 250) {
      return (int)(3u + phase);
    }
    if (rx_buf[0] != 'B' || rx_buf[1] != 'I' || rx_buf[2] != 'O' || rx_buf[3] != '!') {
      return (int)(1u + phase);
    }

    tx_buf[3] = rx_buf[0];
    tx_buf[4] = rx_buf[1];
    tx_buf[5] = rx_buf[2];
    tx_buf[6] = rx_buf[3];

    sw_uart_tx_buf(tx_buf, 7u, (uint32_t)det_cyc);
  }

  // Phase 3A: Explicit Stop-Bit Framing Error Detection (host sends stop bit == 0!)
  int rc_fe = sw_uart_autobaud_rx(rx_buf, 1u, 0x13u, SW_UART_WAIT_TIMEOUT_CYC);
  if (rc_fe != SW_UART_ERR_FRAMING) {
    return 5;
  }

  // Phase 3B: Disconnected Idle UART Line Timeout Escape via wfe_arm_pin_wait_timeout!
  int rc_to = sw_uart_autobaud_rx(rx_buf, 1u, 0x14u, 2400u);
  if (rc_to != SW_UART_ERR_TIMEOUT) {
    return 6;
  }

  return 0;
}
