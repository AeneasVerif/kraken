// =============================================================================
// Track 9 Demo 1: PS/2 Mouse Host + PS/2 Keyboard Device (bootPort = 2'b01 Split Quad!)
// Target: Locked 1,264-FF TV0Bio-Harvard (Pass-5D) @ 48.0 MHz (EXACT 20.833 ns/cyc)
//
// First showcase of bootPort = 2'b01 (Split Quad Flash) with ZERO ui_in jumpers:
//   - ui_in[7:6] = 2'b01 (crt0.S auto-switches Flash to Quad 0xEB!)
//   - uo_out[0] = Flash CS0#, uo_out[1] = Flash SCK, uio[3:0] = Flash SD[3:0]
//   - uo_out[4] = HW UART TX (uoFunc = 1, 8N1, baudDiv = 8)
//   - uio[7:4]  = FREE bidirectional BIO-Light pins (effUioBioEn = uioBioEn & 0xF0)
//   - uio[4]    = PS2_CLK  (strict open-drain wired-AND: bioOut = 0, drive via bioDir!;
//                 Pass-5D QWAIT_UIO_HIGH 0xF + edgeSrcUio=1 QWAIT_UI_EDGE directly on uio[4]!)
//   - uio[5]    = PS2_DATA (strict open-drain wired-AND: bioOut = 0, drive via bioDir!)
//
// I-Cache Architecture (512 B = 4 x 128 B direct-mapped I-Cache, QSPI_PREF_DIS=1):
//   - Self-warming 2-pass (live=0 dry-run -> live=1 active) inside each wire primitive
//     guarantees 0 mid-frame Flash misses without returning to main()!
//   - Part B Device RX/TX + ps2_dly fit in .text.hot (<= 512 B).
//   - Part A Host RX/TX + ps2_wait_clk fit in 128B-aligned .text.ps2a (<= 512 B).
// =============================================================================
#include "tv0bio.h"

// Real-silicon PS/2 timing @ 48.0 MHz:
//   PS2_INHIBIT_CYC = 4800 cyc = 100.0 us (IBM PS/2 spec >= 100 us)
//   PS2_HALF_CYC    = 1600 cyc =  33.3 us (15.0 kHz PS/2 clock; spec 10..16.7 kHz)
// Simulation overrides: -DPS2_INHIBIT_CYC=200u -DPS2_HALF_CYC=96u
#ifndef PS2_INHIBIT_CYC
#define PS2_INHIBIT_CYC 4800u
#endif

#ifndef PS2_HALF_CYC
#define PS2_HALF_CYC 1600u
#endif

#define PS2_CLK_BIT    (1u << 4) // uio[4]
#define PS2_DATA_BIT   (1u << 5) // uio[5]

// Odd parity bit via Zbb CPOP: (popcount(b) + parity) is odd
static inline uint32_t ps2_odd_parity(uint8_t b) {
  return (~rv_cpop((uint32_t)b)) & 1u;
}

// Verify 9-bit {parity, data[7:0]} has odd parity via Zbb CPOP
static inline uint32_t ps2_check_odd_parity9(uint32_t word9) {
  return (rv_cpop(word9 & 0x1FFu) & 1u);
}

// =============================================================================
// .text.hot (<= 512 B): Part B PS/2 Device (Keyboard) Primitives + Shared Delay
// =============================================================================
__attribute__((section(".text.hot"), noinline))
static void ps2_dly(uint32_t n) {
  delay_cycles(n);
}

// Part B: Device RX after Host RTS (CLK=1, DATA=0); DUT generates all 11 PS2_CLK pulses.
__attribute__((section(".text.hot"), noinline))
static int ps2_dev_rx_byte(void) {
  // Wait for Host RTS: CLK released HIGH while DATA held LOW
  while ((bio_read_in() & (PS2_CLK_BIT | PS2_DATA_BIT)) != PS2_CLK_BIT) {}
  ps2_dly(PS2_HALF_CYC >> 1);

  uint32_t rx10 = 0u; // bits 0..7=Data, bit 8=Parity, bit 9=Stop
  for (uint32_t i = 0u; i < 10u; i++) {
    bio_set_dir(PS2_CLK_BIT);          // Pull CLK LOW -> Host sets bit i on DATA
    ps2_dly(PS2_HALF_CYC);
    bio_set_dir(0u);                   // Release CLK HIGH
    ps2_dly(PS2_HALF_CYC >> 1);
    rx10 |= (((bio_read_in() >> 5) & 1u) << i);
    ps2_dly(PS2_HALF_CYC >> 1);
  }

  uint32_t word9 = rx10 & 0x1FFu;
  if (((rx10 >> 9) & 1u) != 1u || !ps2_check_odd_parity9(word9)) {
    return -1;
  }

  // 11th clock pulse: Drive DATA LOW (Line-ACK), pulse CLK LOW, release CLK then DATA
  bio_set_dir(PS2_DATA_BIT);
  ps2_dly(PS2_HALF_CYC >> 1);
  bio_set_dir(PS2_CLK_BIT | PS2_DATA_BIT);
  ps2_dly(PS2_HALF_CYC);
  bio_set_dir(PS2_DATA_BIT);
  ps2_dly(PS2_HALF_CYC >> 1);
  bio_set_dir(0u);
  ps2_dly(PS2_HALF_CYC);
  return (int)(word9 & 0xFFu);
}

// Part B: Device TX (Start=0, D0..D7, OddParity, Stop=1); DUT generates all 11 PS2_CLK pulses.
__attribute__((section(".text.hot"), noinline))
static void ps2_dev_tx_byte(uint8_t b) {
  uint32_t frame11 = ((uint32_t)b << 1) | (ps2_odd_parity(b) << 9) | (1u << 10);

  for (uint32_t i = 0u; i < 11u; i++) {
    uint32_t d_dir = ((frame11 >> i) & 1u) ? 0u : PS2_DATA_BIT;
    bio_set_dir(d_dir);                // Present bit while CLK HIGH
    ps2_dly(PS2_HALF_CYC >> 1);
    bio_set_dir(d_dir | PS2_CLK_BIT);  // Pull CLK LOW -> Host samples on falling edge
    ps2_dly(PS2_HALF_CYC);
    bio_set_dir(d_dir);                // Release CLK HIGH
    ps2_dly(PS2_HALF_CYC >> 1);
  }
  bio_set_dir(0u);
  ps2_dly(PS2_HALF_CYC);
}

// =============================================================================
// Part A PS/2 Host Primitives (contiguous <= 432 B, 128B-aligned, self-warming!)
// =============================================================================
__attribute__((section(".text.ps2a"), noinline))
static void ps2_wait_clk(uint32_t want_hi) {
  // Pass-5D D0 + D1: QWAIT_UIO_HIGH (0xF, bioMask=PS2_CLK_BIT) & edgeSrcUio=1 QWAIT_UI_EDGE (0x3)!
  uint32_t mode = want_hi ? QWAIT_UIO_HIGH : QWAIT_UI_EDGE;
  while (((bio_read_in() >> 4) & 1u) != want_hi) {
    bio_qwait(mode);
  }
}

__attribute__((section(".text.ps2a"), noinline, aligned(128)))
static int ps2_host_tx_byte(uint8_t b) {
  uint32_t shift10 = (uint32_t)b | (ps2_odd_parity(b) << 8) | (1u << 9);
  int res = -1;

  for (uint32_t live = 0u; live < 2u; live++) {
    uint32_t m = live ? 0xFFu : 0u;

    // 1. Inhibit bus: pull CLK LOW for >= PS2_INHIBIT_CYC
    bio_set_dir(PS2_CLK_BIT & m);
    delay_cycles(live ? PS2_INHIBIT_CYC : 2u);

    // 2. Request-to-Send (RTS): pull DATA LOW (Start=0), wait briefly, release CLK
    bio_set_dir((PS2_CLK_BIT | PS2_DATA_BIT) & m);
    delay_cycles(live ? 24u : 2u);
    bio_set_dir(PS2_DATA_BIT & m);
    ps2_wait_clk(1u); // Already HIGH when !live -> warms ps2_wait_clk!

    // 3. Send D0..D7 + Odd Parity + Stop(1): update DATA after CLK falls, wait CLK rise
    uint32_t nb = live ? 10u : 1u;
    for (uint32_t i = 0u; i < nb; i++) {
      if (live) ps2_wait_clk(0u);
      bio_set_dir((((shift10 >> i) & 1u) ? 0u : PS2_DATA_BIT) & m);
      ps2_wait_clk(1u);
    }

    // 4. Device Line-ACK (11th clock): Device pulls DATA LOW before 11th CLK falling edge
    if (live) ps2_wait_clk(0u);
    uint32_t ack_bit = (bio_read_in() & PS2_DATA_BIT) ? 1u : 0u;
    ps2_wait_clk(1u);

    // Wait for Device to release both CLK and DATA HIGH
    while (live && ((bio_read_in() & (PS2_CLK_BIT | PS2_DATA_BIT)) != (PS2_CLK_BIT | PS2_DATA_BIT))) {}
    res = (ack_bit == 0u) ? 0 : -1;
  }
  return res;
}

__attribute__((section(".text.ps2a"), noinline))
static int ps2_host_rx_bytes(uint8_t *dst, uint32_t count) {
  for (uint32_t live = 0u; live < 2u; live++) {
    uint32_t nbytes = live ? count : 1u;
    uint32_t nbits  = live ? 11u : 1u;
    for (uint32_t bi = 0u; bi < nbytes; bi++) {
      uint32_t frame = 0u;
      for (uint32_t i = 0u; i < nbits; i++) {
        if (live) ps2_wait_clk(0u);
        frame |= (((bio_read_in() >> 5) & 1u) << i);
        ps2_wait_clk(1u);
      }
      uint32_t word9 = (frame >> 1) & 0x1FFu;
      if (live) {
        if ((frame & 1u) != 0u || ((frame >> 10) & 1u) != 1u || !ps2_check_odd_parity9(word9)) {
          return -1;
        }
        dst[bi] = (uint8_t)(word9 & 0xFFu);
      }
    }
  }
  return 0;
}

// =============================================================================
// Main Orchestrator (Part A: PS/2 Mouse Host -> Part B: PS/2 Keyboard Device)
// =============================================================================
int main(void) {
  // Verify Split Quad bootPort == 2'b01 (crt0.S already enabled Quad 0xEB!)
  if (tv_boot_port() != 1u) return 1;

  // Keep Quad 0xEB + RX_LATE, disable sequential prefetcher so hot lines stay resident!
  QSPI_CACHE_CFG = (QSPI_CACHE_CFG & ~QSPI_BUSY_BIT) | QSPI_PREF_DIS;

  // Enable HW UART TX (uoFunc=1), BIO-Light on uio[7:4] (0xF0), bioInSrc=1,
  // and Pass-5D edgeSrcUio=1 (ZERO ui_in jumpers on bootPort=01 Split Quad!)
  IO_CFG = io_cfg_make_p5d(1u, 0xF0u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  bio_set_mask(0xFFu);
  bio_write(0x00u);          // Open-drain invariant: bioOut ALWAYS 0!
  bio_set_dir(0x00u);        // Release PS2_CLK & PS2_DATA idle HIGH
  bio_set_mask(PS2_CLK_BIT); // Mask Pass-5D QWAIT_UIO_HIGH (0xF) strictly to uio[4] (PS2_CLK)!

  // Settle edgeSrcUio synchronizer and arm hardware QWAIT_UI_EDGE directly on uio[4] = PS2_CLK
  delay_cycles(8u);
  wfe_arm_pin_wait(PS2_CLK_BIT);
  delay_cycles(56u);

  // ===========================================================================
  // PART A: PS/2 Host <-> External PS/2 Mouse Model
  // ===========================================================================
  uint8_t m_init[3];
  uint8_t m_stream[4];

  // 1. Send 0xFF (Reset), expect Mouse 0xFA (ACK), 0xAA (BAT PASS), 0x00 (Mouse ID)
  if (ps2_host_tx_byte(0xFFu) != 0) return 2;
  if (ps2_host_rx_bytes(m_init, 3u) != 0) return 3;
  if (m_init[0] != 0xFAu || m_init[1] != 0xAAu || m_init[2] != 0x00u) return 3;

  // 2. Send 0xF4 (Enable Data Reporting), expect 0xFA (ACK) + 3B movement packet [0x09, 0x1A, 0xEC]
  delay_cycles(PS2_HALF_CYC * 8u);
  if (ps2_host_tx_byte(0xF4u) != 0) return 4;
  if (ps2_host_rx_bytes(m_stream, 4u) != 0) return 5;
  if (m_stream[0] != 0xFAu) return 6;

  // Verify decoded mouse fields: Left button (bit 0), dx=+26 (0x1A), dy=-20 (0xEC)
  if (m_stream[1] != 0x09u || (int8_t)m_stream[2] != 26 || (int8_t)m_stream[3] != -20) {
    return 7;
  }

  // Emit Part A decoded telemetry + Part B ready marker (0x52) over HW UART TX
  uart_tx_byte(0xA1u);
  uart_tx_byte(m_init[2]);
  uart_tx_byte(m_stream[1]);
  uart_tx_byte(m_stream[2]);
  uart_tx_byte(m_stream[3]);
  uart_tx_byte(0x52u); // Sync marker: DUT switching to Part B PS/2 Device (Keyboard)!
  uart_tx_flush();

  // ===========================================================================
  // PART B: PS/2 Device (Keyboard) <-> External PS/2 Host Model
  // ===========================================================================
  // 1. Receive Host command 0xED (Set LEDs) -> Line-ACK -> TX 0xFA (ACK)
  int cmd = ps2_dev_rx_byte();
  if (cmd != 0xED) return 8;
  ps2_dly(PS2_HALF_CYC);
  ps2_dev_tx_byte(0xFAu);

  // 2. Receive Host LED byte 0x02 (NumLock) -> Line-ACK -> TX 0xFA (ACK)
  int led = ps2_dev_rx_byte();
  if (led != 0x02) return 9;
  ps2_dly(PS2_HALF_CYC);
  ps2_dev_tx_byte(0xFAu);

  // Report decoded LED state over HW UART TX
  uart_tx_byte(0xB2u);
  uart_tx_byte((uint8_t)led);
  uart_tx_flush();

  // 3. Generate PS/2 Keyboard Set-2 scan codes: Make 'A' (0x1C), Break 'A' (0xF0, 0x1C)
  ps2_dly(PS2_HALF_CYC * 2u);
  ps2_dev_tx_byte(0x1Cu);
  ps2_dly(PS2_HALF_CYC * 2u);
  ps2_dev_tx_byte(0xF0u);
  ps2_dly(PS2_HALF_CYC * 2u);
  ps2_dev_tx_byte(0x1Cu);

  return 0; // crt0.S emits UART 0xAA PASS!
}
