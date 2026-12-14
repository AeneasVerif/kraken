// =============================================================================
// Track 1 Demo 2: Pure-Firmware 4-Mode SW SPI Master + SW SPI Slave (Modes 0..3)
// =============================================================================
// Hardware: Locked 1,264-FF TV0Bio-Harvard (Pass-5D) @ 48.0 MHz, bootPort=2'b10
//           NO RAW_SPI hardware used — 100% BIO-Light firmware bit-banging!
// Pinout (SINGLE 4-pin bidirectional SPI port on uio[3:0] — ZERO ui_in jumpers!):
//   - Master mode (Part A): uio[0]=CS#, uio[1]=SCLK, uio[2]=MOSI, uio[3]=MISO
//   - Slave mode  (Part B): uio[0]=CS#, uio[1]=SCLK, uio[2]=MOSI, uio[3]=MISO
//                           (Pass-5D edgeSrcUio=1 locks QWAIT_UI_RISE/EDGE directly to uio[1:0]!)
//   - Sync/Status:          uo_out[4] = HW UART TX (0x20..0x23 Part A, 0x30..0x33 Part B, 0xAA PASS)
// I-Cache Layout (<= 512B .text.hot + <= 512B disjoint aligned Master function):
//   - sw_spi_slave_xfer:  .text.hot (<= 512B), self-warming -> 0 Flash misses during CS#=0!
//   - sw_spi_master_xfer: .text aligned(128) (<= 512B), self-warming -> 0 Flash misses during CS#=0!
// =============================================================================
#include "tv0bio.h"

#define SPI_M_CS          (1u << 0)
#define SPI_M_SCLK        (1u << 1)
#define SPI_M_MOSI        (1u << 2)
#define SPI_M_MISO_BIT    3u        // uio[3]

#define SPI_S_CS_MASK     (1u << 0) // uio[0]
#define SPI_S_SCLK_MASK   (1u << 1) // uio[1]
#define SPI_S_MOSI_BIT    2u        // uio[2]
#define SPI_S_MISO_UIO    (1u << 3) // uio[3]

static uint8_t tx_buf[4];
static uint8_t rx_buf[4];

// -----------------------------------------------------------------------------
// Part A Self-Warming Loop: Pure-Firmware 4-Mode SW SPI Master (Modes 0..3)
// Placed in regular .text (aligned 128B, <= 512B) so .text.hot stays <= 512B!
// Half-period = 16 cycles -> 32 cyc/SCLK (1.50 MHz @ 48.0 MHz).
// Hardened: BOTH CPHA=0 (Modes 0/2) and CPHA=1 (Modes 1/3) sample MISO near the
// end of the active half-period (after holding SCK active for delay_cycles(hc))
// to cleanly absorb real-silicon 15-28 ns TT shuttle-mux round-trip delay!
// -----------------------------------------------------------------------------
__attribute__((noinline, aligned(128)))
static void sw_spi_master_xfer(const uint8_t *tx, uint8_t *rx, uint32_t len,
                               uint32_t mode, uint32_t half_cyc) {
  uint32_t cpol = (mode >> 1) & 1u;
  uint32_t cpha = mode & 1u;
  uint32_t sclk_idle = cpol ? SPI_M_SCLK : 0u;
  uint32_t sclk_act  = cpol ? 0u : SPI_M_SCLK;

  for (uint32_t pass = 0; pass < 2u; pass++) {
    uint32_t cnt = pass ? len : 1u;
    uint32_t hc  = pass ? half_cyc : 2u;
    if (!pass) {
      bio_set_mask(0x00u);
    } else {
      bio_set_mask(0xFFu);
      bio_write(SPI_M_CS | sclk_idle);
      bio_set_dir(SPI_M_CS | SPI_M_SCLK | SPI_M_MOSI);
      uart_tx_byte((uint8_t)(0x20u + mode));
      delay_cycles(140u);
    }

    // Assert CS# LOW while keeping SCLK at idle CPOL
    bio_write(sclk_idle);
    delay_cycles(hc);

    for (uint32_t idx = 0; idx < cnt; idx++) {
      uint32_t out_b = tx[idx];
      uint32_t in_b  = 0u;

      if (cpha == 0u) {
        for (uint32_t bit = 0; bit < 8u; bit++) {
          uint32_t mosi = ((out_b >> 7) & 1u) ? SPI_M_MOSI : 0u;
          out_b <<= 1;
          bio_write(sclk_idle | mosi);
          delay_cycles(hc);
          bio_write(sclk_act | mosi);
          delay_cycles(hc);
          // Sample MISO at END of active half-period (absorbs 15-28 ns TT mux RT!)
          uint32_t miso = (bio_read_in() >> SPI_M_MISO_BIT) & 1u;
          in_b = (in_b << 1) | miso;
          bio_write(sclk_idle | mosi);
        }
      } else {
        for (uint32_t bit = 0; bit < 8u; bit++) {
          uint32_t mosi = ((out_b >> 7) & 1u) ? SPI_M_MOSI : 0u;
          out_b <<= 1;
          bio_write(sclk_act | mosi);
          delay_cycles(hc);
          uint32_t miso = (bio_read_in() >> SPI_M_MISO_BIT) & 1u;
          in_b = (in_b << 1) | miso;
          bio_write(sclk_idle | mosi);
          delay_cycles(hc);
        }
      }

      rx[idx] = (uint8_t)in_b;
    }

    delay_cycles(hc);
    bio_write(SPI_M_CS | sclk_idle);
  }
}

// -----------------------------------------------------------------------------
// Part B Self-Warming Hot Loop: Pure-Firmware 4-Mode SW SPI Slave (ONLY fn in .text.hot!)
// Uses QWAIT_UI_RISE (0xB) and QWAIT_UI_EDGE (0x3) across all 4 SPI modes @ 1.20 MHz!
// Hardened: arms BOTH SCLK and CS# in wfe_arm_pin_wait() and checks CS# HIGH
// before/after every bio_qwait() so an early CS# abort NEVER hangs the slave
// and immediately tri-states MISO! Returns exact count of completed bits (0..16).
// -----------------------------------------------------------------------------
__attribute__((section(".text.hot"), noinline, aligned(128)))
static uint32_t sw_spi_slave_xfer(const uint8_t *tx, uint8_t *rx, uint32_t mode,
                                  uint8_t sync_marker) {
  uint32_t cpol = (mode >> 1) & 1u;
  uint32_t cpha = mode & 1u;
  uint32_t lead_wait  = cpol ? QWAIT_UI_EDGE : QWAIT_UI_RISE;
  uint32_t trail_wait = cpol ? QWAIT_UI_RISE : QWAIT_UI_EDGE;
  uint32_t bits_rx = 0u;

  for (uint32_t pass = 0; pass < 2u; pass++) {
    uint32_t live = pass;
    uint32_t cur_tx = ((uint32_t)tx[0] << 8) | (uint32_t)tx[1];
    uint32_t in16   = 0u;
    bits_rx = 0u;

    if (!live) {
      bio_set_dir(0x00u);
    } else {
      uart_tx_byte(sync_marker);
      while ((bio_read_in() & SPI_S_CS_MASK) != 0u) {}
    }
    // Arm BOTH uio[1] (SCLK) and uio[0] (CS#) via Pass-5D edgeSrcUio=1 (zero ui_in jumpers!)
    wfe_arm_pin_wait(SPI_S_SCLK_MASK | SPI_S_CS_MASK);

    if (cpha == 0u) {
      bio_write(((cur_tx >> 15) & 1u) ? SPI_S_MISO_UIO : 0u);
      if (live) bio_set_dir(SPI_S_MISO_UIO);

      for (uint32_t bit = 0; bit < 16u; bit++) {
        uint32_t ui;
        if (live) {
          bio_qwait(lead_wait);
          ui = bio_read_in();
          if (ui & SPI_S_CS_MASK) break;
        } else {
          ui = bio_read_in();
        }
        uint32_t mosi = (ui >> SPI_S_MOSI_BIT) & 1u;
        in16 = (in16 << 1) | mosi;
        cur_tx <<= 1;
        uint32_t next_miso = ((cur_tx >> 15) & 1u) ? SPI_S_MISO_UIO : 0u;
        if (live) {
          bio_qwait(trail_wait);
          if (bio_read_in() & SPI_S_CS_MASK) break;
        }
        bio_write(next_miso);
        bits_rx++;
      }
    } else {
      bio_write(0u);
      if (live) bio_set_dir(SPI_S_MISO_UIO);
      uint32_t miso_out = ((cur_tx >> 15) & 1u) ? SPI_S_MISO_UIO : 0u;

      for (uint32_t bit = 0; bit < 16u; bit++) {
        if (live) {
          bio_qwait(lead_wait);
          if (bio_read_in() & SPI_S_CS_MASK) break;
        }
        bio_write(miso_out);
        cur_tx <<= 1;
        miso_out = ((cur_tx >> 15) & 1u) ? SPI_S_MISO_UIO : 0u;
        uint32_t ui;
        if (live) {
          bio_qwait(trail_wait);
          ui = bio_read_in();
          if (ui & SPI_S_CS_MASK) break;
        } else {
          ui = bio_read_in();
        }
        uint32_t mosi = (ui >> SPI_S_MOSI_BIT) & 1u;
        in16 = (in16 << 1) | mosi;
        bits_rx++;
      }
    }

    rx[0] = (uint8_t)(in16 >> 8);
    rx[1] = (uint8_t)(in16 & 0xFFu);

    if (live) {
      while ((bio_read_in() & SPI_S_CS_MASK) == 0u) {}
      bio_set_dir(0x00u);
    }
  }
  return bits_rx;
}

int main(void) {
  // Pass-5D: uioBioEn=0x0F (uio[3:0] = CS#/SCLK/MOSI/MISO), bioInSrc=1, edgeSrcUio=1!
  IO_CFG = io_cfg_make_p5d(1u, 0x0Fu, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  bio_set_mask(0xFFu);
  delay_cycles(8u); // Settle Pass-5D edgeSrcUio synchronizer

  // PART A: SW SPI Master across ALL 4 SPI Modes (0, 1, 2, 3) @ 1.50 MHz (48 MHz clk)
  uint8_t m_tx0[4] = {0xA5u, 0x5Au, 0x3Cu, 0xC3u};
  uint8_t m_tx1[4] = {0x69u, 0x96u, 0xF0u, 0x0Fu};
  uint8_t m_rx0[4] = {0x11u, 0x22u, 0x33u, 0x44u};
  uint8_t m_rx1[4] = {0xA1u, 0xB2u, 0xC3u, 0xD4u};

  for (uint32_t mode = 0; mode < 4u; mode++) {
    tx_buf[0] = m_tx0[mode];
    tx_buf[1] = m_tx1[mode];
    rx_buf[0] = 0u;
    rx_buf[1] = 0u;

    sw_spi_master_xfer(tx_buf, rx_buf, 2u, mode, 16u);

    if (rx_buf[0] != m_rx0[mode] || rx_buf[1] != m_rx1[mode]) {
      return (int)(1u + mode);
    }
  }

  bio_set_dir(0x00u);

  // PART B: SW SPI Slave across ALL 4 SPI Modes (0, 1, 2, 3) @ 1.20 MHz (48 MHz clk)
  uint8_t s_exp0[4] = {0xD2u, 0x7Eu, 0xB4u, 0x9Au};
  uint8_t s_exp1[4] = {0x4Bu, 0x81u, 0x2Du, 0x65u};
  uint8_t s_tx0[4]  = {0x51u, 0x62u, 0x73u, 0x84u};
  uint8_t s_tx1[4]  = {0xE2u, 0xD3u, 0xC4u, 0xB5u};

  for (uint32_t mode = 0; mode < 4u; mode++) {
    tx_buf[0] = s_tx0[mode];
    tx_buf[1] = s_tx1[mode];
    rx_buf[0] = 0u;
    rx_buf[1] = 0u;

    uint32_t nbits = sw_spi_slave_xfer(tx_buf, rx_buf, mode, (uint8_t)(0x30u + mode));

    if (nbits != 16u || rx_buf[0] != s_exp0[mode] || rx_buf[1] != s_exp1[mode]) {
      return (int)(5u + mode);
    }
  }

  // PART B2: Early CS# Abort Safety Test (Master aborts after 5 bits in Mode 0!)
  // Slave MUST wake on CS# rising edge, tri-state MISO cleanly, and return 5 (< 16)!
  tx_buf[0] = 0xAAu;
  tx_buf[1] = 0x55u;
  rx_buf[0] = 0u;
  rx_buf[1] = 0u;
  uint32_t abort_bits = sw_spi_slave_xfer(tx_buf, rx_buf, 0u, 0x34u);
  if (abort_bits != 5u) {
    return 9;
  }

  return 0;
}
