// =============================================================================
// TV0Bio-Harvard Track 6: Coupled 2-Chip `BIO-Bus8` (`8+1`) — Chip A (Initiator)
//
// 4-Phase Protocol (bootPort = 2'b10, 8+1 open-drain BIO-Bus8, Zbkc CLMUL CRC-16):
//   Phase 1: Wake Chip B from deep WFI sleep via open-drain 0x5A pattern -> UART 0x01
//   Phase 2: Send 8B payload + 2B CLMUL CRC-16 (10B), receive 8B inverted echo + 2B CRC-16 (10B)
//            with live wired-AND BCLK clock-stretching -> UART 0x02
//   Phase 3: Drive masked uio[0] LOW (must NOT wake B), then unmasked uio[2] LOW -> UART 0x03
//   Phase 4: Simultaneous collision (A pulls bit 0, B pulls bit 1 -> bus 0xFC),
//            A wins arbitration -> sends [C0 DE]+CRC16 (4B), receives B retry [B0 07]+CRC16 (4B)
//            -> UART 0x04
//   Phase 5: Fast multi-byte burst API (biobus8_tx_burst / biobus8_rx_burst):
//            8B payload + 2B CLMUL CRC-16 (10B) each way -> UART 0x05, return 0 (UART 0xAA)!
// =============================================================================
#include "biobus8_common.h"

int main(void) {
  uint32_t tx_w[2] = {0xD4C3B2A1u, 0xF00FAA55u}; // [A1 B2 C3 D4 55 AA 0F F0] in D-TCM (0 Flash D-reads!)
  uint8_t *p2_tx = (uint8_t *)tx_w;
  uint8_t  rx_buf[8];

  if (biobus8_init() != 0) return 1;

  // ===========================================================================
  // Phase 1: Wake Chip B from Deep WFI Sleep via Open-Drain 0x5A
  // ===========================================================================
  biobus8_barrier(BIOBUS8_BAR_A, BIOBUS8_BAR_B);
  _biobus8_spin(16u);                // ~120 cyc: guarantee B cleared EXTI/WFE_CFG & entered WFI
  bio_set_dir(BIOBUS8_WAKE_PAT);     // drive bits {6,4,3,1} LOW -> B EXTI_PEND = 0x5A
  _biobus8_spin(6u);                 // ~45 cyc: hold >> 131ns flight + 2-FF sync
  bio_set_dir(0x00u);                // release bus HIGH through 40ns RC pull-up
  _biobus8_spin(24u);                // ~180 cyc: let B check & W1C-clear EXTI_PEND before barrier
  biobus8_barrier(BIOBUS8_BAR_A, BIOBUS8_BAR_B);
  uart_tx_byte(0x01u);

  // ===========================================================================
  // Phase 2: Bidirectional CLMUL CRC-16 Packet Transfer w/ BCLK Clock-Stretching
  // ===========================================================================
  if (biobus8_send_frame_crc(BIOBUS8_BAR_A, BIOBUS8_BAR_B, p2_tx, 8u, 1u) != 0) return 2;
  if (biobus8_recv_frame_crc(BIOBUS8_BAR_A, BIOBUS8_BAR_B, rx_buf, 8u, 1u) != 0) return 2;
  for (uint32_t i = 0u; i < 8u; i++) {
    if (rx_buf[i] != (uint8_t)(p2_tx[i] ^ 0xFFu)) return 2;
  }
  uart_tx_byte(0x02u);

  // ===========================================================================
  // Phase 3: QWAIT_UIO_LOW Masked-Bit Reject (uio[0]) + Unmasked Wake (uio[2])
  // ===========================================================================
  biobus8_barrier(BIOBUS8_BAR_A, BIOBUS8_BAR_B);
  _biobus8_spin(16u);                // ~120 cyc: guarantee B armed bioMask=0x04 & entered QWAIT_UIO_LOW
  bio_set_dir(0x01u);                // pull MASKED uio[0] LOW -> MUST NOT wake B!
  _biobus8_spin(16u);                // ~120 cyc masked pulse
  bio_set_dir(0x00u);                // release uio[0] + RC settle
  _biobus8_spin(8u);                 // ~60 cyc gap
  bio_set_dir(0x04u);                // pull UNMASKED uio[2] LOW -> MUST wake B!
  _biobus8_spin(6u);                 // ~45 cyc unmasked wake pulse
  bio_set_dir(0x00u);                // release uio[2]
  _biobus8_spin(24u);                // ~180 cyc: let B verify EXTI_PEND==0x04 & W1C clear
  biobus8_barrier(BIOBUS8_BAR_A, BIOBUS8_BAR_B);
  uart_tx_byte(0x03u);

  // ===========================================================================
  // Phase 4: Simultaneous Bus Collision (0xFC) + Arbitration Win + CRC-16 Recovery
  // ===========================================================================
  int arb = biobus8_arbitrate_collision(BIOBUS8_BAR_A, BIOBUS8_BAR_B, BIOBUS8_ARB_A, BIOBUS8_ARB_B);
  if (arb != 1) return 4;            // Chip A (bit 0) MUST observe 0xFC and WIN arbitration!

  // Deliver winning frame [C0 DE] + 2B CLMUL CRC-16 (4B)
  p2_tx[0] = 0xC0u;
  p2_tx[1] = 0xDEu;
  if (biobus8_send_frame_crc(BIOBUS8_BAR_A, BIOBUS8_BAR_B, p2_tx, 2u, 1u) != 0) return 4;

  // Receive Chip B's retry frame [B0 07] + 2B CLMUL CRC-16 (4B)
  if (biobus8_recv_frame_crc(BIOBUS8_BAR_A, BIOBUS8_BAR_B, rx_buf, 2u, 1u) != 0) return 4;
  if (rx_buf[0] != 0xB0u || rx_buf[1] != 0x07u) return 4;

  uart_tx_byte(0x04u);

  // ===========================================================================
  // Phase 5: Fast Multi-Byte Burst API (biobus8_tx_burst / biobus8_rx_burst)
  //          8B payload + 2B Zbkc CLMUL CRC-16 (10B) each way w/ locked BCLK!
  // ===========================================================================
  uint8_t b_tx[10];
  uint8_t b_rx[10];
  for (uint32_t i = 0u; i < 8u; i++) b_tx[i] = (uint8_t)((i + 1u) * 0x11u);
  uint16_t bcrc = biobus8_crc16(b_tx, 8u);
  b_tx[8] = (uint8_t)(bcrc & 0xFFu);
  b_tx[9] = (uint8_t)(bcrc >> 8);

  biobus8_tx_burst(BIOBUS8_BAR_A, BIOBUS8_BAR_B, b_tx, 10u);
  biobus8_rx_burst(BIOBUS8_BAR_A, BIOBUS8_BAR_B, b_rx, 10u);

  uint16_t rx_crc = (uint16_t)b_rx[8] | ((uint16_t)b_rx[9] << 8);
  if (biobus8_crc16(b_rx, 8u) != rx_crc) return 5;
  for (uint32_t i = 0u; i < 8u; i++) {
    if (b_rx[i] != (uint8_t)(b_tx[i] ^ 0xA5u)) return 5;
  }

  uart_tx_byte(0x05u);
  return 0;
}
