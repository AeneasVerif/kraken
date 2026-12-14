// =============================================================================
// TV0Bio-Harvard Track 6: Coupled 2-Chip `BIO-Bus8` (`8+1`) — Chip B (Responder)
//
// 4-Phase Protocol (bootPort = 2'b10, 8+1 open-drain BIO-Bus8, Zbkc CLMUL CRC-16):
//   Phase 1: Deep WFI sleep -> AON EXTI_PEND == 0x5A wake -> W1C clear 0x00 -> UART 0x01
//   Phase 2: Receive 8B + 2B CLMUL CRC-16 (10B) w/ BCLK clock-stretching, verify CRC-16,
//            send 8B inverted echo + 2B CLMUL CRC-16 (10B) -> UART 0x02
//   Phase 3: bioMask = 0x04, QWAIT_UIO_LOW rejects uio[0], wakes on uio[2],
//            verifies EXTI_PEND == 0x04 & W1C clears -> UART 0x03
//   Phase 4: Simultaneous collision (A pulls bit 0, B pulls bit 1 -> bus 0xFC),
//            B backs off -> receives A's [C0 DE]+CRC16 (4B) -> retries [B0 07]+CRC16 (4B)
//            -> UART 0x04
//   Phase 5: Fast multi-byte burst API (biobus8_rx_burst / biobus8_tx_burst):
//            8B payload + 2B CLMUL CRC-16 (10B) XOR 0xA5 echo -> UART 0x05, return 0 (UART 0xAA)!
// =============================================================================
#include "biobus8_common.h"

int main(void) {
  uint8_t  buf[8];
  uint8_t  exti_after = 0xFFu;
  uint32_t elapsed = 0u;

  if (biobus8_init() != 0) return 1;

  // ===========================================================================
  // Phase 1: Deep WFI Sleep -> AON EXTI_PEND[7:0] == 0x5A Wake & W1C Clear
  // ===========================================================================
  int exti1 = biobus8_sleep_wfi_exti(BIOBUS8_BAR_B, BIOBUS8_BAR_A, &exti_after);
  if (exti1 != (int)BIOBUS8_WAKE_PAT || exti_after != 0x00u) return 1;
  biobus8_barrier(BIOBUS8_BAR_B, BIOBUS8_BAR_A);
  uart_tx_byte(0x01u);

  // ===========================================================================
  // Phase 2: Bidirectional CLMUL CRC-16 Packet Transfer w/ BCLK Clock-Stretching
  // ===========================================================================
  if (biobus8_recv_frame_crc(BIOBUS8_BAR_B, BIOBUS8_BAR_A, buf, 8u, 1u) != 0) return 2;
  for (uint32_t i = 0u; i < 8u; i++) {
    buf[i] = (uint8_t)(buf[i] ^ 0xFFu);
  }
  if (biobus8_send_frame_crc(BIOBUS8_BAR_B, BIOBUS8_BAR_A, buf, 8u, 1u) != 0) return 2;
  uart_tx_byte(0x02u);

  // ===========================================================================
  // Phase 3: QWAIT_UIO_LOW Masked-Bit Reject (uio[0]) + Unmasked Wake (uio[2])
  // ===========================================================================
  int exti3 = biobus8_wait_uio_low_masked(
      BIOBUS8_BAR_B, BIOBUS8_BAR_A, 0x04u, &elapsed, &exti_after);
  if (elapsed < 120u || exti3 != 0x04 || exti_after != 0x00u) return 3;
  biobus8_barrier(BIOBUS8_BAR_B, BIOBUS8_BAR_A);
  uart_tx_byte(0x03u);

  // ===========================================================================
  // Phase 4: Simultaneous Bus Collision (0xFC) + Backoff + Retry CRC-16 Recovery
  // ===========================================================================
  int arb = biobus8_arbitrate_collision(BIOBUS8_BAR_B, BIOBUS8_BAR_A, BIOBUS8_ARB_B, BIOBUS8_ARB_A);
  if (arb != 0) return 4;            // Chip B (bit 1) MUST observe 0xFC and BACK OFF!

  // Receive Chip A's winning frame [C0 DE] + 2B CLMUL CRC-16 (4B)
  if (biobus8_recv_frame_crc(BIOBUS8_BAR_B, BIOBUS8_BAR_A, buf, 2u, 1u) != 0) return 4;
  if (buf[0] != 0xC0u || buf[1] != 0xDEu) return 4;

  // Retry and deliver Chip B's frame [B0 07] + 2B CLMUL CRC-16 (4B)
  buf[0] = 0xB0u;
  buf[1] = 0x07u;
  if (biobus8_send_frame_crc(BIOBUS8_BAR_B, BIOBUS8_BAR_A, buf, 2u, 1u) != 0) return 4;

  uart_tx_byte(0x04u);

  // ===========================================================================
  // Phase 5: Fast Multi-Byte Burst API (biobus8_rx_burst / biobus8_tx_burst)
  //          Receive 8B + 2B CLMUL CRC-16 (10B), XOR 0xA5, reply 10B burst!
  // ===========================================================================
  uint8_t b_buf[10];
  biobus8_rx_burst(BIOBUS8_BAR_B, BIOBUS8_BAR_A, b_buf, 10u);
  uint16_t rx_crc = (uint16_t)b_buf[8] | ((uint16_t)b_buf[9] << 8);
  if (biobus8_crc16(b_buf, 8u) != rx_crc) return 5;
  for (uint32_t i = 0u; i < 8u; i++) {
    b_buf[i] = (uint8_t)(b_buf[i] ^ 0xA5u);
  }
  uint16_t tx_crc = biobus8_crc16(b_buf, 8u);
  b_buf[8] = (uint8_t)(tx_crc & 0xFFu);
  b_buf[9] = (uint8_t)(tx_crc >> 8);
  biobus8_tx_burst(BIOBUS8_BAR_B, BIOBUS8_BAR_A, b_buf, 10u);

  uart_tx_byte(0x05u);
  return 0;
}
