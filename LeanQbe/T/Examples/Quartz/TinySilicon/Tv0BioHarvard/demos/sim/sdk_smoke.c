// SDK self-test verifying crt0, bootPort 00/10, Zbkb ZIP/UNZIP, and Zbkc CLMUL CRC-32/16/15/5
#include "tv0bio.h"

static uint8_t buf[16];

int main(void) {
  // 1. Verify Zbkb 1-cycle Manchester encode/decode
  uint16_t val = 0xA53Cu;
  uint32_t m = manchester_encode16(val);
  uint16_t dec = 0;
  if (manchester_decode16(m, &dec) != 0 || dec != val) return 1;

  // 2. Verify Zbkc CLMUL IEEE 802.3 CRC-32("123456789") == 0xCBF43926
  static const uint8_t s9[9] = {'1','2','3','4','5','6','7','8','9'};
  tv_memcpy(buf, s9, 9);
  if (tv_crc32_clmul(buf, 9) != 0xCBF43926u) return 2;

  // 3. Verify Zbkc CLMUL USB CRC-5 (addr=0,ep=0 -> wire LSB-first 0x02; addr=5,ep=1 -> 0x0C)
  if (tv_usb_crc5_clmul(0x000u) != 0x02u) return 3;
  if (tv_usb_crc5_clmul((1u << 7) | 5u) != 0x0Cu) return 3;

  // 4. Verify Zbkc CLMUL USB CRC-16 over SETUP GET_DESCRIPTOR (80 06 00 01 00 00 40 00) -> 0x94DD
  static const uint8_t setup[8] = {0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x00};
  tv_memcpy(buf, setup, 8);
  if (tv_usb_crc16_clmul(buf, 8) != 0x94DDu) return 4;

  // 5. Verify Zbkc CLMUL CAN CRC-15 over 16 bits 0xA55A -> ref check
  uint16_t c15 = tv_can_crc15_step_clmul(0u, 0xA55Au, 16u);
  // Compute bitwise ref for 0xA55A:
  uint16_t ref15 = 0;
  for (int i = 15; i >= 0; i--) {
    uint16_t b = (0xA55Au >> i) & 1u;
    uint16_t msb = (ref15 >> 14) & 1u;
    ref15 = (uint16_t)((ref15 << 1) & 0x7FFFu);
    if (b ^ msb) ref15 ^= 0x4599u;
  }
  if (c15 != ref15) return 5;

  // Emit bootPort tag over UART before returning 0 (crt0 emits 0xAA!)
  uart_tx_byte((uint8_t)(0xB0u | tv_boot_port()));
  return 0;
}
