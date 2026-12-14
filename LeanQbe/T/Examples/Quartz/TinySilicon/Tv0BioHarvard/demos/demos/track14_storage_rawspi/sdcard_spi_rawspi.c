// Track 14 Deliverable 1: High-Speed SDHC SPI Reader via Pass-5D RAW_SPI
// Showcases Pass-5D A1 + A2 + F on locked TV0Bio-Harvard ASIC (48.0 MHz, bootPort=2'b00):
//   - A1 (QSPI_RAW_CS_HOLD): CS2# (uio[7]) held continuously LOW across 525-byte CMD17!
//   - A2 (sb/sh/sw RAW_SPI): 8-bit cmd/poll, 32-bit LE arg/R7/R3/512B sector, 16-bit CRC-16!
//   - F  (QSPI_RX_LATE):     Mode 0 @ slowDiv=0 (24.0 MHz SCK) clearing 15 ns TT-mux RT + SD t_V!
//   - Zero 512B buffer (<= 64 B static D-TCM): streams 128 x 32-bit words on-the-fly through
//     hardware Zbkc CLMUL SD CRC-16-CCITT (MU32=0x11303471, P=0x1021) + live FAT32 BPB parser!
//
// Pinout (bootPort = 2'b00, Stock TT QSPI PMOD):
//   uio[0]   = CS0# (Quad Flash 0xEB)
//   uio[1]   = MOSI / SD0
//   uio[2]   = MISO / SD1
//   uio[3]   = SCK  (24.0 MHz during RAW_SPI!)
//   uio[4:5] = SD2, SD3 (Quad Flash)
//   uio[7]   = CS2# (External SDHC Card Model via QSPI_RAW_CS2)
//   uo_out[4]= HW UART TX (uoFunc=1, 8N1 baudDiv=8 -> telemetry frame + 0xAA PASS)

#include "tv0bio.h"

#define QSPI_SD_IDLE_CFG (QSPI_QUAD_EN | QSPI_PREF_DIS | QSPI_RX_LATE)
#define QSPI_SD_HOLD_CFG \
  (QSPI_QUAD_EN | QSPI_RAW_EN | QSPI_RAW_CS2 | QSPI_PREF_DIS | QSPI_RX_LATE | QSPI_RAW_CS_HOLD)

// Compact 44-byte static D-TCM capture (ZERO 512-byte sector buffer!).
// Stores ONLY the 9 FAT32 BPB words captured on-the-fly during the 128-word stream:
//   w[0..3] -> sector words 0..3   (OEM "TV0BIO5D" @ 3..10, BytesPerSec=512 @ 11..12)
//   w[4..7] -> sector words 17..20 (VolLabel "TV0HARVARD " @ 71..81)
//   w[8]    -> sector word  127    (FAT32 boot signature 0xAA55 @ 510..511)
typedef struct {
  uint32_t w[9];
  uint16_t clmul_crc16;
  uint16_t wire_crc16;
  uint8_t  r1;
  uint8_t  token;
} SdSectorInfo;

static SdSectorInfo g_sec;

extern char _dtcm_used[];

// Single 128B-aligned .text.hot line (<= 128 B): sends any 6-byte SD command (CMD0/8/55/41/58)
// with CS2# held LOW continuously across sb(cmd) + sw(rev8(arg)) + sb(crc) + R1 poll + optional
// 32-bit R7/R3 payload, then releases CS2# cleanly before returning.
__attribute__((noinline, aligned(128), section(".text.hot")))
static uint8_t sd_cmd_txn(uint8_t cmd, uint32_t arg, uint8_t crc, uint32_t *resp32) {
  QSPI_CACHE_CFG = QSPI_SD_HOLD_CFG;
  (void)raw_spi_xfer8(cmd);
  (void)raw_spi_xfer32(rv_rev8(arg));
  (void)raw_spi_xfer8(crc);

  uint8_t r1 = 0xFFu;
  for (uint32_t tries = 0u; tries < 16u; tries++) {
    r1 = raw_spi_xfer8(0xFFu);
    if ((r1 & 0x80u) == 0u) break;
  }
  if (resp32) {
    *resp32 = rv_rev8(raw_spi_xfer32(0xFFFFFFFFu));
  }
  raw_spi_cs_release(QSPI_SD_IDLE_CFG);
  return r1;
}

// Self-warming .text.hot CMD17 Sector #0 streaming reader (<= 384 B, 0 Flash refills during CS2#!):
//   Pass 0 (pass == 0): dry-run warming every cache line of this function without touching CS2#.
//   Pass 1 (pass == 1): unbroken CS2# hold across CMD17(6B) -> R1 -> 0xFE -> 128 x 32-bit RAW_SPI32
//                       with on-the-fly Zbkc CLMUL SD CRC-16-CCITT (MU32=0x11303471, P=0x1021)
//                       & live FAT32 BPB extraction -> 1 x 16-bit RAW_SPI16 CRC-16 -> release CS2#!
__attribute__((noinline, aligned(128), section(".text.hot")))
static void sd_cmd17_stream_sector0(SdSectorInfo *info) {
  const uint32_t mu32 = 0x11303471u;
  const uint32_t poly = 0x1021u;

  for (uint32_t pass = 0u; pass < 2u; pass++) {
    __asm__ volatile("" : "+r"(pass)); // prevent loop peeling so Pass 0 warms Pass 1 lines!
    uint32_t crc = 0u;
    uint8_t r1 = 0xFFu;
    uint8_t tok = 0xFFu;

    if (pass) {
      QSPI_CACHE_CFG = QSPI_SD_HOLD_CFG;
      (void)raw_spi_xfer8(0x51u);        // CMD17 (sb)
      (void)raw_spi_xfer32(0x00000000u); // Sector #0 LBA (sw)
      (void)raw_spi_xfer8(0xFFu);        // Dummy CRC7 (sb)
      for (uint32_t t = 0u; t < 16u; t++) {
        r1 = raw_spi_xfer8(0xFFu);       // Poll R1 (sb)
        if ((r1 & 0x80u) == 0u) break;
      }
      for (uint32_t t = 0u; t < 32u; t++) {
        tok = raw_spi_xfer8(0xFFu);      // Poll 0xFE data start token (sb)
        if (tok != 0xFFu) break;
      }
    }

    for (uint32_t i = 0u; i < 128u; i++) {
      uint32_t w = pass ? raw_spi_xfer32(0xFFFFFFFFu) : 0u; // 128 x 32-bit burst (sw)!
      uint32_t m = rv_rev8(w);                              // MSB-first wire order (Zbb rev8)
      uint32_t a = (crc << 16) ^ m;
      uint32_t q = rv_clmulh(a, mu32) ^ a;                  // GF(2) Barrett quotient (Zbkc)
      crc = rv_clmul(q, poly) & 0xFFFFu;                    // Exact SD CRC-16-CCITT (Zbkc)

      if (i < 4u) {
        info->w[i] = w;
      } else if ((i - 17u) < 4u) {
        info->w[i - 13u] = w;
      } else if (i == 127u) {
        info->w[8] = w;
      }
    }

    if (pass) {
      uint16_t rx_crc_le = raw_spi_xfer16(0xFFFFu);         // 2-byte big-endian CRC-16 (sh)!
      raw_spi_cs_release(QSPI_SD_IDLE_CFG);
      info->r1 = r1;
      info->token = tok;
      info->clmul_crc16 = (uint16_t)crc;
      info->wire_crc16 = (uint16_t)(((rx_crc_le & 0xFFu) << 8) | (rx_crc_le >> 8));
    }
  }
}

int main(void) {
  // Confirm Stock TT QSPI PMOD bootPort == 2'b00
  if (tv_boot_port() != 0u) return 1;

  // Pause speculative next-line I-Cache prefetcher so Flash CS0# never collides with RAW_SPI!
  uint32_t qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();

  // 1. CMD0 (GO_IDLE_STATE): 0x40 00 00 00 00 95 -> R1 = 0x01 (Idle)
  uint8_t r1 = sd_cmd_txn(0x40u, 0x00000000u, 0x95u, (uint32_t *)0);
  if (r1 != 0x01u) return 2;
  delay_cycles(4u);

  // 2. CMD8 (SEND_IF_COND): 0x48 00 00 01 AA 87 -> R7 = 0x01 + 0x000001AA
  uint32_t r7 = 0u;
  r1 = sd_cmd_txn(0x48u, 0x000001AAu, 0x87u, &r7);
  if (r1 != 0x01u || r7 != 0x000001AAu) return 3;
  delay_cycles(4u);

  // 3. CMD55 + ACMD41 (HCS=1, 0x40000000) poll loop -> R1 = 0x00 (Ready!)
  uint8_t ready_r1 = 0xFFu;
  for (uint32_t tries = 0u; tries < 8u; tries++) {
    r1 = sd_cmd_txn(0x77u, 0x00000000u, 0x65u, (uint32_t *)0);
    if (r1 > 0x01u) return 4;
    delay_cycles(4u);
    ready_r1 = sd_cmd_txn(0x69u, 0x40000000u, 0x77u, (uint32_t *)0);
    delay_cycles(4u);
    if (ready_r1 == 0x00u) break;
    if (ready_r1 != 0x01u) return 5;
  }
  if (ready_r1 != 0x00u) return 6;

  // 4. CMD58 (READ_OCR) -> R3 = 0x00 + 0xC0FF8000 (CCS=1 SDHC confirmed!)
  uint32_t ocr = 0u;
  r1 = sd_cmd_txn(0x7Au, 0x00000000u, 0xFDu, &ocr);
  if (r1 != 0x00u || ocr != 0xC0FF8000u) return 7;
  delay_cycles(4u);

  // 5. CMD17 (READ_SINGLE_BLOCK Sector #0): unbroken CS2# hold + 128x sw + sh CRC-16 + CLMUL!
  sd_cmd17_stream_sector0(&g_sec);

  roi_stop();

  // Restore QSPI prefetcher cleanly
  qspi_exit_realtime(qsaved);

  // Verify CMD17 R1, 0xFE Data Token, and bit-exact Zbkc CLMUL SD CRC-16-CCITT!
  if (g_sec.r1 != 0x00u || g_sec.token != 0xFEu) return 8;
  if (g_sec.clmul_crc16 != g_sec.wire_crc16) return 9;

  // Verify live-parsed FAT32 BPB fields (OEM="TV0BIO5D", BytesPerSec=512, VolLabel="TV0HARVARD ", 0xAA55)
  uint32_t w0 = g_sec.w[0], w1 = g_sec.w[1], w2 = g_sec.w[2], w3 = g_sec.w[3];
  uint8_t oem[8];
  oem[0] = (uint8_t)(w0 >> 24);
  oem[1] = (uint8_t)(w1 >> 0);
  oem[2] = (uint8_t)(w1 >> 8);
  oem[3] = (uint8_t)(w1 >> 16);
  oem[4] = (uint8_t)(w1 >> 24);
  oem[5] = (uint8_t)(w2 >> 0);
  oem[6] = (uint8_t)(w2 >> 8);
  oem[7] = (uint8_t)(w2 >> 16);
  if (oem[0] != 'T' || oem[1] != 'V' || oem[2] != '0' || oem[3] != 'B' ||
      oem[4] != 'I' || oem[5] != 'O' || oem[6] != '5' || oem[7] != 'D') {
    return 10;
  }

  uint16_t bytes_per_sec = (uint16_t)(((w2 >> 24) & 0xFFu) | ((w3 & 0xFFu) << 8));
  if (bytes_per_sec != 512u) return 11;

  // VolLabel "TV0HARVARD " @ bytes 71..81: w[4]=word17, w[5]=word18, w[6]=word19, w[7]=word20
  if (((g_sec.w[4] >> 24) & 0xFFu) != (uint32_t)'T') return 12;
  if (g_sec.w[5] != 0x41483056u || g_sec.w[6] != 0x52415652u) return 13;
  if ((g_sec.w[7] & 0xFFFFu) != 0x2044u) return 14;

  // Boot sector signature 0xAA55 @ bytes 510..511 (w[8] = word 127)
  uint16_t fat32_sig = (uint16_t)(g_sec.w[8] >> 16);
  if (fat32_sig != 0xAA55u) return 15;

  // Emit framed UART telemetry packet so blackbox TB cross-checks firmware's own CLMUL CRC-16,
  // FAT32 signature, OEM string, and linker _dtcm_used before crt0 emits 0xAA!
  //   [0x5A, dtcm_b, crc_hi, crc_lo, sig_hi, sig_lo, oem[0..7]] (14 bytes)
  uint8_t dtcm_b = (uint8_t)(uintptr_t)_dtcm_used;
  uart_tx_byte(0x5Au);
  uart_tx_byte(dtcm_b);
  uart_tx_byte((uint8_t)(g_sec.clmul_crc16 >> 8));
  uart_tx_byte((uint8_t)(g_sec.clmul_crc16 & 0xFFu));
  uart_tx_byte((uint8_t)(fat32_sig >> 8));
  uart_tx_byte((uint8_t)(fat32_sig & 0xFFu));
  for (uint32_t k = 0u; k < 8u; k++) {
    uart_tx_byte(oem[k]);
  }
  uart_tx_flush();
  return 0;
}
