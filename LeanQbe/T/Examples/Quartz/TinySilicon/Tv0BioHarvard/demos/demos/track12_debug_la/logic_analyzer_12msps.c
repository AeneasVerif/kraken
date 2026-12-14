// =============================================================================
// Track 12 Deliverable 2: 12.000 Msps (4.000 cyc/sample) 8-Channel Triggered
//                         Logic Analyzer with Zbb CTZ Edge-Delta RLE Compression
// Target: TV0Bio-Harvard (Locked 1,264-FF Pass-5D) @ 48.0 MHz, bootPort=2'b10
//
// Pinout (bootPort = 2'b10 -> 1-bit SPI Flash on uo/ui, ALL 8 uio[7:0] free!):
//   - uio[7:0]:  8 parallel Logic Analyzer probe channels CH0..CH7
//                (bioInSrc=1, bioDir=0x00, uioBioEn=0xFF -> 1-cycle read in x21[7:0];
//                 Pass-5D edgeSrcUio=1 triggers QWAIT_UI_RISE directly on uio[0] / ANY
//                 of the 8 probe channels with ZERO external ui_in jumpers!)
//   - uo_out[4]: HW UART TX (uoFunc=1, baudDiv=8 = 6.000 Mbps readout + 0xAA PASS)
//
// Real-Time Engine (.text.hot = 72 B -> HALF of ONE 128B I-Cache line!):
//   - Arms on CH0 rising edge via QWAIT_UI_RISE (waking dead-center +2 cyc into
//     the 4-cycle sample slot), then samples all 8 channels every EXACT 4.000
//     cycles (83.333 ns = 12.000 Msps) for 256 samples (21.333 us window):
//       * 1-cycle `add t0/t1/t2, x21, x0` sampling ALL 8 channels simultaneously
//       * 1-cycle Zbkb `packh` + `pack` packing 4 x 8-bit samples into 32-bit word
//       * 1-cycle zero-stall word-aligned `c.sw` + `c.addi` (fbuf.hi16) to D-TCM
//       * Equalized `c.beqz` (3 cyc) / `c.j` (1+2=3 cyc) loop control
//       * ZERO Flash CS0# refills during active capture (`hot_flash_txns == 0`)!
//
// Post-Capture Compression & Streamout:
//   - Word-at-a-time XOR + Zbb CTZ (`rv_ctz`) edge-delta RLE encoder jumps
//     directly to the first changed byte lane across 4-sample words!
//   - Streams framed RLE packet:
//       [0x5A, num_pairs, val0, len0, ..., val_{N-1}, len_{N-1}, crc8_clmul]
//     where crc8_clmul is computed by hardware Zbkc CLMUL (`tv_ow_crc8_clmul`).
// =============================================================================
#include "tv0bio.h"

// Static D-TCM footprint: 260 + 132 = 392 B (<= 512 B; 120 B stack headroom; ZERO PSRAM!)
// g_raw[0] = dummy pipelined store slot; g_raw[1..64] = 64 words = 256 x 8-bit samples!
static uint32_t g_raw[65];
// g_rle[0] = num_pairs; g_rle[1 .. 2*num_pairs] = (val, run_len) pairs (max 65 pairs)
static uint8_t  g_rle[132];

#define LA_WORDS   64u
#define LA_SAMPLES 256u

// =============================================================================
// 1. Real-Time 12.000 Msps (EXACT 4.000 cyc/sample @ 48.0 MHz) 8-Ch Capture
//    - 72 bytes total -> fits inside ONE SINGLE 128B I-Cache line!
//    - Uses ONLY caller-saved RV32E regs (a0, a1, a3..a5, t0..t2): ZERO stack!
//    - Stores dummy word to dst[0] and exact consecutive little-endian 4-sample
//      words into dst[1 .. nwords] (bytes dst+4 .. dst+4+4*nwords-1).
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void la_capture_12msps(uint32_t *dst __attribute__((unused)),
                              uint32_t nwords __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.li   t0, 11\n"           // +0x00 (2B): QWAIT_UI_RISE (0xB)
    "c.nop\n"                   // +0x02 (2B): align to 4B
    ".option norvc\n"
    ".word  0x00028A33\n"       // +0x04 (4B): add x20, t0(5), x0 -> QWAIT_UI_RISE!
    // Wakes on uioSync2[0] (CH0, edgeSrcUio=1) rising edge (T+2); FETCH(T+2)->SRAM_W(T+3)->EXEC(T+4)
    // lands DEAD-CENTER (+2 cyc into the 4-cyc sample slot) on Sample 0!

    "1:\n"                      // .Lword_loop (4B-aligned @ +0x08): EXACT 16 cyc / 4 samples!
    ".word  0x000A82B3\n"       // +0x08 (4B) [cyc 0]:  add t0(5), x21(21), x0   [SAMPLE S0]
    "packh  a5, t2, t1\n"       // +0x0C (4B) [cyc 1]:  a5 = {16'b0, prev_S3, prev_S2}
    "pack   a3, a4, a5\n"       // +0x10 (4B) [cyc 2]:  a3 = {prev_S3, prev_S2, prev_S1, prev_S0}
    "nop\n"                     // +0x14 (4B) [cyc 3]:  pad to 4 cyc
    ".word  0x000A8333\n"       // +0x18 (4B) [cyc 4]:  add t1(6), x21(21), x0   [SAMPLE S1]
    ".option rvc\n"
    "c.sw   a3, 0(a0)\n"        // +0x1C (2B) [cyc 5]:  1-cyc zero-stall D-TCM store!
    "c.addi a0, 4\n"            // +0x1E (2B) [cyc 6]:  dst += 4 (fbuf.hi16 -> 0 stall!)
    ".option norvc\n"
    "packh  a4, t0, t1\n"       // +0x20 (4B) [cyc 7]:  a4 = {16'b0, S1, S0}
    ".word  0x000A83B3\n"       // +0x24 (4B) [cyc 8]:  add t2(7), x21(21), x0   [SAMPLE S2]
    "addi   a1, a1, -1\n"       // +0x28 (4B) [cyc 9]:  rem_words--
    "nop\n"                     // +0x2C (4B) [cyc 10]: pad
    "nop\n"                     // +0x30 (4B) [cyc 11]: pad
    ".word  0x000A8333\n"       // +0x34 (4B) [cyc 12]: add t1(6), x21(21), x0   [SAMPLE S3]
    ".option rvc\n"
    "c.beqz a1, 2f\n"           // +0x38 (2B) [cyc 13]: FORWARD taken=3 cyc -> 2f
    "c.j    1b\n"               // +0x3A (2B) [cyc 14]: not-taken(1)+c.j(2)=3 cyc -> 1b @ cyc 16!
    ".option norvc\n"

    "2:\n"                      // .Ldone (4B-aligned @ +0x3C): store final word 63!
    "packh  a5, t2, t1\n"       // +0x3C (4B): {16'b0, S255, S254}
    "pack   a3, a4, a5\n"       // +0x40 (4B): {S255, S254, S253, S252}
    ".option rvc\n"
    "c.sw   a3, 0(a0)\n"        // +0x44 (2B): store dst[nwords]
    "c.jr   ra\n"               // +0x46 (2B): return!
    ".option pop\n"
  );
}

// =============================================================================
// 2. Word-at-a-Time XOR + Zbb CTZ Edge-Delta RLE Encoder
//    Scans 4 samples per word; rv_ctz(diff) >> 3 jumps straight to the first
//    changed byte lane! Writes [num_pairs, val0, len0, ...] into out_rle[].
// =============================================================================
static uint32_t rle_encode_ctz(const uint32_t *words, uint8_t *out_rle) {
  const uint8_t *samples = (const uint8_t *)words;
  uint32_t pos = 0u;
  uint32_t num_pairs = 0u;

  while (pos < LA_SAMPLES) {
    uint8_t cur = samples[pos];
    // Replicate 8-bit sample across all 4 lanes in 2 Zbkb cycles!
    uint32_t p16 = rv_packh(cur, cur);
    uint32_t pat = rv_pack(p16, p16);

    uint32_t p = pos;
    while (p < LA_SAMPLES) {
      uint32_t lane = p & 3u;
      uint32_t diff = (words[p >> 2] ^ pat) >> (lane << 3);
      if (diff != 0u) {
        // Zbb CTZ finds lowest differing bit -> >> 3 gives exact matching byte count!
        p += (rv_ctz(diff) >> 3);
        break;
      }
      p += (4u - lane);
    }

    uint32_t run_len = p - pos;
    if (run_len > 255u) {
      run_len = 255u;
      p = pos + 255u;
    }
    if (num_pairs < 65u) {
      out_rle[1u + 2u * num_pairs] = cur;
      out_rle[2u + 2u * num_pairs] = (uint8_t)run_len;
      num_pairs++;
    }
    pos = p;
  }

  out_rle[0] = (uint8_t)num_pairs;
  return num_pairs;
}

int main(void) {
  // bootPort = 2'b10: uoFunc=1 (UART TX uo_out[4]), uioBioEn=0xFF (CH0..7),
  // bioInSrc=1 (uio_in), Pass-5D edgeSrcUio=1 (zero-jumper trigger on uio[7:0]!)
  IO_CFG = io_cfg_make_p5d(1u, 0xFFu, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u); // All 8 probe channels uio[7:0] high-Z inputs!
  delay_cycles(8u);   // Settle edgeSrcUio synchronizer before arming trigger!

  roi_start();

  // Disable speculative I$ prefetcher and arm uio[0] (CH0) rising-edge trigger BEFORE signaling ready!
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  wfe_arm_pin_wait(1u << 0); // uio[0] = CH0 rising edge trigger (zero ui_in jumpers!)

  // Notify TB that Logic Analyzer is armed & ready, then immediately park in 72B hot QWAIT_UI_RISE!
  uart_tx_byte(0x51u);
  uart_tx_flush();
  la_capture_12msps(g_raw, LA_WORDS);
  qspi_exit_realtime(qsaved);

  // Compress 256 x 8-bit samples via word-at-a-time XOR + Zbb CTZ RLE
  uint32_t num_pairs = rle_encode_ctz(&g_raw[1], g_rle);
  if (num_pairs == 0u || num_pairs > 65u) return 1;

  // Compute hardware Zbkc CLMUL CRC-8 over [num_pairs, val0, len0, ...]
  uint32_t body_len = 1u + 2u * num_pairs;
  uint8_t  crc8     = tv_ow_crc8_clmul(g_rle, body_len);

  // Stream framed RLE packet over 6.000 Mbps HW UART TX (uo_out[4], baudDiv=8)
  uart_tx_byte(0x5Au);
  for (uint32_t i = 0u; i < body_len; i++) {
    uart_tx_byte(g_rle[i]);
  }
  uart_tx_byte(crc8);
  uart_tx_flush();

  roi_stop();
  return 0; // crt0 emits HW UART 0xAA PASS!
}
