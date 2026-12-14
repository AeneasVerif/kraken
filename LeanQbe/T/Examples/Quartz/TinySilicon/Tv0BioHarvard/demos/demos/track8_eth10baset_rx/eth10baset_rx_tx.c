// =============================================================================
// Track 8: Full 10.000 Mbps 10BASE-T Ethernet RX + TX ARP Responder
// Target: TV0Bio-Harvard (Locked 1,259-FF Pass-5BC, bootPort=00, ZERO RTL edits)
//
// Operating Point & Silicon Signoff Compatibility:
//   - Clock: 80.0 MHz (12.500 ns/cycle, exact 4.000 cyc/half-bit = 50.000 ns,
//     8.000 cyc/bit = 10.000 Mbps!)
//   - Built with `-DTV0BIO_SLOW_SPI` (slowDiv=1 -> /4 = 20 MHz QSPI SCK + rxLate=1).
//   - Pinout (bootPort=00 Stock TT QSPI PMOD on uio[7:0]):
//       ui_in[0]  = RD+ (incoming 10.000 Mbps IEEE 802.3 Manchester stream)
//       uo_out[0] = TD+ (outgoing 10.000 Mbps differential Manchester TX)
//       uo_out[1] = TD- (outgoing 10.000 Mbps differential Manchester TX)
//       uo_out[4] = HW UART TX (uoFunc=1, baudDiv=8: 0x51/0x52 ready + 0xAA PASS)
//
// I-Cache Residency Architecture (STRICT <= 512 B .text.hot = <= 4 I$ Lines!):
//   - `eth_rx_capture_raw` (88 B, 128B-aligned -> 1 single I-Cache line!):
//       Locks to RD+ rising edge via hardware `QWAIT_UI_RISE` (waking dead-center
//       at +2 cyc into the 4-cyc half-bit), then samples infinite half-bits at
//       EXACT 4.000 cycles/half-bit (20.000 Msps) using `andi t0/t1, x21, 1`,
//       `Zba sh1add`, 1-cycle zero-stall `c.sw` to D-TCM across word boundaries,
//       and equalized `c.beqz` (3 cyc) / `c.j` (1+2=3 cyc) loop control!
//       ZERO skipped half-bits, ZERO Flash CS0# refills (`rx_cs0 == 0`)!
//   - `eth_tx_frame_raw` (208 B, 128B-aligned -> 2 I-Cache lines!):
//       Compact 2-pass self-warming 10.000 Mbps differential Manchester TX engine
//       reusing Track 4's `Zbkb ZIP(PACK(~h, h))` + 3-cycle 1P D-TCM `lhu` inside
//       Bit 11 Half-bit B, with equalized `c.beqz`/`c.j` inner (Bits 0..10) and
//       outer loops guaranteeing 50.000 +/- 0.000 ns across ALL 1,152 half-bits
//       for ANY payload/FCS bit 575 (both '0' and '1') and ZERO Flash CS0# refills!
//
// Protocol Flow (RFC 826 ARP over IEEE 802.3 10BASE-T):
//   1. Frame 1 (corrupted IEEE 802.3 CRC-32 FCS): capture -> SFD lock -> Zbkb UNZIP
//      Manchester decode (0 errors) -> Zbkc CLMUL CRC-32 residue check FAILS ->
//      silently dropped (zero TX activity on TD+/TD-)!
//   2. Frame 2 (valid 64B ARP Request "Who has 10.27.0.1? Tell 10.27.0.99"):
//      capture -> SFD lock -> Zbkb UNZIP decode (0 errors) -> Zbkc CLMUL CRC-32
//      residue == 0x2144DF1C -> validate ARP Request -> dynamically build 72B
//      on-wire ARP Reply with live Zbkc CLMUL CRC-32 FCS -> TX at exact 50.000 ns!
// =============================================================================
#include "tv0bio.h"

// Static D-TCM footprint: 152 + 64 + 76 = 292 B (<= 512 B; 220 B stack headroom; ZERO PSRAM!)
// g_rx_raw[0] = dummy pipelined store slot; g_rx_raw[1..37] = 37 words = 1,184 half-bits (74 B)
static uint32_t g_rx_raw[38];
static uint8_t  g_rx_frame[64] __attribute__((aligned(4)));
// 72 B on-wire ARP Reply (36 halfwords) + 2 B speculative prefetch pad + 2 B align
static uint16_t g_tx_hw[38];

#define RX_WORDS 37u  // 37 * 32 = 1,184 half-bits = 74 bytes (covers 72B frame + TP_IDL!)

// =============================================================================
// 1. Real-Time 20.000 Msps (EXACT 4.000 cyc/half-bit @ 80.0 MHz) 10BASE-T RX
//    - 88 bytes total -> fits inside ONE SINGLE 128B I-Cache line!
//    - Uses ONLY caller-saved RV32E regs (a0..a4, t0, t1): ZERO stack!
//    - Stores dummy word to dst[0] and exact consecutive 32-half-bit MSB-first
//      words into dst[1 .. nwords].
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void eth_rx_capture_raw(uint32_t *dst __attribute__((unused)),
                               uint32_t nwords __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.li   t0, 11\n"           // +0x00 (2B): QWAIT_UI_RISE (0xB)
    "c.li   a2, 0\n"            // +0x02 (2B): init shift accumulator
    ".option norvc\n"
    ".word  0x00028A33\n"       // +0x04 (4B): add x20, t0(5), x0 -> QWAIT_UI_RISE!
    // Wakes on uiSync2[0] rising edge (T+2); FETCH(T+2)->SRAM_W(T+3)->EXEC(T+4)
    // lands DEAD-CENTER (+2 cyc into the 4-cyc half-bit) on first sample!

    "1:\n"                      // .Lword_loop: Pair #0 (hb 0, 1) + 1-cyc store Word w-1!
    ".word  0x001AF293\n"       // +0x08 (4B) [cyc 0]: andi t0(5), x21(21), 1  [SAMPLE hb 0]
    "sh1add a3, a2, t1\n"       // +0x0C (4B) [cyc 1]: a3 = (a2 << 1) | prev_hb31
    ".option rvc\n"
    "c.sw   a3, 0(a0)\n"        // +0x10 (2B) [cyc 2]: 1-cyc zero-stall D-TCM store!
    "c.addi a0, 4\n"            // +0x12 (2B) [cyc 3]: dst += 4 (fbuf.hi16 -> 0 stall!)
    ".option norvc\n"
    ".word  0x001AF313\n"       // +0x14 (4B) [cyc 4]: andi t1(6), x21(21), 1  [SAMPLE hb 1]
    ".option rvc\n"
    "c.mv   a2, t0\n"           // +0x18 (2B) [cyc 5]: a2 = hb 0
    "c.li   a4, 14\n"           // +0x1A (2B) [cyc 6]: 14 inner pairs = 28 hb (hb 2..29)
    ".option norvc\n"
    "nop\n"                     // +0x1C (4B) [cyc 7]: exact 4 cyc to Pair #1!

    "2:\n"                      // .Lpair_loop: Pairs #1..#14 (hb 2..29, exact 4+4 cyc!)
    ".word  0x001AF293\n"       // +0x20 (4B) [cyc 0]: andi t0(5), x21(21), 1  [SAMPLE hb 2k]
    "sh1add a2, a2, t1\n"       // +0x24 (4B) [cyc 1]: absorb hb 2k-1
    "sh1add a2, a2, t0\n"       // +0x28 (4B) [cyc 2]: absorb hb 2k
    "addi   a4, a4, -1\n"       // +0x2C (4B) [cyc 3]: pair_cnt--
    ".word  0x001AF313\n"       // +0x30 (4B) [cyc 4]: andi t1(6), x21(21), 1  [SAMPLE hb 2k+1]
    ".option rvc\n"
    "c.beqz a4, 3f\n"           // +0x34 (2B) [cyc 5]: FORWARD taken=3 cyc -> 3f @ cyc 8!
    "c.j    2b\n"               // +0x36 (2B) [cyc 6]: not-taken(1)+c.j(2)=3 cyc -> 2b @ cyc 8!
    ".option norvc\n"

    "3:\n"                      // .Llast_pair: Pair #15 (hb 30, 31, exact 4+4 cyc!)
    ".word  0x001AF293\n"       // +0x38 (4B) [cyc 0]: andi t0(5), x21(21), 1  [SAMPLE hb 30]
    "sh1add a2, a2, t1\n"       // +0x3C (4B) [cyc 1]: absorb hb 29
    "sh1add a2, a2, t0\n"       // +0x40 (4B) [cyc 2]: absorb hb 30
    "addi   a1, a1, -1\n"       // +0x44 (4B) [cyc 3]: rem_words--
    ".word  0x001AF313\n"       // +0x48 (4B) [cyc 4]: andi t1(6), x21(21), 1  [SAMPLE hb 31]
    ".option rvc\n"
    "c.beqz a1, 4f\n"           // +0x4C (2B) [cyc 5]: FORWARD taken -> 4f!
    "c.j    1b\n"               // +0x4E (2B) [cyc 6]: not-taken(1)+c.j(2)=3 cyc -> 1b @ cyc 8!
    ".option norvc\n"

    "4:\n"                      // .Lrx_done: store final word N-1!
    "sh1add a3, a2, t1\n"       // +0x50 (4B): complete final 32-bit word
    ".option rvc\n"
    "c.sw   a3, 0(a0)\n"        // +0x54 (2B): store dst[nwords]
    "c.jr   ra\n"               // +0x56 (2B): return!
    ".option pop\n"
  );
}

// =============================================================================
// 2. Compact 10.000 Mbps (EXACT 50.000 +/- 0.000 ns) Differential Manchester TX
//    - 208 bytes total (128B-aligned -> 2 I-Cache lines; combined .text.hot = 336 B!)
//    - 2-pass self-warming (Pass 0 bioMask=0x00 silent -> Pass 1 bioMask=0x03 live)
//    - Equalized c.beqz / c.j loops guarantee exact 4.000 cyc (50.000 ns) on EVERY
//      half-bit 0..1151 including bit 575 (whether '0' or '1') + 275 ns TP_IDL!
// =============================================================================
#define TX_HALF_A_80M \
  ".word 0x00060AB3\n" /* add x21, a2, x0  (half-bit A: TD+, TD-) [1 cyc, 4B] */ \
  "xori a3, a2, 3\n"   /* invert [1:0]                            [1 cyc, 4B] */ \
  ".option rvc\n"      \
  "c.srli a2, 2\n"     /* shift next bit into [1:0]               [1 cyc, 2B] */ \
  "c.nop\n"            /* pad half-bit A to 4 cyc (50.000 ns)     [1 cyc, 2B] */ \
  ".option norvc\n"

__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void eth_tx_frame_raw(const uint16_t *hw __attribute__((unused)),
                             uint32_t nhw __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    // Prologue: a0 = hw, a1 = nhw (caller-saved only -> 0 stack bytes!)
    "c.mv   t0, a0\n"           // +0x00 (2B): save base ptr
    "c.mv   t1, a1\n"           // +0x02 (2B): save nhw
    "c.li   t2, 0\n"            // +0x04 (2B): Pass 0 (silent I-Cache warm-up)
    "c.li   a5, 0\n"            // +0x06 (2B): bioMask = 0x00 (silent)
    "c.li   a1, 1\n"            // +0x08 (2B): Pass 0 runs 1 halfword across BOTH cache lines
    "c.nop\n"                   // +0x0A (2B): align to 4B
    ".option norvc\n"
    ".word  0x00078CB3\n"       // +0x0C (4B): add x25, a5, x0 -> bioMask = 0x00

    "1:\n"                      // .Lstart_pass: preload hw[0] -> a2, a5 = 11
    "lhu    a4, 0(a0)\n"        // +0x10 (4B)
    "addi   a0, a0, 2\n"        // +0x14 (4B)
    "xori   a5, a4, -1\n"       // +0x18 (4B)
    "pack   a5, a5, a4\n"       // +0x1C (4B): Zbkb pack(~h0, h0)
    "zip    a2, a5\n"           // +0x20 (4B): Zbkb zip -> 16 differential Manchester pairs!
    ".option rvc\n"
    "c.li   a5, 11\n"           // +0x24 (2B): 11 bits (Bits 0..10)
    "c.nop\n"                   // +0x26 (2B): align 2: to 4B
    ".option norvc\n"

    "2:\n"                      // .Lbit_loop: Bits 0..10 (exact 4+4 cyc = 50.000 ns!)
    ".word  0x00060AB3\n"       // +0x28 (4B) [cyc 0]: Half-bit A
    "xori   a3, a2, 3\n"        // +0x2C (4B) [cyc 1]
    ".option rvc\n"
    "c.srli a2, 2\n"            // +0x30 (2B) [cyc 2]
    "c.addi a5, -1\n"           // +0x32 (2B) [cyc 3]: bit_cnt--
    ".option norvc\n"
    ".word  0x00068AB3\n"       // +0x34 (4B) [cyc 4]: Half-bit B
    ".option rvc\n"
    "c.beqz a5, 3f\n"           // +0x38 (2B) [cyc 5]: FORWARD taken=3 cyc -> 3f @ cyc 8!
    "c.j    2b\n"               // +0x3A (2B) [cyc 6]: not-taken(1)+c.j(2)=3 cyc -> 2b @ cyc 8!
    ".option norvc\n"

    "3:\n"                      // Bit 11: 3-cyc 1P D-TCM `lhu` fits EXACTLY in Half-bit B!
    TX_HALF_A_80M
    ".word  0x00068AB3\n"       // Bit 11 Half-bit B [1 cyc]
    "lhu    a4, 0(a0)\n"        // 1P D-TCM load     [3 cyc] -> 1 + 3 = 4 cyc EXACT!

    // Bit 12: ~next_h and ptr += 2
    TX_HALF_A_80M
    ".word  0x00068AB3\n"       // Bit 12 Half-bit B [1 cyc]
    "xori   a5, a4, -1\n"       // ~next_h           [1 cyc]
    ".option rvc\n"
    "c.addi a0, 2\n"            // ptr += 2          [1 cyc, 2B]
    "c.nop\n"                   // pad to 4 cyc      [1 cyc, 2B]
    ".option norvc\n"

    // Bit 13: Zbkb pack(~next_h, next_h)
    TX_HALF_A_80M
    ".word  0x00068AB3\n"       // Bit 13 Half-bit B [1 cyc]
    "pack   a5, a5, a4\n"       // Zbkb pack         [1 cyc]
    ".option rvc\n"
    "c.nop; c.nop\n"            // pad to 4 cyc      [2 cyc, 4B]
    ".option norvc\n"

    // Bit 14: Zbkb zip -> next_m + reload bit_cnt = 11!
    TX_HALF_A_80M
    ".word  0x00068AB3\n"       // Bit 14 Half-bit B [1 cyc]
    "zip    a4, a5\n"           // Zbkb zip          [1 cyc]
    ".option rvc\n"
    "c.li   a5, 11\n"           // reload bit_cnt=11 [1 cyc, 2B]
    "c.nop\n"                   // pad to 4 cyc      [1 cyc, 2B]
    ".option norvc\n"

    // Bit 15: load next_m -> a2, rem_hw--, equalized 4-cyc loop OR TP_IDL!
    ".word  0x00060AB3\n"       // Bit 15 Half-bit A [cyc 0]
    "xori   a3, a2, 3\n"        //                   [cyc 1]
    ".option rvc\n"
    "c.mv   a2, a4\n"           // a2 = next_m       [cyc 2]
    "c.addi a1, -1\n"           // rem_hw--          [cyc 3]
    ".option norvc\n"
    ".word  0x00068AB3\n"       // Bit 15 Half-bit B [cyc 4]
    ".option rvc\n"
    "c.beqz a1, 4f\n"           // FORWARD taken=3 cyc -> 4f (TP_IDL) @ cyc 8 EXACT!
    "c.j    2b\n"               // not-taken(1)+c.j(2)=3 cyc -> 2b @ cyc 8 EXACT!
    ".option norvc\n"

    "4:\n"                      // .Ltp_idl: Pass 1 has t2==1 -> 2'b01 (+V TP_IDL)!
    ".word  0x00038AB3\n"       // add x21, t2(7), x0 -> start TP_IDL! [cyc 0]
    ".option rvc\n"
    "c.li   a4, 6\n"            // hold 2'b01 for 22 cyc = 275.000 ns (IEEE 802.3: 250..300 ns!)
    "5:\n"
    "c.addi a4, -1\n"
    "c.bnez a4, 5b\n"
    "c.li   a5, 3\n"            // preload bioMask=0x03 (keeps 4B alignment!)
    ".option norvc\n"
    ".word  0x00000AB3\n"       // add x21, x0, x0 -> return to 2'b00 idle!
    "bnez   t2, 6f\n"           // Pass 1 complete -> return!
    ".option rvc\n"
    "c.li   t2, 1\n"            // mark Pass 1 (also = 2'b01 TP_IDL value!)
    "c.nop\n"                   // align to 4B
    ".option norvc\n"
    ".word  0x00078CB3\n"       // add x25, a5, x0 -> bioMask=0x03 (live TD+/TD-!)
    ".option rvc\n"
    "c.mv   a0, t0\n"           // restore base ptr
    "c.mv   a1, t1\n"           // restore nhw
    "c.j    1b\n"               // jump to .Lstart_pass with ALL 2 I$ lines warm!
    "6:\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// =============================================================================
// Cold Helpers: SFD Framing + Zbkb UNZIP Manchester Decode + ARP Reply Builder
// =============================================================================
static inline uint32_t rx_window_lsb(const uint32_t *raw, uint32_t bit_pos) {
  uint32_t w = bit_pos >> 5;
  uint32_t r = bit_pos & 31u;
  uint32_t v = (r == 0u) ? raw[w] : ((raw[w] << r) | (raw[w + 1u] >> (32u - r)));
  // Convert MSB-first captured word to LSB-first time order in 2 cycles (Zbb+Zbkb!)
  return rv_brev8(rv_rev8(v));
}

// Scans captured 1,184-half-bit buffer for exact 64-half-bit Preamble+SFD (55 55 55 D5),
// then decodes 64-byte Ethernet II frame using 1-cycle Zbkb UNZIP (manchester_decode16).
// Returns 0 on SFD lock, -1 if SFD not found; writes Manchester violation count to *manch_errs.
static int decode_rx_eth64(const uint32_t *raw, uint8_t *out64, uint32_t *manch_errs) {
  uint32_t pat_pre  = manchester_encode16(0x5555u);
  uint32_t pat_sfd  = manchester_encode16(0xD555u); // 0x55 followed by 0xD5 (LSB-first!)
  uint32_t sfd_end  = 0u;
  int found = 0;

  for (uint32_t pos = 32u; pos <= 128u; pos++) {
    if (rx_window_lsb(raw, pos) == pat_sfd &&
        rx_window_lsb(raw, pos - 32u) == pat_pre) {
      sfd_end = pos + 32u;
      found = 1;
      break;
    }
  }
  if (!found) return -1;

  uint32_t errs = 0u;
  for (uint32_t k = 0u; k < 32u; k++) {
    uint32_t m = rx_window_lsb(raw, sfd_end + (k << 5));
    uint16_t hw = 0u;
    if (manchester_decode16(m, &hw) != 0) errs++;
    out64[2u * k]      = (uint8_t)(hw & 0xFFu);
    out64[2u * k + 1u] = (uint8_t)(hw >> 8);
  }
  *manch_errs = errs;
  return 0;
}

// Validate RFC 826 ARP Request targeting TV0Bio IP (10.27.0.1)
static int is_valid_arp_request_for_us(const uint8_t *f) {
  // EtherType == 0x0806 (ARP)
  if (f[12] != 0x08u || f[13] != 0x06u) return 0;
  // HTYPE=0x0001 (Ethernet), PTYPE=0x0800 (IPv4), HLEN=6, PLEN=4, OPER=0x0001 (Request)
  if (f[14] != 0x00u || f[15] != 0x01u) return 0;
  if (f[16] != 0x08u || f[17] != 0x00u) return 0;
  if (f[18] != 0x06u || f[19] != 0x04u) return 0;
  if (f[20] != 0x00u || f[21] != 0x01u) return 0;
  // TPA == 10.27.0.1
  if (f[38] != 10u || f[39] != 27u || f[40] != 0u || f[41] != 1u) return 0;
  return 1;
}

// Dynamically build 72-byte on-wire RFC 826 ARP Reply from parsed ARP Request
static void build_arp_reply(uint8_t *wire, const uint8_t *req) {
  static const uint8_t our_mac[6] = {0x02u, 0x54u, 0x56u, 0x30u, 0x42u, 0x00u};
  static const uint8_t our_ip[4]  = {10u, 27u, 0u, 1u};

  // 1. IEEE 802.3 Preamble (7x 0x55) + SFD (0xD5)
  for (uint32_t i = 0u; i < 7u; i++) wire[i] = 0x55u;
  wire[7] = 0xD5u;

  uint8_t *f = &wire[8];
  tv_memset(f, 0u, 64u);

  // 2. Ethernet II Header: Dst = req.SHA, Src = TV0Bio MAC, EtherType = 0x0806
  tv_memcpy(&f[0], &req[22], 6u);
  tv_memcpy(&f[6], our_mac, 6u);
  f[12] = 0x08u;
  f[13] = 0x06u;

  // 3. RFC 826 ARP Reply: HTYPE=1, PTYPE=0x0800, HLEN=6, PLEN=4, OPER=2 (Reply)
  f[15] = 0x01u;
  f[16] = 0x08u;
  f[18] = 0x06u;
  f[19] = 0x04u;
  f[21] = 0x02u;
  // SHA = our_mac, SPA = our_ip, THA = req.SHA, TPA = req.SPA
  tv_memcpy(&f[22], our_mac, 6u);
  tv_memcpy(&f[28], our_ip, 4u);
  tv_memcpy(&f[32], &req[22], 6u);
  tv_memcpy(&f[38], &req[28], 4u);

  // 4. Live IEEE 802.3 CRC-32 FCS via Zbkc CLMUL/CLMULH (60B -> little-endian FCS)
  uint32_t fcs = tv_crc32_clmul(f, 60u);
  f[60] = (uint8_t)(fcs & 0xFFu);
  f[61] = (uint8_t)((fcs >> 8) & 0xFFu);
  f[62] = (uint8_t)((fcs >> 16) & 0xFFu);
  f[63] = (uint8_t)((fcs >> 24) & 0xFFu);

  // Speculative prefetch pad halfword
  wire[72] = 0u;
  wire[73] = 0u;
}

static void capture_frame_realtime(uint8_t ready_byte) {
  // Notify host TB over HW UART TX, then disable I$ prefetcher, arm RD+ edge wake,
  // and enter single-cache-line 20.000 Msps RX engine!
  uart_tx_byte(ready_byte);
  uart_tx_flush();
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  wfe_arm_pin_wait(0x01u);
  eth_rx_capture_raw(g_rx_raw, RX_WORDS);
  qspi_exit_realtime(qsaved);
}

int main(void) {
  // Keep TD+/TD- cleanly at differential idle 2'b00
  bio_set_mask(0x03u);
  bio_write(0x00u);

  roi_start();

  // ===========================================================================
  // Frame 1: Incoming Corrupted-FCS ARP Request -> MUST be silently dropped!
  // ===========================================================================
  capture_frame_realtime(0x51u);
  uint32_t manch_errs1 = 0u;
  if (decode_rx_eth64(&g_rx_raw[1], g_rx_frame, &manch_errs1) != 0) return 1;
  if (manch_errs1 != 0u) return 2;
  // IEEE 802.3 CRC-32 residue over full 64B (60B + 4B FCS) MUST fail (!= 0x2144DF1C)!
  if (tv_crc32_clmul(g_rx_frame, 64u) == 0x2144DF1Cu) return 3;
  // Drop Frame 1 silently: zero TD+/TD- activity!

  // ===========================================================================
  // Frame 2: Incoming Valid 64B ARP Request -> Decode, Verify CRC-32, TX Reply!
  // ===========================================================================
  capture_frame_realtime(0x52u);
  uint32_t manch_errs2 = 0u;
  if (decode_rx_eth64(&g_rx_raw[1], g_rx_frame, &manch_errs2) != 0) return 4;
  if (manch_errs2 != 0u) return 5;
  // IEEE 802.3 CRC-32 residue over full 64B MUST equal exact 0x2144DF1C!
  if (tv_crc32_clmul(g_rx_frame, 64u) != 0x2144DF1Cu) return 6;
  if (!is_valid_arp_request_for_us(g_rx_frame)) return 7;

  // Dynamically construct 72B on-wire ARP Reply + live Zbkc CLMUL CRC-32 FCS
  build_arp_reply((uint8_t *)g_tx_hw, g_rx_frame);

  // Transmit 10.000 Mbps differential Manchester ARP Reply with 0 Flash misses & 0.000 ns jitter
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  eth_tx_frame_raw(g_tx_hw, 36u);
  qspi_exit_realtime(qsaved);

  roi_stop();

  bio_write(0x00u);
  return 0;
}
