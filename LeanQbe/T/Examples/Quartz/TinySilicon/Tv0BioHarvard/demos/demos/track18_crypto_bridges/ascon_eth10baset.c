// =============================================================================
// Track 18 Deliverable 1: Hardware-Root-of-Trust Ascon-128a Encrypted 10BASE-T
//   Ethernet II / IPv4 / UDP / ITCH Execution Gateway (NIST SP 800-232 AEAD)
// Target: TV0Bio-Harvard (Locked 1,264-FF Pass-5D, bootPort=00, ZERO RTL edits)
//
// Operating Point & Pinout:
//   - Clock: 80.0 MHz (12.500 ns/cyc -> exact 4.000 cyc/half-bit = 50.000 ns,
//     8.000 cyc/bit = 10.000 Mbps!)
//   - Built with `-DTV0BIO_SLOW_SPI` (slowDiv=1 -> /4 = 20 MHz QSPI SCK + rxLate=1).
//   - Pinout (bootPort=00 Stock TT QSPI PMOD on uio[7:0]):
//       ui_in[0]  = RD+ (incoming 10.000 Mbps IEEE 802.3 Manchester stream)
//       uo_out[0] = TD+ (outgoing 10.000 Mbps differential Manchester TX)
//       uo_out[1] = TD- (outgoing 10.000 Mbps differential Manchester TX)
//       uo_out[4] = HW UART TX (uoFunc=1, baudDiv=8: 0x51/0x52 ready + 0xAA PASS)
//
// Cryptographic Stack (Cold Flash, ZERO PSRAM, <= 512 B D-TCM total!):
//   - Zbkc CLMUL/CLMULH 128x256 GF(2) Toeplitz Universal Hash PUF KDF deriving
//     a 128-bit device root key from a deterministic 32-byte .rodata enrollment
//     vector (100% deterministic across RTL and Slow-corner SDF GLS!).
//   - Real NIST SP 800-232 Ascon-AEAD128 (Ascon-128a: 320-bit state, 128-bit
//     key/nonce/rate, p^12 init/final, p^8 absorb/crypt) using Zbkb ZIP/UNZIP/
//     PACK bit-interleaved 32-bit half-words + 1-cycle Zbb/Zbkb RORI & ANDN!
//
// I-Cache Residency Architecture (STRICT <= 512 B .text.hot = <= 4 I$ Lines!):
//   - `eth_rx_capture_raw` (88 B, 128B-aligned -> 1 I-Cache line, rx_cs0 == 0)
//   - `eth_tx_frame_raw`  (208 B, 128B-aligned -> 2 I-Cache lines, tx_cs0 == 0,
//     50.000 +/- 0.000 ns half-bit timing across all 1,632 half-bits!)
// =============================================================================
#include "t18_crypto.h"

// 94B Ethernet II frame: 14B Eth + 20B IPv4 + 8B UDP + 48B AEAD (16B N + 16B CT + 16B Tag) + 4B FCS
// 102B on-wire frame: 8B Preamble+SFD + 94B Eth II = 51 halfwords = 1,632 half-bits
#define ETH_FRAME_BYTES 94u
#define ETH_WIRE_HW     51u
#define RX_WORDS        54u  // 54 * 32 = 1,728 half-bits (108 B -> covers 102B frame + TP_IDL!)

// Static D-TCM footprint: 220 B + 16 B = 236 B (<= 512 B; 276 B stack headroom; ZERO PSRAM!)
// In-place union: rx_raw[1..54] decodes safely into pkt.rx_frame[0..93] (read cursor
// always >= 12 + 4*k > write cursor 2*k+1!), then pkt.tx_hw[0..51] builds at +104.
typedef union {
  uint32_t rx_raw[RX_WORDS + 1u]; // [0]=dummy pipelined store, [1..54]=captured half-bits
  struct {
    uint8_t  rx_frame[ETH_FRAME_BYTES]; // [0..93]: decoded 94B Ethernet II frame
    uint8_t  pad[10];                   // [94..103]: 4B alignment gap
    uint16_t tx_hw[ETH_WIRE_HW + 1u];   // [104..207]: 51 hw on-wire TX + 1 prefetch pad hw
  } pkt;
} EthWireBuf;

_Static_assert(sizeof(EthWireBuf) == 220u, "EthWireBuf size");

static EthWireBuf g_wire;
static uint32_t   g_key[4];

// =============================================================================
// 1. Real-Time 20.000 Msps (EXACT 4.000 cyc/half-bit @ 80.0 MHz) 10BASE-T RX
//    - 88 bytes total -> fits inside ONE SINGLE 128B I-Cache line (rx_cs0 == 0)!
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
// Cold Helpers: SFD Lock, Zbkb UNZIP Decode, IPv4/UDP Checksums & Ascon Reply
// =============================================================================
static inline uint32_t rx_window_lsb(const uint32_t *raw, uint32_t bit_pos) {
  uint32_t w = bit_pos >> 5;
  uint32_t r = bit_pos & 31u;
  uint32_t v = (r == 0u) ? raw[w] : ((raw[w] << r) | (raw[w + 1u] >> (32u - r)));
  return rv_brev8(rv_rev8(v));
}

static int decode_rx_eth94(const uint32_t *raw, uint8_t *out94, uint32_t *manch_errs) {
  uint32_t pat_pre = manchester_encode16(0x5555u);
  uint32_t pat_sfd = manchester_encode16(0xD555u);
  uint32_t sfd_end = 0u;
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
  for (uint32_t k = 0u; k < (ETH_FRAME_BYTES / 2u); k++) {
    uint32_t m = rx_window_lsb(raw, sfd_end + (k << 5));
    uint16_t hw = 0u;
    if (manchester_decode16(m, &hw) != 0) errs++;
    out94[2u * k]      = (uint8_t)(hw & 0xFFu);
    out94[2u * k + 1u] = (uint8_t)(hw >> 8);
  }
  *manch_errs = errs;
  return 0;
}

static inline void put_be16(uint8_t *p, uint16_t v) {
  p[0] = (uint8_t)(v >> 8);
  p[1] = (uint8_t)(v & 0xFFu);
}

static inline uint16_t get_be16(const uint8_t *p) {
  return (uint16_t)(((uint32_t)p[0] << 8) | (uint32_t)p[1]);
}

static uint32_t csum_add_bytes(uint32_t sum, const uint8_t *p, uint32_t len) {
  for (uint32_t i = 0u; i < len; i += 2u) {
    sum += ((uint32_t)p[i] << 8) | (uint32_t)p[i + 1u];
  }
  return sum;
}

static uint16_t csum_fold(uint32_t sum) {
  while (sum >> 16) sum = (sum & 0xFFFFu) + (sum >> 16);
  return (uint16_t)(~sum & 0xFFFFu);
}

// Validate L2 Eth II (IPv4), L3 IPv4 header + checksum, L4 UDP header + checksum
static int validate_ipv4_udp_aead(const uint8_t *f) {
  if (get_be16(&f[12]) != 0x0800u) return 0; // EtherType == IPv4
  const uint8_t *ip = &f[14];
  if (ip[0] != 0x45u || ip[9] != 17u) return 0; // IPv4 IHL=5, Proto=UDP
  if (get_be16(&ip[2]) != 76u) return 0;        // 20 IP + 8 UDP + 48 AEAD
  if (csum_fold(csum_add_bytes(0u, ip, 20u)) != 0u) return 0;
  // Target IP == 10.27.0.1
  if (ip[16] != 10u || ip[17] != 27u || ip[18] != 0u || ip[19] != 1u) return 0;

  const uint8_t *udp = &f[34];
  if (get_be16(&udp[2]) != 9001u || get_be16(&udp[4]) != 56u) return 0;
  uint32_t usum = csum_add_bytes(0u, &ip[12], 8u) + 17u + 56u;
  usum = csum_add_bytes(usum, udp, 56u);
  if (csum_fold(usum) != 0u) return 0;
  return 1;
}

// Build 102B on-wire Ascon-128a encrypted ITCH Execution Ack reply
static void build_ascon_ack_reply(uint8_t *wire, const uint8_t *rx_f, const uint8_t pt_order[16]) {
  static const uint8_t our_mac[6] = {0x02u, 0x54u, 0x56u, 0x30u, 0x42u, 0x00u};

  // 1. IEEE 802.3 Preamble (7x 0x55) + SFD (0xD5)
  for (uint32_t i = 0u; i < 7u; i++) wire[i] = 0x55u;
  wire[7] = 0xD5u;

  uint8_t *f = &wire[8]; // 94B Ethernet II frame [0..93]

  // 2. Ethernet II Header [0..13]: Dst = rx Src MAC, Src = TV0Bio MAC, Type = 0x0800
  tv_memcpy(&f[0], &rx_f[6], 6u);
  tv_memcpy(&f[6], our_mac, 6u);
  put_be16(&f[12], 0x0800u);

  // 3. IPv4 Header [14..33] (20B): swap Src/Dst IP, compute RFC 791 checksum
  uint8_t *ip = &f[14];
  ip[0] = 0x45u;
  ip[1] = 0x00u;
  put_be16(&ip[2], 76u);     // 20 IP + 8 UDP + 48 AEAD
  put_be16(&ip[4], 0x18A2u); // Identification (Track 18 Ascon Ack)
  put_be16(&ip[6], 0x4000u); // Don't Fragment
  ip[8] = 64u;
  ip[9] = 17u;               // UDP
  ip[10] = 0x00u; ip[11] = 0x00u;
  tv_memcpy(&ip[12], &rx_f[14 + 16], 4u); // Src IP = our IP (10.27.0.1)
  tv_memcpy(&ip[16], &rx_f[14 + 12], 4u); // Dst IP = host IP (10.27.0.99)
  put_be16(&ip[10], csum_fold(csum_add_bytes(0u, ip, 20u)));

  // 4. UDP Header [34..41] (8B): swap Src/Dst ports, Len = 56
  uint8_t *udp = &f[34];
  tv_memcpy(&udp[0], &rx_f[36], 2u); // Src Port = 9001
  tv_memcpy(&udp[2], &rx_f[34], 2u); // Dst Port = 9000
  put_be16(&udp[4], 56u);
  udp[6] = 0x00u; udp[7] = 0x00u;

  // 5. Increment 128-bit Nonce (32-bit LE word 0 += 1) -> [42..57]
  tv_memcpy(&f[42], &rx_f[42], 16u);
  t18_store_le32(&f[42], t18_load_le32(&rx_f[42]) + 1u);

  // 6. Dynamically format 16B ITCH Execution Ack from decrypted order "B:<4B>:<4B>:<4B>"
  //    "B:TV0B:1500:1264" -> "ACK:TV0B:1500 OK"
  uint8_t ack_pt[16];
  ack_pt[0]  = 'A'; ack_pt[1]  = 'C'; ack_pt[2]  = 'K'; ack_pt[3]  = ':';
  ack_pt[4]  = pt_order[2]; ack_pt[5]  = pt_order[3];
  ack_pt[6]  = pt_order[4]; ack_pt[7]  = pt_order[5];
  ack_pt[8]  = ':';
  ack_pt[9]  = pt_order[7]; ack_pt[10] = pt_order[8];
  ack_pt[11] = pt_order[9]; ack_pt[12] = pt_order[10];
  ack_pt[13] = ' '; ack_pt[14] = 'O'; ack_pt[15] = 'K';

  // 7. Real NIST SP 800-232 Ascon-128a AEAD Encrypt (AD = 26B IPv4 + UDP ports/len)
  t18_ascon128a_encrypt(g_key, &f[42], &f[14], 26u, ack_pt, &f[58], 16u, &f[74]);

  // 8. RFC 768 UDP Checksum over IPv4 pseudo-header + UDP header + 48B AEAD payload
  uint32_t usum = csum_add_bytes(0u, &ip[12], 8u) + 17u + 56u;
  usum = csum_add_bytes(usum, udp, 56u);
  uint16_t ucs = csum_fold(usum);
  if (ucs == 0u) ucs = 0xFFFFu;
  put_be16(&udp[6], ucs);

  // 9. Live IEEE 802.3 CRC-32 FCS [90..93] via Zbkc CLMUL/CLMULH
  uint32_t fcs = tv_crc32_clmul(f, 90u);
  t18_store_le32(&f[90], fcs);

  // 10. Speculative prefetch pad halfword
  wire[102] = 0u;
  wire[103] = 0u;
}

static void capture_frame_realtime(uint8_t ready_byte) {
  uart_tx_byte(ready_byte);
  uart_tx_flush();
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  wfe_arm_pin_wait(0x01u);
  eth_rx_capture_raw(g_wire.rx_raw, RX_WORDS);
  qspi_exit_realtime(qsaved);
}

int main(void) {
  if (tv_boot_port() != 0u) return 1;

  // Keep TD+/TD- cleanly at differential idle 2'b00
  bio_set_mask(0x03u);
  bio_write(0x00u);

  // Derive 128-bit hardware root key via Zbkc CLMUL/CLMULH Toeplitz PUF KDF
  t18_puf_toeplitz_kdf(g_key);

  roi_start();

  uint8_t pt[16];

  // ===========================================================================
  // Frame 1: Valid Eth/IPv4/UDP/CRC-32 carrying 1-bit TAMPERED Ascon-128a CT
  //   -> L2/L3/L4 pass, Ascon-128a 128-bit tag MUST fail -> SILENTLY DROPPED!
  // ===========================================================================
  capture_frame_realtime(0x51u);
  uint32_t manch_errs = 0u;
  if (decode_rx_eth94(&g_wire.rx_raw[1], g_wire.pkt.rx_frame, &manch_errs) != 0) return 2;
  if (manch_errs != 0u) return 3;
  if (tv_crc32_clmul(g_wire.pkt.rx_frame, ETH_FRAME_BYTES) != 0x2144DF1Cu) return 4;
  if (!validate_ipv4_udp_aead(g_wire.pkt.rx_frame)) return 5;
  // Tampered ciphertext MUST be rejected by Ascon-128a 128-bit auth tag check!
  if (t18_ascon128a_decrypt(g_key, &g_wire.pkt.rx_frame[42], &g_wire.pkt.rx_frame[14], 26u,
                            &g_wire.pkt.rx_frame[58], pt, 16u, &g_wire.pkt.rx_frame[74]) == 0) {
    return 6;
  }
  // Drop Frame 1 silently: ZERO TD+/TD- activity!

  // ===========================================================================
  // Frame 2: Authentic Ascon-128a Encrypted UDP/ITCH Order ("B:TV0B:1500:1264")
  //   -> Verify CRC-32 + IP/UDP + Ascon-128a Tag -> TX Encrypted ITCH Ack!
  // ===========================================================================
  capture_frame_realtime(0x52u);
  if (decode_rx_eth94(&g_wire.rx_raw[1], g_wire.pkt.rx_frame, &manch_errs) != 0) return 7;
  if (manch_errs != 0u) return 8;
  if (tv_crc32_clmul(g_wire.pkt.rx_frame, ETH_FRAME_BYTES) != 0x2144DF1Cu) return 9;
  if (!validate_ipv4_udp_aead(g_wire.pkt.rx_frame)) return 10;
  if (t18_ascon128a_decrypt(g_key, &g_wire.pkt.rx_frame[42], &g_wire.pkt.rx_frame[14], 26u,
                            &g_wire.pkt.rx_frame[58], pt, 16u, &g_wire.pkt.rx_frame[74]) != 0) {
    return 11;
  }
  // Confirm decrypted ITCH Buy Order syntax ("B:<4B>:<4B>:<4B>")
  if (pt[0] != 'B' || pt[1] != ':' || pt[6] != ':' || pt[11] != ':') return 12;

  // Build 102B encrypted Ascon-128a ITCH Ack ("ACK:TV0B:1500 OK") + CLMUL CRC-32
  build_ascon_ack_reply((uint8_t *)g_wire.pkt.tx_hw, g_wire.pkt.rx_frame, pt);

  // Transmit at exact 10.000 Mbps (50.000 +/- 0.000 ns, tx_cs0 == 0!)
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  eth_tx_frame_raw(g_wire.pkt.tx_hw, ETH_WIRE_HW);
  qspi_exit_realtime(qsaved);

  roi_stop();

  bio_write(0x00u);
  return 0;
}
