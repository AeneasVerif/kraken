// =============================================================================
// Track 4: Real-Time 10.000 Mbps 10BASE-T Ethernet TX Showcase
// Target: TV0Bio-Harvard (Locked 1,259-FF Pass-5BC, bootPort=00)
//
// Operating Point & Silicon Signoff Compatibility:
//   - Clock: 80.0 MHz (12.500 ns/cycle, 4 cycles/half-bit = 50.000 ns +/- 0.000 ns,
//     8 cycles/bit = 10.000 Mbps exact!).
//   - Deliberately avoids 50 / 62.5 / 75 MHz LC PDN resonance notches.
//   - Targets `ihp-sg13g2` all corners (81.0 MHz Slow / ~125 MHz Typ) and
//     `TTIHP27a` (`ihp-sg13cmos5l`) Nominal (1.20 V 25 C, 102.35 MHz Typ).
//   - Built with `-DTV0BIO_SLOW_SPI` (slowDiv=1 -> /4 = 20 MHz QSPI SCK + rxLate=1)
//     for clean Flash SOA; once `eth_tx_frame_raw` (<= 512 B, 4 I$ lines) warms,
//     ZERO Flash transactions (`frame_flash_txns == 0`) occur during the frame!
//
// Features:
//   1. Hardware `deadlinewait` (`WFE_DEADLINE | WFE_SLEEP_REQ | WFE_TIMER_EN`) +
//      `WFI` clock-gated sleep generating IEEE 802.3 10BASE-T Normal Link Pulses
//      (NLP): exact 100.000 ns (8 cyc @ 80.0 MHz) positive pulses spaced by
//      NLP_PERIOD_CYC (default 960,000 cyc = 12.000 ms @ 80.0 MHz, strictly
//      within IEEE 802.3 Clause 14 spec of 16 ms +/- 8 ms [8..24 ms], fits
//      natively in 20-bit WFE_CFG.deadlinePeriod with 0-cycle jitter!).
//   2. Standards-compliant 72-byte on-wire frame built live in 512B D-TCM:
//        - 8B  IEEE 802.3 Preamble (7x 0x55) + SFD (0xD5)
//        - 14B Ethernet II Header (Dst 01:00:5E:00:01:27, Src 02:54:56:30:42:00, 0x0800)
//        - 20B IPv4 Header (10.27.0.1 -> 239.0.1.39, Proto 17, live RFC 791 checksum)
//        - 8B  UDP Header (9000 -> 9001, Len 26, live RFC 768 checksum)
//        - 18B ITCH-Style Market Tick ('A', 'B', Seq=1, "TV0B", 1000 sh, $125.90 [1259], "10BT")
//        - 4B  IEEE 802.3 CRC-32 FCS computed live via Zbkc CLMUL/CLMULH (tv_crc32_clmul)
//   3. Exact 10.000 Mbps (50.000 ns +/- 0.000 ns = 4 cyc/half-bit @ 80.0 MHz)
//      differential Manchester TX on uo_out[0]=TD+, uo_out[1]=TD- using Zbkb
//      ZIP(PACK(~h, h)) and single-cycle BIO-Light x21 writes (bioMask=0x03).
//      The 3-cycle 1P D-TCM `lhu` fits directly inside Bit 11 Half-bit B
//      (1 cyc add x21 + 3 cyc lhu = 4 cyc = 50.000 ns EXACT!) for 100%
//      arbitrary payload data (including all-0s and all-1s!), followed by
//      IEEE 802.3 TP_IDL (+V hold >= 250 ns) -> 2'b00 differential idle.
// =============================================================================
#include "tv0bio.h"

#ifndef NLP_PERIOD_CYC
#define NLP_PERIOD_CYC 960000u  // 12.000 ms @ 80.0 MHz (IEEE 802.3: 16 ms +/- 8 ms; fits 20-bit WFE_PERIOD!)
#endif

#ifndef NLP_COUNT
#define NLP_COUNT 2u
#endif

// 72B on-wire frame (36 halfwords) + 2B speculative prefetch pad = 76B in D-TCM (4B-aligned)
static uint16_t g_tx_hw[38];

// RFC 791 / RFC 768 ones'-complement 16-bit checksum accumulator (big-endian words)
static uint32_t csum_add_bytes(uint32_t sum, const uint8_t *buf, uint32_t len) {
  for (uint32_t i = 0; i < len; i += 2u) {
    uint32_t w = ((uint32_t)buf[i] << 8) | (uint32_t)buf[i + 1u];
    sum += w;
  }
  return sum;
}

static uint16_t csum_fold(uint32_t sum) {
  while (sum >> 16) {
    sum = (sum & 0xFFFFu) + (sum >> 16);
  }
  return (uint16_t)(~sum & 0xFFFFu);
}

static void put_be16(uint8_t *p, uint16_t v) {
  p[0] = (uint8_t)(v >> 8);
  p[1] = (uint8_t)(v & 0xFFu);
}

static void put_be32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v >> 24);
  p[1] = (uint8_t)((v >> 16) & 0xFFu);
  p[2] = (uint8_t)((v >> 8) & 0xFFu);
  p[3] = (uint8_t)(v & 0xFFu);
}

static void build_eth_frame(uint8_t *wire) {
  // 1. IEEE 802.3 Preamble (7x 0x55) + SFD (0xD5) [wire 0..7]
  for (uint32_t i = 0; i < 7u; i++) wire[i] = 0x55u;
  wire[7] = 0xD5u;

  uint8_t *f = &wire[8]; // 64-byte Ethernet II frame [f 0..63]

  // 2. Ethernet II Header [f 0..13] (14B)
  // Dst MAC: 01:00:5E:00:01:27 (RFC 1112 multicast for 239.0.1.39)
  f[0] = 0x01u; f[1] = 0x00u; f[2] = 0x5Eu;
  f[3] = 0x00u; f[4] = 0x01u; f[5] = 0x27u;
  // Src MAC: 02:54:56:30:42:00 (LAA "TV0B")
  f[6] = 0x02u; f[7] = 0x54u; f[8] = 0x56u;
  f[9] = 0x30u; f[10] = 0x42u; f[11] = 0x00u;
  // EtherType: 0x0800 (IPv4)
  put_be16(&f[12], 0x0800u);

  // 3. IPv4 Header [f 14..33] (20B)
  uint8_t *ip = &f[14];
  ip[0] = 0x45u;                // Version 4, IHL 5 (20 bytes)
  ip[1] = 0x00u;                // DSCP/ECN
  put_be16(&ip[2], 46u);        // Total Length = 20 IP + 8 UDP + 18 ITCH
  put_be16(&ip[4], 0x2701u);    // Identification
  put_be16(&ip[6], 0x4000u);    // Flags: Don't Fragment
  ip[8] = 64u;                  // TTL
  ip[9] = 17u;                  // Protocol: UDP
  ip[10] = 0x00u; ip[11] = 0x00u;
  // Src IP: 10.27.0.1
  ip[12] = 10u; ip[13] = 27u; ip[14] = 0u; ip[15] = 1u;
  // Dst IP: 239.0.1.39
  ip[16] = 239u; ip[17] = 0u; ip[18] = 1u; ip[19] = 39u;
  // Live RFC 791 IPv4 Header Checksum
  uint16_t ip_csum = csum_fold(csum_add_bytes(0u, ip, 20u));
  put_be16(&ip[10], ip_csum);

  // 4. UDP Header [f 34..41] (8B)
  uint8_t *udp = &f[34];
  put_be16(&udp[0], 9000u);     // Src Port
  put_be16(&udp[2], 9001u);     // Dst Port
  put_be16(&udp[4], 26u);       // Length = 8 UDP + 18 ITCH
  udp[6] = 0x00u; udp[7] = 0x00u;

  // 5. Jane Street / NASDAQ ITCH-Style Market Tick Payload [f 42..59] (18B)
  uint8_t *itch = &f[42];
  itch[0] = 'A';                // MsgType: Add Order
  itch[1] = 'B';                // Side: Buy
  put_be16(&itch[2], 1u);       // Sequence = 1
  itch[4] = 'T'; itch[5] = 'V'; itch[6] = '0'; itch[7] = 'B'; // Stock "TV0B"
  put_be32(&itch[8], 1000u);    // Shares = 1000
  put_be16(&itch[12], 1259u);   // Price = $125.90 (1259 = locked RTL FF count!)
  itch[14] = '1'; itch[15] = '0'; itch[16] = 'B'; itch[17] = 'T'; // Tag "10BT"

  // Live RFC 768 UDP Checksum (IPv4 pseudo-header + UDP header + ITCH payload)
  uint32_t usum = csum_add_bytes(0u, &ip[12], 8u); // Src IP + Dst IP
  usum += 17u + 26u;                               // {0x00, Proto(17)} + UdpLen(26)
  usum = csum_add_bytes(usum, udp, 26u);           // UDP header + 18B payload
  uint16_t udp_csum = csum_fold(usum);
  if (udp_csum == 0u) udp_csum = 0xFFFFu;
  put_be16(&udp[6], udp_csum);

  // 6. Live IEEE 802.3 CRC-32 FCS [f 60..63] via Zbkc CLMUL/CLMULH (60B = 15x 4B words)
  uint32_t fcs = tv_crc32_clmul(f, 60u);
  f[60] = (uint8_t)(fcs & 0xFFu);
  f[61] = (uint8_t)((fcs >> 8) & 0xFFu);
  f[62] = (uint8_t)((fcs >> 16) & 0xFFu);
  f[63] = (uint8_t)((fcs >> 24) & 0xFFu);

  // Zero trailing speculative prefetch pad halfword
  wire[72] = 0u;
  wire[73] = 0u;
}

// =============================================================================
// Exact 10.000 Mbps (50.000 ns +/- 0.000 ns = 4 cyc/half-bit @ 80.0 MHz) TX
//   - Self-warming 2-pass design fits strictly <= 512 B (<= 4 I-Cache lines,
//     128B-aligned in .text.hot):
//       Pass 0: bioMask=0x00 (silent), executes 1 halfword + TP_IDL across ALL
//               cache lines -> 100% resident in 4-line I-Cache!
//       Pass 1: bioMask=0x03 (uo_out[0]=TD+, uo_out[1]=TD-), streams all 36
//               halfwords (72 B = 576 b = 1,152 half-bits) + TP_IDL (275.0 ns)
//               with ZERO I-Cache misses (`frame_flash_txns == 0`) and
//               ZERO half-bit jitter (exact 4 cycles = 50.000 ns everywhere!).
//   - Uses 100% 4-byte-aligned words (paired 16b RV32C insns only in 2+2=4B
//     pairs -> ZERO halfword straddles!).
//   - Uses ONLY caller-saved RV32E regs (a0..a5, t0..t2): ZERO stack footprint!
// =============================================================================
#define TX_HALF_A_80M \
  ".word 0x00060AB3\n" /* add x21, a2, x0  (half-bit A: TD+, TD-) [1 cyc, 4B] */ \
  "xori a3, a2, 3\n"   /* invert [1:0]                            [1 cyc, 4B] */ \
  ".option rvc\n"      \
  "c.srli a2, 2\n"     /* shift next bit into [1:0]               [1 cyc, 2B] */ \
  "c.nop\n"            /* pad half-bit A to 4 cyc (50.000 ns)     [1 cyc, 2B] */ \
  ".option norvc\n"

#define TX_IDLE_BIT_80M \
  TX_HALF_A_80M \
  ".word 0x00068AB3\n" /* add x21, a3, x0  (half-bit B: ~TD+,~TD-)[1 cyc, 4B] */ \
  "nop\n"              /* spare slot 0                            [1 cyc, 4B] */ \
  ".option rvc\n"      \
  "c.nop; c.nop\n"     /* spare slots 1..2 -> 4 cyc (50.000 ns)   [2 cyc, 4B] */ \
  ".option norvc\n"

__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void eth_tx_frame_raw(const uint16_t *hw __attribute__((unused)),
                             uint32_t nhw __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    // Prologue: a0 = hw, a1 = nhw (caller-saved only -> 0 stack bytes!)
    "c.mv   t0, a0\n"           // t0 = base ptr
    "c.mv   t1, a1\n"
    "c.slli t1, 1\n"            // nhw * 2
    "c.add  t1, t0\n"           // base + 2*nhw
    "c.addi t1, 2\n"            // t1 = real_end = base + 2*(nhw+1)
    "c.li   t2, 0\n"            // t2 = 0 (Pass 0: silent I-Cache warm-up)
    "c.li   a5, 0\n"            // bioMask = 0x00 (silent)
    "c.mv   a1, t0\n"
    "c.addi a1, 4\n"            // Pass 0 end = base + 4 (1 halfword)
    ".balign 4\n"
    ".word  0x00078CB3\n"       // add x25, a5, x0 -> bioMask = 0x00

    "1:\n"                      // .Lstart_pass: preload hw[0] -> a2
    ".option norvc\n"
    "lhu    a4, 0(a0)\n"
    "addi   a0, a0, 2\n"
    "xori   a5, a4, -1\n"
    "pack   a5, a5, a4\n"       // Zbkb pack(~h0, h0)
    "zip    a2, a5\n"           // Zbkb zip -> 16 differential Manchester pairs!

    "2:\n"                      // .Ltx_hw: 16 unrolled bits @ 8 cyc/bit = 10.000 Mbps @ 80 MHz
    // Bits 0..10 (11 bits)
    TX_IDLE_BIT_80M TX_IDLE_BIT_80M TX_IDLE_BIT_80M TX_IDLE_BIT_80M
    TX_IDLE_BIT_80M TX_IDLE_BIT_80M TX_IDLE_BIT_80M TX_IDLE_BIT_80M
    TX_IDLE_BIT_80M TX_IDLE_BIT_80M TX_IDLE_BIT_80M

    // Bit 11: 3-cycle 1P D-TCM `lhu` fits EXACTLY in 4-cycle Half-bit B (1 + 3 = 4 cyc!)
    TX_HALF_A_80M
    ".word  0x00068AB3\n"       // Bit 11 Half-bit B [1 cyc]
    "lhu    a4, 0(a0)\n"        // 1P D-TCM load     [3 cyc] -> 1 + 3 = 4 cyc (50.000 ns) EXACT!

    // Bit 12: ptr += 2 and ~next_h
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

    // Bit 14: Zbkb zip -> next_m
    TX_HALF_A_80M
    ".word  0x00068AB3\n"       // Bit 14 Half-bit B [1 cyc]
    "zip    a4, a5\n"           // Zbkb zip          [1 cyc]
    ".option rvc\n"
    "c.nop; c.nop\n"            // pad to 4 cyc      [2 cyc, 4B]
    ".option norvc\n"

    // Bit 15: load next_m -> a2 in Half-bit A, branch in Half-bit B (1+1+2 = 4 cyc!)
    ".word  0x00060AB3\n"       // Bit 15 Half-bit A [1 cyc]
    "xori   a3, a2, 3\n"        //                   [1 cyc]
    ".option rvc\n"
    "c.mv   a2, a4\n"           // a2 = next_m       [1 cyc, 2B]
    "c.nop\n"                   // pad to 4 cyc      [1 cyc, 2B]
    ".option norvc\n"
    ".word  0x00068AB3\n"       // Bit 15 Half-bit B [1 cyc]
    "nop\n"                     //                   [1 cyc]
    "bne    a0, a1, 2b\n"       // taken: [2 cyc -> 1+1+2 = 4 cyc EXACT!] / not-taken: [1 cyc]

    // Fall-through after final FCS bit (bit 575):
    // Finish final half-bit B (1 add x21 + 1 nop + 1 bne not-taken + 1 li = 4 cyc = 50.000 ns!)
    "li     a5, 1\n"            // TD+=1, TD-=0 (2'b01 = TP_IDL +V) [1 cyc]
    ".word  0x00078AB3\n"       // add x21, a5, x0 -> start TP_IDL! [cyc 0]
    ".option rvc\n"
    "c.li   a4, 6\n"            // hold 2'b01 for 22 cyc = 275.000 ns (IEEE 802.3: 250..300 ns!)
    "3:\n"
    "c.addi a4, -1\n"
    "c.bnez a4, 3b\n"
    "c.li   a5, 3\n"            // preload bioMask=0x03 (keeps 4B alignment!)
    ".word  0x00000AB3\n"       // add x21, x0, x0 -> return to 2'b00 idle!
    "bnez   t2, 4f\n"           // Pass 1 complete -> return!
    "c.li   t2, 1\n"            // mark Pass 1!
    ".balign 4\n"
    ".word  0x00078CB3\n"       // add x25, a5, x0 -> bioMask=0x03 (live TD+/TD-!)
    "c.mv   a0, t0\n"           // restore base ptr
    "c.mv   a1, t1\n"           // restore real_end
    "c.j    1b\n"               // jump to .Lstart_pass with ALL 4 I$ lines warm!
    "4:\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// =============================================================================
// Single-Cache-Line (<= 128B) Hardware `deadlinewait` + `WFI` NLP Generator
// Emits `count` IEEE 802.3 10BASE-T Normal Link Pulses (100.000 ns = 8 cycles
// @ 80.0 MHz, TD+=1/TD-=0 then 00) spaced by EXACTLY `period_cyc` cycles
// (0-cycle jitter!). Uses WFE_DEADLINE | WFE_SLEEP_REQ | WFE_TIMER_EN and
// checks/accumulates `deadlineMissed` (WFE_CFG[6]) BEFORE clearing cause!
// Pass count=0 first to pre-warm the single 128B I-Cache line silently.
// =============================================================================
__attribute__((noinline, aligned(128)))
static uint32_t send_nlp_pulses(uint32_t count, uint32_t period_cyc) {
  if (count == 0u) return 0u;
  bio_set_mask(0x03u);
  uint32_t now = bio_cycle();
  WFE_TARGET = (now + 400u) & 0x00FFFFFFu;
  uint32_t cfg_base = WFE_PERIOD(period_cyc) | WFE_DEADLINE | WFE_TIMER_EN | WFE_SLEEP_REQ;
  uint32_t missed = 0u;
  for (uint32_t i = 0u; i < count; i++) {
    if (i == 0u) {
      WFE_CFG = cfg_base | WFE_CLEAR_CAUSE;
    } else {
      missed |= (WFE_CFG >> 6) & 1u;
      WFE_CFG = cfg_base | WFE_CLEAR_CAUSE;
    }
    do_wfi();
    __asm__ volatile(
      ".option push\n"
      ".option norvc\n"
      "li   t0, 1\n"
      ".word 0x00028AB3\n" // add x21, t0(5), x0 -> TD+=1, TD-=0 (2'b01) [cyc 0]
      "nop\n"              // [cyc 1]
      "nop\n"              // [cyc 2]
      "nop\n"              // [cyc 3]
      "nop\n"              // [cyc 4]
      "nop\n"              // [cyc 5]
      "nop\n"              // [cyc 6]
      "nop\n"              // [cyc 7] -> 8 cycles = 100.000 ns exact @ 80.0 MHz!
      ".word 0x00000AB3\n" // add x21, x0(0), x0 -> TD+=0, TD-=0 (2'b00)
      ".option pop\n"
      ::: "t0", "memory"
    );
  }
  missed |= (WFE_CFG >> 6) & 1u;
  WFE_CFG = WFE_CLEAR_CAUSE;
  return missed;
}

int main(void) {
  // Ensure TD+ (uo_out[0]) and TD- (uo_out[1]) start cleanly at differential idle 00
  bio_set_mask(0x03u);
  bio_write(0x00u);

  // Build standards-compliant 72-byte Ethernet II / IPv4 / UDP / ITCH + CLMUL CRC-32 frame
  build_eth_frame((uint8_t *)g_tx_hw);

  // Pre-warm single-cache-line NLP generator (zero pin activity)
  (void)send_nlp_pulses(0u, NLP_PERIOD_CYC);

  roi_start();

  // 1. Transmit 2x IEEE 802.3 10BASE-T Normal Link Pulses via hardware deadlinewait + WFI
  uint32_t missed = send_nlp_pulses(NLP_COUNT, NLP_PERIOD_CYC);
  if (missed != 0u) return 1;

  // 2. Transmit real-time 10.000 Mbps differential Manchester Ethernet frame + TP_IDL
  eth_tx_frame_raw(g_tx_hw, 36u);

  roi_stop();

  // Keep lines idle before crt0 emits final HW UART 0xAA
  bio_write(0x00u);
  return 0;
}
