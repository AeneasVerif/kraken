// =============================================================================
// Track 13 — Flagship Jane Street Competition Gateway:
//   Wire-to-Wire 1.000 Mbps CAN 2.0B Extended (29-bit ID) ->
//   10.000 Mbps 10BASE-T Ethernet II / IPv4 / UDP / ITCH Market Tick Translator
// Target: TV0Bio-Harvard (Locked 1,259-FF Pass-5BC, bootPort=00, ZERO RTL edits)
//
// Operating Point & Silicon Signoff Compatibility:
//   - Clock: 80.0 MHz (12.500 ns/cycle):
//       * CAN 2.0B:  80.0 MHz / 1.000 Mbps = EXACT 80.000 cyc/bit (1.000 us)
//       * 10BASE-T:  80.0 MHz / 20.0 Mbaud = EXACT 4.000 cyc/half-bit (50.000 ns)
//   - Built with `-DTV0BIO_SLOW_SPI` (slowDiv=1 -> /4 = 20 MHz QSPI SCK + rxLate=1)
//     for clean Flash SOA & ihp-sg13g2 Post-GRT Slow SDF signoff @ 80.0 MHz.
//   - Pinout (bootPort=00 Stock TT QSPI PMOD on uio[7:0]):
//       uo_out[0] = ETH TD+ (bioOut[0])
//       uo_out[1] = ETH TD- (bioOut[1])
//       uo_out[2] = CAN_TXD (bioOut[2], idle recessive 1, dominant 0 in ACK slot)
//       uo_out[4] = HW UART TX (uoFunc=1, baudDiv=8: 0x51/0x52 ready + 0xAA PASS)
//       ui_in[0]  = CAN_RXD (wired-AND bus = peer_txd & uo_out[2], bioInSrc=0)
//
// I-Cache Residency Architecture (STRICT <= 512 B .text.hot = <= 4 I$ Lines!):
//   - `can_rx_frame_hot` (<= 256 B, 128B-aligned -> 2 I-Cache lines!):
//       Self-pre-warming 2-pass 1.000 Mbps CAN 2.0B Extended receiver:
//         Pass 0: step=0, bioMask=0x00 (silent) warms all cache lines.
//         Pass 1: bioMask=0x04 (CAN_TXD only!), locks to CAN SOF via hardware
//                 `QWAIT_UI_EDGE`, performs 5-bit destuffing + stuff-error check
//                 + bounded 1->0 soft resync + live 8-bit `Zbkc CLMUL` CRC-15
//                 zero-residue verification (all DLC 0..8!) + CRC Delimiter check
//                 + Dominant 0 ACK strictly inside the 1.000 us CAN ACK slot!
//                 ZERO Flash CS0# refills (`can_cs0 == 0`)!
//   - `eth_tx_frame_raw` (208 B, 128B-aligned -> 2 I-Cache lines!):
//       Reused verbatim from Track 8: self-warming 2-pass 10.000 Mbps differential
//       Manchester TX engine (`Zbkb ZIP(PACK(~h, h))` + 3-cycle 1P D-TCM `lhu`
//       in Bit 11 Half-bit B, `bioMask=0x03` leaving `uo_out[2]` CAN_TXD untouched
//       recessive 1!), strict 50.000 +/- 0.000 ns jitter & `eth_cs0 == 0`!
// =============================================================================
#include "tv0bio.h"

typedef struct {
  uint8_t  st_err;       // +0x00: sticky 5-bit stuff-error flag (cleared at Pass start)
  uint8_t  rx_bytes[15]; // +0x01..+0x0F: packed 8-bit chunks captured at (k & 7) == 6
  uint32_t c_mu;         // +0x10: Zbkc CLMUL Barrett MU15_31 = 0x1F6F4
  uint32_t c_p15;        // +0x14: CAN CRC-15 polynomial P15 = 0xC599
} can_ctx_t;             // 24 B static in D-TCM

// Static D-TCM footprint: 24 B + 76 B = 100 B (<= 512 B; 412 B stack headroom; ZERO PSRAM!)
static can_ctx_t g_can;
// 72 B on-wire Eth/IPv4/UDP/ITCH frame (36 halfwords) + 2 B speculative prefetch pad + 2 B align
static uint16_t  g_tx_hw[38];

// =============================================================================
// 1. Compact 10.000 Mbps (EXACT 50.000 +/- 0.000 ns) Differential Manchester TX
//    - Reused verbatim from Track 8 (208 B, 128B-aligned -> 2 I-Cache lines!)
//    - Pass 0 bioMask=0x00 (silent) -> Pass 1 bioMask=0x03 (TD+/TD- ONLY;
//      uo_out[2] CAN_TXD stays undisturbed recessive 1 for the entire frame!)
// =============================================================================
#define TX_HALF_A_80M \
  ".word 0x00060AB3\n" /* add x21, a2, x0  (half-bit A: TD+, TD-) [1 cyc, 4B] */ \
  "xori a3, a2, 3\n"   /* invert [1:0]                            [1 cyc, 4B] */ \
  ".option rvc\n"      \
  "c.srli a2, 2\n"     /* shift next bit into [1:0]               [1 cyc, 2B] */ \
  "c.nop\n"            /* pad half-bit A to 4 cyc (50.000 ns)     [1 cyc, 2B] */ \
  ".option norvc\n"

__attribute__((naked, noinline, section(".text.hot.0"), aligned(128)))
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
// 2. Real-Time 1.000 Mbps (80.000 cyc/bit @ 80.0 MHz) CAN 2.0B Extended RX + ACK
//    - Zero-spill RV32EMC+Zcb+Zba+Zbb+Zbkc+Zicond engine (~284 B in .text.hot.1)
//    - Combined with eth_tx_frame_raw (208 B) -> STRICTLY <= 512 B (4 I$ lines!)
//    - Self-pre-warming Pass 0 (step=0, bioMask=0x00) touches ALL cache lines ->
//      Pass 1 (step=80, bioMask=0x04 CAN_TXD only!) locks to SOF via hardware
//      `QWAIT_UI_EDGE`, destuffs 5-bit runs + stuff-error check + bounded 1->0
//      soft resync + split 1-CLMUL/bit `Zbkc` CRC-15 zero-residue across ALL
//      DLC 0..8 + CRC Delimiter check + Dominant 0 ACK strictly inside the
//      1.000 us CAN ACK slot (ZERO Flash CS0# refills: `can_cs0 == 0`!)
//    - Returns 1 if valid & ACKed (CRC-15==0 && !st_err && crc_delim==1), else 0.
// =============================================================================
__attribute__((naked, noinline, section(".text.hot.1"), aligned(4)))
static uint32_t can_rx_frame_hot(can_ctx_t *ctx __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    // Prologue: save ra, s0, s1 (zero loop spills!)
    "c.addi sp, -16\n"
    "c.swsp ra, 12(sp)\n"
    "c.swsp s0, 8(sp)\n"
    "c.swsp s1, 4(sp)\n"
    "c.mv   s0, a0\n"           // s0 = ctx
    "c.li   s1, 0\n"            // s1 = step = 0 (Pass 0 silent I-Cache warm-up)
    ".word  0x00048CB3\n"       // add x25, s1(9), x0 -> bioMask = 0x00 (silent)

    "1:\n"                      // .Lpass: start Pass 0 (silent) or Pass 1 (live)
    "c.li   a2, 0\n"            // a2 = rx_crc = 0
    "c.sb   a2, 0(s0)\n"        // Zcb: clear sticky st_err byte at ctx+0
    "c.li   a1, 0\n"            // Pass 0 offset = 0
    "c.beqz s1, 2f\n"           // Pass 0 skips QWAIT_UI_EDGE!
    "c.li   a0, 3\n"            // QWAIT_UI_EDGE (0x3)
    ".word  0x00050A33\n"       // add x20, a0, x0 -> lock to CAN SOF falling edge!
    "c.li   a1, 20\n"           // Pass 1 sample offset = +20 cyc (~30% of SOF; zero-drift CLMUL!)
    "2:\n"                      // .Lno_qwait
    ".word  0x000A0533\n"       // a0 = bio_cycle()
    "c.add  a1, a0\n"           // a1 = t_samp
    "c.li   a3, 0\n"            // a3 = sh = 0
    "c.li   a4, 0\n"            // a4 = k = 0
    "addi   a5, x0, 54\n"       // a5 = tot = 54 (DLC=0 baseline)
    "c.li   t0, 0\n"            // t0 = run = 0
    "c.li   t1, 1\n"            // t1 = last = 1

    "3:\n"                      // .Lbit_loop: sample & process one CAN wire bit
    "c.jal  11f\n"              // wait until bio_cycle() >= t_samp (a1)
    ".word  0x001AF513\n"       // andi a0(10), x21(21), 1 -> CAN_RXD (uiSync2[0])
    "czero.eqz a0, a0, s1\n"    // s = step ? pin0 : 0 (Pass 0 synthetic 0s)
    "c.add  a1, s1\n"           // t_samp += step
    "c.li   t2, 5\n"
    "bne    t0, t2, 4f\n"       // if (run != 5) goto .Ldata_bit

    // Stuff bit (run == 5): must invert polarity (s != last)
    "bne    a0, t1, 13f\n"
    "c.sb   a4, 0(s0)\n"        // Zcb: record sticky st_err (k >= 5, nonzero!)
    "13:\n"
    "c.li   t0, 1\n"            // run = 1
    "c.mv   t1, a0\n"           // last = s
    "c.j    7f\n"               // goto .Lchk_done

    "4:\n"                      // .Ldata_bit: non-stuff bit
    "xor    t2, a0, t1\n"       // t2 = (s != last)
    "czero.nez t0, t0, t2\n"    // if (s != last) run = 0
    "c.addi t0, 1\n"            // run++
    "c.mv   t1, a0\n"           // last = s (a0 now free!)
    "sh1add a3, a3, t1\n"       // Zba: sh = (sh << 1) | s
    "c.addi a4, 1\n"            // k++

    // Dynamic DLC decode at k == 39 (bits 35..38 = DLC)
    "addi   a0, a4, -39\n"
    "c.bnez a0, 5f\n"
    "andi   a5, a3, 15\n"       // d = sh & 0xF
    "c.li   t2, 8\n"
    "minu   a5, a5, t2\n"       // Zbb: d = min(d, 8)
    "c.slli a5, 3\n"            // d << 3
    "addi   a5, a5, 54\n"       // tot = 54 + 8*DLC

    "5:\n"                      // .Lchk_crc: 8-bit Zbkc CLMUL CAN CRC-15 at (k&7)==6
    "c.mv   a0, a4\n"
    "c.andi a0, 7\n"            // k & 7
    "c.addi a0, -6\n"           // (k & 7) == 6 ?
    "c.bnez a0, 7f\n"           // skip if != 6
    "c.mv   a0, a4\n"
    "c.srli a0, 3\n"
    "c.add  a0, s0\n"
    "c.sb   a3, 1(a0)\n"        // Zcb: ctx->rx_bytes[k >> 3] = (uint8_t)sh
    "c.mv   a0, a2\n"
    "c.srli a0, 7\n"            // rx_crc >> 7 (8-bit)
    "andi   t2, a3, 0xFF\n"     // sh & 0xFF
    "xor    t2, t2, a0\n"       // a = (rx_crc >> 7) ^ byte
    "c.lw   a0, 16(s0)\n"       // ctx->c_mu = 0x1F6F4
    "clmul  a0, t2, a0\n"       // Zbkc CLMUL #1 (8 cyc)
    "c.srli a0, 16\n"           // q = clmul >> 16
    "lw     t2, 20(s0)\n"       // ctx->c_p15 = 0xC599
    "clmul  a0, a0, t2\n"       // Zbkc CLMUL #2 (8 cyc)
    "c.slli a2, 8\n"            // rx_crc << 8
    "c.xor  a2, a0\n"           // (rx_crc << 8) ^ r
    "c.slli a2, 17\n"
    "c.srli a2, 17\n"           // rx_crc &= 0x7FFF

    "7:\n"                      // .Lchk_done: exit once k >= tot && run != 5
    "bltu   a4, a5, 8f\n"       // k < tot -> continue
    "c.li   t2, 5\n"
    "bne    t0, t2, 10f\n"      // k >= tot && run != 5 -> CRC Delimiter & ACK!

    "8:\n"                      // .Lresync: bounded 1->0 soft resync (Pass 1 only: last==1)
    "beq    t1, x0, 3b\n"       // if (!last) goto .Lbit_loop
    "addi   t2, a1, -12\n"      // cutoff = t_samp - 12 (+18..+22 cyc into next bit)
    "9:\n"                      // .Lres_loop
    ".word  0x000A0533\n"       // a0 = bio_cycle() (tc)
    "sub    ra, a0, t2\n"       // tc - cutoff
    "bge    ra, x0, 3b\n"       // reached cutoff -> no falling edge
    ".word  0x001AF093\n"       // andi ra(1), x21(21), 1 -> CAN_RXD
    "bne    ra, x0, 9b\n"       // still recessive 1 -> keep polling
    "addi   a1, a0, 20\n"       // 1->0 edge! snap t_samp = tc + 20 (~29% of bit; zero-drift!)
    "c.j    3b\n"

    "10:\n"                     // .Lframe_end: Pass 0 switches to Pass 1; Pass 1 drives ACK!
    "c.beqz s1, 12f\n"          // Pass 0 -> jump to Line 3 Pass 1 init (all lines warm!)
    "c.jal  11f\n"              // wait until CRC Delimiter sample point (t_samp)
    ".word  0x001AF393\n"       // andi t2(7), x21(21), 1 -> crc_delim (must be 1)
    "c.lbu  a0, 0(s0)\n"        // Zcb: sticky st_err
    "c.or   a2, a0\n"           // 0 iff (rx_crc == 0 && st_err == 0)
    "sltiu  a2, a2, 1\n"        // 1 iff CRC-15 OK and no stuff error
    "and    a2, a2, t2\n"       // a2 = crc_ok = (rx_crc==0 && !st_err && crc_delim==1)

    // Drive Dominant 0 on CAN_TXD (uo_out[2]) strictly inside 1.000 us ACK slot
    "addi   a1, a1, 52\n"       // t_ack_on = t_samp + 52 -> ACK_Slot + 4 cyc (+50.0 ns)
    "c.jal  11f\n"
    "c.li   a0, 4\n"            // default recessive 1 (NACK)
    "czero.nez a0, a0, a2\n"    // Zicond: 0 (Dominant ACK) if crc_ok else 4 (Recessive)!
    ".word  0x00050AB3\n"       // bio_write(a0) [bioMask=0x04 -> CAN_TXD only!]

    // Release CAN_TXD = 1 (Recessive) 100 ns clear of ACK Delimiter
    "addi   a1, a1, 66\n"       // ~850 ns dominant ACK pulse strictly inside [50..900 ns]
    "c.jal  11f\n"
    "c.li   a0, 4\n"            // recessive 1
    ".word  0x00050AB3\n"       // bio_write(4)

    "c.mv   a0, a2\n"           // return crc_ok (1=valid & ACKed, 0=NACKed)
    "c.lwsp ra, 12(sp)\n"
    "c.lwsp s0, 8(sp)\n"
    "c.lwsp s1, 4(sp)\n"
    "c.addi sp, 16\n"
    "c.jr   ra\n"

    "12:\n"                     // .Lpass1_init: sits in Line 3 -> warms Line 3 in Pass 0!
    "addi   s1, x0, 80\n"       // Pass 1: 80 cycles/bit (1.000 Mbps @ 80.0 MHz)
    "c.li   a0, 4\n"            // bioMask = 0x04 (CAN_TXD ONLY; TD+/TD- undisturbed!)
    ".word  0x00050CB3\n"       // bio_set_mask(0x04)
    "c.j    1b\n"               // jump to Pass 1 with ALL I-Cache lines 100% resident!

    "11:\n"                     // .Lwait: wait until (int32_t)(bio_cycle() - a1) >= 0
    ".word  0x000A0533\n"       // a0 = bio_cycle()
    "c.sub  a0, a1\n"
    "blt    a0, x0, 11b\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// =============================================================================
// 3. Cold Helpers: CAN 2.0B Unpacker + Live L2/L3/L4/L7 ITCH Frame Translator
// =============================================================================
static uint32_t csum_add_bytes(uint32_t sum, const uint8_t *buf, uint32_t len) {
  for (uint32_t i = 0u; i < len; i += 2u) {
    sum += ((uint32_t)buf[i] << 8) | (uint32_t)buf[i + 1u];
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

// Unpack CAN 2.0B Extended ID, DLC, and 8-byte payload from packed rx_bytes[]
// Returns 0 if valid Extended Data Frame with DLC==8, non-zero otherwise.
static int can_unpack_ext_frame(const can_ctx_t *ctx, uint32_t *out_id, uint8_t out_data[8]) {
  const uint8_t *b = ctx->rx_bytes;
  uint32_t sof = (b[0] >> 5) & 1u;
  uint32_t srr = (b[1] >> 1) & 1u;
  uint32_t ide = b[1] & 1u;
  uint32_t rtr = (b[4] >> 5) & 1u;
  uint32_t dlc = ((uint32_t)(b[4] & 0x07u) << 1) | ((uint32_t)b[5] >> 7);
  if (sof != 0u || srr != 1u || ide != 1u || rtr != 0u || dlc != 8u) return -1;

  uint32_t base_id = ((uint32_t)(b[0] & 0x1Fu) << 6) | ((uint32_t)b[1] >> 2);
  uint32_t ext_id  = ((uint32_t)b[2] << 10) | ((uint32_t)b[3] << 2) | ((uint32_t)b[4] >> 6);
  *out_id = (base_id << 18) | ext_id;

  for (uint32_t j = 0u; j < 8u; j++) {
    out_data[j] = (uint8_t)((b[5u + j] << 1) | (b[6u + j] >> 7));
  }
  return 0;
}

// Dynamically build 72-byte on-wire Ethernet II / IPv4 / UDP / ITCH Market Tick
// directly from decoded CAN 2.0B Extended ID & 8-byte Market Order payload:
//   can_data[0..3] = Stock ASCII (4B, e.g. "TV0B")
//   can_data[4..5] = Shares (2B BE, e.g. 1500 = 0x05DC)
//   can_data[6..7] = Price  (2B BE, e.g. 1259 = 0x04EB -> $125.90)
static void build_eth_itch_from_can(uint8_t *wire, uint32_t can_id, const uint8_t can_data[8]) {
  // 1. IEEE 802.3 Preamble (7x 0x55) + SFD (0xD5) [wire 0..7]
  for (uint32_t i = 0u; i < 7u; i++) wire[i] = 0x55u;
  wire[7] = 0xD5u;

  uint8_t *f = &wire[8]; // 64-byte Ethernet II frame [f 0..63]

  // 2. Ethernet II Header [f 0..13] (14B)
  // Dst MAC: 01:00:5E:00:01:27 (RFC 1112 multicast for 239.0.1.39)
  f[0] = 0x01u; f[1] = 0x00u; f[2] = 0x5Eu;
  f[3] = 0x00u; f[4] = 0x01u; f[5] = 0x27u;
  // Src MAC: 02:54:56:30:42:00 (LAA "TV0B")
  f[6] = 0x02u; f[7] = 0x54u; f[8] = 0x56u;
  f[9] = 0x30u; f[10] = 0x42u; f[11] = 0x00u;
  put_be16(&f[12], 0x0800u); // EtherType = IPv4

  // 3. IPv4 Header [f 14..33] (20B)
  uint8_t *ip = &f[14];
  ip[0] = 0x45u;             // Version 4, IHL 5 (20B)
  ip[1] = 0x00u;             // DSCP/ECN
  put_be16(&ip[2], 46u);     // Total Length = 20 IP + 8 UDP + 18 ITCH
  put_be16(&ip[4], 0x2713u); // Identification (Track 13 Gateway)
  put_be16(&ip[6], 0x4000u); // Flags: Don't Fragment
  ip[8] = 64u;               // TTL
  ip[9] = 17u;               // Protocol: UDP
  ip[10] = 0x00u; ip[11] = 0x00u;
  ip[12] = 10u;  ip[13] = 27u; ip[14] = 0u; ip[15] = 1u;  // Src IP: 10.27.0.1
  ip[16] = 239u; ip[17] = 0u;  ip[18] = 1u; ip[19] = 39u; // Dst IP: 239.0.1.39
  put_be16(&ip[10], csum_fold(csum_add_bytes(0u, ip, 20u)));

  // 4. UDP Header [f 34..41] (8B)
  uint8_t *udp = &f[34];
  put_be16(&udp[0], 9000u);  // Src Port
  put_be16(&udp[2], 9001u);  // Dst Port
  put_be16(&udp[4], 26u);    // Length = 8 UDP + 18 ITCH
  udp[6] = 0x00u; udp[7] = 0x00u;

  // 5. Dynamic L7 ITCH Market Tick Payload [f 42..59] (18B)
  uint8_t *itch = &f[42];
  itch[0] = 'A';             // MsgType: Add Order
  itch[1] = 'B';             // Side: Buy
  put_be32(&itch[2], can_id); // Decoded 29-bit CAN ID (Order Seq / Instrument tag)
  itch[6] = can_data[0];     // Stock[0]
  itch[7] = can_data[1];     // Stock[1]
  itch[8] = can_data[2];     // Stock[2]
  itch[9] = can_data[3];     // Stock[3]
  uint32_t shares = ((uint32_t)can_data[4] << 8) | (uint32_t)can_data[5];
  put_be32(&itch[10], shares);
  itch[14] = can_data[6];    // Price hi (BE16)
  itch[15] = can_data[7];    // Price lo (BE16)
  itch[16] = 'G';            // Tag "GW"
  itch[17] = 'W';

  // Live RFC 768 UDP Checksum (IPv4 pseudo-header + UDP header + 18B ITCH)
  uint32_t usum = csum_add_bytes(0u, &ip[12], 8u);
  usum += 17u + 26u;
  usum = csum_add_bytes(usum, udp, 26u);
  uint16_t udp_csum = csum_fold(usum);
  if (udp_csum == 0u) udp_csum = 0xFFFFu;
  put_be16(&udp[6], udp_csum);

  // 6. Live IEEE 802.3 CRC-32 FCS [f 60..63] via Zbkc CLMUL/CLMULH
  uint32_t fcs = tv_crc32_clmul(f, 60u);
  f[60] = (uint8_t)(fcs & 0xFFu);
  f[61] = (uint8_t)((fcs >> 8) & 0xFFu);
  f[62] = (uint8_t)((fcs >> 16) & 0xFFu);
  f[63] = (uint8_t)((fcs >> 24) & 0xFFu);

  // Speculative prefetch pad halfword
  wire[72] = 0u;
  wire[73] = 0u;
}

static uint32_t receive_can_frame_realtime(uint8_t ready_byte) {
  uart_tx_byte(ready_byte);
  uart_tx_flush();
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  wfe_arm_pin_wait(0x01u);
  uint32_t res = can_rx_frame_hot(&g_can);
  qspi_exit_realtime(qsaved);
  return res;
}

int main(void) {
  // Initialize CAN CLMUL constants
  g_can.c_mu  = 0x1F6F4u;
  g_can.c_p15 = 0xC599u;

  // Drive TD+/TD- = 2'b00 (differential idle) and CAN_TXD (uo_out[2]) = 1 (recessive!)
  bio_set_mask(0x07u);
  bio_write(0x04u);
  delay_cycles(32u); // Let CAN_RXD (uiSync2[0] / uiPrev[0]) settle cleanly to 1

  roi_start();

  // ===========================================================================
  // Frame 1: Corrupted-CRC CAN 2.0B Extended Frame (1.000 Mbps)
  //   -> MUST detect crc_residue != 0, refuse to ACK, and emit ZERO Ethernet!
  // ===========================================================================
  uint32_t r1 = receive_can_frame_realtime(0x51u);
  if (r1 & 1u) return 1; // Corrupted CRC MUST NOT pass!
  // Wait ACK Delimiter (1) + EOF (7) + IFS (3) + margin = 12 bit times (960 cyc)
  delay_cycles(12u * 80u);

  // ===========================================================================
  // Frame 2: Valid CAN 2.0B Extended Market Order Frame (1.000 Mbps)
  //   -> Destuff, verify Zbkc CLMUL CRC-15 == 0, drive Dominant ACK in ACK slot,
  //      validate CAN EOF, dynamically translate -> 10.000 Mbps 10BASE-T ITCH!
  // ===========================================================================
  uint32_t r2 = receive_can_frame_realtime(0x52u);
  uint32_t t_after_ack = bio_cycle();
  if (!(r2 & 1u)) return 2; // Valid frame MUST pass CLMUL CRC-15 & drive ACK!

  // Wait through ACK Delimiter (1 bit) + CAN EOF (7 recessive bits) = 8 bit times
  // (verify CAN bus stays recessive throughout EOF — no CAN Error Frame!)
  uint32_t t_settle = t_after_ack + 20u;
  uint32_t t_eof    = t_after_ack + 656u; // ~8.200 us -> strictly after 7th EOF bit
  while ((int32_t)(bio_cycle() - t_settle) < 0) {}
  while ((int32_t)(bio_cycle() - t_eof) < 0) {
    if (!(bio_read_in24() & 1u)) return 3; // Unexpected dominant error frame in EOF!
  }

  // Immediately upon CAN EOF: dynamically unpack CAN ID & 8-byte Market Order
  uint32_t can_id = 0u;
  uint8_t  can_data[8];
  if (can_unpack_ext_frame(&g_can, &can_id, can_data) != 0) return 4;

  // Dynamically translate into 72B Eth II / IPv4 / UDP / ITCH + live CLMUL CRC-32 FCS
  build_eth_itch_from_can((uint8_t *)g_tx_hw, can_id, can_data);

  // Transmit 10.000 Mbps differential Manchester Ethernet frame (50.000 +/- 0.000 ns,
  // eth_cs0 == 0, CAN_TXD uo_out[2] untouched recessive 1 via bioMask=0x03!)
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  eth_tx_frame_raw(g_tx_hw, 36u);
  qspi_exit_realtime(qsaved);

  roi_stop();

  // Keep TD+/TD- idle 2'b00 (bioMask=0x03 preserves CAN_TXD=1)
  bio_write(0x00u);
  return 0;
}
