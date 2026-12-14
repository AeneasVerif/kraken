// =============================================================================
// Track 21 Deliverable 2: IEEE 1149.1 4-Wire JTAG TAP Master &
//                         ISO/IEC 14443-A (106 kbps) NFC Reader (PCD)
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz, bootPort = 2'b10
//
// Pinout (bootPort = 2'b10, ui_in = 8'h80 + Flash MISO on ui_in[0], ZERO jumpers!):
//   uio[0]    = JTAG TCK (out)
//   uio[1]    = JTAG TMS (out)
//   uio[2]    = JTAG TDI (out)
//   uio[3]    = JTAG TDO (in, bioInSrc = 1)
//   uio[4]    = NFC_MOD_OUT (out, active-low 100% ASK Modified Miller TX pauses:
//               1 = RF carrier ON, 0 = RF pause! 453 cyc/bit = 105.96 kbps,
//               128-cyc = 2.67 us pause!)
//   uio[5]    = NFC_SUBCARRIER_IN (in, 847.5 kHz OOK Manchester subcarrier from
//               PICC tag, locked via Pass-5D D1 edgeSrcUio = 1 on uio[5]!)
//   uo_out[5] = BIO-9 (Pass-5D C): Hot-loop ROI (asserts hot_flash_txns == 0
//               during BOTH JTAG shifts AND NFC TX/RX!)
//   uo_out[4] = HW UART TX (uoFunc = 1, 8N1 baudDiv = 8 -> telemetry + crt0 0xAA)
// =============================================================================
#include "tv0bio.h"

#define JTAG_TCK_BIT  (1u << 0) // uio[0]
#define JTAG_TMS_BIT  (1u << 1) // uio[1]
#define JTAG_TDI_BIT  (1u << 2) // uio[2]
#define JTAG_TDO_BIT  (1u << 3) // uio[3] (in)
#define NFC_MOD_BIT   (1u << 4) // uio[4] (out, active-low pause, idle=1)
#define NFC_SUB_BIT   (1u << 5) // uio[5] (in, 847.5 kHz OOK Manchester subcarrier)

#define PIN_DIR_MASK  (JTAG_TCK_BIT | JTAG_TMS_BIT | JTAG_TDI_BIT | NFC_MOD_BIT) // 0x17
#define PIN_BIO_EN    0x3Fu     // uio[5:0]

#define JTAG_EXP_IDCODE  0x12645456u
#define JTAG_BYPASS_PAT  0xA55AC33Cu
#define JTAG_EXP_CAP     0xCAFEu
#define JTAG_EXTEST_OUT  0xBEEFu

typedef struct {
  uint32_t tms;
  uint32_t tdi;
  uint32_t tdo;
  uint32_t nbits;
} JtagOp;

typedef struct {
  JtagOp   ops[11];     // +0x000 (176 B)
  uint8_t  mm_slots[84];// +0x0B0 ( 84 B: SoC + up to 81 bits + EoC = 83 slots: 0=Z, 1=X, 2=Y)
  uint16_t rx_words[8]; // +0x104 ( 16 B: [8:0]=9b byte+oddpar, [9]=manch_err flag)
} DemoCtx;              // Total D-TCM static = 276 B <= 512 B!

_Static_assert(offsetof(DemoCtx, mm_slots) == 176u, "mm_slots offset mismatch");
_Static_assert(offsetof(DemoCtx, rx_words) == 260u, "rx_words offset mismatch");

static DemoCtx g_ctx;

// =============================================================================
// Hot Kernel 1 (.text.hot.0, <= 128 B single I-Cache line!):
//   IEEE 1149.1 4-Wire JTAG TAP Master Engine (RV32EC compact assembly)
//   a0 = ops (entire function fits inside 1 single 128 B line 0x180..0x1FF ->
//   fetched on entry BEFORE BIO-9=1 is asserted => hot_flash_txns == 0!)
// =============================================================================
__attribute__((naked, noinline, section(".text.hot.0"), aligned(128)))
static void jtag_session_hot(JtagOp *ops __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "addi  sp, sp, -12\n"
    "sw    s0, 0(sp)\n"
    "sw    s1, 4(sp)\n"
    "li    s0, 11\n"                    // 11 JTAG operations
    ".Ljtag_op:\n"
    "lw    a2, 0(a0)\n"                 // tms
    "lw    a3, 4(a0)\n"                 // tdi
    "lw    a4, 12(a0)\n"                // nbits
    "li    a5, 0\n"                     // res = 0
    "li    s1, 0\n"                     // bit idx i = 0
    ".Ljtag_bit:\n"
    "andi  t0, a2, 1\n"
    "slli  t0, t0, 1\n"
    "andi  t1, a3, 1\n"
    "slli  t1, t1, 2\n"
    "or    t0, t0, t1\n"
    "addi  t0, t0, 0x110\n"             // BIO-9=1 (0x100) | NFC_MOD=1 (0x10) | TMS | TDI
    ".word 0x00028ab3\n"                // bio_write(t0): TCK=0
    "nop; nop; nop; nop\n"              // 2-FF uioSync2 settle for TDO
    ".word 0x000a85b3\n"                // a1 = bio_read_in24()
    "bexti a1, a1, 3\n"                 // a1 = TDO (uio[3])
    "sll   a1, a1, s1\n"
    "or    a5, a5, a1\n"
    "ori   t1, t0, 1\n"                 // TCK=1
    ".word 0x00030ab3\n"                // bio_write(t1): posedge TCK (Target samples TMS/TDI)
    "nop; nop; nop; nop\n"
    ".word 0x00028ab3\n"                // bio_write(t0): negedge TCK (Target updates TDO)
    "srli  a2, a2, 1\n"
    "srli  a3, a3, 1\n"
    "addi  s1, s1, 1\n"
    "bltu  s1, a4, .Ljtag_bit\n"
    "sw    a5, 8(a0)\n"                 // ops[k].tdo = res
    "addi  a0, a0, 16\n"
    "addi  s0, s0, -1\n"
    "bnez  s0, .Ljtag_op\n"
    ".word 0x01200a93\n"                // bio_write(0x12): drop BIO-9=0, keep NFC_MOD=1, TMS=1
    "lw    s0, 0(sp)\n"
    "lw    s1, 4(sp)\n"
    "addi  sp, sp, 12\n"
    "ret\n"
    ".option pop\n"
  );
}

// =============================================================================
// Hot Kernel 2 (.text.hot.1, <= 384 B = 3 I-Cache lines!):
//   ISO/IEC 14443-A (106 kbps) Modified Miller TX + 847.5 kHz OOK Manchester RX
//   a0 = ctx, a1 = nslots, a2 = rx_nbytes
//   Self-warming on entry BEFORE asserting BIO-9 = 1:
//     0x200 (Line 0) -> .Lnfc_warm_mid (Line 1) -> .Lnfc_warm_end (Line 2) ->
//     .Lnfc_go (Line 0) => ALL lines resident in I-Cache with hot_flash_txns == 0!
// =============================================================================
__attribute__((naked, noinline, section(".text.hot.1"), aligned(128)))
static void nfc_xfer_hot(DemoCtx *ctx __attribute__((unused)),
                         uint32_t nslots __attribute__((unused)),
                         uint32_t rx_nbytes __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "j     .Lnfc_warm_mid\n"            // Pre-touch Line 0 -> Line 1 -> Line 2 BEFORE BIO-9=1!
    ".Lnfc_go:\n"
    "addi  sp, sp, -20\n"
    "sw    s0, 0(sp)\n"
    "sw    s1, 4(sp)\n"
    "sw    ra, 8(sp)\n"
    "sw    a0, 12(sp)\n"                // save ctx
    "mv    t2, a2\n"                    // t2 = rx_nbytes
    "addi  s0, a0, 176\n"               // s0 = &ctx->mm_slots[0]
    "mv    s1, a1\n"                    // s1 = nslots

    // --- Phase 1: Modified Miller TX (453 cyc/bit, 128-cyc pause) ---
    ".word 0x11000a93\n"                // bio_write(0x110): BIO-9=1, NFC_MOD=1
    ".word 0x000a02b3\n"                // t0 = bio_cycle()
    "addi  t0, t0, 32\n"                // t_slot = now + 32
    ".Ltx_loop:\n"
    "lbu   a1, 0(s0)\n"                 // q = mm_slots[s] (0=Z, 1=X, 2=Y)
    "addi  s0, s0, 1\n"
    "li    a2, 2\n"
    "beq   a1, a2, .Ltx_next\n"
    "mv    t1, t0\n"                    // tp = t_slot
    "beqz  a1, 3f\n"
    "addi  t1, t1, 226\n"               // Seq X: midpoint pause +226
    "3:\n"
    "mv    a0, t1\n"
    "jal   ra, .Lnfc_wait\n"
    ".word 0x10000a93\n"                // bio_write(0x100): RF pause LOW, BIO-9=1
    "addi  a0, t1, 128\n"               // +128 cyc pause
    "jal   ra, .Lnfc_wait\n"
    ".word 0x11000a93\n"                // bio_write(0x110): RF ON HIGH, BIO-9=1
    ".Ltx_next:\n"
    "addi  t0, t0, 453\n"               // t_slot += 453
    "addi  s1, s1, -1\n"
    "bnez  s1, .Ltx_loop\n"
    "addi  a0, t0, 453\n"               // Trailing EoC Seq Y slot
    "jal   ra, .Lnfc_wait\n"

    // --- Phase 2: 847.5 kHz OOK Manchester RX on uio[5] (Pass-5D D1!) ---
    "lui   a0, 0x800\n"                 // MMIO_BASE
    "li    a1, 0x208\n"                 // WFE_PIN_MASK(0x20) | WFE_CLEAR_CAUSE
    "li    a2, 0x200\n"                 // WFE_PIN_MASK(0x20)
    "sw    a1, 0x10(a0)\n"
    "sw    a2, 0x10(a0)\n"
    ".word 0x00b00a13\n"                // QWAIT_UI_RISE on uio[5] (Pass-5D D1!)
    ".word 0x000a02b3\n"                // t0 = bio_cycle() (first rising edge of PICC SoC)
    "addi  t0, t0, 448\n"               // t_bit = t_soc + 448 (skip SoC bit)
    "lw    s0, 12(sp)\n"                // ctx
    "addi  s0, s0, 260\n"               // s0 = &ctx->rx_words[0]

    ".Lrx_byte:\n"
    "li    t1, 0\n"                     // word = 0
    "li    s1, 0\n"                     // bit idx b = 0
    ".Lrx_bit:\n"
    "mv    a0, t0\n"
    "jal   ra, .Lnfc_sample\n"          // a1 = h0 (1st half-bit energy)
    "sw    a1, 16(sp)\n"
    "addi  a0, t0, 224\n"
    "jal   ra, .Lnfc_sample\n"          // a1 = h1 (2nd half-bit energy)
    "lw    a0, 16(sp)\n"                // a0 = h0, a1 = h1
    "bleu  a0, a1, 6f\n"                // Seq D (h0 > h1) => '1', Seq E (h1 > h0) => '0'
    "bset  t1, t1, s1\n"                // Zbs 1-cycle bit set!
    "6:\n"
    "seqz  a0, a0\n"
    "seqz  a1, a1\n"
    "bne   a0, a1, 7f\n"                // Valid Manchester iff exactly one half has energy!
    "bseti t1, t1, 9\n"                 // Flag bit 9 = Manchester error
    "7:\n"
    "addi  t0, t0, 448\n"               // t_bit += 448
    "addi  s1, s1, 1\n"
    "li    a0, 9\n"
    "bltu  s1, a0, .Lrx_bit\n"
    "sh    t1, 0(s0)\n"                 // rx_words[bi] = word
    "addi  s0, s0, 2\n"
    "addi  t2, t2, -1\n"
    "bnez  t2, .Lrx_byte\n"

    ".word 0x01000a93\n"                // bio_write(0x010): drop BIO-9=0, keep RF ON (NFC_MOD=1)
    "lw    s0, 0(sp)\n"
    "lw    s1, 4(sp)\n"
    "lw    ra, 8(sp)\n"
    "addi  sp, sp, 20\n"
    "ret\n"
    ".Lnfc_warm_mid:\n"                 // Sits in Line 0x280..0x2FF -> warms middle line!
    "j     .Lnfc_warm1\n"

    // --- Local Helper: wait_until(a0 = target) using QWAIT_ALIGN16 (clobbers a4, a5) ---
    ".Lnfc_wait:\n"
    "addi  a4, a0, -24\n"
    "1:\n"
    ".word 0x000a07b3\n"                // a5 = bio_cycle()
    "sub   a5, a5, a4\n"
    "bgez  a5, 2f\n"
    ".word 0x00100a13\n"                // QWAIT_ALIGN16
    "j     1b\n"
    "2:\n"
    ".word 0x000a07b3\n"                // a5 = bio_cycle()
    "sub   a5, a5, a0\n"
    "bltz  a5, 2b\n"
    "ret\n"

    // --- Local Helper: sample_half(a0 = t0) -> a1 = count (preserves s0,s1,t0,t1,t2) ---
    ".Lnfc_sample:\n"
    "mv    a3, ra\n"                    // save ra in a3 (preserved by .Lnfc_wait!)
    "addi  a2, a0, 208\n"               // end window = t0 + 208
    "addi  a0, a0, 16\n"                // start window = t0 + 16
    "jal   ra, .Lnfc_wait\n"
    "li    a1, 0\n"
    "4:\n"
    ".word 0x000a07b3\n"                // a5 = bio_cycle()
    "sub   a5, a5, a2\n"
    "bgez  a5, 5f\n"
    ".word 0x000a8733\n"                // a4 = bio_read_in24()
    "bexti a4, a4, 5\n"                 // uio[5] = NFC_SUBCARRIER_IN
    "add   a1, a1, a4\n"
    "j     4b\n"
    "5:\n"
    "jr    a3\n"

    // --- Self-Warming Tail Hop (sits on last NFC cache line -> jumps back to .Lnfc_go!) ---
    ".Lnfc_warm1:\n"
    "j     .Lnfc_go\n"
    ".option pop\n"
  );
}

// =============================================================================
// Cold Helpers: ISO/IEC 14443-A CRC_A (poly 0x1021 / ref 0x8408, init 0x6363,
//               xorout 0x0000) via Zbkc CLMUL + Modified Miller Encoder!
// =============================================================================
static uint16_t nfc_crc_a_clmul(const uint8_t *buf, uint32_t len) {
  const uint32_t P16C     = 0x11021u;
  const uint32_t MU16C_32 = 0x11130u;
  const uint32_t MU16C_24 = 0x00111u;
  uint32_t crc = 0xC6C6u; // bitrev16(0x6363) in MSB-first reflected Barrett domain
  uint32_t i = 0u;
  while (i + 2u <= len) {
    uint32_t w_rev = ((rv_brev8((uint32_t)buf[i]) & 0xFFu) << 8) |
                     (rv_brev8((uint32_t)buf[i + 1u]) & 0xFFu);
    uint32_t a = crc ^ w_rev;
    uint32_t q = (rv_clmul(a, MU16C_32) >> 16) & 0xFFFFu;
    crc = rv_clmul(q, P16C) & 0xFFFFu;
    i += 2u;
  }
  if (i < len) {
    uint32_t a = ((crc >> 8) ^ (rv_brev8((uint32_t)buf[i]) & 0xFFu)) & 0xFFu;
    uint32_t q = (rv_clmul(a, MU16C_24) >> 8) & 0xFFu;
    crc = ((crc << 8) ^ (rv_clmul(q, P16C) & 0xFFFFu)) & 0xFFFFu;
  }
  uint32_t b0 = rv_brev8((crc >> 8) & 0xFFu) & 0xFFu;
  uint32_t b1 = rv_brev8(crc & 0xFFu) & 0xFFu;
  return (uint16_t)(b0 | (b1 << 8));
}

// Encode bitstream (7b short frame if is_short!=0, else nbytes x 9b w/ Zbb CPOP odd parity)
// into g_ctx.mm_slots[] (0=Seq Z, 1=Seq X, 2=Seq Y), including SoC and EoC '0'!
static uint32_t nfc_encode_miller(const uint8_t *bytes, uint32_t nbytes, uint32_t is_short) {
  uint32_t s = 0u;
  uint32_t prev = 0u;
  g_ctx.mm_slots[s++] = 0u; // SoC = Seq Z
  if (is_short) {
    uint32_t v = bytes[0];
    for (uint32_t k = 0u; k < 7u; k++) {
      uint32_t b = (v >> k) & 1u;
      g_ctx.mm_slots[s++] = b ? 1u : (prev ? 2u : 0u);
      prev = b;
    }
  } else {
    for (uint32_t i = 0u; i < nbytes; i++) {
      uint32_t v   = bytes[i];
      uint32_t par = (~rv_cpop(v)) & 1u; // Zbb CPOP odd parity!
      uint32_t w9  = v | (par << 8);
      for (uint32_t k = 0u; k < 9u; k++) {
        uint32_t b = (w9 >> k) & 1u;
        g_ctx.mm_slots[s++] = b ? 1u : (prev ? 2u : 0u);
        prev = b;
      }
    }
  }
  g_ctx.mm_slots[s++] = prev ? 2u : 0u; // EoC Logic '0' (Seq Y after '1', Seq Z after '0')
  return s;
}

// Verify Manchester & Zbb CPOP odd parity on received rx_words[0..n-1], unpack into dst[]
static int nfc_check_rx(uint8_t *dst, uint32_t n) {
  for (uint32_t i = 0u; i < n; i++) {
    uint32_t w = g_ctx.rx_words[i];
    if (w & (1u << 9)) return -1;               // Manchester violation
    if ((rv_cpop(w & 0x1FFu) & 1u) == 0u) return -2; // Zbb CPOP odd parity error!
    dst[i] = (uint8_t)(w & 0xFFu);
  }
  return 0;
}

static void uart_tx_be32(uint32_t v) {
  uart_tx_byte((uint8_t)(v >> 24));
  uart_tx_byte((uint8_t)(v >> 16));
  uart_tx_byte((uint8_t)(v >>  8));
  uart_tx_byte((uint8_t)(v >>  0));
}

int main(void) {
  // Verify bootPort == 2'b10 (1-bit SPI Flash on uo/ui[0], ALL uio[7:0] free!)
  if (tv_boot_port() != 2u) return 1;

  tv_memset(&g_ctx, 0u, sizeof(g_ctx));

  // Configure pins BEFORE enabling uioBioEn:
  //   uio[4]=NFC_MOD_OUT=1 (RF ON), uio[1]=TMS=1, uio[0]=TCK=0, BIO-9=0 (ROI OFF)
  bio_set_mask(PIN_BIO_EN);
  bio_write(NFC_MOD_BIT | JTAG_TMS_BIT);
  bio_set_dir(PIN_DIR_MASK);

  // Pass-5D pinmux: uoFunc=1 (UART TX uo[4]), uioBioEn=0x3F (uio[5:0]),
  // bioInSrc=1 (uio_in), bio9En=1 (BIO-9 ROI uo[5]), edgeSrcUio=1 (D1 on uio[5]!)
  IO_CFG = io_cfg_make_p5d(1u, PIN_BIO_EN, 1u, 0u, 0u, 1u, 0u, 0u, 1u, 0u);
  if ((IO_CFG & IO_CFG_EDGE_SRC_UIO) == 0u) return 2;

  // [R87-M2] Settle synchronizer after edgeSrcUio 0->1 and arm WFE pin mask for uio[5]
  delay_cycles(16u);
  wfe_arm_pin_wait(NFC_SUB_BIT);

  // =========================================================================
  // PART A: IEEE 1149.1 4-Wire JTAG TAP Master (IDCODE + BYPASS + EXTEST)
  // =========================================================================
  g_ctx.ops[0]  = (JtagOp){ 0x05Fu, 0u, 0u, 9u };
  g_ctx.ops[1]  = (JtagOp){ 0x80000000u, 0u, 0u, 32u };
  g_ctx.ops[2]  = (JtagOp){ 0x0Du, 0u, 0u, 6u };
  g_ctx.ops[3]  = (JtagOp){ 0x8u, 0xFu, 0u, 4u };
  g_ctx.ops[4]  = (JtagOp){ 0x05u, 0u, 0u, 5u };
  g_ctx.ops[5]  = (JtagOp){ 0x00000000u, JTAG_BYPASS_PAT, 0u, 32u };
  g_ctx.ops[6]  = (JtagOp){ 0x1Bu, 0u, 0u, 7u };
  g_ctx.ops[7]  = (JtagOp){ 0x8u, 0x0u, 0u, 4u };
  g_ctx.ops[8]  = (JtagOp){ 0x05u, 0u, 0u, 5u };
  g_ctx.ops[9]  = (JtagOp){ 0x8000u, JTAG_EXTEST_OUT, 0u, 16u };
  g_ctx.ops[10] = (JtagOp){ 0x01u, 0u, 0u, 2u };

  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  jtag_session_hot(g_ctx.ops);
  roi_stop();

  uint32_t idcode     = g_ctx.ops[1].tdo;
  uint32_t ir_cap1    = g_ctx.ops[3].tdo & 0xFu;
  uint32_t byp_lo     = g_ctx.ops[5].tdo;
  uint32_t byp_msb    = g_ctx.ops[6].tdo & 1u;
  uint32_t byp_ret    = (byp_lo >> 1) | (byp_msb << 31);
  uint32_t ir_cap2    = g_ctx.ops[7].tdo & 0xFu;
  uint32_t extest_cap = g_ctx.ops[9].tdo & 0xFFFFu;

  if (idcode != JTAG_EXP_IDCODE) return 3;
  if (ir_cap1 != 0x1u || ir_cap2 != 0x1u) return 4;
  if ((byp_lo & 1u) != 0u || byp_ret != JTAG_BYPASS_PAT) return 5;
  if (extest_cap != JTAG_EXP_CAP) return 6;

  // =========================================================================
  // PART B: ISO/IEC 14443-A (106 kbps) NFC Reader PCD <-> PICC Tag
  // =========================================================================
  // Step 1: REQA (7-bit short frame 0x26) -> ATQA [0x04, 0x00]
  uint8_t reqa = 0x26u;
  uint32_t ns1 = nfc_encode_miller(&reqa, 1u, 1u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  roi_start();
  nfc_xfer_hot(&g_ctx, ns1, 2u);
  roi_stop();

  uint8_t atqa_b[2];
  if (nfc_check_rx(atqa_b, 2u) != 0) return 7;
  uint16_t atqa = ((uint16_t)atqa_b[0] << 8) | (uint16_t)atqa_b[1];
  if (atqa_b[0] != 0x04u || atqa_b[1] != 0x00u) return 8;

  // Step 2: ANTICOLLISION CL1 [0x93, 0x20] -> UID [0x54, 0x56, 0x12, 0x64] + BCC 0x74
  uint8_t anticoll[2] = { 0x93u, 0x20u };
  uint32_t ns2 = nfc_encode_miller(anticoll, 2u, 0u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  roi_start();
  nfc_xfer_hot(&g_ctx, ns2, 5u);
  roi_stop();

  uint8_t uid_bcc[5];
  if (nfc_check_rx(uid_bcc, 5u) != 0) return 9;
  uint8_t calc_bcc = uid_bcc[0] ^ uid_bcc[1] ^ uid_bcc[2] ^ uid_bcc[3];
  if (calc_bcc != uid_bcc[4]) return 10;
  uint32_t uid32 = ((uint32_t)uid_bcc[0] << 24) | ((uint32_t)uid_bcc[1] << 16) |
                   ((uint32_t)uid_bcc[2] <<  8) | ((uint32_t)uid_bcc[3] <<  0);
  if (uid32 != 0x54561264u || calc_bcc != 0x74u) return 11;

  // Step 3: SELECT CL1 [0x93, 0x70, UID0..3, BCC, CRC_A(lo,hi)] via Zbkc CLMUL -> SAK + CRC_A
  uint8_t sel_cmd[9];
  sel_cmd[0] = 0x93u;
  sel_cmd[1] = 0x70u;
  for (uint32_t i = 0u; i < 5u; i++) sel_cmd[2u + i] = uid_bcc[i];
  uint16_t sel_crc = nfc_crc_a_clmul(sel_cmd, 7u);
  sel_cmd[7] = (uint8_t)(sel_crc & 0xFFu);
  sel_cmd[8] = (uint8_t)(sel_crc >> 8);

  uint32_t ns3 = nfc_encode_miller(sel_cmd, 9u, 0u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  roi_start();
  nfc_xfer_hot(&g_ctx, ns3, 3u);
  roi_stop();

  uint8_t sak_buf[3];
  if (nfc_check_rx(sak_buf, 3u) != 0) return 12;
  uint8_t  sak     = sak_buf[0];
  uint16_t sak_crc = nfc_crc_a_clmul(sak_buf, 1u);
  uint16_t rx_crc  = (uint16_t)sak_buf[1] | ((uint16_t)sak_buf[2] << 8);
  uint16_t residue = nfc_crc_a_clmul(sak_buf, 3u);
  if (sak != 0x08u) return 13;
  if (sak_crc != rx_crc || residue != 0x0000u) return 14;

  qspi_exit_realtime(qsaved);

  // Report verified JTAG & NFC values over HW UART TX before crt0 emits 0xAA PASS
  uart_tx_byte(0x22u);
  uart_tx_be32(idcode);
  uart_tx_byte((uint8_t)(extest_cap >> 8));
  uart_tx_byte((uint8_t)(extest_cap & 0xFFu));
  uart_tx_byte((uint8_t)(atqa >> 8));
  uart_tx_byte((uint8_t)(atqa & 0xFFu));
  uart_tx_be32(uid32);
  uart_tx_byte(sak);
  uart_tx_flush();
  return 0;
}
