// =============================================================================
// Track 11 Demo 1: MIL-STD-1553B (1.000 Mbps Bi-Phase Manchester II)
//                  Full Bidirectional Bus Controller (BC) + Remote Terminal (RT)
// Target: Locked 1,259-FF TV0Bio-Harvard (Pass-5BC), 48.0 MHz, bootPort = 2'b00
//
// Pinout (bootPort = 2'b00, Stock Quad QSPI Flash on uio[7:0], uoFunc = 1):
//   uo_out[0] = TX_P (+V)  | 3-state bipolar transceiver control:
//   uo_out[1] = TX_N (-V)  |   00=idle/0V, {TX_P,TX_N}=10 (+V, uo[1:0]=01),
//                          |   {TX_P,TX_N}=01 (-V, uo[1:0]=10), 11=FORBIDDEN!
//   ui_in[0]  = RX_P (+V)  | Differential receiver inputs:
//   ui_in[1]  = RX_N (-V)  |   idle=00, +V=01, -V=10 (QWAIT_UI_RISE on mask 0x03!)
//   uo_out[4] = HW UART TX (uoFunc = 1, baudDiv = 8 -> telemetry + 0xAA PASS)
//
// MIL-STD-1553B Timing @ 48.0 MHz (20.833 ns/cyc):
//   - Half-bit = EXACT 24 cyc (500.0 ns), Bit = 48 cyc (1.000 us = 1.000 Mbps)
//   - Command/Status Sync: 72 cyc +V then 72 cyc -V (111000, 3.000 us)
//   - Data Sync:           72 cyc -V then 72 cyc +V (000111, 3.000 us)
//   - 16-bit Payload (MSB-first Manchester II): 1-cycle Zbkb ZIP / UNZIP!
//   - 1-bit Odd Parity: 1-cycle Zbb CPOP (2 - (rv_cpop(w) & 1) -> 2='10', 1='01')!
//
// Word Packing (2 x uint32_t per 40-half-bit MIL-STD-1553B word):
//   w[2*i+0] = (sync6 << 26) | (manch32 >> 6)   [32 half-bits, MSB-first]
//   w[2*i+1] = (manch32 << 26) | (par2 << 24)   [ 8 half-bits in [31:24]]
//   TX engine toggles reload count 32 <-> 8 via `xori t2, t2, 40` -> contiguous
//   multi-word streams with ZERO inter-word gap and EXACT 24..24 cyc/hb!
// =============================================================================
#include "tv0bio.h"

#define SYNC_CMD_STAT 0x38u // 111000: 1.5 us +V then 1.5 us -V
#define SYNC_DATA     0x07u // 000111: 1.5 us -V then 1.5 us +V

typedef struct {
  uint32_t bc_tx_w[6];       // +0x00: 3 contiguous words (2 x uint32_t each = 120 hb)
  uint32_t rt_reply_w[4];    // +0x18: 2 contiguous words (Status + Telemetry Data = 80 hb)
  uint32_t rx_a[3];          // +0x28: Phase A RX raw {hi, lo, diff_errs}
  uint32_t rx_b[3];          // +0x34: Phase B RX raw {hi, lo, diff_errs}
  uint16_t rt_cmd_rx;        // +0x40: Phase B decoded BC Command Word (expect 0x2C61)
  uint16_t pad0;             // +0x42
  uint32_t err_flags;        // +0x44: Non-zero on any Phase B decode/check error
} mil1553_ctx_t;

static mil1553_ctx_t g_ctx;

// -----------------------------------------------------------------------------
// Hot Kernel 1 (.text.hot): Exact 24.000 cyc/half-bit 32/8 Differential TX
//   a0 = const uint32_t *w2 (pairs of 32-hb + 8-hb words), a1 = nhb (>= 1)
//   Caller-saved RV32E regs only (a0..a4, t0..t2): ZERO stack!
// -----------------------------------------------------------------------------
__attribute__((naked, noinline, section(".text.hot")))
static void mil1553_tx_stream(const uint32_t *w2 __attribute__((unused)),
                              uint32_t nhb __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.lw   a2, 0(a0)\n"        // preload first 32 half-bits
    "c.addi a0, 4\n"
    "c.li   t1, 2\n"            // constant 2: (2 - bit) -> 1 (+V), 2 (-V)
    ".option norvc\n"
    "li     t2, 32\n"           // toggles 32 <-> 8 via xori t2, t2, 40
    ".option rvc\n"
    "c.mv   a3, t2\n"
    ".option norvc\n"

    ".balign 4\n"
    "1:\n"                      // .Ltx_hb: EXACT 24 cycles/half-bit!
    "srli   t0, a2, 31\n"       // [cyc 0]  MSB half-bit (0 or 1)
    "sub    t0, t1, t0\n"       // [cyc 1]  1 (+V: TX_P=1,TX_N=0) or 2 (-V: TX_P=0,TX_N=1)
    ".word  0x00028AB3\n"       // [cyc 2]  add x21, t0(5), x0 -> ATOMIC 3-state pin drive!
    ".option rvc\n"
    "c.slli a2, 1\n"            // [cyc 3]  2B: advance shift reg
    "c.addi a1, -1\n"           // [cyc 4]  2B: nhb--
    "c.beqz a1, 4f\n"           // [cyc 5]  2B: last half-bit?
    "c.addi a3, -1\n"           // [cyc 6]  2B: chunk bits--
    "c.beqz a3, 3f\n"           // [cyc 7]  2B: reload next chunk (32 <-> 8)?
    "c.li   a4, 4\n"            // [cyc 8]  2B
    "2:\n"
    "c.addi a4, -1\n"           // 2B (0 mod 4!)
    "c.bnez a4, 2b\n"           // 2B: 4 iters = 11 cyc
    "c.nop\n"                   // 2B
    "c.nop\n"                   // 2B -> +1 cyc = EXACT 24 cyc!
    "c.j    1b\n"               // 2B

    ".balign 4\n"
    "3:\n"                      // Reload next chunk (alternates 32 hb <-> 8 hb): EXACT 24 cyc!
    "c.lw   a2, 0(a0)\n"        // [3 cyc]  1P D-TCM load (2B)
    "c.addi a0, 4\n"            // [1 cyc]  2B
    ".option norvc\n"
    "xori   t2, t2, 40\n"       // [1 cyc]  toggle 32 <-> 8 (4B)
    ".option rvc\n"
    "c.mv   a3, t2\n"           // [1 cyc]  2B
    "c.li   a4, 2\n"            // [1 cyc]  2B
    "31:\n"
    "c.addi a4, -1\n"           // 2B
    "c.bnez a4, 31b\n"          // 2B: 2 iters = 5 cyc
    "c.nop\n"                   // 2B
    "c.j    1b\n"               // 2B -> EXACT 24 cyc across 32/8 boundary!

    ".balign 4\n"
    "4:\n"                      // Hold final half-bit for EXACT 24 cyc, then drive 0V idle!
    "c.li   a4, 5\n"            // 2B (0 mod 4)
    "c.nop\n"                   // 2B (2 mod 4)
    "41:\n"
    "c.addi a4, -1\n"           // 2B (0 mod 4)
    "c.bnez a4, 41b\n"          // 2B: 5 iters = 14 cyc
    "c.nop\n"                   // 2B
    "c.nop\n"                   // 2B -> total -1 cyc = EXACT 24 cyc!
    ".option norvc\n"
    ".word  0x00000AB3\n"       // add x21, x0, x0 -> drive 00 (idle 0V) at exact +24 cyc!
    ".option rvc\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// -----------------------------------------------------------------------------
// Hot Kernel 2 (.text.hot): Exact 24.000 cyc/half-bit Differential RX Capture
//   a0 = uint32_t out3[3] ({hi, lo, diff_errs}), a1 = live (0=warm, 1=live)
//   Caller-saved RV32E regs only (a0..a5, t0, t1): ZERO stack!
// -----------------------------------------------------------------------------
__attribute__((naked, noinline, section(".text.hot")))
static void mil1553_rx_word(uint32_t *out3 __attribute__((unused)),
                            uint32_t live __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.li   a4, 2\n"            // warm-up: 2 half-bits
    "c.beqz a1, 01f\n"          // Pass 0 warm-up skips WFE + QWAIT!

    // Arm WFE pin-edge mask for ui_in[1:0] (RX_P | RX_N = 0x03) & clear stale cause
    "lui    a3, 0x800\n"
    ".option norvc\n"
    "li     a2, 0x38\n"         // WFE_PIN_MASK(0x03) | WFE_CLEAR_CAUSE
    ".option rvc\n"
    "c.sw   a2, 0x10(a3)\n"     // 2B!
    "c.addi a2, -8\n"           // 0x30 = WFE_PIN_MASK(0x03) (2B!)
    "c.sw   a2, 0x10(a3)\n"     // 2B!
    "c.li   t0, 11\n"           // QWAIT_UI_RISE (0xB)
    ".option norvc\n"
    ".word  0x00028A33\n"       // add x20, t0(5), x0 -> wake on first RX_P or RX_N edge!
    ".option rvc\n"
    "c.li   a1, 2\n"            // center-align to T = +12 cyc of first 24-cyc sync hb!
    "c.nop\n"
    "0:\n"
    "c.addi a1, -1\n"
    "c.bnez a1, 0b\n"
    ".option norvc\n"
    "li     a4, 40\n"           // 40 half-bits = 6 sync + 32 payload + 2 parity
    ".option rvc\n"
    "01:\n"
    "c.li   a2, 0\n"            // hi = 0
    "c.li   a3, 0\n"            // lo = 0
    "c.li   a5, 0\n"            // diff_errs = 0
    ".option norvc\n"

    ".balign 4\n"
    "1:\n"                      // .Lrx_hb: EXACT 24 cycles/half-bit!
    ".word  0x000A82B3\n"       // [cyc 0]  add t0, x21, x0 (uiSync2[7:0])
    "andi   a1, t0, 3\n"        // [cyc 1]  p = {RX_N, RX_P}
    "srli   t1, a1, 1\n"        // [cyc 2]  RX_N
    "xor    a1, a1, t1\n"       // [cyc 3]  RX_N ^ RX_P (1 iff valid 01 or 10)
    ".option rvc\n"
    "c.andi a1, 1\n"            // [cyc 4]  2B!
    ".option norvc\n"
    "xori   a1, a1, 1\n"        // [cyc 5]  1 iff differential error (00 or 11)
    ".option rvc\n"
    "c.add  a5, a1\n"           // [cyc 6]  2B! diff_errs += err
    ".option norvc\n"
    "srli   t1, a3, 31\n"       // [cyc 7]  lo[31]
    "sh1add a2, a2, t1\n"       // [cyc 8]  hi = (hi << 1) | lo[31] (Zba!)
    "andi   t0, t0, 1\n"        // [cyc 9]  b = RX_P (1=+V, 0=-V)
    "sh1add a3, a3, t0\n"       // [cyc 10] lo = (lo << 1) | b (Zba!)
    ".option rvc\n"
    "c.li   a1, 3\n"            // [cyc 11] 2B
    "c.addi a4, -1\n"           // [cyc 12] 2B
    "2:\n"
    "c.addi a1, -1\n"           // 2B
    "c.bnez a1, 2b\n"           // 2B: 3 iters = 8 cyc (cyc 13..20)
    "c.nop\n"                   // [cyc 21] 2B
    "c.bnez a4, 1b\n"           // [cyc 22..23] 2B -> EXACT 24 cyc/sample!
    "c.sw   a2, 0(a0)\n"
    "c.sw   a3, 4(a0)\n"
    "c.sw   a5, 8(a0)\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// -----------------------------------------------------------------------------
// Hot Kernel 3 (.text.hot): Self-Warming Full Phase A (BC) + Phase B (RT#5)
//   Branchless Zicond pass control -> ZERO duplicated calls, <= 512 B total!
//   100% resident in 4-line I-Cache -> ZERO Flash CS0# refills!
// -----------------------------------------------------------------------------
__attribute__((noinline, minsize, section(".text.hot")))
static void mil1553_run_hot(mil1553_ctx_t *ctx) {
  __asm__ volatile("" : "+r"(ctx));
  uint32_t live = 0u;
  for (;;) {
    __asm__ volatile("" : "+r"(live));
    while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
    bio_set_mask(rv_czero_eqz(0xFFu, live));

    // --- Phase A: BC TX (3 words = 120 hb) -> RT#5 Status RX (40 hb) ---
    mil1553_tx_stream(ctx->bc_tx_w, 33u + rv_czero_eqz(87u, live));
    mil1553_rx_word(ctx->rx_a, live);

    // Wait cleanly for bus idle (ui_in[1:0] == 00; already 00 in Pass 0!)
    while ((bio_read_ui() & 3u) != 0u) {}

    // --- Phase B: RT#5 RX BC Transmit Command (0x2C61) ---
    mil1553_rx_word(ctx->rx_b, live);
    uint32_t t_rx_end = bio_cycle();

    // Branchless 1-cycle Zbkb UNZIP + 1-cycle Zbb CPOP validation!
    uint32_t hi = ctx->rx_b[0];
    uint32_t lo = ctx->rx_b[1];
    uint32_t u  = rv_unzip((hi << 30) | (lo >> 2));
    uint32_t w  = u >> 16;
    uint32_t bad = ctx->rx_b[2]
                 | ((hi >> 2) ^ SYNC_CMD_STAT)
                 | (uint16_t)((u ^ w) + 1u)
                 | ((lo & 3u) ^ (2u - (rv_cpop(w) & 1u)))
                 | ((w >> 10) ^ 0x0Bu);   // RT=5 (00101), T/R=1 -> 0x0B
    ctx->rt_cmd_rx = (uint16_t)w;
    ctx->err_flags = bad;

    // Dynamically construct & encode RT#5 Status Word (RT addr echoed from cmd
    // = w & 0xF800 -> 0x2800) via 1-cycle Zbkb ZIP + 1-cycle Zbb CPOP!
    // (Telemetry Data Word 0x5A3C is already Zbkb-ZIP-encoded in rt_reply_w[2..3]!)
    uint32_t st_w = w & 0xF800u;
    uint32_t m0   = rv_zip(rv_pack(~st_w, st_w));
    uint32_t p0   = 2u - (rv_cpop(st_w) & 1u);
    ctx->rt_reply_w[0] = (SYNC_CMD_STAT << 26) | (m0 >> 6);
    ctx->rt_reply_w[1] = (m0 << 26) | (p0 << 24);

    // Wait exact MIL-STD-1553B RT response window (~5.75 us quiet / ~7.75 us mid-to-mid, inside 4-12 us!)
    uint32_t wait_cyc = rv_czero_eqz(288u, live);
    while ((bio_cycle() - t_rx_end) < wait_cyc) {}

    // Transmit RT#5 Status + Telemetry Data (2 contiguous words = 80 half-bits!)
    if (rv_czero_eqz(bad, live) == 0u) {
      mil1553_tx_stream(ctx->rt_reply_w, 33u + rv_czero_eqz(47u, live));
    }

    if (live) return;
    live = 1u;
  }
}

// Cold helper: pack a 40-half-bit MIL-STD-1553B word into dst[0..1]
static void mil1553_pack_word(uint32_t *dst, uint32_t sync6, uint16_t w) {
  uint32_t m = manchester_encode16(w);
  uint32_t p = 2u - (rv_cpop((uint32_t)w) & 1u);
  dst[0] = (sync6 << 26) | (m >> 6);
  dst[1] = (m << 26) | (p << 24);
}

int main(void) {
  bio_write(0u); // Idle 0V (TX_P=0, TX_N=0)
  g_ctx.err_flags = 0u;

  // Phase A BC-to-RT Receive message: Cmd=0x2842 (RT=5, T/R=0, Subaddr=2, WC=2) + 0xA55A + 0x1234
  mil1553_pack_word(&g_ctx.bc_tx_w[0], SYNC_CMD_STAT, 0x2842u);
  mil1553_pack_word(&g_ctx.bc_tx_w[2], SYNC_DATA,     0xA55Au);
  mil1553_pack_word(&g_ctx.bc_tx_w[4], SYNC_DATA,     0x1234u);

  // Phase B Telemetry Data Word (0x5A3C, Data Sync) pre-staged via Zbkb ZIP + Zbb CPOP
  mil1553_pack_word(&g_ctx.rt_reply_w[2], SYNC_DATA,  0x5A3Cu);

  // Disable speculative I-Cache prefetch and drain QSPI before entering .text.hot
  uint32_t qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  mil1553_run_hot(&g_ctx);
  roi_stop();

  qspi_exit_realtime(qcfg);

  // Decode and verify Phase A RT#5 Status Word (1-cycle Zbkb UNZIP + 1-cycle Zbb CPOP!)
  uint32_t hi = g_ctx.rx_a[0];
  uint32_t lo = g_ctx.rx_a[1];
  uint32_t u  = rv_unzip((hi << 30) | (lo >> 2));
  uint16_t st_rx = (uint16_t)(u >> 16);
  uint32_t a_bad = g_ctx.rx_a[2]
                 | ((hi >> 2) ^ SYNC_CMD_STAT)
                 | (uint16_t)((u ^ (uint32_t)st_rx) + 1u)
                 | ((lo & 3u) ^ (2u - (rv_cpop((uint32_t)st_rx) & 1u)));

  if (a_bad != 0u || st_rx != 0x2800u) return 1;
  if (g_ctx.err_flags != 0u || g_ctx.rt_cmd_rx != 0x2C61u) return 2;

  // Report decoded Phase A Status Word & Phase B Command Word over HW UART TX
  uart_tx_byte((uint8_t)(st_rx & 0xFFu));
  uart_tx_byte((uint8_t)(st_rx >> 8));
  uart_tx_byte((uint8_t)(g_ctx.rt_cmd_rx & 0xFFu));
  uart_tx_byte((uint8_t)(g_ctx.rt_cmd_rx >> 8));
  return 0;
}
