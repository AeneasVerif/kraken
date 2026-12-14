// =============================================================================
// Track 5: 1.000 Mbps CAN 2.0B Extended (29-bit ID) Node on TV0Bio-Harvard
//   - 48.0 MHz clock (cleanly off 50/62.5/75 MHz PDN notches)
//     -> EXACT 48 cycles / 1.000 Mbps CAN bit (12 TQ x 4 cyc/TQ, sample @ 34 = 70.8%)
//   - Open-drain wired-AND bus on uio[0]: bioOut=0, Dominant(0) -> bioDir=1,
//     Recessive(1) -> bioDir=0; live bus sampled via x21[0] (bioInSrc=1)
//   - Dual-loop zero-spill .text.hot wire engine (<= 512 B = <= 4x128 B I-Cache!):
//     * Loop 1 (TX + Live Wired-AND Arbitration): ~19 insns/bit -> 0-cycle jitter!
//     * Instant Mid-Frame Arb-Loss Handover -> Loop 2 (RX + 5-Bit Unstuffing
//       + Soft Resync + Zbkc CLMUL CRC-15 Zero-Residue + Dominant ACK Drive!)
//     * Self-pre-warming Pass 1 (step=0, uioBioEn=0, NO ui_in[0] MISO dependency)
//       loads ALL <=4 cache lines before enabling uioBioEn=0xFF for Pass 2 ->
//       ZERO Flash CS0# refills during ANY CAN frame!
// =============================================================================
#include "tv0bio.h"

// tx_wire[w] byte encoding (pre-stuffed in cold can_pack_tx):
//   bit 0: wire bit value (0=Dominant, 1=Recessive)
//   bit 1: 1 if this wire bit is a 5-bit stuff bit
//   bit 2: 1 if this wire bit is in arbitration field (SOF..RTR, non-stuff)
// arb_info[w] (32-bit word) + arb_sh_hi[w] (8-bit high shift) for wire bits w=0..41
//   (covers ALL 33 unstuffed arb bits SOF..RTR + up to 8 worst-case stuff bits, e.g.
//    all-zeros Extended ID 0x00000000 stuffed up to wire bit 40!):
//   arb_info[w] bits 14:0 : precomputed Zbkc CLMUL CRC-15 at last (k&7)==6 boundary
//   arb_info[w] bits 20:15: unstuffed bit index k at wire bit w (0..32)
//   arb_info[w] bits 23:21: run_len BEFORE wire bit w (0..5)
//   arb_info[w] bit  24   : last_bit BEFORE wire bit w (0 or 1)
//   arb_info[w] bits 31:25: partial shift register bits [6:0]
//   arb_sh_hi[w] bits 7:0 : partial shift register bits [14:7]
typedef struct {
  uint8_t  tx_wire[116];  // +0x00 (116 B): Pre-stuffed TX wire bits + CRC Delim + ACK
  uint32_t c_mu;          // +0x74 (  4 B): Zbkc CLMUL Barrett MU15_31 = 0x1F6F4
  uint32_t c_iocfg;       // +0x78 (  4 B): Live IO_CFG = io_cfg_make(1, 0xFF, 1, 0, 0, 0)
  uint16_t c_p15;         // +0x7C (  2 B): CAN CRC-15 polynomial P15 = 0xC599
  uint8_t  tx_wlen;       // +0x7E (  1 B): Stuffed wire length (SOF..CRC15)
  uint8_t  tx_stuff;      // +0x7F (  1 B): TX stuff bit count
  union {
    uint16_t blk16[8];    // +0x80 ( 16 B): Bit-packed 16-bit chunks (arb-loss 2.0B RX!)
    uint32_t blk32[4];    // +0x80 ( 16 B): Bit-packed 32-bit chunks (passive 2.0A/2.0B RX!)
    uint8_t  blk8[16];    // +0x80 ( 16 B): Scratch bit-pack buffer for cold can_pack_tx!
  } rx_bits;              // 16 B total (down from 120 B byte array -> saves 104 B!)
  uint32_t arb_info[42];  // +0x90 (168 B): Precomputed handover state (wire bits 0..41)
  uint8_t  arb_sh_hi[42]; // +0x138( 42 B): High bits [14:7] of blk_sh (wire bits 0..41)
  uint8_t  arb_bit;       // +0x162(  1 B): Exact unstuffed bit index of arbitration loss
  uint8_t  rx_mode;       // +0x163(  1 B): 0 = 16b-chunk 2.0B arb-loss, 1 = 8b-chunk passive RX
} can_ctx_t;              // 356 B static in 512 B D-TCM (<= 360 B! 156 B stack headroom!)

static can_ctx_t g_can;

// -----------------------------------------------------------------------------
// Engine 1 (.text.hot, <= 512 B!): 1.000 Mbps CAN 2.0B TX + Live Arbitration +
//   Seamless Mid-Frame Arb-Loss RX + 16-Bit Zbkc CLMUL CRC-15 + Dominant ACK!
//   Bit-packs RX directly into 16 B ctx->rx_bits.blk16[8] at (k & 15) == 6!
//   Returns: bit0=is_rx, bit1=tx_acked, bit2=rx_crc_ok
// -----------------------------------------------------------------------------
__attribute__((noinline, minsize, section(".text.hot"), aligned(128)))
uint32_t can_tx_or_arb_rx(can_ctx_t *ctx) {
  uint32_t step = 0u;
  uint32_t res = 0u;

  for (;;) {
    uint32_t w = 0u;
    uint32_t cur = ctx->tx_wire[0];
    uint32_t w_ack = (uint32_t)ctx->tx_wlen + 1u;
    uint32_t t_bit = bio_cycle();

    // =========================================================================
    // LOOP 1: 1.000 Mbps TX + Live Wired-AND Arbitration (~19 insns/bit!)
    //   Exact 48.000 cycles/bit: drive +0, sample +34 (70.8%), next drive +48!
    // =========================================================================
    for (;;) {
      while ((int32_t)(bio_cycle() - t_bit) < 0) {}
      bio_set_dir((cur & 1u) ^ 1u);

      uint32_t nw = ctx->tx_wire[w + 1u];
      while ((int32_t)(bio_cycle() - (t_bit + 34u)) < 0) {}
      uint32_t s = rv_czero_eqz(bio_read_in24() & 1u, step);
      t_bit += step;

      if ((cur & 5u) == 5u && !s) {
        bio_set_dir(0u); // IMMEDIATE ARBITRATION LOSS -> release bus!
        goto rx_takeover;
      }
      if (w == w_ack) {
        res = s ? 0u : 2u; // bit1 = tx_acked!
        goto done_release;
      }
      w++;
      cur = nw;
    }

    // =========================================================================
    // LOOP 2: Seamless Mid-Frame RX + 5-Bit Unstuffing + Bounded Soft Resync
    //         + Pipelined 1-CLMUL/bit 16-Bit Zbkc CRC-15 + Bit-Packed rx_bits[16] + ACK!
    // =========================================================================
  rx_takeover:;
    uint32_t info   = ctx->arb_info[w];
    uint32_t rx_crc = (info << 17) >> 17;
    uint32_t k      = (info >> 15) & 0x3Fu;
    uint32_t run    = (info >> 21) & 7u;
    uint32_t last   = (info >> 24) & 1u;
    uint32_t sh     = (info >> 25) | ((uint32_t)ctx->arb_sh_hi[w] << 7);
    uint32_t tot    = 86u, s = 0u;
    ctx->arb_bit    = (uint8_t)k;
    uint32_t t_samp = t_bit + (step >> 1);

    for (;;) {
      uint32_t is_st = (run == 5u);
      run = (s == last) ? (run + 1u) : 1u;
      last = s;

      if (!is_st) {
        sh = (sh << 1) | s;
        k++;
        // Spaced 16-bit 1-CLMUL/bit pipeline: (k&15)==6 -> pack 16b + CLMUL #1,
        // (k&15)==10 -> CLMUL #2 (+ DLC decode @ k==42)!
        if (((k + 10u) & 11u) == 0u) {
          if (k & 4u) {
            ctx->rx_bits.blk16[k >> 4] = (uint16_t)sh;
            uint32_t a = ((rx_crc << 1) ^ sh) & 0xFFFFu;
            rx_crc = 0x80000000u | (rv_clmul(a, ctx->c_mu) >> 16);
          } else if ((int32_t)rx_crc < 0) {
          do_clmul2:
            rx_crc = (rv_clmul(rx_crc & 0xFFFFu, ctx->c_p15) << 17) >> 17;
            if (k >= tot) break; // Now in CRC Delimiter -> ACK Slot!
            if (k == 42u) {
              uint32_t d = (sh >> 3) & 0xFu;
              if (d & 8u) d = 8u;
              tot = 54u + (d << 3);
            }
          }
        }
      }

      if (k >= tot && run != 5u) goto do_clmul2;

      // Zero-overrun bounded 1->0 soft resync inside idle window [t_next+0..+4]
      if (last) {
        uint32_t tc;
        while ((int32_t)((tc = bio_cycle()) - (t_samp - 14u)) < 0) {
          if (!(bio_read_in24() & 1u)) {
            t_samp = tc + 16u;
            break;
          }
        }
      }

      // Wait for nominal sample point & sample live uio_in[0]
      while ((int32_t)(bio_cycle() - t_samp) < 0) {}
      s = rv_czero_eqz(bio_read_in24() & 1u, step);
      t_samp += step;
    }

    // Drive ACK Slot cleanly at Peer's ACK_Slot + 6 (28 cyc before Peer samples @ +34)!
    t_bit = t_samp + step - (step >> 2);
    uint32_t crc_ok = (rx_crc == 0u);
    while ((int32_t)(bio_cycle() - t_bit) < 0) {}
    bio_set_dir(crc_ok); // Drive Dominant 0 during ACK slot if CLMUL CRC-15 == 0!
    t_bit += step;       // Start of ACK Delimiter
    res = 1u | (crc_ok << 2);

  done_release:
    while ((int32_t)(bio_cycle() - t_bit) < 0) {}
    bio_set_dir(0u); // Release bus at exact start of ACK Delimiter!
    if (step) return res;
    step = 48u;
    IO_CFG = ctx->c_iocfg;
  }
}

// -----------------------------------------------------------------------------
// Engine 2 (Self-Warming Disjoint-Phase .text, aligned 128B, <= 512 B -> 0 CS0# refills!):
//   Passive Idle Listen RX via hardware QWAIT_UIO_LOW (0x7) on uio[0]!
//   Ultra-lean zero-overrun 1.000 Mbps bit-unstuffing & 32-bit packing loop
//   (packs into 16 B rx_bits.blk32[4]), auto-detecting IDE bit 13 for BOTH
//   11-bit CAN 2.0A Standard (IDE=0, DLC 0..8) AND 29-bit CAN 2.0B Extended
//   (IDE=1, DLC 0..8). Precomputes w0x=clmul(blk32[0], 0x25B1) at k==24, then
//   runs single-copy 32-bit Zbkc clmulh+clmul direct zero-residue M(x) mod P15
//   (ONLY 2 CLMULs post-frame -> drives Dominant 0 ACK cleanly before Peer's
//   ACK sample point, storing any partial tail word during the ACK hold!).
//   Returns: bit0=1 (is_rx), bit2=rx_crc_ok
// -----------------------------------------------------------------------------
__attribute__((noinline, minsize, section(".text.can_prx"), aligned(128)))
uint32_t can_passive_rx(can_ctx_t *ctx) {
  uint32_t step = 0u;

  for (;;) {
    uint32_t t_samp = bio_cycle();
    if (step) {
      bio_qwait(QWAIT_UIO_LOW);
      t_samp = bio_cycle() + 54u; // Bit 1 start (+42) + nominal sample (+12)!
    }

    uint32_t k = 0u, run = 0u, last = 1u, sh = 0u;
    uint32_t tot = 86u, s = 0u;

    for (;;) {
      uint32_t is_st = (run == 5u);
      run = (s == last) ? (run + 1u) : 1u;
      last = s;

      if (!is_st) {
        sh = (sh << 1) | s;
        k++;
        if ((k & 31u) == 18u) {
          ctx->rx_bits.blk32[k >> 5] = sh;
        } else if (k == 19u || k == 39u) {
          if (((ctx->rx_bits.blk32[0] >> 4) & 1u) == (k >> 5)) {
            tot = k + 15u + (rv_minu(sh & 0xFu, 8u) << 3);
          }
        } else if (k == 24u) {
          ctx->arb_info[0] = rv_clmul(ctx->rx_bits.blk32[0], 0x25B1u);
        }
      }

      if (k >= tot && run != 5u) break;

      if (last) {
        uint32_t tc;
        while ((int32_t)((tc = bio_cycle()) - (t_samp - 8u)) < 0) {
          if (!(bio_read_in24() & 1u)) {
            t_samp = tc + 8u;
            break;
          }
        }
      }

      while ((int32_t)(bio_cycle() - t_samp) < 0) {}
      s = rv_czero_eqz(bio_read_in24() & 1u, step);
      t_samp += step;
    }

    // Immediately run 32-bit Zbkc clmulh+clmul direct zero-residue M(x) mod P15!
    uint32_t nfull  = (tot - 18u) >> 5;
    uint32_t rem    = (tot - 18u) & 31u;
    uint32_t mu32   = (ctx->c_mu << 1) | 1u; // floor(x^32 / P15) = 0x3EDE9
    uint32_t p15    = ctx->c_p15;
    uint32_t rx_crc = nfull ? (ctx->arb_info[0] ^ ctx->rx_bits.blk32[1]) : ctx->rx_bits.blk32[0];
    uint32_t idx    = 1u;
    for (;;) {
      rx_crc = (rx_crc ^ rv_clmul(rv_clmulh(rx_crc, mu32), p15)) & 0x7FFFu;
      if (++idx <= nfull) {
        rx_crc = rv_clmul(rx_crc, 0x25B1u) ^ ctx->rx_bits.blk32[idx];
      } else if (rem) {
        uint32_t chunk = rv_minu(rem, 16u);
        rx_crc = (rx_crc << chunk) ^ ((sh << (32u - rem)) >> (32u - chunk));
        rem -= chunk;
      } else {
        break;
      }
    }

    uint32_t crc_ok = (rx_crc == 0u);
    t_samp += 42u; // ~T(CRC_Delim) + 54 (6 cyc into ACK slot, 28 cyc before Peer sample!)
    while ((int32_t)(bio_cycle() - t_samp) < 0) {}
    bio_set_dir(crc_ok);

    // Save sh & tot during idle ACK hold for cold tail-word packing in can_run_passive_rx!
    ctx->arb_info[1] = sh;
    ctx->arb_info[2] = tot;

    t_samp += 40u; // ~T(CRC_Delim) + 94 (2 cyc before ACK Delimiter!)
    while ((int32_t)(bio_cycle() - t_samp) < 0) {}
    bio_set_dir(0u);

    if (step) return 1u | (crc_ok << 2);
    step = 48u;
    IO_CFG = ctx->c_iocfg;
  }
}

// -----------------------------------------------------------------------------
// Cold helpers (in normal .text): Bit-packed CAN 2.0B TX + 5-bit stuffing
//   + Zbkc CLMUL CRC-15 + CAN 2.0A/2.0B RX unpacking + Passive Idle RX
// -----------------------------------------------------------------------------
static inline void pbit_set(uint8_t *buf, uint32_t idx, uint32_t v) {
  if (v) buf[idx >> 3] |=  (uint8_t)(1u << (idx & 7u));
  else   buf[idx >> 3] &= (uint8_t)~(1u << (idx & 7u));
}

static inline uint32_t pbit_get(const uint8_t *buf, uint32_t idx) {
  return ((uint32_t)buf[idx >> 3] >> (idx & 7u)) & 1u;
}

static void can_pack_tx(can_ctx_t *ctx, uint32_t ext_id, const uint8_t *data, uint8_t dlc) {
  uint32_t w0 = (((ext_id >> 18) & 0x7FFu) << 20) |
                (3u << 18) |
                (ext_id & 0x3FFFFu);
  uint32_t k = 0u;
  for (int i = 31; i >= 0; i--) pbit_set(ctx->rx_bits.blk8, k++, (w0 >> i) & 1u);

  uint32_t ctrl7 = (uint32_t)(dlc & 0xFu);
  for (int i = 6; i >= 0; i--) pbit_set(ctx->rx_bits.blk8, k++, (ctrl7 >> i) & 1u);

  for (uint32_t j = 0; j < (uint32_t)dlc; j++) {
    uint32_t bv = data[j];
    for (int i = 7; i >= 0; i--) pbit_set(ctx->rx_bits.blk8, k++, (bv >> i) & 1u);
  }

  // Compute TX CAN CRC-15 using multi-bit Zbkc CLMUL (up to 16 bits/step!)
  uint32_t crc_bits = k;
  uint16_t crc = 0u;
  for (uint32_t pos = 0; pos < crc_bits; ) {
    uint32_t n = crc_bits - pos;
    if (n > 16u) n = 16u;
    uint32_t val = 0u;
    for (uint32_t j = 0; j < n; j++) val = (val << 1) | pbit_get(ctx->rx_bits.blk8, pos + j);
    crc = tv_can_crc15_step_clmul(crc, (uint16_t)val, n);
    pos += n;
  }
  for (int i = 14; i >= 0; i--) pbit_set(ctx->rx_bits.blk8, k++, (crc >> i) & 1u);

  // Perform 5-bit CAN bit-stuffing & record arb_info[0..41] + arb_sh_hi[0..41]
  // (16-bit CLMUL boundaries at (i+1)&15 == 6 -> covers ALL worst-case ExtID stuffing!)
  uint32_t w = 0u, run = 0u, last = 2u, st_cnt = 0u;
  uint16_t blk_crc = 0u;
  uint32_t blk_sh  = 0u;
  for (uint32_t i = 0; i < k; i++) {
    uint32_t b = pbit_get(ctx->rx_bits.blk8, i);
    uint32_t arb = (i <= 32u) ? 4u : 0u;
    if (w < 42u) {
      ctx->arb_info[w] = (uint32_t)blk_crc | ((i & 0x3Fu) << 15) |
                         ((run & 7u) << 21) | ((last & 1u) << 24) |
                         ((blk_sh & 0x7Fu) << 25);
      ctx->arb_sh_hi[w] = (uint8_t)(blk_sh >> 7);
    }
    ctx->tx_wire[w++] = (uint8_t)(b | arb);
    blk_sh = ((blk_sh << 1) | b) & 0xFFFFu;
    if (((i + 1u) & 15u) == 6u) {
      blk_crc = tv_can_crc15_step_clmul(blk_crc, (uint16_t)blk_sh, 16u);
      blk_sh = 0u;
    }
    if (b == last) run++;
    else { last = b; run = 1u; }
    if (run == 5u) {
      uint32_t sb = b ^ 1u;
      if (w < 42u) {
        ctx->arb_info[w] = (uint32_t)blk_crc | (((i + 1u) & 0x3Fu) << 15) |
                           ((run & 7u) << 21) | ((last & 1u) << 24) |
                           ((blk_sh & 0x7Fu) << 25);
        ctx->arb_sh_hi[w] = (uint8_t)(blk_sh >> 7);
      }
      ctx->tx_wire[w++] = (uint8_t)(sb | 2u);
      last = sb;
      run = 1u;
      st_cnt++;
    }
  }
  ctx->tx_wlen  = (uint8_t)w;
  ctx->tx_stuff = (uint8_t)st_cnt;
  // Fixed-form recessive tail: CRC Delim (w), ACK Slot (w+1), ACK Delim (w+2)
  ctx->tx_wire[w]      = 1u;
  ctx->tx_wire[w + 1u] = 1u;
  ctx->tx_wire[w + 2u] = 1u;
}

// Reconstruct matching arbitration prefix 16-bit chunks from tx_wire[]
static void can_restore_rx_prefix(can_ctx_t *ctx, uint32_t arb_bit) {
  uint32_t k = 0u, sh = 0u;
  for (uint32_t w = 0u; k < arb_bit; w++) {
    uint32_t tw = ctx->tx_wire[w];
    if (!(tw & 2u)) {
      sh = (sh << 1) | (tw & 1u);
      k++;
      if ((k & 15u) == 6u) {
        ctx->rx_bits.blk16[k >> 4] = (uint16_t)sh;
      }
    }
  }
}

static inline __attribute__((always_inline)) uint32_t can_rx_is_ext(const can_ctx_t *ctx) {
  return ctx->rx_mode ? ((ctx->rx_bits.blk32[0] >> 4) & 1u) : 1u;
}

// Extract unstuffed bit `pos` from bit-packed rx_bits (blk16[8] arb-loss OR blk32[4] passive!)
static inline __attribute__((always_inline)) uint32_t can_rx_bit(const can_ctx_t *ctx, uint32_t pos) {
  if (!ctx->rx_mode) {
    if (pos < 6u) return ((uint32_t)ctx->rx_bits.blk16[0] >> (5u - pos)) & 1u;
    uint32_t p = pos - 6u;
    return ((uint32_t)ctx->rx_bits.blk16[1u + (p >> 4)] >> (15u - (p & 15u))) & 1u;
  }
  if (pos < 18u) return (ctx->rx_bits.blk32[0] >> (17u - pos)) & 1u;
  uint32_t p = pos - 18u;
  return (ctx->rx_bits.blk32[1u + (p >> 5)] >> (31u - (p & 31u))) & 1u;
}

__attribute__((noinline, minsize, aligned(128)))
static uint32_t can_unpack_rx_bits(const can_ctx_t *ctx, uint32_t start, uint32_t len) {
  uint32_t v = 0u;
  for (uint32_t i = 0; i < len; i++) v = (v << 1) | can_rx_bit(ctx, start + i);
  return v;
}

static inline uint32_t can_unpack_rx_id(const can_ctx_t *ctx) {
  if (!can_rx_is_ext(ctx)) return can_unpack_rx_bits(ctx, 1u, 11u);
  uint32_t w0 = can_unpack_rx_bits(ctx, 0u, 32u);
  return (((w0 >> 20) & 0x7FFu) << 18) | (w0 & 0x3FFFFu);
}

static inline uint32_t can_unpack_rx_dlc(const can_ctx_t *ctx) {
  return can_unpack_rx_bits(ctx, can_rx_is_ext(ctx) ? 35u : 15u, 4u);
}

__attribute__((noinline, minsize, aligned(128)))
static uint32_t can_count_rx_stuff(const can_ctx_t *ctx) {
  uint32_t tot = (can_rx_is_ext(ctx) ? 54u : 34u) + (can_unpack_rx_dlc(ctx) << 3);
  uint32_t run = 0u, last = 2u, cnt = 0u;
  for (uint32_t i = 0; i < tot; i++) {
    uint32_t b = can_rx_bit(ctx, i);
    if (b == last) run++;
    else { last = b; run = 1u; }
    if (run == 5u) { last = b ^ 1u; run = 1u; cnt++; }
  }
  return cnt;
}

static inline uint32_t can_unpack_rx_u32(const can_ctx_t *ctx) {
  return can_unpack_rx_bits(ctx, can_rx_is_ext(ctx) ? 39u : 19u, 32u);
}

static inline uint32_t can_unpack_rx_u16(const can_ctx_t *ctx) {
  return can_unpack_rx_bits(ctx, can_rx_is_ext(ctx) ? 39u : 19u, 16u);
}

static void uart_emit_sync(uint8_t tag) {
  uart_tx_byte(tag);
  uart_tx_flush();
  delay_cycles(40u);
}

static uint32_t can_run_frame(can_ctx_t *ctx, uint8_t uart_tag) {
  ctx->rx_mode = 0u;
  if (uart_tag) uart_emit_sync(uart_tag);
  IO_CFG = io_cfg_make(1u, 0x00u, 1u, 0u, 0u, 0u);
  uint32_t r = can_tx_or_arb_rx(ctx);
  // Wait ACK Delimiter (1) + EOF (7) + IFS (3) = 11 recessive bits (528 cyc @ 48 MHz)
  delay_cycles(11u * 48u);
  if (r & 1u) can_restore_rx_prefix(ctx, ctx->arb_bit);
  return r;
}

static uint32_t can_run_passive_rx(can_ctx_t *ctx, uint8_t uart_tag) {
  ctx->rx_mode = 1u;
  if (uart_tag) uart_emit_sync(uart_tag);
  WFE_CFG = WFE_CLEAR_CAUSE;
  WFE_CFG = 0u;
  bio_set_mask(0x01u); // Mask QWAIT_UIO_LOW strictly to uio[0] (CAN bus)!
  IO_CFG = io_cfg_make(1u, 0x00u, 1u, 0u, 0u, 0u);
  uint32_t r = can_passive_rx(ctx);
  // Pack any trailing partial 32-bit word (cold path!) for can_unpack_rx_bits()
  uint32_t tot   = ctx->arb_info[2];
  uint32_t nfull = (tot - 18u) >> 5;
  uint32_t r0    = (tot - 18u) & 31u;
  if (r0 && nfull < 3u) ctx->rx_bits.blk32[1u + nfull] = ctx->arb_info[1] << (32u - r0);
  // Wait ACK Delimiter (1) + EOF (7) + IFS (3) = 11 recessive bits (528 cyc @ 48 MHz)
  delay_cycles(11u * 48u);
  return r;
}

int main(void) {
  // Disable speculative I-Cache prefetcher so hot 4-line loop never triggers CS0#!
  QSPI_CACHE_CFG = QSPI_CACHE_CFG | QSPI_PREF_DIS;
  g_can.c_mu    = 0x1F6F4u;
  g_can.c_p15   = 0xC599u;
  g_can.c_iocfg = io_cfg_make(1u, 0xFFu, 1u, 0u, 0u, 0u);
  IO_CFG = g_can.c_iocfg;
  bio_set_mask(0x01u);
  bio_write(0x00u);
  bio_set_dir(0x00u);

  // =========================================================================
  // Scenario 1: Simultaneous Multi-Node Arbitration WIN (0x0ABC1234 vs 0x0ABC123F)
  // =========================================================================
  static const uint8_t s1_data[4] = {0xDE, 0xAD, 0xBE, 0xEF};
  can_pack_tx(&g_can, 0x0ABC1234u, s1_data, 4u);

  uint32_t r1 = can_run_frame(&g_can, 0x51u);
  if (r1 & 1u) return 1;                 // Must WIN arbitration!
  if (!(r1 & 2u)) return 2;              // Must sample Dominant 0 in ACK slot!
  if (g_can.tx_stuff < 2u) return 3;

  // =========================================================================
  // Scenario 2: Simultaneous Arbitration LOSS (0x12345678 vs Peer 0x12345600)
  //             -> Seamless Mid-Frame RX -> CLMUL CRC-15 -> Drive ACK -> Retry WIN
  // =========================================================================
  static const uint8_t s2_data[4] = {0x11, 0x22, 0x33, 0x44};
  can_pack_tx(&g_can, 0x12345678u, s2_data, 4u);

  uint32_t r2 = can_run_frame(&g_can, 0x52u);
  if (!(r2 & 1u)) return 4;              // Must LOSE arbitration -> RX!
  if (g_can.arb_bit != 25u) return 5;    // Exact differing bit: ExtID bit 6 (bit 25)
  if (!(r2 & 4u)) return 6;              // Zbkc CLMUL CRC-15 zero-residue must pass!
  if (!can_rx_is_ext(&g_can)) return 7;
  if (can_unpack_rx_dlc(&g_can) != 4u) return 7;
  if (can_unpack_rx_id(&g_can) != 0x12345600u) return 8;
  if (can_unpack_rx_u32(&g_can) != 0xCAFEBABEu) return 9;
  if (can_count_rx_stuff(&g_can) < 2u) return 10;

  // Automatic Retry of deferred frame 0x12345678 (11 22 33 44) -> Peer RX & ACK!
  uint32_t r3 = can_run_frame(&g_can, 0u);
  if (r3 & 1u) return 11;                // Must WIN arbitration on retry!
  if (!(r3 & 2u)) return 12;             // Must receive Dominant 0 ACK from Peer!
  if (g_can.tx_stuff < 2u) return 13;

  // =========================================================================
  // Scenario 3: Passive Idle RX via QWAIT_UIO_LOW + 11-bit CAN 2.0A Standard Frame!
  //             Peer sends Standard IDE=0, ID=0x321, DLC=2, data=0xCAFE ->
  //             DUT wakes passively, checks CLMUL CRC-15 == 0, drives Dominant ACK!
  // =========================================================================
  uint32_t r4 = can_run_passive_rx(&g_can, 0x53u);
  if (!(r4 & 1u)) return 14;             // Must complete RX!
  if (!(r4 & 4u)) return 15;             // Zbkc CLMUL CRC-15 zero-residue must pass!
  if (can_rx_is_ext(&g_can) != 0u) return 14; // Must detect Standard CAN 2.0A (IDE=0)!
  if (can_unpack_rx_id(&g_can) != 0x321u) return 14;
  if (can_unpack_rx_dlc(&g_can) != 2u) return 14;
  if (can_unpack_rx_u16(&g_can) != 0xCAFEu) return 15;

  return 0;
}
