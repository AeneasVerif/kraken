/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Optional SPI Protocol Companion Header (`qz_spi_helper.h`)
 * Kept separate from universal core `qz_sim_abi.h` so `DualArchCertKit` certifies
 * one minimal ABI for both Tiny Silicon and Mixed-Signal designs.
 */

#ifndef QUARTZ_SPI_HELPER_H
#define QUARTZ_SPI_HELPER_H

#include "qz_sim_abi.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct qz_spi_pins_t {
  uint32_t sig_cs_n;
  uint32_t sig_sclk;
  uint32_t sig_mosi;
  uint32_t sig_miso;
  uint32_t dom_sclk_pos; /* posedge spi_sclk domain id */
  uint32_t dom_sclk_neg; /* negedge spi_sclk domain id (UINT32_MAX if none) */
  uint32_t dom_sys_clk;  /* optional sys clk domain id (UINT32_MAX if async) */
  uint32_t sys_ticks_per_half_sclk;
} qz_spi_pins_t;

static inline int qz_spi_pin_valid_u64(const void* ctx, uint32_t sig_id) {
  const qz_signal_desc_t* info = qz_signal_info(ctx, sig_id);
  return info != NULL && info->width >= 1U && info->width <= 64U;
}

static inline void qz_spi_drive_known(void* ctx, uint32_t sig_id, uint64_t val) {
  uint64_t zero = 0U;
  qz_set_bits(ctx, sig_id, &val);
  if (qz_is_4state(ctx)) qz_set_xmask(ctx, sig_id, &zero);
}

/* Execute an N-bit MSB-first SPI Mode-0 transaction (e.g. 24-bit SiGeLink frame). */
static inline uint64_t qz_spi_xfer_n(
    void* ctx, const qz_spi_pins_t* p, uint64_t tx_word, uint32_t nbits) {
  if (!ctx || !p || nbits == 0U || nbits > 64U) return 0U;
  if (!qz_spi_pin_valid_u64(ctx, p->sig_cs_n) ||
      !qz_spi_pin_valid_u64(ctx, p->sig_sclk) ||
      !qz_spi_pin_valid_u64(ctx, p->sig_mosi) ||
      !qz_spi_pin_valid_u64(ctx, p->sig_miso)) {
    return 0U;
  }
  uint64_t rx = 0U;
  qz_spi_drive_known(ctx, p->sig_cs_n, 0U);
  qz_spi_drive_known(ctx, p->sig_sclk, 0U);
  qz_apply_async_resets(ctx);
  qz_eval_comb(ctx);

  for (uint32_t i = 0; i < nbits; ++i) {
    uint64_t bit = (tx_word >> (nbits - 1U - i)) & UINT64_C(1);
    qz_spi_drive_known(ctx, p->sig_mosi, bit);
    qz_eval_comb(ctx);

    /* Sample Mode-0 MISO right before rising SCLK edge (matches SPI Mode-0 setup) */
    uint64_t miso = 0U;
    qz_get_bits(ctx, p->sig_miso, &miso);
    rx = (rx << 1) | (miso & UINT64_C(1));

    /* Rising edge of SCLK */
    qz_spi_drive_known(ctx, p->sig_sclk, 1U);
    qz_tick_domain(ctx, p->dom_sclk_pos);
    if (p->dom_sys_clk != UINT32_MAX) {
      for (uint32_t k = 0; k < p->sys_ticks_per_half_sclk; ++k) {
        qz_tick_domain(ctx, p->dom_sys_clk);
      }
    }
    qz_eval_comb(ctx);

    /* Falling edge of SCLK */
    qz_spi_drive_known(ctx, p->sig_sclk, 0U);
    if (p->dom_sclk_neg != UINT32_MAX) {
      qz_tick_domain(ctx, p->dom_sclk_neg);
    }
    if (p->dom_sys_clk != UINT32_MAX) {
      for (uint32_t k = 0; k < p->sys_ticks_per_half_sclk; ++k) {
        qz_tick_domain(ctx, p->dom_sys_clk);
      }
    }
    qz_eval_comb(ctx);
  }

  qz_spi_drive_known(ctx, p->sig_cs_n, 1U);
  qz_apply_async_resets(ctx);
  qz_eval_comb(ctx);
  return rx;
}

static inline uint32_t qz_spi_xfer24(
    void* ctx, const qz_spi_pins_t* p, uint32_t tx24) {
  return (uint32_t)qz_spi_xfer_n(ctx, p, (uint64_t)tx24, 24U);
}

#ifdef __cplusplus
}
#endif

#endif /* QUARTZ_SPI_HELPER_H */
