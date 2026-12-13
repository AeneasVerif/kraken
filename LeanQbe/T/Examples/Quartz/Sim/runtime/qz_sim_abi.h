/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * QuartzSim Core Flat C ABI (`qz_sim_abi.h`)
 * Minimal, universal, CXXRTL-inspired C ABI shared across:
 *   - BitInt23 fast C++23 backend
 *   - Bits4X compiled 4-state backend (IEEE 1364 X/Z)
 *   - C0Limb / LeanQbe DualArchCertKit verified native x86-64/AArch64 binaries
 *   - Python ctypes (`QuartzCtypesTransport`)
 *   - Synchronous ngspice-47 XSPICE `d_cosim` bridge
 *
 * Domain-specific protocol helpers (e.g. `qz_spi_xfer24`) live in optional
 * companion headers (`qz_spi_helper.h`), keeping this core ABI universal.
 */

#ifndef QUARTZ_SIM_ABI_H
#define QUARTZ_SIM_ABI_H

#include <stddef.h>
#include <stdint.h>

#if defined(__GNUC__) || defined(__clang__)
#define QZ_ABI_EXPORT __attribute__((visibility("default")))
#else
#define QZ_ABI_EXPORT
#endif

#ifdef __cplusplus
extern "C" {
#endif

typedef enum qz_signal_kind_t {
  QZ_SIG_INPUT    = 0,
  QZ_SIG_OUTPUT   = 1,
  QZ_SIG_REG      = 2,
  QZ_SIG_WIRE     = 3,
  QZ_SIG_BLACKBOX = 4
} qz_signal_kind_t;

typedef struct qz_signal_desc_t {
  const char* name;
  uint32_t    id;
  uint32_t    width;
  uint32_t    kind;      /* qz_signal_kind_t */
  uint32_t    domain_id; /* UINT32_MAX if combinational / non-reg */
  uint32_t    flags;     /* bit 0: is_cdc_sync, bit 1: has_async_reset */
} qz_signal_desc_t;

typedef struct qz_domain_desc_t {
  const char* name;
  uint32_t    id;
  uint32_t    edge;      /* 0 = posedge, 1 = negedge */
  uint32_t    has_icg;   /* 1 if gated by an ICG enable slot */
} qz_domain_desc_t;

typedef void (*qz_bb_fn_t)(void* ctx, uint32_t bb_id, void* user);
typedef void (*qz_analog_cb_t)(void* ctx, uint64_t t_fs, void* user);

/* Lifecycle & O(1) POD Snapshot/Restore (e.g. 32-phase RST360, XSPICE rollback) */
void*    qz_create(void);
void     qz_destroy(void* ctx);
void     qz_reset_state(void* ctx);
size_t   qz_state_bytes(const void* ctx);
void     qz_snapshot(const void* ctx, void* dst_buf);
void     qz_restore(void* ctx, const void* src_buf);

/* Multi-Clock (Coincident NBA Semantics) / Async-Reset / Clockless Execution */
void     qz_eval_comb(void* ctx);
void     qz_apply_async_resets(void* ctx);
/* Partial-reset subset injection (e.g. RST360): if reg_mask != NULL, only reg i
 * with ((reg_mask[i/64] >> (i%64)) & 1) != 0 receives its asserted async reset. */
void     qz_apply_async_resets_mask(
             void* ctx, const uint64_t* reg_mask, uint32_t n_words);
void     qz_eval_domain_next(void* ctx, uint32_t dom_id);
void     qz_commit_domain(void* ctx, uint32_t dom_id);
void     qz_tick_domains_mask(void* ctx, uint64_t dom_mask);

static inline void qz_tick_domain(void* ctx, uint32_t dom_id) {
  qz_tick_domains_mask(ctx, (dom_id < 64U) ? (UINT64_C(1) << dom_id) : 0U);
}

/* Reflection (CXXRTL-style debug_items) + Fast Batch Helper */
uint32_t                qz_num_domains(const void* ctx);
const qz_domain_desc_t* qz_domain_info(const void* ctx, uint32_t idx);
uint32_t                qz_num_signals(const void* ctx);
const qz_signal_desc_t* qz_signal_info(const void* ctx, uint32_t idx);
int32_t                 qz_find_signal(const void* ctx, const char* name);

void     qz_get_bits(const void* ctx, uint32_t sig_id, uint64_t* dst_limbs);
/* In 4-state (Bits4X) builds, `qz_set_bits` writes a fully known value (clearing
 * xmask to 0); call `qz_set_bits` BEFORE `qz_set_xmask` to apply partial X bits. */
void     qz_set_bits(void* ctx, uint32_t sig_id, const uint64_t* src_limbs);

/* 4-State (Bits4X) X-mask accessors; no-op / writes zeros in 2-state builds */
int      qz_is_4state(const void* ctx);
void     qz_get_xmask(const void* ctx, uint32_t sig_id, uint64_t* dst_limbs);
void     qz_set_xmask(void* ctx, uint32_t sig_id, const uint64_t* src_limbs);

/* Tight single-domain & multi-domain batch cycle runners */
void     qz_run_cycles(void* ctx, uint32_t dom_id, uint64_t n_cycles);
void     qz_run_cycles_mask(void* ctx, uint64_t dom_mask, uint64_t n_cycles);

/* Event-Time AMS Scheduler (femtosecond precision; uint64_t -> ~213 days @ 1 fs) */
void     qz_register_blackbox(void* ctx, uint32_t bb_id, qz_bb_fn_t cb, void* user);
void     qz_add_clock(void* ctx, uint32_t dom_id, uint64_t half_period_fs, int64_t phase_fs);
void     qz_clear_clocks(void* ctx);
uint64_t qz_get_time_fs(const void* ctx);
void     qz_set_time_fs(void* ctx, uint64_t t_fs);
void     qz_step_until_fs(void* ctx, uint64_t target_t_fs, qz_analog_cb_t cb, void* user);

/* Optional CDC Fault Injection (compiled out unless -DQZ_CDC_FUZZ) */
void     qz_set_cdc_fuzz(void* ctx, uint64_t seed, uint64_t aperture_fs, uint32_t prob_ppm);

/* Optional VCD Waveform Dump (zero overhead when unopened) */
int      qz_vcd_open(void* ctx, const char* path);
void     qz_vcd_dump(void* ctx, uint64_t t_fs);
void     qz_vcd_close(void* ctx);

#ifdef __cplusplus
}
#endif

#endif /* QUARTZ_SIM_ABI_H */
