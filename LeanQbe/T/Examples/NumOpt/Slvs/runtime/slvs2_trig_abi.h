/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * SLVS2 CONTRACT — Verified Transcendental Trig Extension of Frozen SLVS1 ABI.
 *
 * Extends the 9 algebraic flat-DAG opcodes (SLVS1_OP_CONST..SLVS1_OP_SQUARE, 0..8)
 * with 4 unary transcendental opcodes:
 *   - SLVS2_OP_SIN  = 9   (sin(node[a]))
 *   - SLVS2_OP_COS  = 10  (cos(node[a]))
 *   - SLVS2_OP_ASIN = 11  (asin(node[a]), strict domain guard |node[a]| < 1)
 *   - SLVS2_OP_ACOS = 12  (acos(node[a]), strict domain guard |node[a]| < 1)
 *
 * Wire layout is 100% identical to SLVS1 (64-byte header + aligned payload +
 * 48-byte Slvs1CertOut), distinguished by magic/version:
 *   - (SLVS1_MAGIC, version=1): algebraic-only opcodes 0..8 (backward compatible)
 *   - (SLVS2_MAGIC, version=2): algebraic + trig opcodes 0..12.
 *
 * Exported pure-GPR dual-arch (Amd64 + Arm64 Realization byteSem) symbols:
 *   - leanqbe_slvs2_expected_bytes
 *   - leanqbe_slvs2_scratch_bytes
 *   - leanqbe_slvs2_check_krawczyk_iv64
 */
#ifndef LEANQBE_SLVS2_TRIG_ABI_H
#define LEANQBE_SLVS2_TRIG_ABI_H

#include "slvs1_krawczyk_abi.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SLVS2_MAGIC         0x3253564CUL /* 'SLV2' little-endian tag */
#define SLVS2_VERSION       2U

typedef enum {
  SLVS2_OP_SIN  = 9,   /* sin(node[a]) */
  SLVS2_OP_COS  = 10,  /* cos(node[a]) */
  SLVS2_OP_ASIN = 11,  /* asin(node[a]); fails closed SLVS1_ERR_DOMAIN unless |node[a]| < 1 */
  SLVS2_OP_ACOS = 12   /* acos(node[a]); fails closed SLVS1_ERR_DOMAIN unless |node[a]| < 1 */
} Slvs2TrigOp;

#ifdef SLVS2_LINK_VERIFIED_OBJ
extern uint64_t leanqbe_slvs2_expected_bytes(
    uint64_t flags, uint64_t n_vars, uint64_t m_eqs,
    uint64_t n_nodes, uint64_t n_consts, uint64_t n_guards);

extern uint64_t leanqbe_slvs2_scratch_bytes(
    uint64_t flags, uint64_t n_vars, uint64_t m_eqs, uint64_t n_nodes);

extern uint64_t leanqbe_slvs2_check_krawczyk_iv64(
    const uint8_t *in_buf, uint64_t in_len,
    uint8_t *scr_buf, uint64_t scr_len,
    uint8_t *out_buf, uint64_t out_len);
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_SLVS2_TRIG_ABI_H */
