/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * FROZEN S0 CONTRACT — `SLVS1` Flat-Tape Expr + iv64 Krawczyk Wire ABI
 * Owner: Pillar 3 (`pillar/c-tcb`, L2-3a).
 *
 * Dual-arch (SysV x86-64 + AAPCS64) scalar `f64` + `c0_f64_fma` wire format
 * (NO x86-only AVX2/AVX-512 intrinsics!) modeled on `NumOpt/Spec/WireCsc.lean`
 * (`BWN2`) for verified posterior certification of SolveSpace & Dune 3D
 * nonlinear constraint systems F(y; z) = 0, y in R^m, z in R^{n-m}.
 */
#ifndef LEANQBE_SLVS1_KRAWCZYK_ABI_H
#define LEANQBE_SLVS1_KRAWCZYK_ABI_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SLVS1_MAGIC         0x3153564CUL /* 'SLVS1' little-endian tag (32-bit: '1SVS' / 'SLV1') */
#define SLVS1_VERSION       1U
#define SLVS1_MAX_VARS      2048U
#define SLVS1_MAX_EQS       2048U
#define SLVS1_MAX_NODES     65536U

/* Certificate / return status codes */
#define SLVS1_OK_KRAWCZYK   1ULL /* Certified: residual + Neumann rank + Krawczyk unique root in box */
#define SLVS1_OK_RESIDUAL   2ULL /* Certified: residual |F(x*)| <= eps only (rank/Krawczyk not run) */
#define SLVS1_ERR_BAD_WIRE  3ULL /* Malformed header / bounds / non-topological DAG */
#define SLVS1_ERR_RESIDUAL  4ULL /* Residual exceeds tolerance */
#define SLVS1_ERR_RANK      5ULL /* Neumann ||I - J_y * R||_inf >= 1 (singular / rank deficient) */
#define SLVS1_ERR_KRAWCZYK  6ULL /* Krawczyk box inclusion K([Y]) subset [Y] or kappa < 1 failed */
#define SLVS1_ERR_DOMAIN    7ULL /* Division by interval containing 0 or sqrt of negative interval */
#define SLVS1_ERR_SCRATCH   8ULL /* Caller scratch buffer too small */

/* Flat topological Expr DAG opcodes (zero recursion, true DAG sharing).
 * Every node i may only reference inputs a < i and b < i (topological invariant). */
typedef enum {
  SLVS1_OP_CONST  = 0,  /* constant f64 value = consts[a] */
  SLVS1_OP_PARAM  = 1,  /* parameter variable x[a] (0 <= a < n_vars) */
  SLVS1_OP_ADD    = 2,  /* node[a] + node[b] */
  SLVS1_OP_SUB    = 3,  /* node[a] - node[b] */
  SLVS1_OP_MUL    = 4,  /* node[a] * node[b] */
  SLVS1_OP_DIV    = 5,  /* node[a] / node[b] (fails closed SLVS1_ERR_DOMAIN if 0 in [b]) */
  SLVS1_OP_NEG    = 6,  /* -node[a] */
  SLVS1_OP_SQRT   = 7,  /* sqrt(node[a]) (fails closed SLVS1_ERR_DOMAIN if lo(a) < 0) */
  SLVS1_OP_SQUARE = 8   /* node[a]^2 (tight exact interval squaring!) */
  /* Phase 2 (Arb): SIN=9, COS=10, ASIN=11, ACOS=12 */
} Slvs1Op;

/* 16-byte flat DAG node (zero pointers, cache-friendly, LP64-aligned). */
typedef struct {
  uint32_t op;  /* Slvs1Op */
  uint32_t a;   /* left child node idx, or const/param index */
  uint32_t b;   /* right child node idx (0 for unary/leaf) */
  uint32_t pad; /* must be 0 */
} Slvs1Node;

/* 64-byte wire header at offset 0 of input byte buffer `in_buf`:
 * Followed consecutively by (all 8-byte aligned):
 *   1. Slvs1Node nodes[n_nodes]        (16 * n_nodes bytes)
 *   2. double    consts[n_consts]      (8 * n_consts bytes)
 *   3. uint32_t  eq_roots[m_eqs]       (4 * m_eqs bytes, padded to 8B)
 *   4. uint32_t  free_idx[m_eqs]       (4 * m_eqs bytes, padded to 8B: indices of active vars y)
 *   5. double    x_star[n_vars]        (8 * n_vars bytes: candidate point x* = (y*, z*))
 *   6. double    box_rad[m_eqs]        (8 * m_eqs bytes: Krawczyk half-widths r_i > 0, or uniform)
 *   7. double    R_mat[m_eqs * m_eqs]  (8 * m_eqs * m_eqs bytes: approximate inverse Jacobian R,
 *                                       row-major; omitted when flags & SLVS1_FLAG_RESIDUAL_ONLY) */
#define SLVS1_FLAG_RESIDUAL_ONLY 1U
#define SLVS1_FLAG_CHECK_BOX_GDT 2U /* #certifyBox mode: x_star + x_rad box over fixed params z */

typedef struct {
  uint32_t magic;
  uint32_t version;
  uint32_t flags;
  uint32_t n_vars;
  uint32_t m_eqs;
  uint32_t n_nodes;
  uint32_t n_consts;
  uint32_t pad0;
  double   eps_res;    /* required residual bound |F_i(x*)| <= eps_res */
  double   kappa_max;  /* required contraction cap (< 1.0, e.g. 0.999999) */
  uint64_t total_bytes;/* exact wire byte length for strict bounds checking */
  uint64_t reserved;   /* must be 0 */
} Slvs1Header;

/* 48-byte certified output report written at offset 0 of `out_buf`: */
typedef struct {
  uint64_t status;         /* SLVS1_OK_* or SLVS1_ERR_* */
  uint64_t dof;            /* certified exact DOF = n_vars - m_eqs when status == OK_KRAWCZYK */
  double   max_abs_res;    /* upper bound on max_i |F_i(x*)| */
  double   kappa_inf;      /* upper bound on ||I - R * J_G([Y])||_inf (< 1.0 on OK_KRAWCZYK) */
  double   cert_radius;    /* max_i r_i certified root enclosure radius */
  uint64_t reserved;
} Slvs1CertOut;

/* Target verified C0 entrypoint signature (NativeAbi.buf2Out compatible):
 *   u64 slvs1_check_krawczyk_iv64(const u8 *in_buf, u64 in_len,
 *                                 u8 *scr_buf, u64 scr_len,
 *                                 u8 *out_buf, u64 out_len); */

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_SLVS1_KRAWCZYK_ABI_H */
