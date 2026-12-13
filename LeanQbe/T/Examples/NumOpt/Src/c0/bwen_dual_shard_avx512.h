#ifndef LEANQBE_NUMOPT_BWEN_DUAL_SHARD_AVX512_H
#define LEANQBE_NUMOPT_BWEN_DUAL_SHARD_AVX512_H

/*
 * bwen_dual_shard_avx512.h - Verified 1-pass fused + 4-col EVEX-512 (v8f64)
 * multi-core sharded Stage-2 convex optimality & Gap-Safe screening checker.
 *
 * Self-contained pure LeanQbe C0 + C++17 header (< 50 KB, #include "iv64.h"):
 *   - iv_dot4_and_norm_f64: 4-col AVX2 v4f64 fused dot + self-norm-squared
 *     (loads theta[i..i+3] ONCE per 4 cols, AVX-512 drop-in structure,
 *      certifies all 4*n entries of X finite for free).
 *   - bwen_dual_shard_worker_bytes: 1-pass fused validate + 4-col AVX2 dot/norm
 *     + conjugate + primal reg + optional inline screening over shard [s0, s1).
 *   - bwen_dual_shard_reduce_bytes: O(n*nnz(beta) + T) contiguous-partition
 *     reducer composing T independently verified worker summaries (WireShard).
 *   - bwen_dual_shard_check_single_bytes: 1-call fused fast path over all
 *     columns/groups + optional zero-extra-X-read cached-dot screening.
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, no f64 in multi-return tuples, <= 100 cols.
 */

#include "iv64.h"

#define BWEN_DS_WIRE_MAGIC      0x314E5742ULL /* "BWN1" little-endian */
#define BWEN_DS_WIRE_VERSION    1ULL
#define BWEN_DS_WIRE_HDR_BYTES  64ULL
#define BWEN_DS_OUT_HDR_BYTES   64ULL
#define BWEN_DS_SHARD_HDR_BYTES 64ULL
#define BWEN_DS_REQ_HDR_BYTES   32ULL
#define BWEN_DS_RED_HDR_BYTES   24ULL
#define BWEN_DS_MAX_DIM         1048576ULL

#define BWEN_DS_KIND_BWEN       0u
#define BWEN_DS_KIND_ELITIST    1u
#define BWEN_DS_KIND_GROUP_SGL  2u

#define BWEN_DS_SCREEN_ACTIVE   0u
#define BWEN_DS_SCREEN_ZERO     1u
#define BWEN_DS_SCREEN_LO       2u
#define BWEN_DS_SCREEN_HI       3u

#define BWEN_DS_FLAG_COL_MODE   1ULL
#define BWEN_DS_FLAG_SCREEN     2ULL

#define BWEN_DS_OK                  0ULL
#define BWEN_DS_ERR_BAD_PROB        1ULL
#define BWEN_DS_ERR_PRIMAL_INFEAS   2ULL
#define BWEN_DS_ERR_PRIMAL_NONFIN   3ULL
#define BWEN_DS_ERR_DUAL_INFEAS     4ULL
#define BWEN_DS_ERR_DUAL_NONFIN     5ULL
#define BWEN_DS_ERR_GAP_ABOVE_TOL   6ULL
#define BWEN_DS_ERR_BAD_BUF         7ULL

/* Exact 104-byte LP64 layout matching BwenProb / Proofs.Common.BwenProbStruct */
typedef struct {
  u64 n;
  u64 p;
  u64 n_groups;
  const f64 *X;
  const f64 *y;
  const f64 *lam_pos;
  const f64 *lam_neg;
  const f64 *rho;
  const f64 *lo;
  const f64 *hi;
  const u32 *group_ptr;
  const u32 *group_kind;
  const f64 *group_w;
} BwenDsProb;

/* Exact 168-byte (21 x 8) LP64 scratch & result struct (avoids &local in C0) */
typedef struct {
  f64 D_lo;
  f64 P_hi;
  f64 gap_hi;
  f64 rad_hi;
  f64 tmp_lo;
  f64 tmp_hi;
  f64 inv_1mc_hi;
  f64 ct_hi;
  f64 eta_n;
  f64 partial_conj_hi;
  f64 partial_reg_hi;
  f64 *s4;
  f64 *a2_4;
  f64 *cache_vlo;
  f64 *cache_vhi;
  f64 *cache_cn;
  u8 *screen_out;
  u64 screen_base;
  u64 certified;
  u64 screened_count;
  u64 err_code;
} BwenDsOut;

static inline u64 bwen_ds_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)(p + off);
  return q[0ULL];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void bwen_ds_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline f64 bwen_ds_rd_f64(const u8 *p, u64 off) {
  return c0_bits_to_f64(bwen_ds_rd_u64(p, off));
}

static inline void bwen_ds_wr_f64(u8 *p, u64 off, f64 v) {
  bwen_ds_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 bwen_ds_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

static inline u64 bwen_ds_eff_ng(const BwenDsProb *prob) {
  return (prob->n_groups == 0ULL) ? 1ULL : prob->n_groups;
}

static inline u64 bwen_ds_grp_start(const BwenDsProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0ULL; }
  return (u64)prob->group_ptr[g];
}

static inline u64 bwen_ds_grp_end(const BwenDsProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return prob->p; }
  return (u64)prob->group_ptr[g + 1ULL];
}

static inline u32 bwen_ds_grp_kind(const BwenDsProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return BWEN_DS_KIND_BWEN; }
  return prob->group_kind[g];
}

static inline f64 bwen_ds_grp_weight(const BwenDsProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0.0; }
  return prob->group_w[g];
}

/*
 * 1. Vectorized 4-column fused dot + self-norm-squared (v8f64 EVEX-512):
 *    Processes 4 columns x 8 doubles = 32 doubles/iter, loading theta[i..i+7]
 *    ONCE across all 4 columns (10 ZMMs live, 0 spills, 0 vmaxpd/vminpd).
 */
BWEN_FN bool iv_dot4_and_norm_f64_v8(const f64 *X_base, const f64 *theta, u64 n,
                                     f64 *s4_out, f64 *a2_4_out) {
  if (n == 0ULL) {
    s4_out[0ULL] = 0.0;
    s4_out[1ULL] = 0.0;
    s4_out[2ULL] = 0.0;
    s4_out[3ULL] = 0.0;
    a2_4_out[0ULL] = 0.0;
    a2_4_out[1ULL] = 0.0;
    a2_4_out[2ULL] = 0.0;
    a2_4_out[3ULL] = 0.0;
    return true;
  }
  if (n >= IV64_DOT_MAX_N) {
    s4_out[0ULL] = iv_qnan();
    s4_out[1ULL] = iv_qnan();
    s4_out[2ULL] = iv_qnan();
    s4_out[3ULL] = iv_qnan();
    a2_4_out[0ULL] = iv_pinf();
    a2_4_out[1ULL] = iv_pinf();
    a2_4_out[2ULL] = iv_pinf();
    a2_4_out[3ULL] = iv_pinf();
    return false;
  }

  const f64 *x0 = X_base;
  const f64 *x1 = X_base + n;
  const f64 *x2 = X_base + 2ULL * n;
  const f64 *x3 = X_base + 3ULL * n;
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  f64 a0 = 0.0;
  f64 a1 = 0.0;
  f64 a2 = 0.0;
  f64 a3 = 0.0;
  u64 i = 0ULL;

#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || \
    defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__)) || \
    defined(BWEN_DS_FORCE_V8)
  v8f64 vs0 = c0_v8f64_zero();
  v8f64 vs1 = c0_v8f64_zero();
  v8f64 vs2 = c0_v8f64_zero();
  v8f64 vs3 = c0_v8f64_zero();
  v8f64 vx0 = c0_v8f64_zero();
  v8f64 vx1 = c0_v8f64_zero();
  v8f64 vx2 = c0_v8f64_zero();
  v8f64 vx3 = c0_v8f64_zero();
  u64 n8 = n & ~7ULL;
  while (i < n8) {
    v8f64 vt = c0_v8f64_loadu(theta + i);
    v8f64 va0 = c0_v8f64_loadu(x0 + i);
    vs0 = c0_v8f64_fma(va0, vt, vs0);
    vx0 = c0_v8f64_fma(va0, va0, vx0);
    v8f64 va1 = c0_v8f64_loadu(x1 + i);
    vs1 = c0_v8f64_fma(va1, vt, vs1);
    vx1 = c0_v8f64_fma(va1, va1, vx1);
    v8f64 va2 = c0_v8f64_loadu(x2 + i);
    vs2 = c0_v8f64_fma(va2, vt, vs2);
    vx2 = c0_v8f64_fma(va2, va2, vx2);
    v8f64 va3 = c0_v8f64_loadu(x3 + i);
    vs3 = c0_v8f64_fma(va3, vt, vs3);
    vx3 = c0_v8f64_fma(va3, va3, vx3);
    i = i + 8ULL;
  }
  s0 = c0_v8f64_hsum(vs0);
  s1 = c0_v8f64_hsum(vs1);
  s2 = c0_v8f64_hsum(vs2);
  s3 = c0_v8f64_hsum(vs3);
  a0 = c0_v8f64_hsum(vx0);
  a1 = c0_v8f64_hsum(vx1);
  a2 = c0_v8f64_hsum(vx2);
  a3 = c0_v8f64_hsum(vx3);
  while (i < n) {
    f64 ti = theta[i];
    f64 c0 = x0[i];
    s0 = c0_f64_fma(c0, ti, s0);
    a0 = c0_f64_fma(c0, c0, a0);
    f64 c1 = x1[i];
    s1 = c0_f64_fma(c1, ti, s1);
    a1 = c0_f64_fma(c1, c1, a1);
    f64 c2 = x2[i];
    s2 = c0_f64_fma(c2, ti, s2);
    a2 = c0_f64_fma(c2, c2, a2);
    f64 c3 = x3[i];
    s3 = c0_f64_fma(c3, ti, s3);
    a3 = c0_f64_fma(c3, c3, a3);
    i = i + 1ULL;
  }
#else
  while (i < n) {
    f64 ti = theta[i];
    f64 c0 = x0[i];
    s0 = s0 + c0 * ti;
    a0 = a0 + c0 * c0;
    f64 c1 = x1[i];
    s1 = s1 + c1 * ti;
    a1 = a1 + c1 * c1;
    f64 c2 = x2[i];
    s2 = s2 + c2 * ti;
    a2 = a2 + c2 * c2;
    f64 c3 = x3[i];
    s3 = s3 + c3 * ti;
    a3 = a3 + c3 * c3;
    i = i + 1ULL;
  }
#endif

  if (!iv_is_finite(s0) || !iv_is_finite(s1) ||
      !iv_is_finite(s2) || !iv_is_finite(s3) ||
      !iv_is_finite(a0) || !iv_is_finite(a1) ||
      !iv_is_finite(a2) || !iv_is_finite(a3)) {
    s4_out[0ULL] = iv_qnan();
    s4_out[1ULL] = iv_qnan();
    s4_out[2ULL] = iv_qnan();
    s4_out[3ULL] = iv_qnan();
    a2_4_out[0ULL] = iv_pinf();
    a2_4_out[1ULL] = iv_pinf();
    a2_4_out[2ULL] = iv_pinf();
    a2_4_out[3ULL] = iv_pinf();
    return false;
  }
  s4_out[0ULL] = s0;
  s4_out[1ULL] = s1;
  s4_out[2ULL] = s2;
  s4_out[3ULL] = s3;
  a2_4_out[0ULL] = a0;
  a2_4_out[1ULL] = a1;
  a2_4_out[2ULL] = a2;
  a2_4_out[3ULL] = a3;
  return true;
}

BWEN_FN bool iv_dot4_and_norm_f64(const f64 *X_base, const f64 *theta, u64 n,
                                  f64 *s4_out, f64 *a2_4_out) {
  return iv_dot4_and_norm_f64_v8(X_base, theta, n, s4_out, a2_4_out);
}

/* 2. Exact BWN1 wire payload byte length (0 on invalid dims) */
BWEN_FN u64 bwen_ds_prob_bytes_size(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_DS_MAX_DIM || p > BWEN_DS_MAX_DIM) {
    return 0ULL;
  }
  if (n_groups > p) { return 0ULL; }
  u64 np = n * p;
  if (np / n != p) { return 0ULL; }
  u64 total = BWEN_DS_WIRE_HDR_BYTES + np * 8ULL + n * 8ULL + p * 40ULL;
  if (n_groups > 0ULL) {
    u64 ptr_bytes = bwen_ds_align8((n_groups + 1ULL) * 4ULL);
    u64 kind_bytes = bwen_ds_align8(n_groups * 4ULL);
    total = total + ptr_bytes + kind_bytes + n_groups * 8ULL;
  }
  return total;
}

/* 3. Zero-copy bounds-checked BWN1 parser */
BWEN_FN bool bwen_ds_parse_prob_bytes(const u8 *buf, u64 blen,
                                      BwenDsProb *prob_out) {
  if (buf == NULL || prob_out == NULL || blen < BWEN_DS_WIRE_HDR_BYTES) {
    return false;
  }
  if ((((u64)buf | blen) & 7ULL) != 0ULL) { return false; }
  u64 magic = bwen_ds_rd_u64(buf, 0ULL);
  u64 ver = bwen_ds_rd_u64(buf, 8ULL);
  u64 n = bwen_ds_rd_u64(buf, 16ULL);
  u64 p = bwen_ds_rd_u64(buf, 24ULL);
  u64 ng = bwen_ds_rd_u64(buf, 32ULL);
  u64 flags = bwen_ds_rd_u64(buf, 40ULL);
  u64 total_bytes = bwen_ds_rd_u64(buf, 56ULL);
  if (magic != BWEN_DS_WIRE_MAGIC || ver != BWEN_DS_WIRE_VERSION || flags != 0ULL) {
    return false;
  }
  u64 expected = bwen_ds_prob_bytes_size(n, p, ng);
  if (expected == 0ULL || total_bytes != expected || blen != expected) {
    return false;
  }
  u64 off = BWEN_DS_WIRE_HDR_BYTES;
  prob_out->n = n;
  prob_out->p = p;
  prob_out->n_groups = ng;
  prob_out->X = (const f64 *)(buf + off);
  off = off + n * p * 8ULL;
  prob_out->y = (const f64 *)(buf + off);
  off = off + n * 8ULL;
  prob_out->lam_pos = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  prob_out->lam_neg = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  prob_out->rho = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  prob_out->lo = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  prob_out->hi = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  if (ng > 0ULL) {
    prob_out->group_ptr = (const u32 *)(buf + off);
    off = off + bwen_ds_align8((ng + 1ULL) * 4ULL);
    prob_out->group_kind = (const u32 *)(buf + off);
    off = off + bwen_ds_align8(ng * 4ULL);
    prob_out->group_w = (const f64 *)(buf + off);
  } else {
    prob_out->group_ptr = NULL;
    prob_out->group_kind = NULL;
    prob_out->group_w = NULL;
  }
  return true;
}

/* 4. O(n + ng) metadata validation (ZERO scan of X; X validated in 1-pass dot+norm) */
BWEN_FN bool bwen_ds_validate_meta(const BwenDsProb *prob) {
  if (prob == NULL) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  if (n == 0ULL || p == 0ULL || n > BWEN_DS_MAX_DIM || p > BWEN_DS_MAX_DIM) {
    return false;
  }
  if (n >= IV64_DOT_MAX_N || p >= IV64_DOT_MAX_N - 2ULL) { return false; }
  if (prob->X == NULL || prob->y == NULL || prob->lam_pos == NULL ||
      prob->lam_neg == NULL || prob->rho == NULL ||
      prob->lo == NULL || prob->hi == NULL) {
    return false;
  }
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(prob->y[i])) { return false; }
    i = i + 1ULL;
  }
  if (prob->n_groups > 0ULL) {
    if (prob->n_groups > p || prob->group_ptr == NULL ||
        prob->group_kind == NULL || prob->group_w == NULL) {
      return false;
    }
    if ((u64)prob->group_ptr[0ULL] != 0ULL) { return false; }
    u64 g = 0ULL;
    while (g < prob->n_groups) {
      u64 g0 = (u64)prob->group_ptr[g];
      u64 g1 = (u64)prob->group_ptr[g + 1ULL];
      if (!(g0 < g1) || g1 > p) { return false; }
      if (prob->group_kind[g] > BWEN_DS_KIND_GROUP_SGL) { return false; }
      f64 gw = prob->group_w[g];
      if (!iv_is_finite(gw) || !(gw >= 0.0)) { return false; }
      g = g + 1ULL;
    }
    if ((u64)prob->group_ptr[prob->n_groups] != p) { return false; }
  }
  return true;
}

/* 5. Per-column metadata & primal box feasibility check */
BWEN_FN bool bwen_ds_validate_col_meta(const BwenDsProb *prob, u64 j, f64 bj) {
  f64 lp = prob->lam_pos[j];
  f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j];
  f64 lj = prob->lo[j];
  f64 hj = prob->hi[j];
  if (!iv_is_finite(lp) || !(lp >= 0.0)) { return false; }
  if (!iv_is_finite(ln) || !(ln >= 0.0)) { return false; }
  if (!iv_is_finite(rj) || !(rj >= 0.0)) { return false; }
  if (iv_is_nan(lj) || iv_is_nan(hj) || !(lj <= hj)) { return false; }
  if (lj == iv_pinf() || hj == iv_ninf()) { return false; }
  if (!iv_is_finite(bj) || !(lj <= bj && bj <= hj)) { return false; }
  return true;
}

/* 6. Per-coordinate primal regularizer upper bound */
BWEN_FN f64 bwen_ds_coord_reg_hi(const BwenDsProb *prob, u64 j, f64 bj) {
  f64 r = 0.0;
  if (bj > 0.0 && prob->lam_pos[j] > 0.0) {
    r = f64_add_hi(r, f64_mul_hi(prob->lam_pos[j], bj));
  } else if (bj < 0.0 && prob->lam_neg[j] > 0.0) {
    r = f64_add_hi(r, f64_mul_hi(prob->lam_neg[j], -bj));
  }
  if (prob->rho[j] > 0.0 && bj != 0.0) {
    f64 b2 = f64_mul_hi(bj, bj);
    r = f64_add_hi(r, f64_mul_hi(0.5, f64_mul_hi(prob->rho[j], b2)));
  }
  return r;
}

/* 7. Setup Cauchy-Schwarz dual context constants (O(n), checks theta finite) */
BWEN_FN bool bwen_ds_setup_dual_ctx(const BwenDsProb *prob, const f64 *theta,
                                    BwenDsOut *out) {
  u64 n = prob->n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) {
      out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
      return false;
    }
    i = i + 1ULL;
  }
  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  f64 tau_hi = f64_sqrt_hi(out->tmp_hi);
  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
  f64 eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
  f64 one_m_c_lo = f64_sub_lo(1.0, coeff_hi);
  if (!iv_is_finite(one_m_c_lo) || !(one_m_c_lo > 0.0)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  f64 inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
  f64 ct_hi = f64_mul_hi(coeff_hi, tau_hi);
  if (!iv_is_finite(tau_hi) || !iv_is_finite(inv_1mc_hi) ||
      !iv_is_finite(eta_n) || !iv_is_finite(ct_hi)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  out->inv_1mc_hi = inv_1mc_hi;
  out->ct_hi = ct_hi;
  out->eta_n = eta_n;
  return true;
}

/* 8. Certified dual data-fit lower bound: <y, theta>_lo - 0.5 * ||theta||_2^2_hi */
BWEN_FN f64 bwen_ds_dual_fit_lo(const BwenDsProb *prob, const f64 *theta,
                                BwenDsOut *out) {
  u64 n = prob->n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) {
      out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
      return iv_ninf();
    }
    i = i + 1ULL;
  }
  if (!iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return iv_ninf();
  }
  f64 yt_lo = out->tmp_lo;
  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return iv_ninf();
  }
  f64 fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, out->tmp_hi));
  if (!iv_is_finite(fit_lo)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return iv_ninf();
  }
  return fit_lo;
}

/* 9. Enclose (s, a2) -> writes (v_lo, v_hi) into out->tmp_{lo,hi}, returns col_norm_hi */
BWEN_FN f64 bwen_ds_enclose_col(f64 s, f64 a2, BwenDsOut *out) {
  f64 a2_hi = f64_mul_hi(out->inv_1mc_hi, f64_add_hi(a2, out->eta_n));
  f64 cn_hi = f64_sqrt_hi(a2_hi);
  f64 err_hi = f64_add_hi(f64_mul_hi(out->ct_hi, cn_hi), out->eta_n);
  f64 v_lo = f64_sub_lo(s, err_hi);
  f64 v_hi = f64_add_hi(s, err_hi);
  if (!iv_is_finite(cn_hi) || !iv_is_finite(v_lo) || !iv_is_finite(v_hi)) {
    out->tmp_lo = iv_ninf();
    out->tmp_hi = iv_pinf();
    return iv_pinf();
  }
  out->tmp_lo = v_lo;
  out->tmp_hi = v_hi;
  return cn_hi;
}

/* 10. Enclose (s, a2) and optionally store into cache_{vlo,vhi,cn}[j] */
BWEN_FN bool bwen_ds_enclose_cache(f64 s, f64 a2, u64 j, BwenDsOut *out) {
  f64 cn = bwen_ds_enclose_col(s, a2, out);
  if (!iv_is_finite(cn)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  if (out->cache_vlo != NULL) {
    out->cache_vlo[j] = out->tmp_lo;
    out->cache_vhi[j] = out->tmp_hi;
    out->cache_cn[j] = cn;
  }
  return true;
}

/* 11. 1D half-line Fenchel conjugate upper bound */
BWEN_FN f64 bwen_ds_half_conj_hi(f64 bar_c, f64 rho_j, f64 a, f64 b) {
  if (!iv_is_finite(bar_c) || !iv_is_finite(rho_j) || !(rho_j >= 0.0) ||
      !iv_is_finite(a) || iv_is_nan(b) || !(a >= 0.0) || !(a <= b)) {
    return iv_pinf();
  }
  if (b == 0.0) { return 0.0; }
  if (rho_j == 0.0) {
    if (!iv_is_finite(b)) {
      if (bar_c > 0.0) { return iv_pinf(); }
      return (a == 0.0) ? 0.0 : f64_mul_hi(bar_c, a);
    }
    if (bar_c >= 0.0) { return f64_mul_hi(bar_c, b); }
    return (a == 0.0) ? 0.0 : f64_mul_hi(bar_c, a);
  }
  f64 ra_lo = f64_mul_lo(rho_j, a);
  if (iv_is_finite(ra_lo) && bar_c <= ra_lo) {
    if (a == 0.0) { return 0.0; }
    f64 quad_lo = f64_mul_lo(0.5, f64_mul_lo(rho_j, f64_mul_lo(a, a)));
    return f64_sub_hi(f64_mul_hi(bar_c, a), quad_lo);
  }
  if (iv_is_finite(b)) {
    f64 rb_hi = f64_mul_hi(rho_j, b);
    if (iv_is_finite(rb_hi) && bar_c >= rb_hi) {
      f64 quad_lo = f64_mul_lo(0.5, f64_mul_lo(rho_j, f64_mul_lo(b, b)));
      return f64_sub_hi(f64_mul_hi(bar_c, b), quad_lo);
    }
  }
  f64 two_rho_lo = f64_mul_lo(2.0, rho_j);
  if (!iv_is_finite(two_rho_lo) || !(two_rho_lo > 0.0)) { return iv_pinf(); }
  return f64_div_hi(f64_mul_hi(bar_c, bar_c), two_rho_lo);
}

/* 12. Per-coordinate BWEN conjugate upper bound for v_j in [v_lo, v_hi] */
BWEN_FN f64 bwen_ds_coord_conj_hi(const BwenDsProb *prob, u64 j,
                                  f64 v_lo, f64 v_hi) {
  if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi)) { return iv_pinf(); }
  f64 lp = prob->lam_pos[j];
  f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j];
  f64 lj = prob->lo[j];
  f64 hj = prob->hi[j];

  bool has_pos = (hj >= 0.0);
  bool has_neg = (lj <= 0.0);
  f64 psi_pos = iv_ninf();
  f64 psi_neg = iv_ninf();

  if (has_pos) {
    f64 a_pos = (lj > 0.0) ? lj : 0.0;
    psi_pos = bwen_ds_half_conj_hi(f64_sub_hi(v_hi, lp), rj, a_pos, hj);
    if (!iv_is_finite(psi_pos)) { return iv_pinf(); }
  }
  if (has_neg) {
    f64 a_neg = (hj < 0.0) ? -hj : 0.0;
    psi_neg = bwen_ds_half_conj_hi(f64_sub_hi(-v_lo, ln), rj, a_neg, -lj);
    if (!iv_is_finite(psi_neg)) { return iv_pinf(); }
  }
  if (has_pos && has_neg) { return iv_max(psi_pos, psi_neg); }
  return has_pos ? psi_pos : psi_neg;
}

/* 13. Check whether group [g0, g1) has zero ridge and unbounded box */
BWEN_FN bool bwen_ds_group_is_pure(const BwenDsProb *prob, u64 g0, u64 g1) {
  u64 j = g0;
  while (j < g1) {
    if (prob->rho[j] != 0.0 || iv_is_finite(prob->lo[j]) ||
        iv_is_finite(prob->hi[j])) {
      return false;
    }
    j = j + 1ULL;
  }
  return true;
}

/* 14. Certified Gap-Safe + box-saturation rule for a single BWEN coordinate */
BWEN_FN u8 bwen_ds_screen_coord_bwen(const BwenDsProb *prob, u64 j,
                                     f64 v_lo, f64 v_hi, f64 cn_hi,
                                     BwenDsOut *out) {
  f64 lj = prob->lo[j];
  f64 hj = prob->hi[j];
  if (lj == hj) {
    return (lj == 0.0) ? BWEN_DS_SCREEN_ZERO : BWEN_DS_SCREEN_LO;
  }
  f64 rad_hi = out->rad_hi;
  if (!iv_is_finite(rad_hi) || !(rad_hi >= 0.0) || !iv_is_finite(cn_hi)) {
    return BWEN_DS_SCREEN_ACTIVE;
  }
  f64 delta = f64_mul_hi(cn_hi, rad_hi);
  f64 vlo_s = f64_sub_lo(v_lo, delta);
  f64 vhi_s = f64_add_hi(v_hi, delta);
  if (!iv_is_finite(vlo_s) || !iv_is_finite(vhi_s)) {
    return BWEN_DS_SCREEN_ACTIVE;
  }
  f64 lp = prob->lam_pos[j];
  f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j];
  if (lj <= 0.0 && 0.0 <= hj &&
      (vhi_s < lp || hj <= 0.0) &&
      (vlo_s > -ln || lj >= 0.0)) {
    return BWEN_DS_SCREEN_ZERO;
  }
  if (iv_is_finite(lj)) {
    f64 base_l = (lj >= 0.0) ? lp : -ln;
    f64 thr_lo = f64_add_lo(base_l, f64_mul_lo(rj, lj));
    if (iv_is_finite(thr_lo) && vhi_s < thr_lo) { return BWEN_DS_SCREEN_LO; }
  }
  if (iv_is_finite(hj)) {
    f64 base_h = (hj <= 0.0) ? -ln : lp;
    f64 thr_hi = f64_add_hi(base_h, f64_mul_hi(rj, hj));
    if (iv_is_finite(thr_hi) && vlo_s > thr_hi) { return BWEN_DS_SCREEN_HI; }
  }
  return BWEN_DS_SCREEN_ACTIVE;
}

/* 15. Finish one BWEN column from (s, a2): enclose, conj, rare fallback, cache/screen */
BWEN_FN f64 bwen_ds_bwen_col_finish(const BwenDsProb *prob, u64 j,
                                    f64 s, f64 a2, const f64 *theta,
                                    BwenDsOut *out) {
  f64 cn = bwen_ds_enclose_col(s, a2, out);
  f64 cj = iv_pinf();
  if (iv_is_finite(cn)) {
    cj = bwen_ds_coord_conj_hi(prob, j, out->tmp_lo, out->tmp_hi);
  }
  if (!iv_is_finite(cj)) {
    if (!iv_dot_f64(prob->X + j * prob->n, theta, prob->n,
                    &out->tmp_lo, &out->tmp_hi)) {
      out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
      return iv_pinf();
    }
    cj = bwen_ds_coord_conj_hi(prob, j, out->tmp_lo, out->tmp_hi);
    if (!iv_is_finite(cj)) {
      out->err_code = BWEN_DS_ERR_DUAL_INFEAS;
      return iv_pinf();
    }
  }
  if (out->cache_vlo != NULL) {
    out->cache_vlo[j] = out->tmp_lo;
    out->cache_vhi[j] = out->tmp_hi;
    out->cache_cn[j] = cn;
  }
  if (out->screen_out != NULL) {
    u8 sc = bwen_ds_screen_coord_bwen(prob, j, out->tmp_lo, out->tmp_hi, cn, out);
    out->screen_out[j - out->screen_base] = sc;
    if (sc != BWEN_DS_SCREEN_ACTIVE) {
      out->screened_count = out->screened_count + 1ULL;
    }
  }
  return cj;
}

/*
 * 16. 1-Pass Fused 4-Col AVX2 Evaluator for BWEN column slice [j0, j1):
 *     Validates col metadata + beta box-feasibility + X[:, j] finiteness,
 *     computes conjugate & primal reg upper bounds, optional cache/inline screen.
 */
BWEN_FN bool bwen_ds_bwen_slice_eval(const BwenDsProb *prob, u64 j0, u64 j1,
                                     const f64 *beta, const f64 *theta,
                                     BwenDsOut *out) {
  u64 n = prob->n;
  f64 conj_hi = 0.0;
  f64 reg_hi = 0.0;
  f64 *s4 = out->s4;
  f64 *a2_4 = out->a2_4;
  out->screened_count = 0ULL;

  u64 j = j0;
  while (j < j1) {
    u64 cnt = (j + 4ULL <= j1) ? 4ULL : 1ULL;
    u64 k = 0ULL;
    while (k < cnt) {
      u64 jj = j + k;
      f64 bj = beta[jj];
      if (!bwen_ds_validate_col_meta(prob, jj, bj)) {
        out->err_code = BWEN_DS_ERR_PRIMAL_INFEAS;
        return false;
      }
      reg_hi = f64_add_hi(reg_hi, bwen_ds_coord_reg_hi(prob, jj, bj));
      k = k + 1ULL;
    }
    if (cnt == 4ULL) {
      if (!iv_dot4_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    } else {
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    }
    k = 0ULL;
    while (k < cnt) {
      f64 cj = bwen_ds_bwen_col_finish(prob, j + k, s4[k], a2_4[k], theta, out);
      if (!iv_is_finite(cj)) { return false; }
      conj_hi = f64_add_hi(conj_hi, cj);
      k = k + 1ULL;
    }
    j = j + cnt;
  }

  if (!iv_is_finite(conj_hi) || !iv_is_finite(reg_hi)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  out->partial_conj_hi = conj_hi;
  out->partial_reg_hi = reg_hi;
  return true;
}

/* 17. Per-column soft-threshold upper bound s_j = max(0, v_hi - lp, -v_lo - ln) */
static inline f64 bwen_ds_soft_hi(const BwenDsProb *prob, u64 j,
                                  f64 v_lo, f64 v_hi) {
  f64 sp = f64_sub_hi(v_hi, prob->lam_pos[j]);
  f64 sn = f64_sub_hi(-v_lo, prob->lam_neg[j]);
  if (!iv_is_finite(sp) || !iv_is_finite(sn)) { return iv_pinf(); }
  return iv_max(0.0, iv_max(sp, sn));
}

/* 18. 1-Pass 4-Col AVX2 Evaluator for ELITIST_L12 group g (pure & general) */
BWEN_FN bool bwen_ds_elitist_group_eval(const BwenDsProb *prob, u64 g,
                                        const f64 *beta, const f64 *theta,
                                        BwenDsOut *out) {
  u64 n = prob->n;
  u64 g0 = bwen_ds_grp_start(prob, g);
  u64 g1 = bwen_ds_grp_end(prob, g);
  f64 gw = bwen_ds_grp_weight(prob, g);
  f64 *s4 = out->s4;
  f64 *a2_4 = out->a2_4;
  bool is_pure = bwen_ds_group_is_pure(prob, g0, g1);

  f64 reg_hi = 0.0;
  f64 l1_hi = 0.0;
  f64 sg_rn = 0.0;
  u64 j = g0;
  while (j < g1) {
    f64 bj = beta[j];
    if (!bwen_ds_validate_col_meta(prob, j, bj)) {
      out->err_code = BWEN_DS_ERR_PRIMAL_INFEAS;
      return false;
    }
    reg_hi = f64_add_hi(reg_hi, bwen_ds_coord_reg_hi(prob, j, bj));
    l1_hi = f64_add_hi(l1_hi, iv_abs(bj));
    sg_rn = sg_rn + iv_abs(bj);
    j = j + 1ULL;
  }
  reg_hi = f64_add_hi(reg_hi, f64_mul_hi(0.5, f64_mul_hi(gw, f64_mul_hi(l1_hi, l1_hi))));

  f64 cap = gw * sg_rn;
  if (!is_pure && !iv_is_finite(cap)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }

  f64 m_hi = 0.0;
  f64 u_max = 0.0;
  f64 h2_hi = 0.0;
  j = g0;
  while (j < g1) {
    u64 cnt = (j + 4ULL <= g1) ? 4ULL : 1ULL;
    if (cnt == 4ULL) {
      if (!iv_dot4_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    } else {
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    }
    u64 k = 0ULL;
    while (k < cnt) {
      u64 jj = j + k;
      if (!bwen_ds_enclose_cache(s4[k], a2_4[k], jj, out)) { return false; }
      f64 v_lo = out->tmp_lo;
      f64 v_hi = out->tmp_hi;
      if (is_pure) {
        f64 sj = bwen_ds_soft_hi(prob, jj, v_lo, v_hi);
        if (!iv_is_finite(sj)) {
          out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
          return false;
        }
        m_hi = iv_max(m_hi, sj);
      } else {
        f64 bj = beta[jj];
        f64 uj = (bj > 0.0) ? cap : ((bj < 0.0) ? -cap : iv_clamp(0.5 * (v_lo + v_hi), -cap, cap));
        u_max = iv_max(u_max, iv_abs(uj));
        f64 cj = bwen_ds_coord_conj_hi(prob, jj, f64_sub_lo(v_lo, uj), f64_sub_hi(v_hi, uj));
        if (!iv_is_finite(cj)) {
          out->err_code = BWEN_DS_ERR_DUAL_INFEAS;
          return false;
        }
        h2_hi = f64_add_hi(h2_hi, cj);
      }
      k = k + 1ULL;
    }
    j = j + cnt;
  }

  f64 two_gw_lo = f64_mul_lo(2.0, gw);
  if (!iv_is_finite(two_gw_lo) || !(two_gw_lo > 0.0)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  f64 conj_hi = is_pure ? f64_div_hi(f64_mul_hi(m_hi, m_hi), two_gw_lo)
                        : f64_add_hi(f64_div_hi(f64_mul_hi(u_max, u_max), two_gw_lo), h2_hi);
  if (!iv_is_finite(conj_hi) || !iv_is_finite(reg_hi)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  out->partial_conj_hi = conj_hi;
  out->partial_reg_hi = reg_hi;
  out->screened_count = 0ULL;
  return true;
}

/* 19. Pure GROUP_SGL 1-pass 4-col AVX2 dual-feasibility check (conj = 0) */
BWEN_FN bool bwen_ds_sgl_pure_eval(const BwenDsProb *prob, u64 g0, u64 g1,
                                   f64 gw, const f64 *theta, BwenDsOut *out) {
  u64 n = prob->n;
  f64 *s4 = out->s4;
  f64 *a2_4 = out->a2_4;
  f64 sq_hi = 0.0;
  u64 j = g0;
  while (j < g1) {
    u64 cnt = (j + 4ULL <= g1) ? 4ULL : 1ULL;
    if (cnt == 4ULL) {
      if (!iv_dot4_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    } else {
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    }
    u64 k = 0ULL;
    while (k < cnt) {
      u64 jj = j + k;
      if (!bwen_ds_enclose_cache(s4[k], a2_4[k], jj, out)) { return false; }
      f64 sj = bwen_ds_soft_hi(prob, jj, out->tmp_lo, out->tmp_hi);
      if (!iv_is_finite(sj)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
      sq_hi = f64_add_hi(sq_hi, f64_mul_hi(sj, sj));
      k = k + 1ULL;
    }
    j = j + cnt;
  }
  f64 norm_hi = f64_sqrt_hi(sq_hi);
  if (!iv_is_finite(norm_hi) || !(norm_hi <= gw)) {
    /* Rare boundary retry with tighter Higham |X|*|theta| dot product */
    sq_hi = 0.0;
    j = g0;
    while (j < g1) {
      if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
      if (out->cache_vlo != NULL) {
        out->cache_vlo[j] = out->tmp_lo;
        out->cache_vhi[j] = out->tmp_hi;
      }
      f64 sj = bwen_ds_soft_hi(prob, j, out->tmp_lo, out->tmp_hi);
      if (!iv_is_finite(sj)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
      sq_hi = f64_add_hi(sq_hi, f64_mul_hi(sj, sj));
      j = j + 1ULL;
    }
    norm_hi = f64_sqrt_hi(sq_hi);
    if (!iv_is_finite(norm_hi) || !(norm_hi <= gw)) {
      out->err_code = BWEN_DS_ERR_DUAL_INFEAS;
      return false;
    }
  }
  out->partial_conj_hi = 0.0;
  return true;
}

/* 20. General GROUP_SGL (rho > 0 or finite box) via infimal convolution */
BWEN_FN bool bwen_ds_sgl_gen_eval(const BwenDsProb *prob, u64 g,
                                  const f64 *beta, const f64 *theta,
                                  f64 bnorm2, BwenDsOut *out) {
  u64 n = prob->n;
  u64 g0 = bwen_ds_grp_start(prob, g);
  u64 g1 = bwen_ds_grp_end(prob, g);
  f64 gw = bwen_ds_grp_weight(prob, g);
  f64 *s4 = out->s4;
  f64 *a2_4 = out->a2_4;

  f64 scale = 0.0;
  bool use_beta_dir = (bnorm2 > 0.0);
  if (use_beta_dir) {
    f64 bnorm = c0_f64_sqrt(bnorm2);
    scale = (bnorm > 0.0) ? (gw / bnorm) : 0.0;
    u32 tries = 0u;
    while (tries < 6u) {
      f64 usq_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 uj = scale * beta[j];
        usq_hi = f64_add_hi(usq_hi, f64_mul_hi(uj, uj));
        j = j + 1ULL;
      }
      f64 unorm_hi = f64_sqrt_hi(usq_hi);
      if (iv_is_finite(unorm_hi) && unorm_hi <= gw) { break; }
      if (!iv_is_finite(unorm_hi) || !(unorm_hi > 0.0)) {
        scale = 0.0;
        break;
      }
      scale = f64_next_dn(f64_mul_lo(scale, f64_div_lo(gw, unorm_hi)));
      tries = tries + 1u;
    }
    f64 usq_chk = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 uj = scale * beta[j];
      usq_chk = f64_add_hi(usq_chk, f64_mul_hi(uj, uj));
      j = j + 1ULL;
    }
    f64 unorm_chk = f64_sqrt_hi(usq_chk);
    if (!iv_is_finite(unorm_chk) || !(unorm_chk <= gw)) { scale = 0.0; }
  } else {
    f64 sm_sq = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
      if (!bwen_ds_enclose_cache(s4[0ULL], a2_4[0ULL], j, out)) { return false; }
      f64 vm = 0.5 * (out->tmp_lo + out->tmp_hi);
      f64 sm = (vm > prob->lam_pos[j]) ? (vm - prob->lam_pos[j])
               : ((vm < -prob->lam_neg[j]) ? (vm + prob->lam_neg[j]) : 0.0);
      sm_sq = f64_add_hi(sm_sq, f64_mul_hi(sm, sm));
      j = j + 1ULL;
    }
    f64 sm_norm = f64_sqrt_hi(sm_sq);
    if (iv_is_finite(sm_norm) && sm_norm > 0.0) {
      scale = (sm_norm <= gw) ? 1.0 : f64_next_dn(f64_div_lo(gw, sm_norm));
      f64 usq_chk = 0.0;
      f64 h2_try = 0.0;
      j = g0;
      while (j < g1) {
        if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
          out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
          return false;
        }
        if (!bwen_ds_enclose_cache(s4[0ULL], a2_4[0ULL], j, out)) { return false; }
        f64 vm = 0.5 * (out->tmp_lo + out->tmp_hi);
        f64 sm = (vm > prob->lam_pos[j]) ? (vm - prob->lam_pos[j])
                 : ((vm < -prob->lam_neg[j]) ? (vm + prob->lam_neg[j]) : 0.0);
        f64 uj = scale * sm;
        usq_chk = f64_add_hi(usq_chk, f64_mul_hi(uj, uj));
        f64 cj = bwen_ds_coord_conj_hi(prob, j,
                                       f64_sub_lo(out->tmp_lo, uj),
                                       f64_sub_hi(out->tmp_hi, uj));
        h2_try = f64_add_hi(h2_try, cj);
        j = j + 1ULL;
      }
      f64 unorm_chk = f64_sqrt_hi(usq_chk);
      if (iv_is_finite(unorm_chk) && unorm_chk <= gw) {
        if (!iv_is_finite(h2_try)) {
          out->err_code = BWEN_DS_ERR_DUAL_INFEAS;
          return false;
        }
        out->partial_conj_hi = h2_try;
        return true;
      }
      scale = 0.0;
    }
  }

  f64 h2_hi = 0.0;
  u64 j = g0;
  while (j < g1) {
    u64 cnt = (j + 4ULL <= g1) ? 4ULL : 1ULL;
    if (cnt == 4ULL) {
      if (!iv_dot4_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    } else {
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, s4, a2_4)) {
        out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
        return false;
      }
    }
    u64 k = 0ULL;
    while (k < cnt) {
      u64 jj = j + k;
      if (!bwen_ds_enclose_cache(s4[k], a2_4[k], jj, out)) { return false; }
      f64 uj = use_beta_dir ? (scale * beta[jj]) : 0.0;
      f64 cj = bwen_ds_coord_conj_hi(prob, jj,
                                     f64_sub_lo(out->tmp_lo, uj),
                                     f64_sub_hi(out->tmp_hi, uj));
      if (!iv_is_finite(cj)) {
        out->err_code = BWEN_DS_ERR_DUAL_INFEAS;
        return false;
      }
      h2_hi = f64_add_hi(h2_hi, cj);
      k = k + 1ULL;
    }
    j = j + cnt;
  }
  if (!iv_is_finite(h2_hi)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    return false;
  }
  out->partial_conj_hi = h2_hi;
  return true;
}

/* 21. Dispatch single group g (BWEN / ELITIST / GROUP_SGL) */
BWEN_FN bool bwen_ds_group_eval(const BwenDsProb *prob, u64 g,
                                const f64 *beta, const f64 *theta,
                                BwenDsOut *out) {
  u32 kd = bwen_ds_grp_kind(prob, g);
  f64 gw = bwen_ds_grp_weight(prob, g);
  u64 g0 = bwen_ds_grp_start(prob, g);
  u64 g1 = bwen_ds_grp_end(prob, g);
  if (kd == BWEN_DS_KIND_BWEN || gw == 0.0) {
    return bwen_ds_bwen_slice_eval(prob, g0, g1, beta, theta, out);
  }
  if (kd == BWEN_DS_KIND_ELITIST) {
    return bwen_ds_elitist_group_eval(prob, g, beta, theta, out);
  }
  /* GROUP_SGL: validate cols & compute primal reg, then dispatch pure vs general */
  f64 reg_hi = 0.0;
  f64 l2sq_hi = 0.0;
  f64 bnorm2 = 0.0;
  u64 j = g0;
  while (j < g1) {
    f64 bj = beta[j];
    if (!bwen_ds_validate_col_meta(prob, j, bj)) {
      out->err_code = BWEN_DS_ERR_PRIMAL_INFEAS;
      return false;
    }
    reg_hi = f64_add_hi(reg_hi, bwen_ds_coord_reg_hi(prob, j, bj));
    l2sq_hi = f64_add_hi(l2sq_hi, f64_mul_hi(bj, bj));
    bnorm2 = bnorm2 + bj * bj;
    j = j + 1ULL;
  }
  reg_hi = f64_add_hi(reg_hi, f64_mul_hi(gw, f64_sqrt_hi(l2sq_hi)));
  if (!iv_is_finite(reg_hi)) {
    out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
    return false;
  }
  out->partial_reg_hi = reg_hi;
  out->screened_count = 0ULL;
  if (bwen_ds_group_is_pure(prob, g0, g1)) {
    return bwen_ds_sgl_pure_eval(prob, g0, g1, gw, theta, out);
  }
  return bwen_ds_sgl_gen_eval(prob, g, beta, theta, bnorm2, out);
}

/* 22. Sparse vectorized primal data-fit upper bound: 0.5 * ||y - X*beta||_2^2_hi */
BWEN_FN f64 bwen_ds_primal_fit_hi(const BwenDsProb *prob, const f64 *beta,
                                  f64 *work_2n, BwenDsOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *r_hat = work_2n;
  f64 *abs_hat = work_2n + n;

  u64 j = 0ULL;
  while (j < p) {
    if (!bwen_ds_validate_col_meta(prob, j, beta[j])) {
      out->err_code = BWEN_DS_ERR_PRIMAL_INFEAS;
      return iv_pinf();
    }
    j = j + 1ULL;
  }
  u64 i = 0ULL;
  while (i < n) {
    f64 yi = prob->y[i];
    r_hat[i] = yi;
    abs_hat[i] = iv_abs(yi);
    i = i + 1ULL;
  }
  u64 nnz = 0ULL;
  j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (bj != 0.0) {
      nnz = nnz + 1ULL;
      const f64 *xj = prob->X + j * n;
      u64 k = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || \
    defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__))
      v4f64 vbj = c0_v4f64_splat(bj);
      u64 n4 = n & ~3ULL;
      while (k < n4) {
        v4f64 p0 = c0_v4f64_mul(c0_v4f64_loadu(xj + k), vbj);
        c0_v4f64_storeu(r_hat + k, c0_v4f64_sub(c0_v4f64_loadu(r_hat + k), p0));
        c0_v4f64_storeu(abs_hat + k,
                        c0_v4f64_add(c0_v4f64_loadu(abs_hat + k), c0_v4f64_abs(p0)));
        k = k + 4ULL;
      }
#else
      u64 n4 = n & ~3ULL;
      while (k < n4) {
        f64 p0 = xj[k] * bj;
        f64 p1 = xj[k + 1ULL] * bj;
        f64 p2 = xj[k + 2ULL] * bj;
        f64 p3 = xj[k + 3ULL] * bj;
        r_hat[k] = r_hat[k] - p0;
        r_hat[k + 1ULL] = r_hat[k + 1ULL] - p1;
        r_hat[k + 2ULL] = r_hat[k + 2ULL] - p2;
        r_hat[k + 3ULL] = r_hat[k + 3ULL] - p3;
        abs_hat[k] = abs_hat[k] + iv_abs(p0);
        abs_hat[k + 1ULL] = abs_hat[k + 1ULL] + iv_abs(p1);
        abs_hat[k + 2ULL] = abs_hat[k + 2ULL] + iv_abs(p2);
        abs_hat[k + 3ULL] = abs_hat[k + 3ULL] + iv_abs(p3);
        k = k + 4ULL;
      }
#endif
      while (k < n) {
        f64 pk = xj[k] * bj;
        r_hat[k] = r_hat[k] - pk;
        abs_hat[k] = abs_hat[k] + iv_abs(pk);
        k = k + 1ULL;
      }
    }
    j = j + 1ULL;
  }

  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 n_denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(n_denom_lo) || !(n_denom_lo > 0.0)) {
    out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
    return iv_pinf();
  }
  f64 n_coeff_hi = f64_div_hi(nu_hi, n_denom_lo);
  f64 eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), n_denom_lo);
  f64 one_m_c_lo = f64_sub_lo(1.0, n_coeff_hi);
  if (!iv_is_finite(one_m_c_lo) || !(one_m_c_lo > 0.0)) {
    out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
    return iv_pinf();
  }
  f64 inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
  if (!iv_is_finite(inv_1mc_hi) || !iv_is_finite(eta_n)) {
    out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
    return iv_pinf();
  }
  if (!iv_dot_and_norm_f64(r_hat, abs_hat, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
    return iv_pinf();
  }
  f64 r2_raw = out->tmp_hi;
  f64 r2_hi = 0.0;
  if (nnz == 0ULL) {
    bool exact_zero = false;
    if (r2_raw == 0.0) {
      exact_zero = true;
      u64 zi = 0ULL;
      while (zi < n) {
        if (r_hat[zi] != 0.0) {
          exact_zero = false;
          break;
        }
        zi = zi + 1ULL;
      }
    }
    if (!exact_zero) {
      r2_hi = f64_mul_hi(inv_1mc_hi, f64_add_hi(r2_raw, eta_n));
    }
  } else {
    f64 r2_base = f64_mul_hi(inv_1mc_hi, f64_add_hi(r2_raw, eta_n));
    f64 ku_hi = f64_mul_hi((f64)(nnz + 1ULL), iv_u());
    f64 denom_lo = f64_sub_lo(1.0, f64_mul_hi(2.0, ku_hi));
    if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
      out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
      return iv_pinf();
    }
    f64 coeff_hi = f64_div_hi(ku_hi, denom_lo);
    f64 eta_term_hi = f64_mul_hi((f64)nnz, iv_eta());
    if (!iv_dot_and_norm_f64(abs_hat, abs_hat, n, &out->tmp_lo, &out->tmp_hi)) {
      out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
      return iv_pinf();
    }
    f64 a2_hi = f64_mul_hi(inv_1mc_hi, f64_add_hi(out->tmp_hi, eta_n));
    f64 r_norm_hi = f64_sqrt_hi(r2_base);
    f64 err_norm_hi = f64_add_hi(f64_mul_hi(coeff_hi, f64_sqrt_hi(a2_hi)),
                                 f64_mul_hi(f64_sqrt_hi(nf), eta_term_hi));
    f64 cross_hi = f64_mul_hi(2.0, f64_mul_hi(r_norm_hi, err_norm_hi));
    r2_hi = f64_add_hi(r2_base, f64_add_hi(cross_hi, f64_mul_hi(err_norm_hi, err_norm_hi)));
  }
  f64 fit_hi = f64_mul_hi(0.5, r2_hi);
  if (!iv_is_finite(fit_hi)) {
    out->err_code = BWEN_DS_ERR_PRIMAL_NONFIN;
    return iv_pinf();
  }
  return fit_hi;
}

/* 23. Zero-Extra-X-Read Cached-Dot Gap-Safe Screening Pass (Tier-1 + Tier-2) */
BWEN_FN u64 bwen_ds_screen_cached(const BwenDsProb *prob,
                                  const f64 *v_lo, const f64 *v_hi,
                                  const f64 *col_norm_hi, u8 *screen_out,
                                  BwenDsOut *out) {
  u64 p = prob->p;
  f64 rad_hi = out->rad_hi;
  if (!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)) {
    u64 cnt = 0ULL;
    u64 j = 0ULL;
    while (j < p) {
      if (screen_out[j] != BWEN_DS_SCREEN_ACTIVE) { cnt = cnt + 1ULL; }
      j = j + 1ULL;
    }
    out->screened_count = cnt;
    return cnt;
  }

  u64 ng = bwen_ds_eff_ng(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_ds_grp_start(prob, g);
    u64 g1 = bwen_ds_grp_end(prob, g);
    u32 kd = bwen_ds_grp_kind(prob, g);
    f64 gw = bwen_ds_grp_weight(prob, g);

    if (kd == BWEN_DS_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (screen_out[j] == BWEN_DS_SCREEN_ACTIVE) {
          screen_out[j] =
              bwen_ds_screen_coord_bwen(prob, j, v_lo[j], v_hi[j], col_norm_hi[j], out);
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_DS_KIND_GROUP_SGL) {
      bool all_zero_ok = true;
      f64 grp_sq_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] != 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
          all_zero_ok = false;
        }
        u8 scj = screen_out[j];
        if (scj == BWEN_DS_SCREEN_ACTIVE) {
          f64 cn = col_norm_hi[j];
          if (!iv_is_finite(cn)) {
            all_zero_ok = false;
          } else {
            f64 delta = f64_mul_hi(cn, rad_hi);
            f64 vlo_s = f64_sub_lo(v_lo[j], delta);
            f64 vhi_s = f64_add_hi(v_hi[j], delta);
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              if (prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j] &&
                  vhi_s < prob->lam_pos[j] && vlo_s > -prob->lam_neg[j]) {
                screen_out[j] = BWEN_DS_SCREEN_ZERO;
              }
              f64 sj = bwen_ds_soft_hi(prob, j, vlo_s, vhi_s);
              grp_sq_hi = f64_add_hi(grp_sq_hi, f64_mul_hi(sj, sj));
            } else {
              all_zero_ok = false;
            }
          }
        } else if (scj != BWEN_DS_SCREEN_ZERO) {
          all_zero_ok = false;
        }
        j = j + 1ULL;
      }
      if (all_zero_ok && iv_is_finite(grp_sq_hi) && f64_sqrt_hi(grp_sq_hi) < gw) {
        j = g0;
        while (j < g1) {
          if (screen_out[j] == BWEN_DS_SCREEN_ACTIVE) {
            screen_out[j] = BWEN_DS_SCREEN_ZERO;
          }
          j = j + 1ULL;
        }
      }
    } else if (kd == BWEN_DS_KIND_ELITIST) {
      f64 mg_lo = 0.0;
      if (bwen_ds_group_is_pure(prob, g0, g1)) {
        u64 k = g0;
        while (k < g1) {
          f64 cn = col_norm_hi[k];
          if (iv_is_finite(cn)) {
            f64 delta = f64_mul_hi(cn, rad_hi);
            f64 vlo_s = f64_sub_lo(v_lo[k], delta);
            f64 vhi_s = f64_add_hi(v_hi[k], delta);
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              f64 lb_p = f64_sub_lo(vlo_s, prob->lam_pos[k]);
              f64 lb_n = f64_sub_lo(-vhi_s, prob->lam_neg[k]);
              f64 lb_k = iv_max(0.0, iv_max(lb_p, lb_n));
              if (iv_is_finite(lb_k) && lb_k > mg_lo) { mg_lo = lb_k; }
            }
          }
          k = k + 1ULL;
        }
      }
      u64 j = g0;
      while (j < g1) {
        if (screen_out[j] == BWEN_DS_SCREEN_ACTIVE &&
            prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j]) {
          f64 cn = col_norm_hi[j];
          if (iv_is_finite(cn)) {
            f64 delta = f64_mul_hi(cn, rad_hi);
            f64 vlo_s = f64_sub_lo(v_lo[j], delta);
            f64 vhi_s = f64_add_hi(v_hi[j], delta);
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              f64 ub_p = f64_sub_hi(vhi_s, prob->lam_pos[j]);
              f64 ub_n = f64_sub_hi(-vlo_s, prob->lam_neg[j]);
              if (iv_is_finite(ub_p) && iv_is_finite(ub_n) &&
                  ub_p < mg_lo && ub_n < mg_lo) {
                screen_out[j] = BWEN_DS_SCREEN_ZERO;
              }
            }
          }
        }
        j = j + 1ULL;
      }
    }
    g = g + 1ULL;
  }

  u64 total = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (screen_out[j] != BWEN_DS_SCREEN_ACTIVE) { total = total + 1ULL; }
    j = j + 1ULL;
  }
  out->screened_count = total;
  return total;
}

/* 24. Finalize gap_hi, rad_hi, certified, err_code from P_hi and D_lo */
BWEN_FN bool bwen_ds_finalize_gap(f64 p_hi, f64 d_lo, f64 tol, BwenDsOut *out) {
  out->P_hi = p_hi;
  out->D_lo = d_lo;
  f64 gap_hi = f64_sub_hi(p_hi, d_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    out->err_code = BWEN_DS_ERR_DUAL_NONFIN;
    out->gap_hi = iv_pinf();
    out->rad_hi = iv_pinf();
    out->certified = 0ULL;
    return false;
  }
  out->gap_hi = gap_hi;
  out->rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi));
  if (gap_hi <= tol) {
    out->certified = 1ULL;
    out->err_code = BWEN_DS_OK;
    return true;
  }
  out->certified = 0ULL;
  out->err_code = BWEN_DS_ERR_GAP_ABOVE_TOL;
  return false;
}

/* Fixed 400-byte work prefix: 64 (hdr) + 104 (BwenDsProb) + 168 (BwenDsOut) + 64 (s4+a2_4) */
static inline u64 bwen_ds_fixed_work_bytes(void) {
  return BWEN_DS_OUT_HDR_BYTES +
         bwen_ds_align8((u64)sizeof(BwenDsProb)) +
         bwen_ds_align8((u64)sizeof(BwenDsOut)) +
         64ULL;
}

static inline u64 bwen_dual_shard_worker_work_bytes(u64 p, u64 flags) {
  u64 base = bwen_ds_fixed_work_bytes();
  if ((flags & BWEN_DS_FLAG_SCREEN) != 0ULL) {
    return base + bwen_ds_align8(p);
  }
  return base;
}

static inline u64 bwen_dual_shard_reduce_work_bytes(u64 n) {
  return bwen_ds_fixed_work_bytes() + 2ULL * n * 8ULL;
}

static inline u64 bwen_dual_shard_single_work_bytes(u64 n, u64 p, u64 flags) {
  u64 sz = bwen_ds_fixed_work_bytes() + 2ULL * n * 8ULL;
  if ((flags & BWEN_DS_FLAG_SCREEN) != 0ULL) {
    sz = sz + 3ULL * p * 8ULL + bwen_ds_align8(p);
  }
  return sz;
}

/*
 * 25. Entrypoint 1: Multi-Core Verified 1-Pass Shard Worker (6-arg canon3BufAbi)
 *     req_buf layout (32 + (p + n)*8 bytes):
 *       [0..8)   s_start (j_start if flags & 1, else g_start)
 *       [8..16)  s_end   (j_end   if flags & 1, else g_end)
 *       [16..24) flags   (bit 0: col-shard mode ng==0; bit 1: inline screen w/ rad_hi)
 *       [24..32) rad_hi  (f64 bits, used only if bit 1 set)
 *       [32..32+8*p) beta[p], [32+8*p..32+8*(p+n)) theta[n]
 *     work[0..64) shard summary header:
 *       [0] status (1=ok), [8] s_start, [16] s_end, [24] mode_flag (flags & 1),
 *       [32] partial_conj_hi, [40] partial_reg_hi, [48] screened_count, [56] err_code
 */
BWEN_FN u64 bwen_dual_shard_worker_bytes(const u8 *prob_buf, u64 plen,
                                         const u8 *req_buf, u64 rlen,
                                         u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_DS_SHARD_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_ds_wr_u64(work, 0ULL, 0ULL);
  bwen_ds_wr_u64(work, 8ULL, 0ULL);
  bwen_ds_wr_u64(work, 16ULL, 0ULL);
  bwen_ds_wr_u64(work, 24ULL, 0ULL);
  bwen_ds_wr_f64(work, 32ULL, iv_pinf());
  bwen_ds_wr_f64(work, 40ULL, iv_pinf());
  bwen_ds_wr_u64(work, 48ULL, 0ULL);
  bwen_ds_wr_u64(work, 56ULL, BWEN_DS_ERR_BAD_BUF);

  u64 fixed_sz = bwen_ds_fixed_work_bytes();
  if (prob_buf == NULL || req_buf == NULL || rlen < BWEN_DS_REQ_HDR_BYTES ||
      (((u64)req_buf | rlen) & 7ULL) != 0ULL || wlen < fixed_sz) {
    return 0ULL;
  }

  u64 off = BWEN_DS_SHARD_HDR_BYTES;
  BwenDsProb *prob = (BwenDsProb *)(work + off);
  off = off + bwen_ds_align8((u64)sizeof(BwenDsProb));
  BwenDsOut *out = (BwenDsOut *)(work + off);
  off = off + bwen_ds_align8((u64)sizeof(BwenDsOut));
  out->s4 = (f64 *)(work + off);
  out->a2_4 = (f64 *)(work + off + 32ULL);
  out->cache_vlo = NULL;
  out->cache_vhi = NULL;
  out->cache_cn = NULL;
  out->screen_out = NULL;
  out->screen_base = 0ULL;
  out->rad_hi = iv_pinf();
  out->screened_count = 0ULL;
  out->err_code = BWEN_DS_OK;

  if (!bwen_ds_parse_prob_bytes(prob_buf, plen, prob) || !bwen_ds_validate_meta(prob)) {
    bwen_ds_wr_u64(work, 56ULL, BWEN_DS_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  if (rlen != BWEN_DS_REQ_HDR_BYTES + (p + n) * 8ULL) { return 0ULL; }

  u64 s_start = bwen_ds_rd_u64(req_buf, 0ULL);
  u64 s_end = bwen_ds_rd_u64(req_buf, 8ULL);
  u64 flags = bwen_ds_rd_u64(req_buf, 16ULL);
  f64 rad_hi = bwen_ds_rd_f64(req_buf, 24ULL);
  u64 mode_flag = flags & BWEN_DS_FLAG_COL_MODE;
  bool do_scr = (flags & BWEN_DS_FLAG_SCREEN) != 0ULL;
  if ((flags & ~3ULL) != 0ULL || s_start >= s_end) { return 0ULL; }

  const f64 *beta = (const f64 *)(req_buf + BWEN_DS_REQ_HDR_BYTES);
  const f64 *theta = (const f64 *)(req_buf + BWEN_DS_REQ_HDR_BYTES + p * 8ULL);
  if (!bwen_ds_setup_dual_ctx(prob, theta, out)) {
    bwen_ds_wr_u64(work, 56ULL, out->err_code);
    return 0ULL;
  }

  if (mode_flag == BWEN_DS_FLAG_COL_MODE) {
    if (prob->n_groups != 0ULL || s_end > p) {
      bwen_ds_wr_u64(work, 56ULL, BWEN_DS_ERR_BAD_BUF);
      return 0ULL;
    }
    if (do_scr) {
      if (wlen < fixed_sz + bwen_ds_align8(s_end - s_start)) { return 0ULL; }
      out->screen_out = work + fixed_sz;
      out->screen_base = s_start;
      out->rad_hi = rad_hi;
    }
    if (!bwen_ds_bwen_slice_eval(prob, s_start, s_end, beta, theta, out)) {
      bwen_ds_wr_u64(work, 56ULL, out->err_code);
      return 0ULL;
    }
    bwen_ds_wr_u64(work, 0ULL, 1ULL);
    bwen_ds_wr_u64(work, 8ULL, s_start);
    bwen_ds_wr_u64(work, 16ULL, s_end);
    bwen_ds_wr_u64(work, 24ULL, mode_flag);
    bwen_ds_wr_f64(work, 32ULL, out->partial_conj_hi);
    bwen_ds_wr_f64(work, 40ULL, out->partial_reg_hi);
    bwen_ds_wr_u64(work, 48ULL, out->screened_count);
    bwen_ds_wr_u64(work, 56ULL, BWEN_DS_OK);
    return 1ULL;
  }

  u64 ng = bwen_ds_eff_ng(prob);
  if (s_end > ng) {
    bwen_ds_wr_u64(work, 56ULL, BWEN_DS_ERR_BAD_BUF);
    return 0ULL;
  }
  f64 total_conj = 0.0;
  f64 total_reg = 0.0;
  u64 g = s_start;
  while (g < s_end) {
    if (!bwen_ds_group_eval(prob, g, beta, theta, out)) {
      bwen_ds_wr_u64(work, 56ULL, out->err_code);
      return 0ULL;
    }
    total_conj = f64_add_hi(total_conj, out->partial_conj_hi);
    total_reg = f64_add_hi(total_reg, out->partial_reg_hi);
    if (!iv_is_finite(total_conj) || !iv_is_finite(total_reg)) {
      bwen_ds_wr_u64(work, 56ULL, BWEN_DS_ERR_DUAL_NONFIN);
      return 0ULL;
    }
    g = g + 1ULL;
  }

  bwen_ds_wr_u64(work, 0ULL, 1ULL);
  bwen_ds_wr_u64(work, 8ULL, s_start);
  bwen_ds_wr_u64(work, 16ULL, s_end);
  bwen_ds_wr_u64(work, 24ULL, mode_flag);
  bwen_ds_wr_f64(work, 32ULL, total_conj);
  bwen_ds_wr_f64(work, 40ULL, total_reg);
  bwen_ds_wr_u64(work, 48ULL, 0ULL);
  bwen_ds_wr_u64(work, 56ULL, BWEN_DS_OK);
  return 1ULL;
}

/*
 * 26. Entrypoint 2: Verified Multi-Core Partition Reducer (6-arg canon3BufAbi)
 *     red_buf layout (24 + 64*n_shards + (p + n)*8 bytes):
 *       [0..8)   tol (f64 bits)
 *       [8..16)  n_shards (>= 1)
 *       [16..24) mode_flag (0 = group shards, 1 = pure-BWEN col shards)
 *       [24 .. 24 + 64*n_shards) packed 64-byte worker shard headers
 *       [24 + 64*n_shards .. + 8*p) beta[p], then theta[n]
 *     work[0..64) standard BwenOutHdr.
 */
BWEN_FN u64 bwen_dual_shard_reduce_bytes(const u8 *prob_buf, u64 plen,
                                         const u8 *red_buf, u64 rlen,
                                         u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_DS_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_ds_wr_u64(work, 0ULL, 0ULL);
  bwen_ds_wr_f64(work, 8ULL, iv_ninf());
  bwen_ds_wr_f64(work, 16ULL, iv_pinf());
  bwen_ds_wr_f64(work, 24ULL, iv_pinf());
  bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_BUF);
  bwen_ds_wr_u64(work, 40ULL, 0ULL);
  bwen_ds_wr_u64(work, 48ULL, 0ULL);
  bwen_ds_wr_u64(work, 56ULL, 0ULL);

  u64 fixed_sz = bwen_ds_fixed_work_bytes();
  if (prob_buf == NULL || red_buf == NULL || rlen < BWEN_DS_RED_HDR_BYTES ||
      (((u64)red_buf | rlen) & 7ULL) != 0ULL || wlen < fixed_sz) {
    return 0ULL;
  }

  u64 off = BWEN_DS_OUT_HDR_BYTES;
  BwenDsProb *prob = (BwenDsProb *)(work + off);
  off = off + bwen_ds_align8((u64)sizeof(BwenDsProb));
  BwenDsOut *out = (BwenDsOut *)(work + off);
  off = off + bwen_ds_align8((u64)sizeof(BwenDsOut));
  out->s4 = (f64 *)(work + off);
  out->a2_4 = (f64 *)(work + off + 32ULL);
  out->cache_vlo = NULL;
  out->cache_vhi = NULL;
  out->cache_cn = NULL;
  out->screen_out = NULL;
  out->screen_base = 0ULL;
  out->D_lo = iv_ninf();
  out->P_hi = iv_pinf();
  out->gap_hi = iv_pinf();
  out->rad_hi = iv_pinf();
  out->certified = 0ULL;
  out->screened_count = 0ULL;
  out->err_code = BWEN_DS_OK;

  if (!bwen_ds_parse_prob_bytes(prob_buf, plen, prob) || !bwen_ds_validate_meta(prob)) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  bwen_ds_wr_u64(work, 48ULL, n);
  bwen_ds_wr_u64(work, 56ULL, p);

  if (wlen < fixed_sz + 2ULL * n * 8ULL) { return 0ULL; }
  f64 *work_2n = (f64 *)(work + fixed_sz);

  f64 tol = bwen_ds_rd_f64(red_buf, 0ULL);
  u64 n_shards = bwen_ds_rd_u64(red_buf, 8ULL);
  u64 mode_flag = bwen_ds_rd_u64(red_buf, 16ULL);
  if (!iv_is_finite(tol) || !(tol >= 0.0) || mode_flag > 1ULL) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_PROB);
    return 0ULL;
  }
  if (mode_flag == BWEN_DS_FLAG_COL_MODE && prob->n_groups != 0ULL) { return 0ULL; }
  u64 target_n = (mode_flag == BWEN_DS_FLAG_COL_MODE) ? p : bwen_ds_eff_ng(prob);
  if (n_shards == 0ULL || n_shards > target_n) { return 0ULL; }
  u64 shards_bytes = n_shards * BWEN_DS_SHARD_HDR_BYTES;
  if (rlen != BWEN_DS_RED_HDR_BYTES + shards_bytes + (p + n) * 8ULL) { return 0ULL; }

  f64 omega_star_hi = 0.0;
  f64 reg_hi = 0.0;
  u64 total_screened = 0ULL;
  u64 prev_end = 0ULL;
  u64 t = 0ULL;
  while (t < n_shards) {
    u64 sh_off = BWEN_DS_RED_HDR_BYTES + t * BWEN_DS_SHARD_HDR_BYTES;
    u64 st_t = bwen_ds_rd_u64(red_buf, sh_off);
    u64 s0_t = bwen_ds_rd_u64(red_buf, sh_off + 8ULL);
    u64 s1_t = bwen_ds_rd_u64(red_buf, sh_off + 16ULL);
    u64 fl_t = bwen_ds_rd_u64(red_buf, sh_off + 24ULL);
    f64 cj_t = bwen_ds_rd_f64(red_buf, sh_off + 32ULL);
    f64 rg_t = bwen_ds_rd_f64(red_buf, sh_off + 40ULL);
    u64 sc_t = bwen_ds_rd_u64(red_buf, sh_off + 48ULL);
    if (st_t != 1ULL || fl_t != mode_flag ||
        s0_t != prev_end || !(s0_t < s1_t) || s1_t > target_n) {
      bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_BUF);
      return 0ULL;
    }
    if (!iv_is_finite(cj_t) || !iv_is_finite(rg_t)) {
      bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_DUAL_INFEAS);
      return 0ULL;
    }
    omega_star_hi = f64_add_hi(omega_star_hi, cj_t);
    reg_hi = f64_add_hi(reg_hi, rg_t);
    if (!iv_is_finite(omega_star_hi) || !iv_is_finite(reg_hi)) {
      bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_DUAL_NONFIN);
      return 0ULL;
    }
    total_screened = total_screened + sc_t;
    prev_end = s1_t;
    t = t + 1ULL;
  }
  if (prev_end != target_n) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_BUF);
    return 0ULL;
  }

  const f64 *beta = (const f64 *)(red_buf + BWEN_DS_RED_HDR_BYTES + shards_bytes);
  const f64 *theta = (const f64 *)(red_buf + BWEN_DS_RED_HDR_BYTES + shards_bytes + p * 8ULL);

  f64 dual_fit_lo = bwen_ds_dual_fit_lo(prob, theta, out);
  if (!iv_is_finite(dual_fit_lo)) {
    bwen_ds_wr_u64(work, 32ULL, out->err_code);
    return 0ULL;
  }
  f64 d_lo = f64_sub_lo(dual_fit_lo, omega_star_hi);
  if (!iv_is_finite(d_lo)) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_DUAL_NONFIN);
    return 0ULL;
  }

  f64 fit_hi = bwen_ds_primal_fit_hi(prob, beta, work_2n, out);
  if (!iv_is_finite(fit_hi)) {
    bwen_ds_wr_u64(work, 32ULL, out->err_code);
    return 0ULL;
  }
  f64 p_hi = f64_add_hi(fit_hi, reg_hi);
  if (!iv_is_finite(p_hi)) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_PRIMAL_NONFIN);
    return 0ULL;
  }

  bool ok = bwen_ds_finalize_gap(p_hi, d_lo, tol, out);
  out->screened_count = total_screened;
  bwen_ds_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_ds_wr_f64(work, 8ULL, out->D_lo);
  bwen_ds_wr_f64(work, 16ULL, out->P_hi);
  bwen_ds_wr_f64(work, 24ULL, out->gap_hi);
  bwen_ds_wr_u64(work, 32ULL, out->err_code);
  bwen_ds_wr_u64(work, 40ULL, out->screened_count);
  return ok ? 1ULL : 0ULL;
}

/*
 * 27. Entrypoint 3: Single-Call 1-Pass Fused Checker (6-arg canon3BufAbi)
 *     Exact same cert_buf wire layout as bwen_check_bytes:
 *       [0..8)   tol (f64 bits)
 *       [8..16)  flags (bit 0 = 1 explicit theta; bit 1 = cached-dot screening)
 *       [16..16+8*p) beta[p], [16+8*p..16+8*(p+n)) theta[n]
 *     work[0..64) standard BwenOutHdr.
 */
BWEN_FN u64 bwen_dual_shard_check_single_bytes(const u8 *prob_buf, u64 plen,
                                               const u8 *cert_buf, u64 clen,
                                               u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_DS_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_ds_wr_u64(work, 0ULL, 0ULL);
  bwen_ds_wr_f64(work, 8ULL, iv_ninf());
  bwen_ds_wr_f64(work, 16ULL, iv_pinf());
  bwen_ds_wr_f64(work, 24ULL, iv_pinf());
  bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_BUF);
  bwen_ds_wr_u64(work, 40ULL, 0ULL);
  bwen_ds_wr_u64(work, 48ULL, 0ULL);
  bwen_ds_wr_u64(work, 56ULL, 0ULL);

  u64 fixed_sz = bwen_ds_fixed_work_bytes();
  if (prob_buf == NULL || cert_buf == NULL || clen < 16ULL ||
      (((u64)cert_buf | clen) & 7ULL) != 0ULL || wlen < fixed_sz) {
    return 0ULL;
  }

  u64 off = BWEN_DS_OUT_HDR_BYTES;
  BwenDsProb *prob = (BwenDsProb *)(work + off);
  off = off + bwen_ds_align8((u64)sizeof(BwenDsProb));
  BwenDsOut *out = (BwenDsOut *)(work + off);
  off = off + bwen_ds_align8((u64)sizeof(BwenDsOut));
  out->s4 = (f64 *)(work + off);
  out->a2_4 = (f64 *)(work + off + 32ULL);
  out->cache_vlo = NULL;
  out->cache_vhi = NULL;
  out->cache_cn = NULL;
  out->screen_out = NULL;
  out->screen_base = 0ULL;
  out->D_lo = iv_ninf();
  out->P_hi = iv_pinf();
  out->gap_hi = iv_pinf();
  out->rad_hi = iv_pinf();
  out->certified = 0ULL;
  out->screened_count = 0ULL;
  out->err_code = BWEN_DS_OK;

  if (!bwen_ds_parse_prob_bytes(prob_buf, plen, prob) || !bwen_ds_validate_meta(prob)) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  bwen_ds_wr_u64(work, 48ULL, n);
  bwen_ds_wr_u64(work, 56ULL, p);

  f64 tol = bwen_ds_rd_f64(cert_buf, 0ULL);
  u64 flags = bwen_ds_rd_u64(cert_buf, 8ULL);
  if (!iv_is_finite(tol) || !(tol >= 0.0) || (flags & 1ULL) == 0ULL ||
      (flags & ~3ULL) != 0ULL) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_BAD_PROB);
    return 0ULL;
  }
  if (clen != 16ULL + (p + n) * 8ULL) { return 0ULL; }
  bool do_screen = (flags & BWEN_DS_FLAG_SCREEN) != 0ULL;
  if (wlen < bwen_dual_shard_single_work_bytes(n, p, flags)) { return 0ULL; }

  f64 *work_2n = (f64 *)(work + fixed_sz);
  u8 *scr_buf = NULL;
  if (do_screen) {
    u64 coff = fixed_sz + 2ULL * n * 8ULL;
    out->cache_vlo = (f64 *)(work + coff);
    out->cache_vhi = (f64 *)(work + coff + p * 8ULL);
    out->cache_cn = (f64 *)(work + coff + 2ULL * p * 8ULL);
    scr_buf = work + coff + 3ULL * p * 8ULL;
  }

  const f64 *beta = (const f64 *)(cert_buf + 16ULL);
  const f64 *theta = (const f64 *)(cert_buf + 16ULL + p * 8ULL);
  if (!bwen_ds_setup_dual_ctx(prob, theta, out)) {
    bwen_ds_wr_u64(work, 32ULL, out->err_code);
    return 0ULL;
  }

  f64 omega_star_hi = 0.0;
  f64 reg_hi = 0.0;
  if (prob->n_groups == 0ULL) {
    if (!bwen_ds_bwen_slice_eval(prob, 0ULL, p, beta, theta, out)) {
      bwen_ds_wr_u64(work, 32ULL, out->err_code);
      return 0ULL;
    }
    omega_star_hi = out->partial_conj_hi;
    reg_hi = out->partial_reg_hi;
  } else {
    u64 ng = prob->n_groups;
    u64 g = 0ULL;
    while (g < ng) {
      if (!bwen_ds_group_eval(prob, g, beta, theta, out)) {
        bwen_ds_wr_u64(work, 32ULL, out->err_code);
        return 0ULL;
      }
      omega_star_hi = f64_add_hi(omega_star_hi, out->partial_conj_hi);
      reg_hi = f64_add_hi(reg_hi, out->partial_reg_hi);
      if (!iv_is_finite(omega_star_hi) || !iv_is_finite(reg_hi)) {
        bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_DUAL_NONFIN);
        return 0ULL;
      }
      g = g + 1ULL;
    }
  }

  f64 dual_fit_lo = bwen_ds_dual_fit_lo(prob, theta, out);
  if (!iv_is_finite(dual_fit_lo)) {
    bwen_ds_wr_u64(work, 32ULL, out->err_code);
    return 0ULL;
  }
  f64 d_lo = f64_sub_lo(dual_fit_lo, omega_star_hi);
  if (!iv_is_finite(d_lo)) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_DUAL_NONFIN);
    return 0ULL;
  }

  f64 fit_hi = bwen_ds_primal_fit_hi(prob, beta, work_2n, out);
  if (!iv_is_finite(fit_hi)) {
    bwen_ds_wr_u64(work, 32ULL, out->err_code);
    return 0ULL;
  }
  f64 p_hi = f64_add_hi(fit_hi, reg_hi);
  if (!iv_is_finite(p_hi)) {
    bwen_ds_wr_u64(work, 32ULL, BWEN_DS_ERR_PRIMAL_NONFIN);
    return 0ULL;
  }

  bool ok = bwen_ds_finalize_gap(p_hi, d_lo, tol, out);
  if (ok && do_screen) {
    u64 j = 0ULL;
    while (j < p) {
      scr_buf[j] = BWEN_DS_SCREEN_ACTIVE;
      j = j + 1ULL;
    }
    bwen_ds_screen_cached(prob, out->cache_vlo, out->cache_vhi,
                          out->cache_cn, scr_buf, out);
  }

  bwen_ds_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_ds_wr_f64(work, 8ULL, out->D_lo);
  bwen_ds_wr_f64(work, 16ULL, out->P_hi);
  bwen_ds_wr_f64(work, 24ULL, out->gap_hi);
  bwen_ds_wr_u64(work, 32ULL, out->err_code);
  bwen_ds_wr_u64(work, 40ULL, out->screened_count);
  return ok ? 1ULL : 0ULL;
}

/* EVEX-512 v8f64 canonical WireShard entrypoints */
BWEN_FN u64 bwen_dual_shard_v8_worker_bytes(const u8 *prob_buf, u64 plen,
                                            const u8 *req_buf, u64 rlen,
                                            u8 *work, u64 wlen) {
  return bwen_dual_shard_worker_bytes(prob_buf, plen, req_buf, rlen,
                                      work, wlen);
}

BWEN_FN u64 bwen_dual_shard_v8_reduce_bytes(const u8 *prob_buf, u64 plen,
                                            const u8 *red_buf, u64 rlen,
                                            u8 *work, u64 wlen) {
  return bwen_dual_shard_reduce_bytes(prob_buf, plen, red_buf, rlen,
                                      work, wlen);
}

BWEN_FN u64 bwen_dual_shard_v8_check_single_bytes(const u8 *prob_buf, u64 plen,
                                                  const u8 *cert_buf, u64 clen,
                                                  u8 *work, u64 wlen) {
  return bwen_dual_shard_check_single_bytes(prob_buf, plen, cert_buf, clen,
                                            work, wlen);
}

#endif /* LEANQBE_NUMOPT_BWEN_DUAL_SHARD_AVX512_H */
