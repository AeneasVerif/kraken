#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_CHECKER_AVX512_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_CHECKER_AVX512_H

/*
 * bwen_l0_card_checker_avx512.h - Verified Stage-2 C0 EVEX-512 (v8f64) L0C1 checker
 * (Ext 1/3, COMP_DISTINCT, MinEffect, EL0PS-1/2/4, nonneg OBBT tag 15, sharded frontier tag 16).
 * Includes ONLY iv64.h (18 fns) + 32 modular BWEN_FN fns (50 total). Strict C0, <= 100 cols.
 */

#include "iv64.h"

#define L0C1_BWN1_MAGIC 0x314E5742ULL
#define L0C1_BWN1_VERSION 1ULL
#define L0C1_BWN1_HDR_BYTES 64ULL
#define L0C1_OUT_HDR_BYTES 64ULL
#define L0C1_MAX_DIM 1048576ULL
#define L0C1_MAX_P 16384ULL
#define L0C1_MAX_M 64ULL
#define L0C1_TILE_B 16ULL
#define L0C1_HDR_WORDS 8ULL
#define L0C1_MAGIC 0x3143304CULL
#define L0C1_VERSION 1ULL
#define L0C1_FLAG_EXACT_K 1ULL
#define L0C1_FLAG_COMP_DISTINCT 2ULL
#define L0C1_FLAG_MIN_EFFECT 4ULL
#define L0C1_FLAG_OBBT 8ULL
#define L0C1_FLAG_SHARD_DEFER 16ULL
#define L0C1_FLAG_SHARD_INIT 32ULL
#define L0C1_OP_SPARSE_BETA 1ULL
#define L0C1_OP_BRANCH 2ULL
#define L0C1_OP_SOS1_BRANCH 3ULL
#define L0C1_OP_SOS1_SPLIT 4ULL
#define L0C1_OP_SOS1_SINGLETON 5ULL
#define L0C1_OP_INFEAS 6ULL
#define L0C1_OP_COLLAPSE0 7ULL
#define L0C1_OP_COLLAPSE1 8ULL
#define L0C1_OP_DUAL_PRUNE 9ULL
#define L0C1_OP_CLOSE_LEAF 10ULL
#define L0C1_OP_SCREEN 11ULL
#define L0C1_OP_RESCREEN_MU 12ULL
#define L0C1_OP_MULTICUT_PRUNE 13ULL
#define L0C1_OP_MULTICUT_SCREEN 14ULL
#define L0C1_OP_OBBT_TIGHTEN 15ULL
#define L0C1_OP_FRONTIER_DEFER 16ULL
#define L0C1_OBBT_DUAL_XJ 0ULL
#define L0C1_OBBT_PRIMAL_XJ 1ULL
#define L0C1_OBBT_DUAL_KKT 2ULL
#define L0C1_SCR_KIND_FIX0 0ULL
#define L0C1_SCR_KIND_FIX1 1ULL
#define L0C1_SCR_KIND_MP_COMP 2ULL
#define L0C1_SCR_KIND_MP_DOM0 3ULL
#define L0C1_WEIGHT_ONE (1ULL << 48ULL)
#define L0C1_WEIGHT_SCALE_BITS 0x3CF0000000000000ULL
#define L0C1_UNDEC 0u
#define L0C1_FIXED0 1u
#define L0C1_FIXED1 2u
#define L0C1_MP_BASE 3u
#define L0C1_OK 0ULL
#define L0C1_ERR_BAD_PROB 1ULL
#define L0C1_ERR_PRIMAL_INFEAS 2ULL
#define L0C1_ERR_PRIMAL_NONFIN 3ULL
#define L0C1_ERR_DUAL_INFEAS 4ULL
#define L0C1_ERR_DUAL_NONFIN 5ULL
#define L0C1_ERR_GAP_ABOVE_TOL 6ULL
#define L0C1_ERR_BAD_BUF 7ULL
#define L0C1_ERR_BAD_CERT 8ULL
#define L0C1_TF_MU 0ULL
#define L0C1_TF_CUTOFF 16ULL
#define L0C1_TF_DUAL_FIT 32ULL
#define L0C1_TF_CT_HI 48ULL
#define L0C1_TF_FIX_LAM0 64ULL
#define L0C1_TF_CONJ_HI 80ULL
#define L0C1_TF_BONUS_LO 96ULL
#define L0C1_TF_DOTS 112ULL
#define L0C1_TF_SCR_FIT 0ULL
#define L0C1_TF_SCR_GAP 1ULL
#define L0C1_TF_SCR_MU 2ULL
#define L0C1_TF_WEIGHT 64ULL
#define L0C1_TU_K1 0ULL
#define L0C1_TU_MM 16ULL

typedef struct {
  u64 n; u64 p; u64 n_groups;
  const f64 *X; const f64 *y; const f64 *lam_pos; const f64 *lam_neg;
  const f64 *rho; const f64 *lo; const f64 *hi;
} BwenL0C1Prob;

typedef struct {
  u64 certified; f64 D_lo; f64 P_hi; f64 gap_hi;
  u64 err_code; f64 tmp_lo; f64 tmp_hi;
} BwenL0C1Out;

typedef struct {
  BwenL0C1Out cert;
  f64 *pool_pHi; f64 *pool_beta; f64 *work_2n; f64 *col_norm_hi;
  u8 *col_norm_ok; u8 *stack_assign; u64 *stack_mm; u8 *tile_assign;
  f64 *tile_theta; f64 *tile_f64; u64 *tile_u64; f64 *tile_cl_g;
  f64 *tile_mp_max; u64 *tile_mp_cnt; f64 *cj_buf; f64 *tmp_beta;
  u64 flags; u64 card_K; u64 pool_M; u64 max_depth; u64 n_comps; u64 n_events;
  u64 stride; u64 pool_len; u64 sp; u64 tile_cnt; u64 cur_pos; u64 leaves_checked;
  f64 delta_min; f64 n_coeff_hi; f64 eta_n; f64 min_D_lo;
} BwenL0C1State;

static inline u64 l0c1_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *w = (const u64 *)(p + off);
  return *w;
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void l0c1_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *w = (u64 *)(p + off);
  *w = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline void l0c1_wr_f64(u8 *p, u64 off, f64 v) {
  l0c1_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 l0c1_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

/* 0. Vectorized EVEX-512 v8f64 4-leaf FMA dot micro-kernel (32 doubles/iter) */
BWEN_FN void l0c1_dot4_tile_v8(const f64 *x_col, const f64 *th_base,
                               u64 n, u64 stride, f64 *out4) {
  const f64 *t0 = th_base;
  const f64 *t1 = th_base + stride;
  const f64 *t2 = th_base + 2ULL * stride;
  const f64 *t3 = th_base + 3ULL * stride;
  u64 i = 0ULL;
  f64 s0 = 0.0; f64 s1 = 0.0; f64 s2 = 0.0; f64 s3 = 0.0;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || \
    defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__)) || \
    defined(L0C1_FORCE_V8)
  if (n >= 8ULL) {
    v8f64 v0 = c0_v8f64_zero(); v8f64 v1 = c0_v8f64_zero();
    v8f64 v2 = c0_v8f64_zero(); v8f64 v3 = c0_v8f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v8f64 vx = c0_v8f64_loadu(x_col + i);
      v0 = c0_v8f64_fma(vx, c0_v8f64_loadu(t0 + i), v0);
      v1 = c0_v8f64_fma(vx, c0_v8f64_loadu(t1 + i), v1);
      v2 = c0_v8f64_fma(vx, c0_v8f64_loadu(t2 + i), v2);
      v3 = c0_v8f64_fma(vx, c0_v8f64_loadu(t3 + i), v3);
      i = i + 8ULL;
    }
    s0 = c0_v8f64_hsum(v0); s1 = c0_v8f64_hsum(v1);
    s2 = c0_v8f64_hsum(v2); s3 = c0_v8f64_hsum(v3);
  }
  while (i < n) {
    f64 xi = x_col[i];
    s0 = c0_f64_fma(xi, t0[i], s0); s1 = c0_f64_fma(xi, t1[i], s1);
    s2 = c0_f64_fma(xi, t2[i], s2); s3 = c0_f64_fma(xi, t3[i], s3);
    i = i + 1ULL;
  }
#else
  while (i < n) {
    f64 xi = x_col[i];
    s0 = s0 + xi * t0[i]; s1 = s1 + xi * t1[i];
    s2 = s2 + xi * t2[i]; s3 = s3 + xi * t3[i];
    i = i + 1ULL;
  }
#endif
  out4[0] = s0; out4[1] = s1; out4[2] = s2; out4[3] = s3;
}

/* 1. Exact BWN1 byte size for ng == 0 (0 on invalid dims) */
BWEN_FN u64 l0c1_prob_bytes_size(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > L0C1_MAX_DIM || p > L0C1_MAX_P || n_groups != 0ULL) {
    return 0ULL;
  }
  return L0C1_BWN1_HDR_BYTES + n * p * 8ULL + n * 8ULL + p * 40ULL;
}

/* 2. Parse BWN1 header and populate BwenL0C1Prob pointers */
BWEN_FN bool l0c1_parse_prob_bytes(const u8 *buf, u64 blen, BwenL0C1Prob *prob) {
  if (buf == NULL || prob == NULL || blen < L0C1_BWN1_HDR_BYTES) { return false; }
  if ((((u64)buf | blen) & 7ULL) != 0ULL) { return false; }
  u64 magic = l0c1_rd_u64(buf, 0ULL);
  u64 ver = l0c1_rd_u64(buf, 8ULL);
  u64 n = l0c1_rd_u64(buf, 16ULL);
  u64 p = l0c1_rd_u64(buf, 24ULL);
  u64 ng = l0c1_rd_u64(buf, 32ULL);
  u64 flags = l0c1_rd_u64(buf, 40ULL);
  u64 resv = l0c1_rd_u64(buf, 48ULL);
  u64 total = l0c1_rd_u64(buf, 56ULL);
  if (magic != L0C1_BWN1_MAGIC || ver != L0C1_BWN1_VERSION ||
      ng != 0ULL || flags != 0ULL || resv != 0ULL) { return false; }
  u64 expect = l0c1_prob_bytes_size(n, p, ng);
  if (expect == 0ULL || total != expect || blen != expect) { return false; }
  u64 off = L0C1_BWN1_HDR_BYTES;
  prob->n = n; prob->p = p; prob->n_groups = 0ULL;
  prob->X = (const f64 *)(buf + off); off = off + n * p * 8ULL;
  prob->y = (const f64 *)(buf + off); off = off + n * 8ULL;
  prob->lam_pos = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->lam_neg = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->rho = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->lo = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->hi = (const f64 *)(buf + off);
  return true;
}

/* 3. Exact 8-byte-aligned scratch size for bwen_l0_card_check_bytes (0 on invalid dims) */
BWEN_FN u64 l0c1_work_bytes(u64 n, u64 p, u64 pool_m, u64 max_depth) {
  if (n == 0ULL || p == 0ULL || pool_m == 0ULL || max_depth == 0ULL ||
      n > L0C1_MAX_DIM || p > L0C1_MAX_P || pool_m > L0C1_MAX_M ||
      max_depth > p + 2ULL) {
    return 0ULL;
  }
  u64 stride = l0c1_align8(p);
  u64 sz = L0C1_OUT_HDR_BYTES;
  sz = sz + pool_m * 8ULL;                              /* pool_pHi */
  sz = sz + pool_m * p * 8ULL;                          /* pool_beta */
  sz = sz + l0c1_align8((u64)sizeof(BwenL0C1Prob));     /* prob (80) */
  sz = sz + l0c1_align8((u64)sizeof(BwenL0C1State));    /* st (312) */
  sz = sz + 2ULL * n * 8ULL;                            /* work_2n */
  sz = sz + p * 8ULL;                                   /* col_norm_hi */
  sz = sz + stride;                                     /* col_norm_ok */
  sz = sz + max_depth * stride;                         /* stack_assign */
  sz = sz + max_depth * 8ULL;                           /* stack_mm */
  sz = sz + L0C1_TILE_B * stride;                       /* tile_assign */
  sz = sz + L0C1_TILE_B * n * 8ULL;                     /* tile_theta */
  sz = sz + 128ULL * 8ULL + 32ULL * 8ULL;               /* tile_f64 + tile_u64 */
  sz = sz + L0C1_TILE_B * p * 8ULL;                     /* tile_cl_g */
  sz = sz + L0C1_TILE_B * 64ULL * 16ULL;                /* tile_mp_max + tile_mp_cnt */
  sz = sz + p * 8ULL;                                   /* cj_buf */
  sz = sz + p * 8ULL;                                   /* tmp_beta */
  return sz;
}

/* 4. O(n + p) problem + lam0 + comp_id validation (0 upfront O(n * p) X scan!) */
BWEN_FN bool l0c1_validate_prob(const BwenL0C1Prob *prob, const f64 *lam0,
                                const u64 *comp_id, u64 n_comps, u64 flags) {
  if (prob == NULL || lam0 == NULL) { return false; }
  u64 n = prob->n; u64 p = prob->p;
  if (n == 0ULL || p == 0ULL || n > L0C1_MAX_DIM || p > L0C1_MAX_P ||
      prob->n_groups != 0ULL) { return false; }
  if (prob->X == NULL || prob->y == NULL || prob->lam_pos == NULL ||
      prob->lam_neg == NULL || prob->rho == NULL || prob->lo == NULL ||
      prob->hi == NULL) { return false; }
  bool comp_d = (flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  if (comp_d) {
    if (comp_id == NULL || n_comps == 0ULL || n_comps > p) { return false; }
  } else {
    if (n_comps != 0ULL) { return false; }
  }
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(prob->y[i])) { return false; }
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    f64 lp = prob->lam_pos[j]; f64 ln = prob->lam_neg[j];
    f64 rj = prob->rho[j]; f64 lj = prob->lo[j]; f64 hj = prob->hi[j];
    f64 l0 = lam0[j];
    if (!iv_is_finite(lp) || !(lp >= 0.0)) { return false; }
    if (!iv_is_finite(ln) || !(ln >= 0.0)) { return false; }
    if (!iv_is_finite(rj) || !(rj >= 0.0)) { return false; }
    if (iv_is_nan(lj) || iv_is_nan(hj)) { return false; }
    if (lj == iv_pinf() || hj == iv_ninf()) { return false; }
    if (!(lj <= 0.0 && 0.0 <= hj)) { return false; }
    if (!iv_is_finite(l0) || !(l0 >= 0.0)) { return false; }
    if (comp_d && comp_id[j] >= n_comps) { return false; }
    j = j + 1ULL;
  }
  return true;
}

/* 5. Rigorous upper bound on sup_{z in [a, b]} (bar_c * z - 0.5 * rho_j * z^2) */
BWEN_FN f64 l0c1_half_conj_hi(f64 bar_c, f64 rho_j, f64 a, f64 b) {
  if (!iv_is_finite(bar_c) || !iv_is_finite(rho_j) || !(rho_j >= 0.0) ||
      !iv_is_finite(a) || iv_is_nan(b) || !(a >= 0.0) || !(a <= b)) {
    return iv_pinf();
  }
  if (b == 0.0) {
    return 0.0;
  }
  if (rho_j == 0.0) {
    if (!iv_is_finite(b)) {
      if (bar_c > 0.0) {
        return iv_pinf();
      }
      if (a == 0.0) { return 0.0; }
      return f64_mul_hi(bar_c, a);
    }
    if (bar_c >= 0.0) {
      return f64_mul_hi(bar_c, b);
    }
    if (a == 0.0) { return 0.0; }
    return f64_mul_hi(bar_c, a);
  }
  f64 ra_lo = f64_mul_lo(rho_j, a);
  if (iv_is_finite(ra_lo) && bar_c <= ra_lo) {
    if (a == 0.0) { return 0.0; }
    f64 lin_hi = f64_mul_hi(bar_c, a);
    f64 quad_lo = f64_mul_lo(0.5, f64_mul_lo(rho_j, f64_mul_lo(a, a)));
    return f64_sub_hi(lin_hi, quad_lo);
  }
  if (iv_is_finite(b)) {
    f64 rb_hi = f64_mul_hi(rho_j, b);
    if (iv_is_finite(rb_hi) && bar_c >= rb_hi) {
      f64 lin_hi = f64_mul_hi(bar_c, b);
      f64 quad_lo = f64_mul_lo(0.5, f64_mul_lo(rho_j, f64_mul_lo(b, b)));
      return f64_sub_hi(lin_hi, quad_lo);
    }
  }
  f64 two_rho_lo = f64_mul_lo(2.0, rho_j);
  if (!iv_is_finite(two_rho_lo) || !(two_rho_lo > 0.0)) {
    return iv_pinf();
  }
  return f64_div_hi(f64_mul_hi(bar_c, bar_c), two_rho_lo);
}

/* 6. Rigorous upper bound on per-coordinate BWEN conjugate omega_j^*(v_j) */
BWEN_FN f64 l0c1_coord_conj_hi(const BwenL0C1Prob *prob, u64 j, f64 v_lo, f64 v_hi) {
  if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi)) { return iv_pinf(); }
  f64 lp = prob->lam_pos[j]; f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j]; f64 lj = prob->lo[j]; f64 hj = prob->hi[j];
  bool has_pos = (hj >= 0.0);
  bool has_neg = (lj <= 0.0);
  f64 psi_pos = iv_ninf();
  f64 psi_neg = iv_ninf();
  if (has_pos) {
    f64 a_pos = (lj > 0.0) ? lj : 0.0;
    psi_pos = l0c1_half_conj_hi(f64_sub_hi(v_hi, lp), rj, a_pos, hj);
    if (!iv_is_finite(psi_pos)) { return iv_pinf(); }
  }
  if (has_neg) {
    f64 a_neg = (hj < 0.0) ? -hj : 0.0;
    psi_neg = l0c1_half_conj_hi(f64_sub_hi(-v_lo, ln), rj, a_neg, -lj);
    if (!iv_is_finite(psi_neg)) { return iv_pinf(); }
  }
  if (has_pos && has_neg) { return iv_max(psi_pos, psi_neg); }
  return has_pos ? psi_pos : psi_neg;
}

/* 7. O(n * k) sparse primal feasibility & outward-rounded upper bound P_hi >= P_l0(beta) */
BWEN_FN bool l0c1_sparse_primal_upper(const BwenL0C1Prob *prob, const f64 *lam0,
                                      const u64 *comp_id, const u64 *cert_w,
                                      u64 clen_w, BwenL0C1State *st) {
  u64 pos = st->cur_pos;
  if (pos >= clen_w) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  u64 k = cert_w[pos];
  pos = pos + 1ULL;
  u64 n = prob->n; u64 p = prob->p; u64 K = st->card_K;
  bool exact_k = (st->flags & L0C1_FLAG_EXACT_K) != 0ULL;
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  bool min_eff = (st->flags & L0C1_FLAG_MIN_EFFECT) != 0ULL;
  if (k > K || k > p || (exact_k && k != K)) {
    st->cert.err_code = L0C1_ERR_PRIMAL_INFEAS; return false;
  }
  if (pos + 2ULL * k > clen_w) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  f64 *r_hat = st->work_2n;
  f64 *abs_hat = st->work_2n + n;
  u64 i = 0ULL;
  while (i < n) {
    f64 yi = prob->y[i];
    r_hat[i] = yi; abs_hat[i] = iv_abs(yi);
    i = i + 1ULL;
  }
  u64 jz = 0ULL;
  while (jz < p) { st->tmp_beta[jz] = 0.0; jz = jz + 1ULL; }
  f64 pen_hi = 0.0;
  u64 r = 0ULL;
  while (r < k) {
    u64 idx = cert_w[pos + 2ULL * r];
    f64 val = c0_bits_to_f64(cert_w[pos + 2ULL * r + 1ULL]);
    if (idx >= p) { st->cert.err_code = L0C1_ERR_PRIMAL_INFEAS; return false; }
    if (r > 0ULL && idx <= cert_w[pos + 2ULL * (r - 1ULL)]) {
      st->cert.err_code = L0C1_ERR_PRIMAL_INFEAS; return false;
    }
    if (!iv_is_finite(val) || val == 0.0 ||
        !(prob->lo[idx] <= val && val <= prob->hi[idx])) {
      st->cert.err_code = L0C1_ERR_PRIMAL_INFEAS; return false;
    }
    if (min_eff && !(iv_abs(val) >= st->delta_min)) {
      st->cert.err_code = L0C1_ERR_PRIMAL_INFEAS; return false;
    }
    if (comp_d) {
      u64 c_cur = comp_id[idx];
      u64 r0 = 0ULL;
      while (r0 < r) {
        if (comp_id[cert_w[pos + 2ULL * r0]] == c_cur) {
          st->cert.err_code = L0C1_ERR_PRIMAL_INFEAS; return false;
        }
        r0 = r0 + 1ULL;
      }
    }
    st->tmp_beta[idx] = val;
    const f64 *xj = prob->X + idx * n;
    i = 0ULL;
    while (i < n) {
      f64 xij = xj[i];
      if (!iv_is_finite(xij)) { st->cert.err_code = L0C1_ERR_BAD_PROB; return false; }
      f64 pk = xij * val;
      r_hat[i] = r_hat[i] - pk;
      abs_hat[i] = abs_hat[i] + iv_abs(pk);
      i = i + 1ULL;
    }
    f64 lin = (val > 0.0) ? f64_mul_hi(prob->lam_pos[idx], val)
                          : f64_mul_hi(prob->lam_neg[idx], -val);
    f64 quad = f64_mul_hi(0.5, f64_mul_hi(prob->rho[idx], f64_mul_hi(val, val)));
    pen_hi = f64_add_hi(pen_hi, f64_add_hi(lam0[idx], f64_add_hi(lin, quad)));
    if (!iv_is_finite(pen_hi)) { st->cert.err_code = L0C1_ERR_PRIMAL_NONFIN; return false; }
    r = r + 1ULL;
  }
  f64 one_m_c_lo = f64_sub_lo(1.0, st->n_coeff_hi);
  if (!iv_is_finite(one_m_c_lo) || !(one_m_c_lo > 0.0)) {
    st->cert.err_code = L0C1_ERR_PRIMAL_NONFIN; return false;
  }
  f64 inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
  if (!iv_is_finite(inv_1mc_hi)) { st->cert.err_code = L0C1_ERR_PRIMAL_NONFIN; return false; }
  if (!iv_dot_and_norm_f64(r_hat, abs_hat, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    st->cert.err_code = L0C1_ERR_PRIMAL_NONFIN; return false;
  }
  f64 r2_raw = st->cert.tmp_hi;
  f64 r2_hi = 0.0;
  if (k == 0ULL) {
    bool exact_zero = false;
    if (r2_raw == 0.0) {
      exact_zero = true;
      u64 zi = 0ULL;
      while (zi < n) {
        if (r_hat[zi] != 0.0) { exact_zero = false; break; }
        zi = zi + 1ULL;
      }
    }
    if (!exact_zero) { r2_hi = f64_mul_hi(inv_1mc_hi, f64_add_hi(r2_raw, st->eta_n)); }
  } else {
    f64 r2_base = f64_mul_hi(inv_1mc_hi, f64_add_hi(r2_raw, st->eta_n));
    f64 kf = (f64)(k + 1ULL);
    f64 ku_hi = f64_mul_hi(kf, iv_u());
    f64 denom_lo = f64_sub_lo(1.0, f64_mul_hi(2.0, ku_hi));
    if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
      st->cert.err_code = L0C1_ERR_PRIMAL_NONFIN; return false;
    }
    f64 coeff_hi = f64_div_hi(ku_hi, denom_lo);
    f64 eta_term_hi = f64_mul_hi((f64)k, iv_eta());
    if (!iv_dot_and_norm_f64(abs_hat, abs_hat, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_PRIMAL_NONFIN; return false;
    }
    f64 a2_hi = f64_mul_hi(inv_1mc_hi, f64_add_hi(st->cert.tmp_hi, st->eta_n));
    f64 err_norm_hi = f64_add_hi(f64_mul_hi(coeff_hi, f64_sqrt_hi(a2_hi)),
                                 f64_mul_hi(f64_sqrt_hi((f64)n), eta_term_hi));
    f64 cross_hi = f64_mul_hi(2.0, f64_mul_hi(f64_sqrt_hi(r2_base), err_norm_hi));
    r2_hi = f64_add_hi(r2_base, f64_add_hi(cross_hi, f64_mul_hi(err_norm_hi, err_norm_hi)));
  }
  f64 p_hi = f64_add_hi(f64_mul_hi(0.5, r2_hi), pen_hi);
  if (!iv_is_finite(p_hi)) { st->cert.err_code = L0C1_ERR_PRIMAL_NONFIN; return false; }
  st->cert.P_hi = p_hi;
  st->cur_pos = pos + 2ULL * k;
  return true;
}

/* 8. Verified sorted pairwise-distinct Top-M pool insertion / same-support update */
BWEN_FN u64 l0c1_pool_insert(BwenL0C1State *st, const f64 *beta,
                             f64 p_hi, u64 p, u64 M) {
  u64 len = st->pool_len;
  if (M == 0ULL || len > M || !iv_is_finite(p_hi)) { return len; }
  u64 match_idx = len;
  u64 a = 0ULL;
  while (a < len) {
    const f64 *pb = st->pool_beta + a * p;
    bool same = true;
    u64 j = 0ULL;
    while (j < p) {
      bool z1 = (beta[j] == 0.0);
      bool z2 = (pb[j] == 0.0);
      if (z1 != z2) { same = false; }
      j = j + 1ULL;
    }
    if (same && match_idx == len) { match_idx = a; }
    a = a + 1ULL;
  }
  u64 new_len = len;
  u64 pos = 0ULL;
  if (match_idx < len) {
    if (!(p_hi < st->pool_pHi[match_idx])) { return len; }
    pos = match_idx;
  } else if (len == M) {
    if (!(p_hi < st->pool_pHi[M - 1ULL])) { return len; }
    new_len = M;
    pos = M - 1ULL;
  } else {
    new_len = len + 1ULL;
    pos = len;
  }
  while (pos > 0ULL && p_hi <= st->pool_pHi[pos - 1ULL]) {
    st->pool_pHi[pos] = st->pool_pHi[pos - 1ULL];
    f64 *dst = st->pool_beta + pos * p;
    const f64 *src = st->pool_beta + (pos - 1ULL) * p;
    u64 j = 0ULL;
    while (j < p) { dst[j] = src[j]; j = j + 1ULL; }
    pos = pos - 1ULL;
  }
  st->pool_pHi[pos] = p_hi;
  f64 *out_b = st->pool_beta + pos * p;
  u64 j = 0ULL;
  while (j < p) { out_b[j] = beta[j]; j = j + 1ULL; }
  st->pool_len = new_len;
  return new_len;
}

/* 9. Vectorized 4-leaf FMA dot micro-kernel wrapper -> EVEX-512 v8f64 */
BWEN_FN void l0c1_dot4_tile(const f64 *x_col, const f64 *th_base,
                            u64 n, u64 stride, f64 *out4) {
  l0c1_dot4_tile_v8(x_col, th_base, n, stride, out4);
}

/* 10. Prepare per-leaf dual-fit & Cauchy-Schwarz scalars for B_tile leaves */
BWEN_FN bool l0c1_tile_prep(const BwenL0C1Prob *prob, BwenL0C1State *st) {
  u64 b_cnt = st->tile_cnt;
  u64 n = prob->n; u64 p = prob->p; u64 K = st->card_K;
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  f64 *tf = st->tile_f64;
  const u64 *tu = st->tile_u64;
  u64 t = 0ULL;
  while (t < b_cnt) {
    const f64 *th = st->tile_theta + t * n;
    f64 mu = tf[L0C1_TF_MU + t];
    u64 k1 = tu[L0C1_TU_K1 + t];
    if (!iv_is_finite(mu) || !(mu >= 0.0) || k1 > K) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    if (!iv_dot_f64(prob->y, th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    f64 yt_lo = st->cert.tmp_lo;
    if (!iv_norm2_sq_f64(th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    f64 tt_hi = st->cert.tmp_hi;
    f64 tau_hi = f64_sqrt_hi(tt_hi);
    f64 dual_fit = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
    f64 ct_hi = f64_mul_hi(st->n_coeff_hi, tau_hi);
    f64 r_mu_hi = (K > k1 && mu > 0.0) ? f64_mul_hi((f64)(K - k1), mu) : 0.0;
    if (!iv_is_finite(dual_fit) || !iv_is_finite(ct_hi) || !iv_is_finite(r_mu_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    tf[L0C1_TF_DUAL_FIT + t] = dual_fit;
    tf[L0C1_TF_CT_HI + t] = ct_hi;
    tf[L0C1_TF_FIX_LAM0 + t] = 0.0;
    tf[L0C1_TF_CONJ_HI + t] = r_mu_hi;
    tf[L0C1_TF_BONUS_LO + t] = 0.0;
    if (comp_d) {
      f64 *cg = st->tile_cl_g + t * p;
      u64 c = 0ULL;
      while (c < st->n_comps) { cg[c] = 0.0; c = c + 1ULL; }
    }
    if (tu[L0C1_TU_MM + t] != 0ULL) {
      f64 *mmax = st->tile_mp_max + t * 64ULL;
      u64 *mcnt = st->tile_mp_cnt + t * 64ULL;
      u64 g = 0ULL;
      while (g < 64ULL) { mmax[g] = iv_ninf(); mcnt[g] = 0ULL; g = g + 1ULL; }
    }
    t = t + 1ULL;
  }
  return true;
}

/* 11. Process one active (act_mask != 0) column j across all B_tile leaves */
BWEN_FN bool l0c1_tile_col_step(const BwenL0C1Prob *prob, const f64 *lam0,
                                const u64 *comp_id, u64 j, u64 act_mask,
                                BwenL0C1State *st) {
  u64 b_cnt = st->tile_cnt;
  u64 n = prob->n; u64 p = prob->p; u64 stride = st->stride;
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  f64 *tf = st->tile_f64;
  const f64 *xj = prob->X + j * n;
  if (st->col_norm_ok[j] == 0u) {
    if (!iv_norm2_sq_f64(xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
    }
    f64 cn_hi = f64_sqrt_hi(st->cert.tmp_hi);
    if (!iv_is_finite(cn_hi)) { st->cert.err_code = L0C1_ERR_BAD_PROB; return false; }
    st->col_norm_hi[j] = cn_hi;
    st->col_norm_ok[j] = 1u;
  }
  f64 cn_j = st->col_norm_hi[j];
  u64 t0 = 0ULL;
  while (t0 + 4ULL <= b_cnt) {
    if ((act_mask & (15ULL << t0)) != 0ULL) {
      l0c1_dot4_tile(xj, st->tile_theta + t0 * n, n, n, tf + L0C1_TF_DOTS + t0);
    }
    t0 = t0 + 4ULL;
  }
  u64 tail_start = t0;
  u64 t = 0ULL;
  while (t < b_cnt) {
    if (((act_mask >> t) & 1ULL) != 0ULL) {
      f64 err_hi = f64_add_hi(f64_mul_hi(cn_j, tf[L0C1_TF_CT_HI + t]), st->eta_n);
      f64 v_lo = iv_ninf(); f64 v_hi = iv_pinf();
      if (t < tail_start) {
        f64 s = tf[L0C1_TF_DOTS + t];
        if (!iv_is_finite(s) || !iv_is_finite(err_hi)) {
          st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
        }
        v_lo = f64_sub_lo(s, err_hi);
        v_hi = f64_add_hi(s, err_hi);
      } else {
        if (!iv_dot_norm_f64(xj, st->tile_theta + t * n, n, err_hi,
                             &st->cert.tmp_lo, &st->cert.tmp_hi)) {
          st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
        }
        v_lo = st->cert.tmp_lo; v_hi = st->cert.tmp_hi;
      }
      if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi)) {
        st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
      }
      f64 cj = l0c1_coord_conj_hi(prob, j, v_lo, v_hi);
      if (!iv_is_finite(cj)) { st->cert.err_code = L0C1_ERR_DUAL_INFEAS; return false; }
      u8 ast = st->tile_assign[t * stride + j];
      f64 mu = tf[L0C1_TF_MU + t];
      if (ast == L0C1_FIXED1) {
        tf[L0C1_TF_FIX_LAM0 + t] = f64_add_lo(tf[L0C1_TF_FIX_LAM0 + t], lam0[j]);
        tf[L0C1_TF_CONJ_HI + t] = f64_add_hi(tf[L0C1_TF_CONJ_HI + t], cj);
      } else if (ast >= L0C1_MP_BASE) {
        u64 g = (u64)(ast - L0C1_MP_BASE);
        if (g >= 64ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
        f64 gj_hi = f64_sub_hi(cj, lam0[j]);
        if (!iv_is_finite(gj_hi)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
        u64 slot = t * 64ULL + g;
        if (st->tile_mp_cnt[slot] == 0ULL || gj_hi > st->tile_mp_max[slot]) {
          st->tile_mp_max[slot] = gj_hi;
        }
        st->tile_mp_cnt[slot] = st->tile_mp_cnt[slot] + 1ULL;
        if (!comp_d) {
          f64 diff_hi = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
          if (!iv_is_finite(diff_hi)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
          if (diff_hi > 0.0) {
            tf[L0C1_TF_CONJ_HI + t] = f64_add_hi(tf[L0C1_TF_CONJ_HI + t], diff_hi);
          }
        }
      } else {
        f64 diff_hi = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
        if (!iv_is_finite(diff_hi)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
        if (diff_hi > 0.0) {
          if (comp_d) {
            u64 cid = comp_id[j];
            f64 *cg = st->tile_cl_g + t * p;
            if (diff_hi > cg[cid]) { cg[cid] = diff_hi; }
          } else {
            tf[L0C1_TF_CONJ_HI + t] = f64_add_hi(tf[L0C1_TF_CONJ_HI + t], diff_hi);
          }
        }
      }
      if (!iv_is_finite(tf[L0C1_TF_FIX_LAM0 + t]) || !iv_is_finite(tf[L0C1_TF_CONJ_HI + t])) {
        st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
      }
    }
    t = t + 1ULL;
  }
  return true;
}

/* 12. Batched B_tile = 16 FIXED0-skipping dual-leaf tile verifier */
BWEN_FN bool l0c1_check_dual_tile(const BwenL0C1Prob *prob, const f64 *lam0,
                                  const u64 *comp_id, BwenL0C1State *st, f64 tol) {
  u64 b_cnt = st->tile_cnt;
  if (b_cnt == 0ULL) { return true; }
  if (b_cnt > L0C1_TILE_B) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  if (!l0c1_tile_prep(prob, st)) { return false; }
  u64 p = prob->p; u64 stride = st->stride;
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    u64 act_mask = 0ULL;
    u64 t = 0ULL;
    while (t < b_cnt) {
      if (st->tile_assign[t * stride + j] != L0C1_FIXED0) {
        act_mask = act_mask | (1ULL << t);
      }
      t = t + 1ULL;
    }
    if (act_mask != 0ULL) {
      if (!l0c1_tile_col_step(prob, lam0, comp_id, j, act_mask, st)) { return false; }
    }
    j = j + 1ULL;
  }
  const f64 *tf = st->tile_f64;
  const u64 *tu = st->tile_u64;
  u64 t = 0ULL;
  while (t < b_cnt) {
    f64 conj_hi = tf[L0C1_TF_CONJ_HI + t];
    f64 bonus_lo = tf[L0C1_TF_BONUS_LO + t];
    f64 mu = tf[L0C1_TF_MU + t];
    if (comp_d) {
      const f64 *cg = st->tile_cl_g + t * p;
      u64 c = 0ULL;
      while (c < st->n_comps) {
        if (cg[c] > 0.0) { conj_hi = f64_add_hi(conj_hi, cg[c]); }
        c = c + 1ULL;
      }
    }
    u64 mm = tu[L0C1_TU_MM + t];
    if (mm != 0ULL) {
      u64 g = 0ULL;
      while (g < 64ULL) {
        if (((mm >> g) & 1ULL) != 0ULL) {
          u64 slot = t * 64ULL + g;
          if (st->tile_mp_cnt[slot] == 0ULL) {
            st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
          }
          f64 mg = st->tile_mp_max[slot];
          if (!iv_is_finite(mg)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
          if (mg < mu) {
            f64 bg = f64_sub_lo(mu, mg);
            if (!iv_is_finite(bg)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
            if (bg > 0.0) { bonus_lo = f64_add_lo(bonus_lo, bg); }
          } else if (comp_d && mg > mu) {
            f64 eg = f64_sub_hi(mg, mu);
            if (!iv_is_finite(eg)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
            if (eg > 0.0) { conj_hi = f64_add_hi(conj_hi, eg); }
          }
        }
        g = g + 1ULL;
      }
    }
    f64 d_lo = f64_sub_lo(
      f64_add_lo(tf[L0C1_TF_DUAL_FIT + t], f64_add_lo(tf[L0C1_TF_FIX_LAM0 + t], bonus_lo)),
      conj_hi);
    f64 gap_hi = f64_sub_hi(tf[L0C1_TF_CUTOFF + t], d_lo);
    if (!iv_is_finite(d_lo) || !iv_is_finite(gap_hi) || !(gap_hi <= tol)) {
      st->cert.err_code = L0C1_ERR_GAP_ABOVE_TOL; return false;
    }
    if (st->leaves_checked == 0ULL || d_lo < st->min_D_lo) { st->min_D_lo = d_lo; }
    st->leaves_checked = st->leaves_checked + 1ULL;
    t = t + 1ULL;
  }
  st->tile_cnt = 0ULL;
  return true;
}

/* 13a. Evaluate node dual bound from pre-filled st->cj_buf + tile_f64[SCR_FIT] */
BWEN_FN bool l0c1_eval_cj_top(const BwenL0C1Prob *prob, const f64 *lam0,
                              const u64 *comp_id, f64 mu, BwenL0C1State *st) {
  u64 p = prob->p; u64 K = st->card_K;
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 mm = st->stack_mm[st->sp - 1ULL];
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) { st->tile_cl_g[c] = 0.0; c = c + 1ULL; }
  }
  if (mm != 0ULL) {
    u64 g = 0ULL;
    while (g < 64ULL) { st->tile_mp_max[g] = iv_ninf(); st->tile_mp_cnt[g] = 0ULL; g = g + 1ULL; }
  }
  u64 k1 = 0ULL; f64 fix_lam0 = 0.0; f64 conj_hi = 0.0; u64 j = 0ULL;
  while (j < p) {
    u8 ast = top[j];
    if (ast != L0C1_FIXED0) {
      f64 cj = st->cj_buf[j];
      if (!iv_is_finite(cj)) { st->cert.err_code = L0C1_ERR_DUAL_INFEAS; return false; }
      if (ast == L0C1_FIXED1) {
        k1 = k1 + 1ULL; fix_lam0 = f64_add_lo(fix_lam0, lam0[j]);
        conj_hi = f64_add_hi(conj_hi, cj);
      } else if (ast >= L0C1_MP_BASE) {
        u64 g = (u64)(ast - L0C1_MP_BASE);
        if (g >= 64ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
        f64 gj_hi = f64_sub_hi(cj, lam0[j]);
        if (!iv_is_finite(gj_hi)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
        if (st->tile_mp_cnt[g] == 0ULL || gj_hi > st->tile_mp_max[g]) {
          st->tile_mp_max[g] = gj_hi;
        }
        st->tile_mp_cnt[g] = st->tile_mp_cnt[g] + 1ULL;
        if (!comp_d) {
          f64 dh = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
          if (!iv_is_finite(dh)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
          if (dh > 0.0) { conj_hi = f64_add_hi(conj_hi, dh); }
        }
      } else {
        f64 dh = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
        if (!iv_is_finite(dh)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
        f64 dhp = (dh > 0.0) ? dh : 0.0;
        st->tmp_beta[j] = dhp;
        if (dhp > 0.0) {
          if (comp_d) {
            u64 cid = comp_id[j];
            if (dhp > st->tile_cl_g[cid]) { st->tile_cl_g[cid] = dhp; }
          } else { conj_hi = f64_add_hi(conj_hi, dhp); }
        }
      }
    }
    j = j + 1ULL;
  }
  if (k1 > K) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  if (K > k1 && mu > 0.0) { conj_hi = f64_add_hi(conj_hi, f64_mul_hi((f64)(K - k1), mu)); }
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      if (st->tile_cl_g[c] > 0.0) { conj_hi = f64_add_hi(conj_hi, st->tile_cl_g[c]); }
      c = c + 1ULL;
    }
  }
  f64 bonus_lo = 0.0;
  if (mm != 0ULL) {
    u64 g = 0ULL;
    while (g < 64ULL) {
      if (((mm >> g) & 1ULL) != 0ULL) {
        if (st->tile_mp_cnt[g] == 0ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
        f64 mg = st->tile_mp_max[g];
        if (!iv_is_finite(mg)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
        if (mg < mu) {
          f64 bg = f64_sub_lo(mu, mg);
          if (bg > 0.0) { bonus_lo = f64_add_lo(bonus_lo, bg); }
        } else if (comp_d && mg > mu) {
          f64 eg = f64_sub_hi(mg, mu);
          if (eg > 0.0) { conj_hi = f64_add_hi(conj_hi, eg); }
        }
      }
      g = g + 1ULL;
    }
  }
  f64 fit = st->tile_f64[L0C1_TF_SCR_FIT];
  f64 d_lo = f64_sub_lo(f64_add_lo(fit, f64_add_lo(fix_lam0, bonus_lo)), conj_hi);
  f64 gap_hi = f64_sub_hi(st->pool_pHi[st->pool_M - 1ULL], d_lo);
  if (!iv_is_finite(d_lo) || !iv_is_finite(gap_hi)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  st->cert.D_lo = d_lo;
  st->tile_f64[L0C1_TF_SCR_GAP] = (gap_hi > 0.0) ? gap_hi : 0.0;
  st->tile_f64[L0C1_TF_SCR_MU] = mu;
  return true;
}

/* 13b. Apply verified FIX0 / FIX1 / COMP_DISTINCT MUST_PICK / MP_DOM0 ops on stack top */
BWEN_FN bool l0c1_apply_screen_ops(u64 p, const f64 *lam0, const u64 *comp_id,
                                   const u64 *fix_idx, u64 n_fix, BwenL0C1State *st) {
  u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 mm0 = st->stack_mm[st->sp - 1ULL]; u64 mm = mm0;
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  f64 gap_hi = st->tile_f64[L0C1_TF_SCR_GAP]; f64 mu = st->tile_f64[L0C1_TF_SCR_MU];
  u64 r = 0ULL;
  while (r < n_fix) {
    u64 op_w = fix_idx[r]; u64 kind = op_w >> 32ULL; u64 arg = op_w & 0xFFFFFFFFULL;
    if (kind == L0C1_SCR_KIND_FIX0) {
      if (arg >= p || top[arg] != L0C1_UNDEC) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      f64 sum_hi = f64_add_hi(st->cj_buf[arg], gap_hi);
      f64 thr_lo = f64_add_lo(lam0[arg], mu);
      if (!iv_is_finite(sum_hi) || !iv_is_finite(thr_lo) || !(sum_hi < thr_lo)) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      top[arg] = L0C1_FIXED0;
    } else if (kind == L0C1_SCR_KIND_FIX1) {
      if (arg >= p || top[arg] != L0C1_UNDEC) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      f64 dh = st->tmp_beta[arg];
      if (!comp_d) {
        if (!(dh > gap_hi)) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
        top[arg] = L0C1_FIXED1;
      } else {
        u64 cid = comp_id[arg]; f64 sec_hi = 0.0; u64 j = 0ULL;
        while (j < p) {
          if (comp_id[j] == cid) {
            if (top[j] == L0C1_FIXED1 || top[j] >= L0C1_MP_BASE) {
              st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
            }
            if (j != arg && top[j] == L0C1_UNDEC) {
              f64 dj = st->tmp_beta[j];
              if (dj > sec_hi) { sec_hi = dj; }
            }
          }
          j = j + 1ULL;
        }
        f64 adv_lo = f64_sub_lo(dh, sec_hi);
        if (!iv_is_finite(adv_lo) || !(adv_lo > gap_hi)) {
          st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
        }
        top[arg] = L0C1_FIXED1; j = 0ULL;
        while (j < p) {
          if (j != arg && comp_id[j] == cid) { top[j] = L0C1_FIXED0; }
          j = j + 1ULL;
        }
      }
    } else if (kind == L0C1_SCR_KIND_MP_COMP) {
      u64 cid = arg & 0xFFFFULL; u64 g = (arg >> 16ULL) & 0xFFFFULL;
      if (!comp_d || cid >= st->n_comps || g >= 64ULL || ((mm >> g) & 1ULL) != 0ULL) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      u64 u_cnt = 0ULL; f64 best_dh = 0.0; u64 j = 0ULL;
      while (j < p) {
        if (comp_id[j] == cid) {
          if (top[j] == L0C1_FIXED1 || top[j] >= L0C1_MP_BASE) {
            st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
          }
          if (top[j] == L0C1_UNDEC) {
            u_cnt = u_cnt + 1ULL;
            f64 dj = st->tmp_beta[j];
            if (dj > best_dh) { best_dh = dj; }
          }
        }
        j = j + 1ULL;
      }
      if (u_cnt < 2ULL || !(best_dh > gap_hi)) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      u8 mtag = (u8)(L0C1_MP_BASE + g); j = 0ULL;
      while (j < p) {
        if (comp_id[j] == cid && top[j] == L0C1_UNDEC) { top[j] = mtag; }
        j = j + 1ULL;
      }
      mm = mm | (1ULL << g); st->stack_mm[st->sp - 1ULL] = mm;
    } else if (kind == L0C1_SCR_KIND_MP_DOM0) {
      if (!comp_d || arg >= p || top[arg] < L0C1_MP_BASE) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      u64 g = (u64)(top[arg] - L0C1_MP_BASE);
      if (g >= 64ULL || ((mm0 >> g) & 1ULL) == 0ULL || st->tile_mp_cnt[g] == 0ULL) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      f64 gj_hi = f64_sub_hi(st->cj_buf[arg], lam0[arg]);
      f64 adv_lo = f64_sub_lo(st->tile_mp_max[g], gj_hi);
      if (!iv_is_finite(gj_hi) || !iv_is_finite(adv_lo) || !(adv_lo > gap_hi)) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      top[arg] = L0C1_FIXED0;
    } else { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    r = r + 1ULL;
  }
  return true;
}

/* 13c. Verified bulk screening on stack top (OP_SCREEN & zero-rescan OP_RESCREEN_MU) */
BWEN_FN bool l0c1_screen_top(const BwenL0C1Prob *prob, const f64 *lam0,
                             const u64 *comp_id, const u64 *cert_w,
                             u64 clen_w, BwenL0C1State *st) {
  u64 pos = st->cur_pos; u64 n = prob->n; u64 p = prob->p;
  if (st->sp == 0ULL || st->pool_len != st->pool_M || pos == 0ULL || pos + 2ULL > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  bool is_rescr = (cert_w[pos - 1ULL] == L0C1_OP_RESCREEN_MU);
  f64 mu = c0_bits_to_f64(cert_w[pos]); u64 n_fix = cert_w[pos + 1ULL]; pos = pos + 2ULL;
  u64 tail_w = is_rescr ? 0ULL : n;
  if (!iv_is_finite(mu) || !(mu >= 0.0) || n_fix == 0ULL || n_fix > 2ULL * p ||
      pos + n_fix + tail_w > clen_w) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  const u64 *fix_idx = cert_w + pos;
  if (!is_rescr) {
    const f64 *th = (const f64 *)(cert_w + pos + n_fix);
    const u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
    if (!iv_dot_f64(prob->y, th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    f64 yt_lo = st->cert.tmp_lo;
    if (!iv_norm2_sq_f64(th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    f64 tt_hi = st->cert.tmp_hi;
    f64 dual_fit = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
    f64 ct_hi = f64_mul_hi(st->n_coeff_hi, f64_sqrt_hi(tt_hi));
    if (!iv_is_finite(dual_fit) || !iv_is_finite(ct_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    u64 j = 0ULL;
    while (j < p) {
      if (top[j] == L0C1_FIXED0) { st->cj_buf[j] = 0.0; }
      else {
        const f64 *xj = prob->X + j * n;
        if (st->col_norm_ok[j] == 0u) {
          if (!iv_norm2_sq_f64(xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
            st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
          }
          f64 cn_hi = f64_sqrt_hi(st->cert.tmp_hi);
          if (!iv_is_finite(cn_hi)) { st->cert.err_code = L0C1_ERR_BAD_PROB; return false; }
          st->col_norm_hi[j] = cn_hi; st->col_norm_ok[j] = 1u;
        }
        f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_hi[j], ct_hi), st->eta_n);
        if (!iv_dot_norm_f64(xj, th, n, err_hi, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
          st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
        }
        f64 cj = l0c1_coord_conj_hi(prob, j, st->cert.tmp_lo, st->cert.tmp_hi);
        if (!iv_is_finite(cj)) { st->cert.err_code = L0C1_ERR_DUAL_INFEAS; return false; }
        st->cj_buf[j] = cj;
      }
      j = j + 1ULL;
    }
    st->tile_f64[L0C1_TF_SCR_FIT] = dual_fit;
  }
  if (!l0c1_eval_cj_top(prob, lam0, comp_id, mu, st)) { return false; }
  if (!l0c1_apply_screen_ops(p, lam0, comp_id, fix_idx, n_fix, st)) { return false; }
  st->cur_pos = pos + n_fix + tail_w;
  return true;
}

/* 13d. Prepare T <= 16 Kelley OA cuts (exact 2^48 integer simplex weights + dual_fit) */
BWEN_FN bool l0c1_mc_prep_cuts(const BwenL0C1Prob *prob, const u64 *w_ints,
                               const u64 *th_words, u64 T, BwenL0C1State *st) {
  u64 n = prob->n; f64 *tf = st->tile_f64;
  f64 w_scale = c0_bits_to_f64(L0C1_WEIGHT_SCALE_BITS);
  u64 m_sum = 0ULL; f64 bar_fit = 0.0; u64 t = 0ULL;
  while (t < T) {
    u64 mt = w_ints[t];
    if (mt == 0ULL || mt > L0C1_WEIGHT_ONE || L0C1_WEIGHT_ONE - m_sum < mt) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    m_sum = m_sum + mt; f64 wt = (f64)mt * w_scale; tf[L0C1_TF_WEIGHT + t] = wt;
    f64 *dth = st->tile_theta + t * n; const u64 *src = th_words + t * n; u64 i = 0ULL;
    while (i < n) { dth[i] = c0_bits_to_f64(src[i]); i = i + 1ULL; }
    if (!iv_dot_f64(prob->y, dth, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    f64 yt_lo = st->cert.tmp_lo;
    if (!iv_norm2_sq_f64(dth, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    f64 tt_hi = st->cert.tmp_hi;
    f64 fit_t = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
    f64 ct_hi = f64_mul_hi(st->n_coeff_hi, f64_sqrt_hi(tt_hi));
    if (!iv_is_finite(fit_t) || !iv_is_finite(ct_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    tf[L0C1_TF_CT_HI + t] = ct_hi;
    bar_fit = f64_add_lo(bar_fit, f64_mul_lo(wt, fit_t));
    if (!iv_is_finite(bar_fit)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
    t = t + 1ULL;
  }
  if (m_sum != L0C1_WEIGHT_ONE) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  tf[L0C1_TF_SCR_FIT] = bar_fit;
  return true;
}

/* 13e. Single B_tile = 16 tiled X^T Theta pass computing weighted conjugates bar_c_hi[j] */
BWEN_FN bool l0c1_mc_fill_cj(const BwenL0C1Prob *prob, u64 T, BwenL0C1State *st) {
  u64 n = prob->n; u64 p = prob->p;
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  f64 *tf = st->tile_f64; u64 j = 0ULL;
  while (j < p) {
    if (top[j] == L0C1_FIXED0) { st->cj_buf[j] = 0.0; }
    else {
      const f64 *xj = prob->X + j * n;
      if (st->col_norm_ok[j] == 0u) {
        if (!iv_norm2_sq_f64(xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
          st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
        }
        f64 cn_hi = f64_sqrt_hi(st->cert.tmp_hi);
        if (!iv_is_finite(cn_hi)) { st->cert.err_code = L0C1_ERR_BAD_PROB; return false; }
        st->col_norm_hi[j] = cn_hi; st->col_norm_ok[j] = 1u;
      }
      f64 cn_j = st->col_norm_hi[j]; u64 t0 = 0ULL;
      while (t0 + 4ULL <= T) {
        l0c1_dot4_tile(xj, st->tile_theta + t0 * n, n, n, tf + L0C1_TF_DOTS + t0);
        t0 = t0 + 4ULL;
      }
      u64 tail_start = t0; f64 bar_c = 0.0; u64 t = 0ULL;
      while (t < T) {
        f64 err_hi = f64_add_hi(f64_mul_hi(cn_j, tf[L0C1_TF_CT_HI + t]), st->eta_n);
        f64 v_lo = iv_ninf(); f64 v_hi = iv_pinf();
        if (t < tail_start) {
          f64 s = tf[L0C1_TF_DOTS + t];
          if (!iv_is_finite(s) || !iv_is_finite(err_hi)) {
            st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
          }
          v_lo = f64_sub_lo(s, err_hi); v_hi = f64_add_hi(s, err_hi);
        } else {
          if (!iv_dot_norm_f64(xj, st->tile_theta + t * n, n, err_hi,
                               &st->cert.tmp_lo, &st->cert.tmp_hi)) {
            st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
          }
          v_lo = st->cert.tmp_lo; v_hi = st->cert.tmp_hi;
        }
        f64 cj_t = l0c1_coord_conj_hi(prob, j, v_lo, v_hi);
        if (!iv_is_finite(cj_t)) { st->cert.err_code = L0C1_ERR_DUAL_INFEAS; return false; }
        bar_c = f64_add_hi(bar_c, f64_mul_hi(tf[L0C1_TF_WEIGHT + t], cj_t));
        if (!iv_is_finite(bar_c)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
        t = t + 1ULL;
      }
      st->cj_buf[j] = bar_c;
    }
    j = j + 1ULL;
  }
  return true;
}

/* 13f. Verify OP_MULTICUT_PRUNE (tag 13) or OP_MULTICUT_SCREEN (tag 14) */
BWEN_FN bool l0c1_step_multicut(const BwenL0C1Prob *prob, const f64 *lam0,
                                const u64 *comp_id, const u64 *cert_w,
                                u64 clen_w, BwenL0C1State *st) {
  u64 pos = st->cur_pos; u64 n = prob->n; u64 p = prob->p;
  if (st->sp == 0ULL || st->pool_len != st->pool_M || pos < 3ULL || pos > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  bool is_scr = (cert_w[pos - 1ULL] == L0C1_OP_MULTICUT_SCREEN);
  u64 hdr_w = is_scr ? 3ULL : 2ULL;
  if (pos + hdr_w > clen_w) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  f64 mu = c0_bits_to_f64(cert_w[pos]); u64 T = cert_w[pos + 1ULL];
  u64 n_fix = is_scr ? cert_w[pos + 2ULL] : 0ULL; pos = pos + hdr_w;
  if (!iv_is_finite(mu) || !(mu >= 0.0) || T == 0ULL || T > L0C1_TILE_B ||
      (is_scr && (n_fix == 0ULL || n_fix > 2ULL * p)) || pos + T + n_fix + T * n > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  const u64 *w_ints = cert_w + pos; const u64 *fix_idx = cert_w + pos + T;
  const u64 *th_words = cert_w + pos + T + n_fix;
  if (!l0c1_mc_prep_cuts(prob, w_ints, th_words, T, st)) { return false; }
  if (!l0c1_mc_fill_cj(prob, T, st)) { return false; }
  if (!l0c1_eval_cj_top(prob, lam0, comp_id, mu, st)) { return false; }
  if (is_scr) {
    if (!l0c1_apply_screen_ops(p, lam0, comp_id, fix_idx, n_fix, st)) { return false; }
  } else {
    f64 tol = c0_bits_to_f64(cert_w[2ULL]); f64 d_lo = st->cert.D_lo;
    if (!(st->tile_f64[L0C1_TF_SCR_GAP] <= tol)) {
      st->cert.err_code = L0C1_ERR_GAP_ABOVE_TOL; return false;
    }
    if (st->leaves_checked == 0ULL || d_lo < st->min_D_lo) { st->min_D_lo = d_lo; }
    st->leaves_checked = st->leaves_checked + 1ULL; st->sp = st->sp - 1ULL;
  }
  st->cur_pos = pos + T + n_fix + T * n;
  return true;
}

/* 14. Binary branch step (OP_BRANCH) */
BWEN_FN bool l0c1_step_branch(u64 p, const u64 *comp_id, const u64 *cert_w,
                              u64 clen_w, BwenL0C1State *st) {
  if (st->sp == 0ULL || st->sp >= st->max_depth || st->cur_pos >= clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 bv = cert_w[st->cur_pos]; st->cur_pos = st->cur_pos + 1ULL;
  u8 *c0 = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u8 *c1 = st->stack_assign + st->sp * st->stride;
  if (bv >= p || c0[bv] != L0C1_UNDEC) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 j = 0ULL;
  while (j < p) { c1[j] = c0[j]; j = j + 1ULL; }
  st->stack_mm[st->sp] = st->stack_mm[st->sp - 1ULL];
  c0[bv] = L0C1_FIXED0;
  c1[bv] = L0C1_FIXED1;
  if ((st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL) {
    u64 cid = comp_id[bv];
    j = 0ULL;
    while (j < p) {
      if (j != bv && comp_id[j] == cid) {
        if (c1[j] == L0C1_FIXED1 || c1[j] >= L0C1_MP_BASE) {
          st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
        }
        c1[j] = L0C1_FIXED0;
      }
      j = j + 1ULL;
    }
  }
  st->sp = st->sp + 1ULL;
  return true;
}

/* 15. SOS1 cluster branch / split / singleton step */
BWEN_FN bool l0c1_step_sos1(u64 p, const u64 *comp_id, const u64 *cert_w,
                            u64 clen_w, u64 tag, BwenL0C1State *st) {
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  u64 stride = st->stride;
  if (tag == L0C1_OP_SOS1_SINGLETON) {
    if (st->sp == 0ULL || st->cur_pos + 2ULL > clen_w) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    u64 g = cert_w[st->cur_pos]; u64 idx = cert_w[st->cur_pos + 1ULL];
    st->cur_pos = st->cur_pos + 2ULL;
    u64 mm0 = st->stack_mm[st->sp - 1ULL];
    u8 *top = st->stack_assign + (st->sp - 1ULL) * stride;
    u8 mtag = (u8)(L0C1_MP_BASE + g);
    if (g >= 64ULL || ((mm0 >> g) & 1ULL) == 0ULL || idx >= p || top[idx] != mtag) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    u64 j = 0ULL;
    while (j < p) {
      if (j != idx && top[j] == mtag) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      j = j + 1ULL;
    }
    top[idx] = L0C1_FIXED1;
    st->stack_mm[st->sp - 1ULL] = mm0 & ~(1ULL << g);
    return true;
  }
  if (st->sp == 0ULL || st->sp >= st->max_depth || st->cur_pos + 2ULL > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 g = cert_w[st->cur_pos]; u64 cnt = cert_w[st->cur_pos + 1ULL];
  st->cur_pos = st->cur_pos + 2ULL;
  u64 mm0 = st->stack_mm[st->sp - 1ULL];
  if (g >= 64ULL || cnt == 0ULL || cnt > p || st->cur_pos + cnt > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u8 *c0 = st->stack_assign + (st->sp - 1ULL) * stride;
  u8 *c1 = st->stack_assign + st->sp * stride;
  u8 mtag = (u8)(L0C1_MP_BASE + g);
  u64 j = 0ULL;
  while (j < p) { c1[j] = c0[j]; j = j + 1ULL; }
  if (tag == L0C1_OP_SOS1_BRANCH) {
    if (((mm0 >> g) & 1ULL) != 0ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    u64 cid0 = 0ULL;
    u64 r = 0ULL;
    while (r < cnt) {
      u64 idx = cert_w[st->cur_pos + r];
      if (idx >= p || c1[idx] != L0C1_UNDEC) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      if (comp_d) {
        if (r == 0ULL) { cid0 = comp_id[idx]; }
        else if (comp_id[idx] != cid0) {
          st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
        }
      }
      c0[idx] = L0C1_FIXED0; c1[idx] = mtag;
      r = r + 1ULL;
    }
    st->stack_mm[st->sp] = mm0 | (1ULL << g);
  } else {
    if (((mm0 >> g) & 1ULL) == 0ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    u64 r = 0ULL;
    while (r < cnt) {
      u64 idx = cert_w[st->cur_pos + r];
      if (idx >= p || c0[idx] != mtag) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      c0[idx] = L0C1_FIXED0; c1[idx] = 255u;
      r = r + 1ULL;
    }
    u8 repl = comp_d ? (u8)L0C1_FIXED0 : (u8)L0C1_UNDEC;
    j = 0ULL;
    while (j < p) {
      if (c1[j] == mtag) { c1[j] = repl; }
      else if (c1[j] == 255u) { c1[j] = mtag; }
      j = j + 1ULL;
    }
    st->stack_mm[st->sp] = mm0;
  }
  st->sp = st->sp + 1ULL;
  st->cur_pos = st->cur_pos + cnt;
  return true;
}

/* 16. Infeasibility & collapse-0 / collapse-1 step */
BWEN_FN bool l0c1_step_infeas_collapse(const BwenL0C1Prob *prob, u64 tag,
                                       BwenL0C1State *st) {
  if (st->sp == 0ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  u64 p = prob->p; u64 K = st->card_K;
  bool exact_k = (st->flags & L0C1_FLAG_EXACT_K) != 0ULL;
  bool min_eff = (st->flags & L0C1_FLAG_MIN_EFFECT) != 0ULL;
  u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 mm = st->stack_mm[st->sp - 1ULL];
  if (tag == L0C1_OP_INFEAS) {
    u64 k1 = 0ULL; u64 n_und = 0ULL; bool box_inf = false;
    u64 g = 0ULL;
    while (g < 64ULL) { st->tile_mp_cnt[g] = 0ULL; g = g + 1ULL; }
    u64 j = 0ULL;
    while (j < p) {
      u8 s = top[j];
      if (s == L0C1_FIXED1) {
        k1 = k1 + 1ULL;
        if (min_eff) {
          if (prob->lo[j] > -st->delta_min && prob->hi[j] < st->delta_min) { box_inf = true; }
        } else if (prob->lo[j] == 0.0 && prob->hi[j] == 0.0) { box_inf = true; }
      } else if (s == L0C1_UNDEC) {
        n_und = n_und + 1ULL;
      } else if (s >= L0C1_MP_BASE) {
        n_und = n_und + 1ULL;
        u64 mg = (u64)(s - L0C1_MP_BASE);
        if (mg < 64ULL) { st->tile_mp_cnt[mg] = st->tile_mp_cnt[mg] + 1ULL; }
      }
      j = j + 1ULL;
    }
    u64 mp_act = 0ULL; bool empty_mp = false;
    g = 0ULL;
    while (g < 64ULL) {
      if (((mm >> g) & 1ULL) != 0ULL) {
        mp_act = mp_act + 1ULL;
        if (st->tile_mp_cnt[g] == 0ULL) { empty_mp = true; }
      }
      g = g + 1ULL;
    }
    if (!box_inf && !empty_mp && !(k1 + mp_act > K) &&
        !(exact_k && (k1 + n_und < K))) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    st->sp = st->sp - 1ULL;
    return true;
  }
  if (tag == L0C1_OP_COLLAPSE0) {
    u64 k1 = 0ULL; u64 mp_act = 0ULL;
    u64 g = 0ULL;
    while (g < 64ULL) { if (((mm >> g) & 1ULL) != 0ULL) { mp_act = mp_act + 1ULL; } g = g + 1ULL; }
    u64 j = 0ULL;
    while (j < p) { if (top[j] == L0C1_FIXED1) { k1 = k1 + 1ULL; } j = j + 1ULL; }
    if (k1 + mp_act != K) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    j = 0ULL;
    while (j < p) { if (top[j] == L0C1_UNDEC) { top[j] = L0C1_FIXED0; } j = j + 1ULL; }
    return true;
  }
  if (!exact_k || mm != 0ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  u64 k1 = 0ULL; u64 n_und = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (top[j] == L0C1_FIXED1) { k1 = k1 + 1ULL; }
    else if (top[j] == L0C1_UNDEC) { n_und = n_und + 1ULL; }
    else if (top[j] >= L0C1_MP_BASE) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    j = j + 1ULL;
  }
  if (k1 + n_und != K) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  j = 0ULL;
  while (j < p) { if (top[j] == L0C1_UNDEC) { top[j] = L0C1_FIXED1; } j = j + 1ULL; }
  return true;
}

/* 17. Buffer one DUAL_PRUNE or CLOSE_LEAF leaf into the B_tile = 16 dual tile */
BWEN_FN bool l0c1_step_buffer_leaf(const BwenL0C1Prob *prob, const u64 *cert_w,
                                   u64 clen_w, u64 tag, BwenL0C1State *st) {
  u64 n = prob->n; u64 p = prob->p; u64 K = st->card_K; u64 stride = st->stride;
  if (st->sp == 0ULL || st->tile_cnt >= L0C1_TILE_B || st->cur_pos + 1ULL + n > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * stride;
  u64 mm = st->stack_mm[st->sp - 1ULL];
  u64 w_arg = cert_w[st->cur_pos];
  st->cur_pos = st->cur_pos + 1ULL;
  f64 mu = 0.0; f64 cut = 0.0; u64 k1 = 0ULL;
  if (tag == L0C1_OP_DUAL_PRUNE) {
    if (st->pool_len != st->pool_M) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    mu = c0_bits_to_f64(w_arg);
    cut = st->pool_pHi[st->pool_M - 1ULL];
    u64 j = 0ULL;
    while (j < p) { if (top[j] == L0C1_FIXED1) { k1 = k1 + 1ULL; } j = j + 1ULL; }
  } else {
    if (mm != 0ULL || st->pool_len == 0ULL) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    u64 j = 0ULL;
    while (j < p) {
      u8 s = top[j];
      if (s == L0C1_FIXED1) { k1 = k1 + 1ULL; }
      else if (s != L0C1_FIXED0) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
      j = j + 1ULL;
    }
    u64 hit_a = st->pool_len;
    u64 a = 0ULL;
    while (a < st->pool_len) {
      const f64 *pb = st->pool_beta + a * p;
      bool cons = true;
      j = 0ULL;
      while (j < p) {
        u8 s = top[j];
        if (s == L0C1_FIXED0 && pb[j] != 0.0) { cons = false; }
        if (s == L0C1_FIXED1 && pb[j] == 0.0) { cons = false; }
        j = j + 1ULL;
      }
      if (cons && hit_a == st->pool_len) { hit_a = a; }
      a = a + 1ULL;
    }
    if (hit_a < st->pool_len) {
      cut = st->pool_pHi[hit_a];
    } else if (st->pool_len == st->pool_M) {
      cut = st->pool_pHi[st->pool_M - 1ULL];
    } else {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    mu = 0.0;
  }
  if (k1 > K || !iv_is_finite(mu) || !(mu >= 0.0) || !iv_is_finite(cut)) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 slot = st->tile_cnt;
  u8 *da = st->tile_assign + slot * stride;
  u64 j = 0ULL;
  while (j < p) { da[j] = top[j]; j = j + 1ULL; }
  f64 *dth = st->tile_theta + slot * n;
  u64 i = 0ULL;
  while (i < n) {
    dth[i] = c0_bits_to_f64(cert_w[st->cur_pos + i]);
    i = i + 1ULL;
  }
  st->cur_pos = st->cur_pos + n;
  st->tile_f64[L0C1_TF_MU + slot] = mu;
  st->tile_f64[L0C1_TF_CUTOFF + slot] = cut;
  st->tile_u64[L0C1_TU_K1 + slot] = k1;
  st->tile_u64[L0C1_TU_MM + slot] = mm;
  st->tile_cnt = slot + 1ULL;
  st->sp = st->sp - 1ULL;
  return true;
}

/* 17a. Verify finite X >= 0 and lo >= 0 for nonnegative OBBT (L0C1_FLAG_OBBT) */
BWEN_FN bool l0c1_obbt_check_nonneg(const BwenL0C1Prob *prob) {
  u64 n = prob->n; u64 p = prob->p; u64 j = 0ULL;
  while (j < p) {
    if (!iv_is_finite(prob->lo[j]) || !(prob->lo[j] >= 0.0)) { return false; }
    j = j + 1ULL;
  }
  u64 tot = n * p; u64 i = 0ULL;
  while (i < tot) {
    if (!iv_is_finite(prob->X[i]) || !(prob->X[i] >= 0.0)) { return false; }
    i = i + 1ULL;
  }
  return true;
}

/* 17b. Dual-sphere OBBT prep: dot_lo -> tile_cl_g[p + j], D_lo, R_hi -> tmp_hi */
BWEN_FN bool l0c1_obbt_dual_radius(const BwenL0C1Prob *prob, const f64 *lam0, const u64 *comp_id,
                                   const f64 *th, f64 mu, BwenL0C1State *st) {
  u64 n = prob->n; u64 p = prob->p;
  if (!iv_dot_f64(prob->y, th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  f64 yt_lo = st->cert.tmp_lo;
  if (!iv_norm2_sq_f64(th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  f64 tt_hi = st->cert.tmp_hi;
  f64 dual_fit = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  f64 ct_hi = f64_mul_hi(st->n_coeff_hi, f64_sqrt_hi(tt_hi));
  if (!iv_is_finite(dual_fit) || !iv_is_finite(ct_hi)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    if (st->col_norm_ok[j] == 0u) {
      if (!iv_norm2_sq_f64(xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
      }
      f64 cn_hi = f64_sqrt_hi(st->cert.tmp_hi);
      if (!iv_is_finite(cn_hi)) { st->cert.err_code = L0C1_ERR_BAD_PROB; return false; }
      st->col_norm_hi[j] = cn_hi; st->col_norm_ok[j] = 1u;
    }
    f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_hi[j], ct_hi), st->eta_n);
    if (!iv_dot_norm_f64(xj, th, n, err_hi, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    st->tile_cl_g[p + j] = st->cert.tmp_lo;
    f64 cj = l0c1_coord_conj_hi(prob, j, st->cert.tmp_lo, st->cert.tmp_hi);
    if (!iv_is_finite(cj)) { st->cert.err_code = L0C1_ERR_DUAL_INFEAS; return false; }
    st->cj_buf[j] = cj; j = j + 1ULL;
  }
  st->tile_f64[L0C1_TF_SCR_FIT] = dual_fit;
  if (!l0c1_eval_cj_top(prob, lam0, comp_id, mu, st)) { return false; }
  f64 r_hi = f64_sqrt_hi(f64_mul_hi(2.0, st->tile_f64[L0C1_TF_SCR_GAP]));
  if (!iv_is_finite(r_hi)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
  st->cert.tmp_hi = r_hi; return true;
}

#include "bwen_l0_card_kkt_obbt.h"

/* 17c. Strict-root / SHARD_INIT-primal nonnegative u = X_j OBBT step (tag 15) */
BWEN_FN bool l0c1_step_obbt(const BwenL0C1Prob *prob, const f64 *lam0, const u64 *comp_id,
                            const u64 *cert_w, u64 clen_w, BwenL0C1State *st) {
  u64 pos = st->cur_pos; u64 n = prob->n; u64 p = prob->p;
  if ((st->flags & L0C1_FLAG_OBBT) == 0ULL || st->sp != 1ULL || st->tile_cnt != 0ULL ||
      st->leaves_checked != 0ULL || st->pool_len != st->pool_M || pos + 2ULL > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  bool is_shard = (st->flags & L0C1_FLAG_SHARD_INIT) != 0ULL;
  u64 j = 0ULL;
  if (!is_shard) {
    if (st->stack_mm[0] != 0ULL) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    while (j < p) {
      if (st->stack_assign[j] != L0C1_UNDEC) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      j = j + 1ULL;
    }
  }
  u64 mode = cert_w[pos];
  if (mode == L0C1_OBBT_DUAL_KKT) {
    return l0c1_step_obbt_kkt(prob, lam0, comp_id, cert_w, clen_w, st);
  }
  f64 mu = c0_bits_to_f64(cert_w[pos + 1ULL]); pos = pos + 2ULL;
  if (mode > L0C1_OBBT_PRIMAL_XJ || !iv_is_finite(mu) || !(mu >= 0.0)) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  bool use_dual = (mode == L0C1_OBBT_DUAL_XJ);
  if (use_dual && (is_shard || pos + n > clen_w)) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  f64 r_hi = 0.0;
  if (use_dual) {
    const f64 *th = (const f64 *)(cert_w + pos);
    if (!l0c1_obbt_dual_radius(prob, lam0, comp_id, th, mu, st)) { return false; }
    r_hi = st->cert.tmp_hi;
  } else {
    f64 p_cut = st->pool_pHi[st->pool_M - 1ULL];
    if (!iv_is_finite(p_cut) || !(p_cut >= 0.0)) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    r_hi = f64_sqrt_hi(f64_mul_hi(2.0, p_cut));
    if (!iv_is_finite(r_hi)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
  }
  f64 *eff_hi = st->tmp_beta + p; j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    if (!iv_norm2_sq_f64(xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
    }
    f64 cn2_lo = st->cert.tmp_lo; f64 cn_hi = f64_sqrt_hi(st->cert.tmp_hi);
    if (!iv_is_finite(cn_hi)) { st->cert.err_code = L0C1_ERR_BAD_PROB; return false; }
    if (st->col_norm_ok[j] == 0u) { st->col_norm_hi[j] = cn_hi; st->col_norm_ok[j] = 1u; }
    if (cn2_lo > 1e-18) {
      if (!iv_dot_f64(xj, prob->y, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
      }
      f64 base = use_dual ? f64_sub_hi(st->cert.tmp_hi, st->tile_cl_g[p + j]) : st->cert.tmp_hi;
      f64 hi_n = f64_div_hi(f64_add_hi(base, f64_mul_hi(cn_hi, r_hi)), cn2_lo);
      if (iv_is_finite(hi_n) && hi_n >= 0.0 && hi_n < eff_hi[j]) { eff_hi[j] = hi_n; }
    }
    j = j + 1ULL;
  }
  st->cur_pos = pos + (use_dual ? n : 0ULL); return true;
}

/* 17d. Self-certify finiteness of any untouched X column */
BWEN_FN bool l0c1_certify_unseen_x(const BwenL0C1Prob *prob, BwenL0C1State *st) {
  u64 n = prob->n; u64 p = prob->p; u64 j = 0ULL;
  while (j < p) {
    if (st->col_norm_ok[j] == 0u &&
        !iv_norm2_sq_f64(prob->X + j * n, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
    }
    j = j + 1ULL;
  }
  return true;
}

/* 17e. Initialize stack[0] from root (all UNDEC, mm=0) or SHARD_INIT header tail */
BWEN_FN bool l0c1_init_root_node(u64 p, const u64 *comp_id, const u64 *cert_w,
                                 u64 clen_w, BwenL0C1State *st) {
  bool is_init = (st->flags & L0C1_FLAG_SHARD_INIT) != 0ULL;
  if (!is_init) {
    u64 j = 0ULL;
    while (j < p) { st->stack_assign[j] = L0C1_UNDEC; j = j + 1ULL; }
    st->stack_mm[0] = 0ULL;
    st->sp = 1ULL;
    return true;
  }
  u64 stride = st->stride;
  u64 n_aw = stride >> 3ULL;
  u64 pos = st->cur_pos;
  if (pos + 1ULL + n_aw > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 init_mm = cert_w[pos];
  bool comp_d = (st->flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  u64 g = 0ULL;
  while (g < 64ULL) { st->tile_mp_cnt[g] = 0ULL; g = g + 1ULL; }
  u64 k1 = 0ULL;
  u64 j = 0ULL;
  while (j < stride) {
    u64 w = cert_w[pos + 1ULL + (j >> 3ULL)];
    u64 sh = (j & 7ULL) * 8ULL;
    u8 s = (u8)((w >> sh) & 255ULL);
    if (j >= p) {
      if (s != 0u) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    } else {
      if (s == L0C1_FIXED1) {
        k1 = k1 + 1ULL;
      } else if (s >= L0C1_MP_BASE) {
        u64 mg = (u64)(s - L0C1_MP_BASE);
        if (mg >= 64ULL || ((init_mm >> mg) & 1ULL) == 0ULL) {
          st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
        }
        if (comp_d) {
          u64 cid = comp_id[j];
          if (st->tile_mp_cnt[mg] == 0ULL) {
            st->tile_mp_cnt[mg] = cid + 1ULL;
          } else if (st->tile_mp_cnt[mg] != cid + 1ULL) {
            st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
          }
        } else {
          st->tile_mp_cnt[mg] = 1ULL;
        }
      }
      st->stack_assign[j] = s;
    }
    j = j + 1ULL;
  }
  if (k1 > st->card_K) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  g = 0ULL;
  while (g < 64ULL) {
    if (((init_mm >> g) & 1ULL) != 0ULL && st->tile_mp_cnt[g] == 0ULL) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    g = g + 1ULL;
  }
  st->stack_mm[0] = init_mm;
  st->sp = 1ULL;
  st->cur_pos = pos + 1ULL + n_aw;
  return true;
}

/* 17f. Verbatim zero-hash frontier defer step (OP_FRONTIER_DEFER, tag 16) */
BWEN_FN bool l0c1_step_frontier_defer(u64 p, const u64 *cert_w, u64 clen_w,
                                      BwenL0C1State *st) {
  u64 stride = st->stride;
  u64 n_aw = stride >> 3ULL;
  u64 pos = st->cur_pos;
  if ((st->flags & L0C1_FLAG_SHARD_DEFER) == 0ULL || st->sp == 0ULL ||
      st->tile_cnt != 0ULL || pos + 2ULL + n_aw > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 shard_id = cert_w[pos];
  u64 exp_mm = cert_w[pos + 1ULL];
  if (shard_id == 0ULL || exp_mm != st->stack_mm[st->sp - 1ULL]) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * stride;
  u64 j = 0ULL;
  while (j < stride) {
    u64 w = cert_w[pos + 2ULL + (j >> 3ULL)];
    u64 sh = (j & 7ULL) * 8ULL;
    u8 b = (u8)((w >> sh) & 255ULL);
    if (j < p) {
      if (b != top[j]) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    } else {
      if (b != 0u) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    }
    j = j + 1ULL;
  }
  st->sp = st->sp - 1ULL;
  st->leaves_checked = st->leaves_checked + 1ULL;
  st->cur_pos = pos + 2ULL + n_aw;
  return true;
}

#include "bwen_l0_card_depth_psd.h"

/* 18. Single-pass DFS L0C1 proof-tree stream verifier */
BWEN_FN bool l0c1_replay_stream(const BwenL0C1Prob *prob, const f64 *lam0,
                                const u64 *comp_id, const u64 *cert_w,
                                u64 clen_w, BwenL0C1State *st) {
  u64 p = prob->p;
  f64 tol = c0_bits_to_f64(cert_w[2ULL]);
  BwenL0C1PsdState *psd = l0c1_get_psd(prob, st);
  if (!l0c1_init_root_node(p, comp_id, cert_w, clen_w, st)) { return false; }
  st->tile_cnt = 0ULL;
  bool last_scr_valid = false;
  u64 ev = 0ULL;
  while (ev < st->n_events) {
    if (st->cur_pos >= clen_w) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    u64 tag = cert_w[st->cur_pos];
    st->cur_pos = st->cur_pos + 1ULL;
    if (tag == L0C1_OP_SPARSE_BETA) {
      last_scr_valid = false;
      if (st->tile_cnt > 0ULL && !l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) {
        return false;
      }
      if (!l0c1_sparse_primal_upper(prob, lam0, comp_id, cert_w, clen_w, st)) { return false; }
      (void)l0c1_pool_insert(st, st->tmp_beta, st->cert.P_hi, p, st->pool_M);
    } else if (tag == L0C1_OP_BRANCH) {
      last_scr_valid = false;
      if (!l0c1_step_branch(p, comp_id, cert_w, clen_w, st)) { return false; }
    } else if (tag == L0C1_OP_SOS1_BRANCH || tag == L0C1_OP_SOS1_SPLIT ||
               tag == L0C1_OP_SOS1_SINGLETON) {
      last_scr_valid = false;
      if (!l0c1_step_sos1(p, comp_id, cert_w, clen_w, tag, st)) { return false; }
    } else if (tag == L0C1_OP_INFEAS || tag == L0C1_OP_COLLAPSE0 || tag == L0C1_OP_COLLAPSE1) {
      last_scr_valid = false;
      if (!l0c1_step_infeas_collapse(prob, tag, st)) { return false; }
    } else if (tag == L0C1_OP_DUAL_PRUNE || tag == L0C1_OP_CLOSE_LEAF) {
      last_scr_valid = false;
      if (!l0c1_step_buffer_leaf(prob, cert_w, clen_w, tag, st)) { return false; }
      if (st->tile_cnt == L0C1_TILE_B) {
        if (!l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) { return false; }
      }
    } else if (tag == L0C1_OP_SCREEN || tag == L0C1_OP_RESCREEN_MU) {
      if (tag == L0C1_OP_RESCREEN_MU && !last_scr_valid) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      if (st->tile_cnt > 0ULL && !l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) {
        return false;
      }
      if (!l0c1_screen_top(prob, lam0, comp_id, cert_w, clen_w, st)) { return false; }
      last_scr_valid = true;
    } else if (tag == L0C1_OP_MULTICUT_PRUNE || tag == L0C1_OP_MULTICUT_SCREEN) {
      if (st->tile_cnt > 0ULL && !l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) {
        return false;
      }
      if (!l0c1_step_multicut(prob, lam0, comp_id, cert_w, clen_w, st)) { return false; }
      last_scr_valid = (tag == L0C1_OP_MULTICUT_SCREEN);
    } else if (tag == L0C1_OP_OBBT_TIGHTEN) {
      last_scr_valid = false;
      if (!l0c1_step_obbt(prob, lam0, comp_id, cert_w, clen_w, st)) { return false; }
    } else if (tag == L0C1_OP_FRONTIER_DEFER) {
      last_scr_valid = false;
      if (st->tile_cnt > 0ULL && !l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) {
        return false;
      }
      if (!l0c1_step_frontier_defer(p, cert_w, clen_w, st)) { return false; }
    } else if (tag == L0C1_OP_NODE_PSD) {
      last_scr_valid = false;
      if (st->tile_cnt > 0ULL && !l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) {
        return false;
      }
      if (!l0c1_step_node_psd(prob, cert_w, clen_w, st, psd)) { return false; }
    } else if (tag == L0C1_OP_PSD_PRUNE || tag == L0C1_OP_PSD_MC_PRUNE ||
               tag == L0C1_OP_PSD_SCREEN) {
      if (st->tile_cnt > 0ULL && !l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) {
        return false;
      }
      if (!l0c1_psd_fill_cj(prob, cert_w, clen_w, tag, st, psd)) { return false; }
      if (!l0c1_eval_cj_top(prob, lam0, comp_id, st->tile_f64[L0C1_TF_SCR_MU], st)) {
        return false;
      }
      if (tag == L0C1_OP_PSD_SCREEN) {
        if (!l0c1_apply_screen_ops(p, lam0, comp_id, cert_w + psd->fix_off, psd->n_fix, st)) {
          return false;
        }
      } else {
        if (!l0c1_psd_finish_prune(tol, st, psd)) { return false; }
      }
      st->cur_pos = psd->next_pos;
      last_scr_valid = (tag == L0C1_OP_PSD_SCREEN);
    } else {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    l0c1_psd_pop_scope(st, psd);
    ev = ev + 1ULL;
  }
  if (st->tile_cnt > 0ULL && !l0c1_check_dual_tile(prob, lam0, comp_id, st, tol)) {
    return false;
  }
  bool is_sharded = (st->flags & (L0C1_FLAG_SHARD_DEFER | L0C1_FLAG_SHARD_INIT)) != 0ULL;
  if (st->cur_pos != clen_w || st->sp != 0ULL || st->pool_len == 0ULL) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  if (!is_sharded && (st->leaves_checked == 0ULL || !iv_is_finite(st->min_D_lo))) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  if (is_sharded && !iv_is_finite(st->min_D_lo)) {
    st->min_D_lo = st->pool_pHi[0ULL];
  }
  return true;
}

/* 19. Canonical 6-arg verified L0C1 proof-tree checker entrypoint */
BWEN_FN u64 bwen_l0_card_check_bytes(const u8 *prob_buf, u64 plen,
                                     const u8 *cert_buf, u64 clen,
                                     u8 *work, u64 wlen) {
  if (work == NULL || wlen < L0C1_OUT_HDR_BYTES || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  l0c1_wr_u64(work, 0ULL, 0ULL); l0c1_wr_f64(work, 8ULL, iv_ninf());
  l0c1_wr_f64(work, 16ULL, iv_pinf()); l0c1_wr_f64(work, 24ULL, iv_pinf());
  l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_BUF); l0c1_wr_u64(work, 40ULL, 0ULL);
  l0c1_wr_u64(work, 48ULL, 0ULL); l0c1_wr_u64(work, 56ULL, 0ULL);
  if (prob_buf == NULL || cert_buf == NULL || plen < L0C1_BWN1_HDR_BYTES ||
      clen < L0C1_HDR_WORDS * 8ULL || (((u64)prob_buf | plen) & 7ULL) != 0ULL ||
      (((u64)cert_buf | clen) & 7ULL) != 0ULL) { return 0ULL; }
  const u64 *cw = (const u64 *)cert_buf;
  u64 clen_w = clen / 8ULL;
  u64 magic = cw[0ULL]; u64 ver = cw[1ULL];
  f64 tol = c0_bits_to_f64(cw[2ULL]);
  u64 flags = cw[3ULL]; u64 K = cw[4ULL];
  f64 dmin = c0_bits_to_f64(cw[5ULL]);
  u64 n_comps = cw[6ULL]; u64 n_events = cw[7ULL];
  if (magic != L0C1_MAGIC || ver != L0C1_VERSION ||
      !iv_is_finite(tol) || !(tol >= 0.0) ||
      (flags & 0xFFFFFFFF00000080ULL) != 0ULL) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_CERT); return 0ULL;
  }
  u64 pool_M = (flags >> 8ULL) & 255ULL;
  u64 max_depth = (flags >> 16ULL) & 65535ULL;
  bool comp_d = (flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  bool min_eff = (flags & L0C1_FLAG_MIN_EFFECT) != 0ULL;
  bool has_obbt = (flags & L0C1_FLAG_OBBT) != 0ULL;
  bool has_node_psd = (flags & L0C1_FLAG_NODE_PSD) != 0ULL;
  if (has_node_psd && (flags & L0C1_FLAG_SHARD_DEFER) != 0ULL) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_CERT); return 0ULL;
  }
  if (min_eff) {
    if (!iv_is_finite(dmin) || !(dmin > 0.0)) {
      l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_CERT); return 0ULL;
    }
  } else if (cw[5ULL] != 0ULL) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_CERT); return 0ULL;
  }
  u64 n = l0c1_rd_u64(prob_buf, 16ULL);
  u64 p = l0c1_rd_u64(prob_buf, 24ULL);
  u64 need = l0c1_work_bytes(n, p, pool_M, max_depth);
  if (need == 0ULL || K > p) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_BUF); return 0ULL;
  }
  if (has_obbt) { need = need + p * 8ULL; }
  if (has_node_psd) { need = need + l0c1_psd_extra_bytes(n, p); }
  if (wlen < need) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_BUF); return 0ULL;
  }
  u64 hdr_tail = L0C1_HDR_WORDS + p + (comp_d ? p : 0ULL);
  if (clen_w < hdr_tail) { l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_CERT); return 0ULL; }
  u64 stride = l0c1_align8(p);
  u64 off = L0C1_OUT_HDR_BYTES;
  f64 *pool_pHi = (f64 *)(work + off); off = off + pool_M * 8ULL;
  f64 *pool_beta = (f64 *)(work + off); off = off + pool_M * p * 8ULL;
  BwenL0C1Prob *prob = (BwenL0C1Prob *)(work + off);
  off = off + l0c1_align8((u64)sizeof(BwenL0C1Prob));
  if (!l0c1_parse_prob_bytes(prob_buf, plen, prob)) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_PROB); return 0ULL;
  }
  const f64 *lam0 = (const f64 *)(cert_buf + L0C1_HDR_WORDS * 8ULL);
  const u64 *comp_id = comp_d ? (cw + L0C1_HDR_WORDS + p) : NULL;
  if (!l0c1_validate_prob(prob, lam0, comp_id, n_comps, flags)) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_PROB); return 0ULL;
  }
  BwenL0C1State *st = (BwenL0C1State *)(work + off);
  off = off + l0c1_align8((u64)sizeof(BwenL0C1State));
  st->pool_pHi = pool_pHi; st->pool_beta = pool_beta;
  st->work_2n = (f64 *)(work + off); off = off + 2ULL * n * 8ULL;
  st->col_norm_hi = (f64 *)(work + off); off = off + p * 8ULL;
  st->col_norm_ok = work + off; off = off + stride;
  st->stack_assign = work + off; off = off + max_depth * stride;
  st->stack_mm = (u64 *)(work + off); off = off + max_depth * 8ULL;
  st->tile_assign = work + off; off = off + L0C1_TILE_B * stride;
  st->tile_theta = (f64 *)(work + off); off = off + L0C1_TILE_B * n * 8ULL;
  st->tile_f64 = (f64 *)(work + off); off = off + 128ULL * 8ULL;
  st->tile_u64 = (u64 *)(work + off); off = off + 32ULL * 8ULL;
  st->tile_cl_g = (f64 *)(work + off); off = off + L0C1_TILE_B * p * 8ULL;
  st->tile_mp_max = (f64 *)(work + off); off = off + L0C1_TILE_B * 64ULL * 8ULL;
  st->tile_mp_cnt = (u64 *)(work + off); off = off + L0C1_TILE_B * 64ULL * 8ULL;
  st->cj_buf = (f64 *)(work + off); off = off + p * 8ULL;
  st->tmp_beta = (f64 *)(work + off);
  if (has_obbt) {
    if (!l0c1_obbt_check_nonneg(prob)) { l0c1_wr_u64(work, 32ULL, L0C1_ERR_BAD_PROB); return 0ULL; }
    f64 *eff_hi = st->tmp_beta + p; u64 jj = 0ULL;
    while (jj < p) { eff_hi[jj] = prob->hi[jj]; jj = jj + 1ULL; }
    prob->hi = eff_hi;
  }
  if (has_node_psd) {
    l0c1_psd_init((u8 *)(st->tmp_beta + p + (has_obbt ? p : 0ULL)), n, p);
  }
  f64 nf = (f64)n; f64 nu_hi = f64_mul_hi(nf, iv_u()); f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_DUAL_NONFIN); return 0ULL;
  }
  st->n_coeff_hi = f64_div_hi(nu_hi, denom_lo);
  st->eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
  if (!iv_is_finite(st->n_coeff_hi) || !iv_is_finite(st->eta_n)) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_DUAL_NONFIN); return 0ULL;
  }
  st->flags = flags; st->card_K = K; st->pool_M = pool_M; st->max_depth = max_depth;
  st->n_comps = n_comps; st->n_events = n_events; st->stride = stride; st->pool_len = 0ULL;
  st->sp = 0ULL; st->tile_cnt = 0ULL; st->cur_pos = hdr_tail; st->leaves_checked = 0ULL;
  st->delta_min = dmin; st->min_D_lo = iv_pinf();
  st->cert.certified = 0ULL; st->cert.err_code = L0C1_OK;
  u64 j = 0ULL;
  while (j < p) { st->col_norm_ok[j] = 0u; j = j + 1ULL; }
  if (!l0c1_replay_stream(prob, lam0, comp_id, cw, clen_w, st)) {
    l0c1_wr_u64(work, 32ULL, st->cert.err_code); return 0ULL;
  }
  if (!l0c1_certify_unseen_x(prob, st)) {
    l0c1_wr_u64(work, 32ULL, st->cert.err_code); return 0ULL;
  }
  f64 best_p = st->pool_pHi[0ULL]; f64 gap_hi = f64_sub_hi(best_p, st->min_D_lo);
  if (!iv_is_finite(best_p) || !iv_is_finite(gap_hi)) {
    l0c1_wr_u64(work, 32ULL, L0C1_ERR_DUAL_NONFIN); return 0ULL;
  }
  if (gap_hi < 0.0) { gap_hi = 0.0; }
  l0c1_wr_u64(work, 0ULL, 1ULL); l0c1_wr_f64(work, 8ULL, st->min_D_lo);
  l0c1_wr_f64(work, 16ULL, best_p); l0c1_wr_f64(work, 24ULL, gap_hi);
  l0c1_wr_u64(work, 32ULL, L0C1_OK); l0c1_wr_u64(work, 40ULL, st->leaves_checked);
  l0c1_wr_u64(work, 48ULL, st->pool_len); l0c1_wr_u64(work, 56ULL, pool_M);
  return 1ULL;
}

/* 20. EVEX-512 v8f64 canonical 6-arg verified L0C1 proof-tree checker entrypoint */
BWEN_FN u64 bwen_l0_card_check_v8_bytes(const u8 *prob_buf, u64 plen,
                                        const u8 *cert_buf, u64 clen,
                                        u8 *work, u64 wlen) {
  return bwen_l0_card_check_bytes(prob_buf, plen, cert_buf, clen, work, wlen);
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_CHECKER_AVX512_H */
