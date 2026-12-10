#ifndef LEANQBE_NUMOPT_BWEN_CSC_H
#define LEANQBE_NUMOPT_BWEN_CSC_H

/*
 * bwen_csc.h - Pure C0++/C++17 dual-compiled Sparse CSC (BWN2) wire parser,
 * validator, zero-abs_s Cauchy-Schwarz/Rump certified checker, and fast
 * Stage-1 sparse CSC solver.
 *
 * Wire format BWN2 (64-byte header, all fields little-endian u64):
 *   [0..8)   : magic       = 0x324E5742ULL ("BWN2")
 *   [8..16)  : ver         = 2ULL
 *   [16..24) : n           (1 <= n <= BWEN_MAX_DIM)
 *   [24..32) : p           (1 <= p <= BWEN_MAX_DIM)
 *   [32..40) : n_groups    (0 <= n_groups <= p)
 *   [40..48) : nnz         (0 <= nnz <= n * p)
 *   [48..56) : flags       (must be 0ULL)
 *   [56..64) : total_bytes (exact payload length including 64-byte header)
 *
 * Payload (starting at byte offset 64, 8-byte aligned):
 *   col_ptr[p + 1]   : u64
 *   row_idx[nnz]     : u32, padded with bwen_align8(nnz * 4)
 *   vals[nnz]        : f64
 *   y[n]             : f64
 *   lam_pos[p]       : f64
 *   lam_neg[p]       : f64
 *   rho[p]           : f64
 *   lo[p]            : f64
 *   hi[p]            : f64
 *   if n_groups > 0:
 *     group_ptr[n_groups + 1] : u32, padded with bwen_align8((n_groups + 1) * 4)
 *     group_kind[n_groups]    : u32, padded with bwen_align8(n_groups * 4)
 *     group_w[n_groups]       : f64
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, 0 comma-separated decls, braced if/while, <= 100 cols.
 */

#include "bwen_checker.h"

#define BWEN2_WIRE_MAGIC     0x324E5742ULL /* "BWN2" little-endian */
#define BWEN2_WIRE_VERSION   2ULL
#define BWEN2_WIRE_HDR_BYTES 64ULL
#define BWEN2_DUAL_MAX_K     5u

typedef struct {
  u64 n;
  u64 p;
  u64 n_groups;
  u64 nnz;
  const u64 *col_ptr;    /* length p + 1 */
  const u32 *row_idx;    /* length nnz, strictly increasing per column, < n */
  const f64 *vals;       /* length nnz, finite */
  const f64 *y;          /* length n */
  const f64 *lam_pos;    /* length p, >= 0 */
  const f64 *lam_neg;    /* length p, >= 0 */
  const f64 *rho;        /* length p, >= 0 */
  const f64 *lo;         /* length p, <= hi[j], may be -Inf */
  const f64 *hi;         /* length p, >= lo[j], may be +Inf */
  const u32 *group_ptr;  /* length n_groups + 1 (NULL if n_groups == 0) */
  const u32 *group_kind; /* length n_groups (NULL if n_groups == 0) */
  const f64 *group_w;    /* length n_groups (NULL if n_groups == 0) */
} Bwen2Prob;

typedef struct {
  f64 first;
  f64 second;
} Bwen2Pair;

typedef struct {
  f64 tol;
  u64 max_iters;
  u32 enable_screen;
  u32 check_freq;
  u32 warm_start;
  u32 dual_extrap;
} Bwen2SolveCfg;

typedef struct {
  BwenCertOut cert;
  Bwen2Pair pair_tmp;
  f64 *beta;
  f64 *theta;
  u8 *screen;
  f64 *col_norm2;
  f64 *col_norm_hi;
  f64 *r;
  f64 *work_2n;
  f64 *beta_prev;
  f64 *v_r;
  f64 *r_hist;      /* (BWEN2_DUAL_MAX_K + 1) * n */
  f64 *theta_ext;   /* n */
  f64 *gram_mat;    /* 36 f64s scratch for small KxK dual extrapolation solve */
  u64 *ws_list;     /* p */
  u8 *ws_mark;      /* p */
  u64 ws_len;
  u64 iters;
  u32 r_hist_len;
  u32 pad0;
} Bwen2SolveState;

/* ========================================================================= */
/* 1. BWN2 Wire Size, Parsing & CSC Validation                               */
/* ========================================================================= */

static inline u64 bwen2_eff_n_groups(const Bwen2Prob *prob) {
  return (prob->n_groups == 0ULL) ? 1ULL : prob->n_groups;
}

static inline u64 bwen2_grp_start(const Bwen2Prob *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0ULL; }
  return (u64)prob->group_ptr[g];
}

static inline u64 bwen2_grp_end(const Bwen2Prob *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return prob->p; }
  return (u64)prob->group_ptr[g + 1ULL];
}

static inline u32 bwen2_grp_kind(const Bwen2Prob *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return BWEN_KIND_BWEN; }
  return prob->group_kind[g];
}

static inline f64 bwen2_grp_weight(const Bwen2Prob *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0.0; }
  return prob->group_w[g];
}

/* Compute exact BWN2 wire payload byte length (0 on invalid/overflowing dims) */
BWEN_FN u64 bwen2_prob_bytes_size(u64 n, u64 p, u64 n_groups, u64 nnz) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return 0ULL;
  }
  if (n_groups > p) { return 0ULL; }
  u64 np = n * p;
  if (np / n != p) { return 0ULL; }
  if (nnz > np) { return 0ULL; }
  u64 total = BWEN2_WIRE_HDR_BYTES;
  total = total + (p + 1ULL) * 8ULL;
  total = total + bwen_align8(nnz * 4ULL);
  total = total + nnz * 8ULL;
  total = total + n * 8ULL;
  total = total + p * 40ULL; /* lam_pos, lam_neg, rho, lo, hi */
  if (n_groups > 0ULL) {
    u64 ptr_bytes = bwen_align8((n_groups + 1ULL) * 4ULL);
    u64 kind_bytes = bwen_align8(n_groups * 4ULL);
    u64 w_bytes = n_groups * 8ULL;
    total = total + ptr_bytes + kind_bytes + w_bytes;
  }
  return total;
}

/* Parse BWN2 flat byte buffer into Bwen2Prob (zero copy, bounds-checked) */
BWEN_FN bool bwen2_parse_prob_bytes(const u8 *buf, u64 blen,
                                    Bwen2Prob *prob_out) {
  if (buf == NULL || prob_out == NULL || blen < BWEN2_WIRE_HDR_BYTES) {
    return false;
  }
  if ((((u64)buf | blen) & 7ULL) != 0ULL) { return false; }
  u64 magic = bwen_rd_u64(buf, 0ULL);
  u64 ver = bwen_rd_u64(buf, 8ULL);
  u64 n = bwen_rd_u64(buf, 16ULL);
  u64 p = bwen_rd_u64(buf, 24ULL);
  u64 ng = bwen_rd_u64(buf, 32ULL);
  u64 nnz = bwen_rd_u64(buf, 40ULL);
  u64 flags = bwen_rd_u64(buf, 48ULL);
  u64 total_bytes = bwen_rd_u64(buf, 56ULL);
  if (magic != BWEN2_WIRE_MAGIC || ver != BWEN2_WIRE_VERSION || flags != 0ULL) {
    return false;
  }
  u64 expected = bwen2_prob_bytes_size(n, p, ng, nnz);
  if (expected == 0ULL || total_bytes != expected || blen != expected) {
    return false;
  }

  u64 off = BWEN2_WIRE_HDR_BYTES;
  prob_out->n = n;
  prob_out->p = p;
  prob_out->n_groups = ng;
  prob_out->nnz = nnz;
  prob_out->col_ptr = (const u64 *)(buf + off);
  off = off + (p + 1ULL) * 8ULL;
  prob_out->row_idx = (const u32 *)(buf + off);
  off = off + bwen_align8(nnz * 4ULL);
  prob_out->vals = (const f64 *)(buf + off);
  off = off + nnz * 8ULL;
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
    off = off + bwen_align8((ng + 1ULL) * 4ULL);
    prob_out->group_kind = (const u32 *)(buf + off);
    off = off + bwen_align8(ng * 4ULL);
    prob_out->group_w = (const f64 *)(buf + off);
  } else {
    prob_out->group_ptr = NULL;
    prob_out->group_kind = NULL;
    prob_out->group_w = NULL;
  }
  return true;
}

/* Validate CSC structure (col_ptr, strictly increasing row_idx < n, finite vals)
 * plus problem vectors, bounds, and group partition. */
BWEN_FN bool bwen2_validate_csc(const Bwen2Prob *prob) {
  if (prob == NULL) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 nnz = prob->nnz;
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return false;
  }
  if (n >= IV64_DOT_MAX_N || p >= IV64_DOT_MAX_N - 2ULL) {
    return false;
  }
  if (nnz > n * p) { return false; }
  if (prob->col_ptr == NULL || prob->row_idx == NULL || prob->vals == NULL ||
      prob->y == NULL || prob->lam_pos == NULL || prob->lam_neg == NULL ||
      prob->rho == NULL || prob->lo == NULL || prob->hi == NULL) {
    return false;
  }
  if (prob->col_ptr[0ULL] != 0ULL || prob->col_ptr[p] != nnz) {
    return false;
  }
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(prob->y[i])) { return false; }
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    u64 c0 = prob->col_ptr[j];
    u64 c1 = prob->col_ptr[j + 1ULL];
    if (c0 > c1 || c1 > nnz || (c1 - c0) > n) { return false; }
    u64 k = c0;
    while (k < c1) {
      u64 rk = (u64)prob->row_idx[k];
      if (rk >= n) { return false; }
      if (k > c0) {
        u64 rprev = (u64)prob->row_idx[k - 1ULL];
        if (!(rprev < rk)) { return false; }
      }
      if (!iv_is_finite(prob->vals[k])) { return false; }
      k = k + 1ULL;
    }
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
    j = j + 1ULL;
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
      u32 kd = prob->group_kind[g];
      if (kd > BWEN_KIND_GROUP_SGL) { return false; }
      f64 gw = prob->group_w[g];
      if (!iv_is_finite(gw) || !(gw >= 0.0)) { return false; }
      g = g + 1ULL;
    }
    if ((u64)prob->group_ptr[prob->n_groups] != p) { return false; }
  }
  return true;
}

/* ========================================================================= */
/* 2. Zero-abs_s Cauchy-Schwarz + Rump Certified Sparse Dot (iv_dot_csc_f64) */
/* ========================================================================= */

/*
 * Rigorous certified sparse column dot product:
 *   Computes finite [out->tmp_lo, out->tmp_hi] enclosing
 *     sum_{k=0}^{nnz_j-1} vals[k] * v[row_idx[k]]
 *   given v_norm_hi >= ||v||_2 (with distinct row_idx[k] < n).
 *
 * Zero-abs_s Cauchy-Schwarz + Rump bound (using m = nnz_j <= n):
 *   1. Accumulate RN-even s = fl(sum vals[k] * v[row_idx[k]]) and
 *      non-negative x2 = fl(sum vals[k]^2) in one 4-way unrolled pass.
 *   2. Since vals[k]^2 >= 0, ||X_j||_2^2 <= x2 / (1 - 2*m*u) + m*eta, so
 *      x_norm_hi = f64_sqrt_hi(x2 / denom_lo + m*eta) >= ||X_j||_2.
 *   3. By Cauchy-Schwarz (distinct row_idx[k]),
 *      sum |vals[k] * v[row_idx[k]]| <= x_norm_hi * v_norm_hi.
 *   4. Rump error bound:
 *      |s - exact| <= (m*u / (1 - 2*m*u)) * (x_norm_hi * v_norm_hi) + m*eta.
 */
BWEN_FN bool iv_dot_csc_f64(const u32 *row_idx, const f64 *vals, u64 nnz_j,
                            const f64 *v, f64 v_norm_hi, BwenCertOut *out) {
  if (nnz_j == 0ULL) {
    out->tmp_lo = 0.0;
    out->tmp_hi = 0.0;
    return true;
  }
  if (nnz_j >= IV64_DOT_MAX_N || !iv_is_finite(v_norm_hi) || !(v_norm_hi >= 0.0)) {
    out->tmp_lo = iv_ninf();
    out->tmp_hi = iv_pinf();
    return false;
  }
  if (v_norm_hi == 0.0) {
    out->tmp_lo = 0.0;
    out->tmp_hi = 0.0;
    return true;
  }

  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  f64 x0 = 0.0;
  f64 x1 = 0.0;
  f64 x2 = 0.0;
  f64 x3 = 0.0;

  u64 k = 0ULL;
  u64 m4 = nnz_j & ~3ULL;
  while (k < m4) {
    f64 a0 = vals[k];
    f64 a1 = vals[k + 1ULL];
    f64 a2 = vals[k + 2ULL];
    f64 a3 = vals[k + 3ULL];
    s0 = s0 + a0 * v[row_idx[k]];
    s1 = s1 + a1 * v[row_idx[k + 1ULL]];
    s2 = s2 + a2 * v[row_idx[k + 2ULL]];
    s3 = s3 + a3 * v[row_idx[k + 3ULL]];
    x0 = x0 + a0 * a0;
    x1 = x1 + a1 * a1;
    x2 = x2 + a2 * a2;
    x3 = x3 + a3 * a3;
    k = k + 4ULL;
  }

  f64 s = (s0 + s1) + (s2 + s3);
  f64 xsq = (x0 + x1) + (x2 + x3);
  while (k < nnz_j) {
    f64 ak = vals[k];
    s = s + ak * v[row_idx[k]];
    xsq = xsq + ak * ak;
    k = k + 1ULL;
  }

  if (!iv_is_finite(s) || !iv_is_finite(xsq)) {
    out->tmp_lo = iv_ninf();
    out->tmp_hi = iv_pinf();
    return false;
  }

  f64 mf = (f64)nnz_j;
  f64 mu_hi = f64_mul_hi(mf, iv_u());
  f64 two_mu_hi = f64_mul_hi(2.0, mu_hi);
  f64 denom_lo = f64_sub_lo(1.0, two_mu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    out->tmp_lo = iv_ninf();
    out->tmp_hi = iv_pinf();
    return false;
  }

  f64 m_eta_hi = f64_mul_hi(mf, iv_eta());
  f64 xsq_ub = f64_add_hi(f64_div_hi(xsq, denom_lo), m_eta_hi);
  f64 x_norm_hi = f64_sqrt_hi(xsq_ub);
  f64 coeff_hi = f64_div_hi(mu_hi, denom_lo);
  f64 abs_ub = f64_mul_hi(x_norm_hi, v_norm_hi);
  f64 err_hi = f64_add_hi(f64_mul_hi(coeff_hi, abs_ub), m_eta_hi);
  f64 lo = f64_sub_lo(s, err_hi);
  f64 hi = f64_add_hi(s, err_hi);
  if (!iv_is_finite(lo) || !iv_is_finite(hi)) {
    out->tmp_lo = iv_ninf();
    out->tmp_hi = iv_pinf();
    return false;
  }
  out->tmp_lo = lo;
  out->tmp_hi = hi;
  return true;
}

/* ========================================================================= */
/* 3. Certified Sparse Primal Upper, Dual Lower, Rescaling & Screening       */
/* ========================================================================= */

BWEN_FN f64 bwen2_coord_conj_hi_p(const Bwen2Prob *prob, u64 j,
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
    f64 bar_cp = f64_sub_hi(v_hi, lp);
    psi_pos = bwen_half_conj_hi(bar_cp, rj, a_pos, hj);
    if (!iv_is_finite(psi_pos)) { return iv_pinf(); }
  }
  if (has_neg) {
    f64 a_neg = (hj < 0.0) ? -hj : 0.0;
    f64 b_neg = -lj;
    f64 bar_cn = f64_sub_hi(-v_lo, ln);
    psi_neg = bwen_half_conj_hi(bar_cn, rj, a_neg, b_neg);
    if (!iv_is_finite(psi_neg)) { return iv_pinf(); }
  }
  if (has_pos && has_neg) {
    return iv_max(psi_pos, psi_neg);
  }
  return has_pos ? psi_pos : psi_neg;
}

BWEN_FN bool bwen2_group_is_pure(const Bwen2Prob *prob, u64 g0, u64 g1) {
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

/* Certified primal upper bound P_hi >= P(beta) using sparse CSC columns */
BWEN_FN bool bwen2_primal_upper(const Bwen2Prob *prob, const f64 *beta,
                                f64 *work_2n, BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *r_hat = work_2n;
  f64 *abs_hat = work_2n + n;

  u64 j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (!iv_is_finite(bj) || !(prob->lo[j] <= bj && bj <= prob->hi[j])) {
      out->err_code = BWEN_ERR_PRIMAL_INFEAS;
      out->P_hi = iv_pinf();
      return false;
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

  u64 nnz_beta = 0ULL;
  j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (bj != 0.0) {
      nnz_beta = nnz_beta + 1ULL;
      u64 c0 = prob->col_ptr[j];
      u64 c1 = prob->col_ptr[j + 1ULL];
      u64 k = c0;
      while (k < c1) {
        u32 row = prob->row_idx[k];
        f64 pk = prob->vals[k] * bj;
        r_hat[row] = r_hat[row] - pk;
        abs_hat[row] = abs_hat[row] + iv_abs(pk);
        k = k + 1ULL;
      }
    }
    j = j + 1ULL;
  }

  f64 coeff_hi = 0.0;
  f64 eta_term_hi = 0.0;
  if (nnz_beta > 0ULL) {
    f64 kf = (f64)(nnz_beta + 1ULL);
    f64 ku_hi = f64_mul_hi(kf, iv_u());
    f64 two_ku_hi = f64_mul_hi(2.0, ku_hi);
    f64 denom_lo = f64_sub_lo(1.0, two_ku_hi);
    if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
      out->err_code = BWEN_ERR_PRIMAL_NONFIN;
      out->P_hi = iv_pinf();
      return false;
    }
    coeff_hi = f64_div_hi(ku_hi, denom_lo);
    eta_term_hi = f64_mul_hi((f64)nnz_beta, iv_eta());
  }

  f64 r2_hi = 0.0;
  i = 0ULL;
  while (i < n) {
    f64 ri = r_hat[i];
    f64 ai = abs_hat[i];
    if (!iv_is_finite(ri) || !iv_is_finite(ai)) {
      out->err_code = BWEN_ERR_PRIMAL_NONFIN;
      out->P_hi = iv_pinf();
      return false;
    }
    f64 r_abs_hi = iv_abs(ri);
    if (nnz_beta > 0ULL) {
      f64 err_i = f64_add_hi(f64_mul_hi(coeff_hi, ai), eta_term_hi);
      r_abs_hi = f64_add_hi(r_abs_hi, err_i);
    }
    r2_hi = f64_add_hi(r2_hi, f64_mul_hi(r_abs_hi, r_abs_hi));
    i = i + 1ULL;
  }
  f64 fit_hi = f64_mul_hi(0.5, r2_hi);

  f64 reg_hi = 0.0;
  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen2_grp_start(prob, g);
    u64 g1 = bwen2_grp_end(prob, g);
    u32 kd = bwen2_grp_kind(prob, g);
    f64 gw = bwen2_grp_weight(prob, g);
    f64 l1_hi = 0.0;
    f64 l2sq_hi = 0.0;

    j = g0;
    while (j < g1) {
      f64 bj = beta[j];
      if (bj > 0.0 && prob->lam_pos[j] > 0.0) {
        reg_hi = f64_add_hi(reg_hi, f64_mul_hi(prob->lam_pos[j], bj));
      } else if (bj < 0.0 && prob->lam_neg[j] > 0.0) {
        reg_hi = f64_add_hi(reg_hi, f64_mul_hi(prob->lam_neg[j], -bj));
      }
      if (prob->rho[j] > 0.0 && bj != 0.0) {
        f64 b2 = f64_mul_hi(bj, bj);
        reg_hi = f64_add_hi(reg_hi, f64_mul_hi(0.5, f64_mul_hi(prob->rho[j], b2)));
      }
      if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
        l1_hi = f64_add_hi(l1_hi, iv_abs(bj));
      } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
        l2sq_hi = f64_add_hi(l2sq_hi, f64_mul_hi(bj, bj));
      }
      j = j + 1ULL;
    }

    if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
      f64 l1_sq = f64_mul_hi(l1_hi, l1_hi);
      reg_hi = f64_add_hi(reg_hi, f64_mul_hi(0.5, f64_mul_hi(gw, l1_sq)));
    } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
      reg_hi = f64_add_hi(reg_hi, f64_mul_hi(gw, f64_sqrt_hi(l2sq_hi)));
    }
    g = g + 1ULL;
  }

  f64 P_hi = f64_add_hi(fit_hi, reg_hi);
  if (!iv_is_finite(P_hi)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  out->P_hi = P_hi;
  return true;
}

/* Helper: certified sparse dot for column j against theta with theta_norm_hi */
static inline bool bwen2_col_dot_iv(const Bwen2Prob *prob, u64 j,
                                    const f64 *theta, f64 theta_norm_hi,
                                    BwenCertOut *out) {
  u64 c0 = prob->col_ptr[j];
  u64 c1 = prob->col_ptr[j + 1ULL];
  return iv_dot_csc_f64(prob->row_idx + c0, prob->vals + c0, c1 - c0,
                        theta, theta_norm_hi, out);
}

/* Certified block conjugate upper bound Omega_g^*(X_g^T theta) */
BWEN_FN f64 bwen2_group_conj_hi(const Bwen2Prob *prob, u64 g,
                                const f64 *beta, const f64 *theta,
                                f64 theta_norm_hi, BwenCertOut *out) {
  u64 g0 = bwen2_grp_start(prob, g);
  u64 g1 = bwen2_grp_end(prob, g);
  u32 kd = bwen2_grp_kind(prob, g);
  f64 gw = bwen2_grp_weight(prob, g);

  if (kd == BWEN_KIND_BWEN || gw == 0.0) {
    f64 sum_hi = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
        return iv_pinf();
      }
      f64 cj = bwen2_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      sum_hi = f64_add_hi(sum_hi, cj);
      j = j + 1ULL;
    }
    return sum_hi;
  }

  bool is_pure = bwen2_group_is_pure(prob, g0, g1);

  if (kd == BWEN_KIND_ELITIST) {
    if (is_pure || beta == NULL) {
      f64 m_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
          return iv_pinf();
        }
        f64 sp = f64_sub_hi(out->tmp_hi, prob->lam_pos[j]);
        f64 sn = f64_sub_hi(-out->tmp_lo, prob->lam_neg[j]);
        f64 sj = iv_max(0.0, iv_max(sp, sn));
        if (sj > m_hi) { m_hi = sj; }
        j = j + 1ULL;
      }
      f64 two_gw_lo = f64_mul_lo(2.0, gw);
      if (!iv_is_finite(two_gw_lo) || !(two_gw_lo > 0.0)) { return iv_pinf(); }
      return f64_div_hi(f64_mul_hi(m_hi, m_hi), two_gw_lo);
    }
    /* Hybrid Elitist: infimal-convolution split u_j in gw * ||beta_g||_1 * sign */
    f64 l1_b = 0.0;
    u64 j = g0;
    while (j < g1) {
      l1_b = l1_b + iv_abs(beta[j]);
      j = j + 1ULL;
    }
    f64 m_split = gw * l1_b;
    f64 h1_hi = f64_div_hi(f64_mul_hi(m_split, m_split), f64_mul_lo(2.0, gw));
    if (!iv_is_finite(h1_hi)) { return iv_pinf(); }
    f64 h2_hi = 0.0;
    j = g0;
    while (j < g1) {
      if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
        return iv_pinf();
      }
      f64 v_mid = 0.5 * (out->tmp_lo + out->tmp_hi);
      f64 uj = 0.0;
      if (beta[j] > 0.0) {
        uj = m_split;
      } else if (beta[j] < 0.0) {
        uj = -m_split;
      } else {
        uj = iv_clamp(v_mid, -m_split, m_split);
      }
      f64 w_lo = f64_sub_lo(out->tmp_lo, uj);
      f64 w_hi = f64_sub_hi(out->tmp_hi, uj);
      f64 cj = bwen2_coord_conj_hi_p(prob, j, w_lo, w_hi);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      h2_hi = f64_add_hi(h2_hi, cj);
      j = j + 1ULL;
    }
    return f64_add_hi(h1_hi, h2_hi);
  }

  /* BWEN_KIND_GROUP_SGL */
  if (is_pure || beta == NULL) {
    f64 sq_hi = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
        return iv_pinf();
      }
      f64 sp = f64_sub_hi(out->tmp_hi, prob->lam_pos[j]);
      f64 sn = f64_sub_hi(-out->tmp_lo, prob->lam_neg[j]);
      f64 sj = iv_max(0.0, iv_max(sp, sn));
      sq_hi = f64_add_hi(sq_hi, f64_mul_hi(sj, sj));
      j = j + 1ULL;
    }
    f64 norm_hi = f64_sqrt_hi(sq_hi);
    if (!iv_is_finite(norm_hi) || norm_hi > gw) { return iv_pinf(); }
    return 0.0;
  }

  /* Hybrid Group/SGL: infimal-convolution split ||u_g||_2 <= gw */
  f64 u_norm_sq = 0.0;
  f64 beta_norm_sq = 0.0;
  u64 j = g0;
  while (j < g1) {
    beta_norm_sq = beta_norm_sq + beta[j] * beta[j];
    j = j + 1ULL;
  }
  bool use_beta_dir = (beta_norm_sq > 0.0);
  f64 beta_norm = use_beta_dir ? c0_f64_sqrt(beta_norm_sq) : 0.0;
  f64 raw_scale = 1.0;

  if (use_beta_dir) {
    raw_scale = gw / beta_norm;
    u_norm_sq = 0.0;
    j = g0;
    while (j < g1) {
      f64 uj = raw_scale * beta[j];
      u_norm_sq = f64_add_hi(u_norm_sq, f64_mul_hi(uj, uj));
      j = j + 1ULL;
    }
  } else {
    u_norm_sq = 0.0;
    j = g0;
    while (j < g1) {
      if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
        return iv_pinf();
      }
      f64 vm = 0.5 * (out->tmp_lo + out->tmp_hi);
      u_norm_sq = f64_add_hi(u_norm_sq, f64_mul_hi(vm, vm));
      j = j + 1ULL;
    }
  }

  f64 u_norm_hi = f64_sqrt_hi(u_norm_sq);
  if (!iv_is_finite(u_norm_hi)) { return iv_pinf(); }
  f64 shrink = 1.0;
  if (u_norm_hi > gw) {
    shrink = f64_next_dn(f64_div_lo(gw, u_norm_hi));
    if (!(shrink > 0.0)) { shrink = 0.0; }
  }

  f64 check_sq_hi = 0.0;
  j = g0;
  while (j < g1) {
    f64 uj = 0.0;
    if (use_beta_dir) {
      uj = (shrink * raw_scale) * beta[j];
    } else {
      if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
        return iv_pinf();
      }
      uj = shrink * (0.5 * (out->tmp_lo + out->tmp_hi));
    }
    check_sq_hi = f64_add_hi(check_sq_hi, f64_mul_hi(uj, uj));
    j = j + 1ULL;
  }
  if (!iv_is_finite(check_sq_hi) || f64_sqrt_hi(check_sq_hi) > gw) {
    return iv_pinf();
  }

  f64 h2_hi = 0.0;
  j = g0;
  while (j < g1) {
    if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
      return iv_pinf();
    }
    f64 uj = use_beta_dir ? ((shrink * raw_scale) * beta[j])
                          : (shrink * (0.5 * (out->tmp_lo + out->tmp_hi)));
    f64 w_lo = f64_sub_lo(out->tmp_lo, uj);
    f64 w_hi = f64_sub_hi(out->tmp_hi, uj);
    f64 cj = bwen2_coord_conj_hi_p(prob, j, w_lo, w_hi);
    if (!iv_is_finite(cj)) { return iv_pinf(); }
    h2_hi = f64_add_hi(h2_hi, cj);
    j = j + 1ULL;
  }
  return h2_hi;
}

/* Certified dual lower bound D_lo <= D(theta) using zero-abs_s iv_dot_csc_f64 */
BWEN_FN bool bwen2_dual_lower(const Bwen2Prob *prob, const f64 *beta,
                              const f64 *theta, BwenCertOut *out) {
  u64 n = prob->n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    i = i + 1ULL;
  }

  if (!iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 yt_lo = out->tmp_lo;

  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 tt_hi = out->tmp_hi;
  f64 theta_norm_hi = f64_sqrt_hi(tt_hi);
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(theta_norm_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 omega_star_hi = 0.0;
  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    f64 og_hi = bwen2_group_conj_hi(prob, g, beta, theta, theta_norm_hi, out);
    if (!iv_is_finite(og_hi)) {
      out->err_code = BWEN_ERR_DUAL_INFEAS;
      out->D_lo = iv_ninf();
      return false;
    }
    omega_star_hi = f64_add_hi(omega_star_hi, og_hi);
    if (!iv_is_finite(omega_star_hi)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    g = g + 1ULL;
  }

  f64 D_lo = f64_sub_lo(dual_fit_lo, omega_star_hi);
  if (!iv_is_finite(D_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  out->D_lo = D_lo;
  return true;
}

/* Certified SGL dual scaling bisection (sparse CSC) */
BWEN_FN f64 bwen2_sgl_bisect_alpha(const Bwen2Prob *prob, u64 g,
                                   const f64 *theta, f64 theta_norm_hi,
                                   f64 cur_alpha, BwenCertOut *out) {
  u64 g0 = bwen2_grp_start(prob, g);
  u64 g1 = bwen2_grp_end(prob, g);
  f64 gw = bwen2_grp_weight(prob, g);

  f64 sq_hi = 0.0;
  bool any_lam = false;
  u64 j = g0;
  while (j < g1) {
    if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) { return 0.0; }
    f64 lp = prob->lam_pos[j];
    f64 ln = prob->lam_neg[j];
    if (lp > 0.0 || ln > 0.0) { any_lam = true; }
    f64 sp = f64_sub_hi(out->tmp_hi, lp);
    f64 sn = f64_sub_hi(-out->tmp_lo, ln);
    f64 sj = iv_max(0.0, iv_max(sp, sn));
    sq_hi = f64_add_hi(sq_hi, f64_mul_hi(sj, sj));
    j = j + 1ULL;
  }
  f64 norm_hi = f64_sqrt_hi(sq_hi);
  if (!iv_is_finite(norm_hi)) { return 0.0; }
  if (norm_hi <= gw) { return 1.0; }
  if (gw == 0.0) { return 0.0; }

  f64 a_lo = f64_next_dn(f64_div_lo(gw, norm_hi));
  if (!(a_lo > 0.0)) { a_lo = 0.0; }
  if (!any_lam) { return f64_next_dn(a_lo); }
  if (a_lo >= cur_alpha) { return cur_alpha; }

  f64 a_hi = cur_alpha;
  u32 it = 0u;
  while (it < 52u) {
    f64 mid = 0.5 * (a_lo + a_hi);
    if (mid <= a_lo || mid >= a_hi) { break; }
    f64 m_sq_hi = 0.0;
    j = g0;
    while (j < g1) {
      if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) { return 0.0; }
      f64 mv_hi = f64_mul_hi(mid, out->tmp_hi);
      f64 mv_lo = f64_mul_lo(mid, out->tmp_lo);
      f64 sp = f64_sub_hi(mv_hi, prob->lam_pos[j]);
      f64 sn = f64_sub_hi(-mv_lo, prob->lam_neg[j]);
      f64 sj = iv_max(0.0, iv_max(sp, sn));
      m_sq_hi = f64_add_hi(m_sq_hi, f64_mul_hi(sj, sj));
      j = j + 1ULL;
    }
    if (f64_sqrt_hi(m_sq_hi) <= gw) {
      a_lo = mid;
    } else {
      a_hi = mid;
    }
    it = it + 1u;
  }
  return f64_next_dn(a_lo);
}

/* Auto-derive a strictly dual-feasible theta_out from residual r (sparse CSC) */
BWEN_FN bool bwen2_rescale_dual_for_beta(const Bwen2Prob *prob, const f64 *beta,
                                         const f64 *r, f64 *theta_out,
                                         BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(r[i])) { return false; }
    theta_out[i] = r[i];
    i = i + 1ULL;
  }

  if (!iv_norm2_sq_f64(theta_out, n, &out->tmp_lo, &out->tmp_hi)) {
    return false;
  }
  f64 theta_norm_hi = f64_sqrt_hi(out->tmp_hi);
  if (!iv_is_finite(theta_norm_hi)) { return false; }

  bool pure_zero_conj = true;
  u64 j = 0ULL;
  while (j < p) {
    if (prob->rho[j] > 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0 ||
        (iv_is_finite(prob->lo[j]) && prob->lo[j] < 0.0) ||
        (iv_is_finite(prob->hi[j]) && prob->hi[j] > 0.0)) {
      pure_zero_conj = false;
      break;
    }
    j = j + 1ULL;
  }
  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng && pure_zero_conj) {
    if (bwen2_grp_kind(prob, g) == BWEN_KIND_ELITIST &&
        bwen2_grp_weight(prob, g) > 0.0) {
      pure_zero_conj = false;
    }
    g = g + 1ULL;
  }

  f64 alpha = 1.0;
  g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen2_grp_start(prob, g);
    u64 g1 = bwen2_grp_end(prob, g);
    u32 kd = bwen2_grp_kind(prob, g);
    f64 gw = bwen2_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0 &&
            (!iv_is_finite(prob->hi[j]) || !iv_is_finite(prob->lo[j]))) {
          if (!bwen2_col_dot_iv(prob, j, theta_out, theta_norm_hi, out)) {
            alpha = 0.0;
            break;
          }
          if (!iv_is_finite(prob->hi[j]) && out->tmp_hi > prob->lam_pos[j]) {
            if (prob->lam_pos[j] == 0.0) {
              alpha = 0.0;
            } else {
              f64 aj = f64_next_dn(f64_next_dn(
                  f64_div_lo(prob->lam_pos[j], out->tmp_hi)));
              if (aj < alpha) { alpha = aj; }
            }
          }
          if (!iv_is_finite(prob->lo[j]) && -out->tmp_lo > prob->lam_neg[j]) {
            if (prob->lam_neg[j] == 0.0) {
              alpha = 0.0;
            } else {
              f64 aj = f64_next_dn(f64_next_dn(
                  f64_div_lo(prob->lam_neg[j], -out->tmp_lo)));
              if (aj < alpha) { alpha = aj; }
            }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && bwen2_group_is_pure(prob, g0, g1)) {
      f64 ag = bwen2_sgl_bisect_alpha(prob, g, theta_out, theta_norm_hi, alpha, out);
      if (ag < alpha) { alpha = ag; }
    }
    g = g + 1ULL;
  }

  if (!(alpha > 0.0)) {
    alpha = 0.0;
  } else if (pure_zero_conj) {
    f64 yt = 0.0;
    f64 tt = 0.0;
    i = 0ULL;
    while (i < n) {
      yt = yt + prob->y[i] * theta_out[i];
      tt = tt + theta_out[i] * theta_out[i];
      i = i + 1ULL;
    }
    if (tt > 0.0) {
      f64 a_opt = yt / tt;
      if (a_opt < 0.0) {
        alpha = 0.0;
      } else if (a_opt < alpha) {
        alpha = a_opt;
      }
    } else {
      alpha = 0.0;
    }
  }

  i = 0ULL;
  while (i < n) {
    theta_out[i] = alpha * theta_out[i];
    i = i + 1ULL;
  }

  u32 retry = 0u;
  while (retry < 6u) {
    if (bwen2_dual_lower(prob, beta, theta_out, out)) {
      return true;
    }
    if (out->err_code != BWEN_ERR_DUAL_INFEAS) { break; }
    f64 nudge = f64_sub_lo(1.0, f64_mul_hi(64.0, iv_u()));
    i = 0ULL;
    while (i < n) {
      theta_out[i] = nudge * theta_out[i];
      i = i + 1ULL;
    }
    retry = retry + 1u;
  }

  i = 0ULL;
  while (i < n) {
    theta_out[i] = 0.0;
    i = i + 1ULL;
  }
  return bwen2_dual_lower(prob, beta, theta_out, out);
}

/* Close gap check from already-computed out->P_hi and out->D_lo */
BWEN_FN bool bwen2_close_gap(f64 tol, BwenCertOut *out) {
  if (!iv_is_finite(tol) || !(tol >= 0.0)) {
    out->err_code = BWEN_ERR_BAD_PROB;
    out->certified = 0ULL;
    return false;
  }
  f64 gap_hi = f64_sub_hi(out->P_hi, out->D_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->gap_hi = iv_pinf();
    out->rad_hi = iv_pinf();
    out->certified = 0ULL;
    return false;
  }
  out->gap_hi = gap_hi;
  out->rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi));
  if (gap_hi <= tol) {
    out->certified = 1ULL;
    out->err_code = BWEN_OK;
    return true;
  }
  out->certified = 0ULL;
  out->err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

BWEN_FN bool bwen2_check_cert_validated(const Bwen2Prob *prob,
                                        const f64 *beta, const f64 *theta,
                                        f64 tol, f64 *work_2n,
                                        BwenCertOut *out) {
  out->D_lo = iv_ninf();
  out->P_hi = iv_pinf();
  out->gap_hi = iv_pinf();
  out->rad_hi = iv_pinf();
  out->certified = 0ULL;
  out->err_code = BWEN_OK;

  if (!iv_is_finite(tol) || !(tol >= 0.0)) {
    out->err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  if (beta == NULL || theta == NULL || work_2n == NULL) {
    out->err_code = BWEN_ERR_BAD_BUF;
    return false;
  }
  if (!bwen2_primal_upper(prob, beta, work_2n, out)) { return false; }
  if (!bwen2_dual_lower(prob, beta, theta, out)) { return false; }
  return bwen2_close_gap(tol, out);
}

BWEN_FN bool bwen2_check_cert(const Bwen2Prob *prob, const f64 *beta,
                              const f64 *theta, f64 tol,
                              f64 *work_2n, BwenCertOut *out) {
  out->screened_count = 0ULL;
  if (!bwen2_validate_csc(prob)) {
    out->D_lo = iv_ninf();
    out->P_hi = iv_pinf();
    out->gap_hi = iv_pinf();
    out->rad_hi = iv_pinf();
    out->certified = 0ULL;
    out->err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  return bwen2_check_cert_validated(prob, beta, theta, tol, work_2n, out);
}

/* Certified Gap-Safe & box-saturation screening pass (sparse CSC) */
BWEN_FN u64 bwen2_cert_screen(const Bwen2Prob *prob, const f64 *theta,
                              const f64 *col_norm_hi, u8 *screen_out,
                              BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 rad_hi = out->rad_hi;
  if (!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)) {
    out->screened_count = 0ULL;
    return 0ULL;
  }
  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->screened_count = 0ULL;
    return 0ULL;
  }
  f64 theta_norm_hi = f64_sqrt_hi(out->tmp_hi);
  if (!iv_is_finite(theta_norm_hi)) {
    out->screened_count = 0ULL;
    return 0ULL;
  }

  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen2_grp_start(prob, g);
    u64 g1 = bwen2_grp_end(prob, g);
    u32 kd = bwen2_grp_kind(prob, g);
    f64 gw = bwen2_grp_weight(prob, g);

    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (screen_out[j] == BWEN_SCREEN_ACTIVE) {
          if (bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
            f64 delta = f64_mul_hi(col_norm_hi[j], rad_hi);
            f64 vlo_s = f64_sub_lo(out->tmp_lo, delta);
            f64 vhi_s = f64_add_hi(out->tmp_hi, delta);
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              f64 lp = prob->lam_pos[j];
              f64 ln = prob->lam_neg[j];
              f64 rj = prob->rho[j];
              f64 lj = prob->lo[j];
              f64 hj = prob->hi[j];
              if (lj <= 0.0 && 0.0 <= hj && vhi_s < lp && vlo_s > -ln) {
                screen_out[j] = BWEN_SCREEN_ZERO;
              } else if (iv_is_finite(lj)) {
                f64 base_l = (lj >= 0.0) ? lp : -ln;
                f64 thr_lo = f64_add_lo(base_l, f64_mul_lo(rj, lj));
                if (iv_is_finite(thr_lo) && vhi_s < thr_lo) {
                  screen_out[j] = BWEN_SCREEN_LO;
                }
              }
              if (screen_out[j] == BWEN_SCREEN_ACTIVE && iv_is_finite(hj)) {
                f64 base_h = (hj <= 0.0) ? -ln : lp;
                f64 thr_hi = f64_add_hi(base_h, f64_mul_hi(rj, hj));
                if (iv_is_finite(thr_hi) && vlo_s > thr_hi) {
                  screen_out[j] = BWEN_SCREEN_HI;
                }
              }
            }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL) {
      bool all_zero_ok = true;
      f64 grp_sq_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] != 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
          all_zero_ok = false;
        }
        if (screen_out[j] == BWEN_SCREEN_ACTIVE) {
          if (!bwen2_col_dot_iv(prob, j, theta, theta_norm_hi, out)) {
            all_zero_ok = false;
          } else {
            f64 delta = f64_mul_hi(col_norm_hi[j], rad_hi);
            f64 vlo_s = f64_sub_lo(out->tmp_lo, delta);
            f64 vhi_s = f64_add_hi(out->tmp_hi, delta);
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              f64 lp = prob->lam_pos[j];
              f64 ln = prob->lam_neg[j];
              if (prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j] &&
                  vhi_s < lp && vlo_s > -ln) {
                screen_out[j] = BWEN_SCREEN_ZERO;
              }
              f64 sp = f64_sub_hi(vhi_s, lp);
              f64 sn = f64_sub_hi(-vlo_s, ln);
              f64 sj = iv_max(0.0, iv_max(sp, sn));
              grp_sq_hi = f64_add_hi(grp_sq_hi, f64_mul_hi(sj, sj));
            } else {
              all_zero_ok = false;
            }
          }
        }
        j = j + 1ULL;
      }
      if (all_zero_ok && iv_is_finite(grp_sq_hi) && f64_sqrt_hi(grp_sq_hi) < gw) {
        j = g0;
        while (j < g1) {
          screen_out[j] = BWEN_SCREEN_ZERO;
          j = j + 1ULL;
        }
      }
    }
    g = g + 1ULL;
  }

  u64 total_screened = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (screen_out[j] != BWEN_SCREEN_ACTIVE) {
      total_screened = total_screened + 1ULL;
    }
    j = j + 1ULL;
  }
  out->screened_count = total_screened;
  return total_screened;
}

/* Minimum work bytes needed by bwen2_check_bytes for n */
BWEN_FN u64 bwen2_check_work_bytes(u64 n) {
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + bwen_align8((u64)sizeof(Bwen2Prob));
  sz = sz + bwen_align8((u64)sizeof(BwenCertOut));
  sz = sz + 3ULL * n * 8ULL;
  return sz;
}

/* Canonical 6-arg canon3BufAbi sparse BWN2 checker entrypoint */
BWEN_FN u64 bwen2_check_bytes(const u8 *prob_buf, u64 plen,
                              const u8 *cert_buf, u64 clen,
                              u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 0ULL);
  bwen_wr_f64(work, 8ULL, iv_ninf());
  bwen_wr_f64(work, 16ULL, iv_pinf());
  bwen_wr_f64(work, 24ULL, iv_pinf());
  bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_BUF);
  bwen_wr_u64(work, 40ULL, 0ULL);
  bwen_wr_u64(work, 48ULL, 0ULL);
  bwen_wr_u64(work, 56ULL, 0ULL);

  if (prob_buf == NULL || cert_buf == NULL || clen < 16ULL ||
      (((u64)cert_buf | clen) & 7ULL) != 0ULL) {
    return 0ULL;
  }

  u64 off = BWEN_OUT_HDR_BYTES;
  u64 prob_sz = bwen_align8((u64)sizeof(Bwen2Prob));
  u64 out_sz = bwen_align8((u64)sizeof(BwenCertOut));
  if (wlen < off + prob_sz + out_sz) { return 0ULL; }

  Bwen2Prob *prob = (Bwen2Prob *)(work + off);
  off = off + prob_sz;
  BwenCertOut *out = (BwenCertOut *)(work + off);
  off = off + out_sz;

  if (!bwen2_parse_prob_bytes(prob_buf, plen, prob)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  bwen_wr_u64(work, 48ULL, n);
  bwen_wr_u64(work, 56ULL, p);

  if (wlen < off + 3ULL * n * 8ULL) { return 0ULL; }
  f64 *work_2n = (f64 *)(work + off);
  f64 *theta_tmp = work_2n + 2ULL * n;

  f64 tol = bwen_rd_f64(cert_buf, 0ULL);
  u64 flags = bwen_rd_u64(cert_buf, 8ULL);
  bool has_theta = (flags & 1ULL) != 0ULL;
  u64 need_clen = 16ULL + p * 8ULL + (has_theta ? (n * 8ULL) : 0ULL);
  if (clen != need_clen) { return 0ULL; }

  const f64 *beta = (const f64 *)(cert_buf + 16ULL);
  const f64 *theta = has_theta ? (const f64 *)(cert_buf + 16ULL + p * 8ULL) : theta_tmp;

  bool ok = false;
  out->D_lo = iv_ninf();
  out->P_hi = iv_pinf();
  out->gap_hi = iv_pinf();
  out->rad_hi = iv_pinf();
  out->certified = 0ULL;
  out->screened_count = 0ULL;
  out->err_code = BWEN_OK;

  if (!bwen2_validate_csc(prob)) {
    out->err_code = BWEN_ERR_BAD_PROB;
  } else if (!has_theta) {
    /* Single-pass: primal_upper + rescale_dual (which verifies dual_lower) + close_gap */
    if (bwen2_primal_upper(prob, beta, work_2n, out) &&
        bwen2_rescale_dual_for_beta(prob, beta, work_2n, theta_tmp, out)) {
      ok = bwen2_close_gap(tol, out);
    }
  } else {
    ok = bwen2_check_cert_validated(prob, beta, theta, tol, work_2n, out);
  }

  bwen_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, out->D_lo);
  bwen_wr_f64(work, 16ULL, out->P_hi);
  bwen_wr_f64(work, 24ULL, out->gap_hi);
  bwen_wr_u64(work, 32ULL, out->err_code);
  bwen_wr_u64(work, 40ULL, out->screened_count);
  return ok ? 1ULL : 0ULL;
}

/* ========================================================================= */
/* 4. Fast Stage-1 Sparse CSC Kernels                                        */
/* ========================================================================= */

/* 4-way unrolled sparse gather dot product: sum_{k=0}^{nnz_j-1} vals[k] * v[row_idx[k]] */
static inline f64 bwen2_fast_dot_csc(const u32 *row_idx, const f64 *vals,
                                     u64 nnz_j, const f64 *v) {
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 k = 0ULL;
  u64 m4 = nnz_j & ~3ULL;
  while (k < m4) {
    s0 = s0 + vals[k] * v[row_idx[k]];
    s1 = s1 + vals[k + 1ULL] * v[row_idx[k + 1ULL]];
    s2 = s2 + vals[k + 2ULL] * v[row_idx[k + 2ULL]];
    s3 = s3 + vals[k + 3ULL] * v[row_idx[k + 3ULL]];
    k = k + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (k < nnz_j) {
    s = s + vals[k] * v[row_idx[k]];
    k = k + 1ULL;
  }
  return s;
}

/* Fused 2-vector sparse gather dot: out->first = <x_j, v0>, out->second = <x_j, v1> */
static inline void bwen2_fast_dot2_csc(const u32 *row_idx, const f64 *vals,
                                       u64 nnz_j, const f64 *v0,
                                       const f64 *v1, Bwen2Pair *out) {
  f64 a0 = 0.0;
  f64 a1 = 0.0;
  f64 b0 = 0.0;
  f64 b1 = 0.0;
  u64 k = 0ULL;
  u64 m2 = nnz_j & ~1ULL;
  while (k < m2) {
    u32 r0 = row_idx[k];
    u32 r1 = row_idx[k + 1ULL];
    f64 x0 = vals[k];
    f64 x1 = vals[k + 1ULL];
    a0 = a0 + x0 * v0[r0];
    b0 = b0 + x0 * v1[r0];
    a1 = a1 + x1 * v0[r1];
    b1 = b1 + x1 * v1[r1];
    k = k + 2ULL;
  }
  f64 sa = a0 + a1;
  f64 sb = b0 + b1;
  while (k < nnz_j) {
    u32 rk = row_idx[k];
    f64 xk = vals[k];
    sa = sa + xk * v0[rk];
    sb = sb + xk * v1[rk];
    k = k + 1ULL;
  }
  out->first = sa;
  out->second = sb;
}

/* 4-way unrolled sparse scatter axpy: dst[row_idx[k]] += scale * vals[k] */
static inline void bwen2_fast_axpy_csc(f64 *dst, const u32 *row_idx,
                                       const f64 *vals, f64 scale, u64 nnz_j) {
  u64 k = 0ULL;
  u64 m4 = nnz_j & ~3ULL;
  while (k < m4) {
    u32 r0 = row_idx[k];
    u32 r1 = row_idx[k + 1ULL];
    u32 r2 = row_idx[k + 2ULL];
    u32 r3 = row_idx[k + 3ULL];
    dst[r0] = dst[r0] + scale * vals[k];
    dst[r1] = dst[r1] + scale * vals[k + 1ULL];
    dst[r2] = dst[r2] + scale * vals[k + 2ULL];
    dst[r3] = dst[r3] + scale * vals[k + 3ULL];
    k = k + 4ULL;
  }
  while (k < nnz_j) {
    u32 rk = row_idx[k];
    dst[rk] = dst[rk] + scale * vals[k];
    k = k + 1ULL;
  }
}

/* Dense dot helper for length-n vectors (y, r, theta) */
static inline f64 bwen2_dense_dot(const f64 *a, const f64 *b, u64 n) {
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 i = 0ULL;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    s0 = s0 + a[i] * b[i];
    s1 = s1 + a[i + 1ULL] * b[i + 1ULL];
    s2 = s2 + a[i + 2ULL] * b[i + 2ULL];
    s3 = s3 + a[i + 3ULL] * b[i + 3ULL];
    i = i + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (i < n) {
    s = s + a[i] * b[i];
    i = i + 1ULL;
  }
  return s;
}

static inline f64 bwen2_scalar_prox_step(f64 c_j, f64 a_j, f64 lp, f64 ln,
                                         f64 lo_j, f64 hi_j) {
  if (!(a_j > 0.0)) {
    return iv_clamp(0.0, lo_j, hi_j);
  }
  f64 x_unc = 0.0;
  if (c_j > lp) {
    x_unc = (c_j - lp) / a_j;
  } else if (c_j < -ln) {
    x_unc = (c_j + ln) / a_j;
  }
  return iv_clamp(x_unc, lo_j, hi_j);
}

/* ========================================================================= */
/* 5. Fast Stage-1 Sparse Working-Set CCD + Celer Dual Extrap + Certify      */
/* ========================================================================= */

BWEN_FN u64 bwen2_solver_work_bytes(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM ||
      n_groups > p) {
    return 0ULL;
  }
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + p * 8ULL;                                  /* beta */
  sz = sz + n * 8ULL;                                  /* theta */
  sz = sz + bwen_align8(p);                            /* screen */
  sz = sz + bwen_align8((u64)sizeof(Bwen2Prob));       /* prob */
  sz = sz + bwen_align8((u64)sizeof(Bwen2SolveCfg));   /* cfg */
  sz = sz + bwen_align8((u64)sizeof(Bwen2SolveState)); /* st */
  sz = sz + p * 8ULL;                                  /* col_norm2 */
  sz = sz + p * 8ULL;                                  /* col_norm_hi */
  sz = sz + n * 8ULL;                                  /* r */
  sz = sz + 2ULL * n * 8ULL;                           /* work_2n */
  sz = sz + p * 8ULL;                                  /* beta_prev */
  sz = sz + p * 8ULL;                                  /* v_r */
  sz = sz + (u64)(BWEN2_DUAL_MAX_K + 1u) * n * 8ULL;   /* r_hist */
  sz = sz + n * 8ULL;                                  /* theta_ext */
  sz = sz + 36ULL * 8ULL;                              /* gram_mat */
  sz = sz + p * 8ULL;                                  /* ws_list */
  sz = sz + bwen_align8(p);                            /* ws_mark */
  return sz;
}

BWEN_FN void bwen2_refresh_residual(const Bwen2Prob *prob, const f64 *beta,
                                    f64 *r) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 i = 0ULL;
  while (i < n) {
    r[i] = prob->y[i];
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (bj != 0.0) {
      u64 c0 = prob->col_ptr[j];
      u64 c1 = prob->col_ptr[j + 1ULL];
      bwen2_fast_axpy_csc(r, prob->row_idx + c0, prob->vals + c0, -bj, c1 - c0);
    }
    j = j + 1ULL;
  }
}

/* Precompute sparse column norms ||X_j||_2^2 and certified upper bounds ||X_j||_2 */
BWEN_FN bool bwen2_precompute_norms(const Bwen2Prob *prob, Bwen2SolveState *st) {
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    u64 c0 = prob->col_ptr[j];
    u64 c1 = prob->col_ptr[j + 1ULL];
    u64 m = c1 - c0;
    const f64 *xj = prob->vals + c0;
    f64 s0 = 0.0;
    f64 s1 = 0.0;
    f64 s2 = 0.0;
    f64 s3 = 0.0;
    u64 k = 0ULL;
    u64 m4 = m & ~3ULL;
    while (k < m4) {
      f64 a0 = xj[k];
      f64 a1 = xj[k + 1ULL];
      f64 a2 = xj[k + 2ULL];
      f64 a3 = xj[k + 3ULL];
      s0 = s0 + a0 * a0;
      s1 = s1 + a1 * a1;
      s2 = s2 + a2 * a2;
      s3 = s3 + a3 * a3;
      k = k + 4ULL;
    }
    f64 xsq = (s0 + s1) + (s2 + s3);
    while (k < m) {
      f64 ak = xj[k];
      xsq = xsq + ak * ak;
      k = k + 1ULL;
    }
    if (!iv_is_finite(xsq)) { return false; }
    st->col_norm2[j] = xsq;
    if (m == 0ULL) {
      st->col_norm_hi[j] = 0.0;
    } else {
      f64 mf = (f64)m;
      f64 mu_hi = f64_mul_hi(mf, iv_u());
      f64 denom_lo = f64_sub_lo(1.0, f64_mul_hi(2.0, mu_hi));
      if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) { return false; }
      f64 ub = f64_add_hi(f64_div_hi(xsq, denom_lo), f64_mul_hi(mf, iv_eta()));
      st->col_norm_hi[j] = f64_sqrt_hi(ub);
    }
    j = j + 1ULL;
  }
  return true;
}

/* Push current residual r into ring buffer for Celer dual extrapolation */
BWEN_FN void bwen2_push_r_hist(Bwen2SolveState *st, u64 n) {
  u32 cap = BWEN2_DUAL_MAX_K + 1u;
  if (st->r_hist_len < cap) {
    f64 *dst = st->r_hist + (u64)st->r_hist_len * n;
    u64 i = 0ULL;
    while (i < n) {
      dst[i] = st->r[i];
      i = i + 1ULL;
    }
    st->r_hist_len = st->r_hist_len + 1u;
  } else {
    u32 s = 0u;
    while (s + 1u < cap) {
      f64 *dst = st->r_hist + (u64)s * n;
      const f64 *src = st->r_hist + (u64)(s + 1u) * n;
      u64 i = 0ULL;
      while (i < n) {
        dst[i] = src[i];
        i = i + 1ULL;
      }
      s = s + 1u;
    }
    f64 *last = st->r_hist + (u64)(cap - 1u) * n;
    u64 i = 0ULL;
    while (i < n) {
      last[i] = st->r[i];
      i = i + 1ULL;
    }
  }
}

/* Solve small KxK linear system M * c = 1 (Gaussian elimination with partial pivoting) */
BWEN_FN bool bwen2_solve_small_ones(f64 *M, f64 *rhs, u32 K) {
  u32 i = 0u;
  while (i < K) {
    rhs[i] = 1.0;
    i = i + 1u;
  }
  u32 col = 0u;
  while (col < K) {
    u32 piv = col;
    f64 best = iv_abs(M[(u64)col * (u64)K + (u64)col]);
    u32 row = col + 1u;
    while (row < K) {
      f64 v = iv_abs(M[(u64)row * (u64)K + (u64)col]);
      if (v > best) {
        best = v;
        piv = row;
      }
      row = row + 1u;
    }
    if (!(best > 1e-18)) { return false; }
    if (piv != col) {
      u32 c2 = col;
      while (c2 < K) {
        f64 tmp = M[(u64)col * (u64)K + (u64)c2];
        M[(u64)col * (u64)K + (u64)c2] = M[(u64)piv * (u64)K + (u64)c2];
        M[(u64)piv * (u64)K + (u64)c2] = tmp;
        c2 = c2 + 1u;
      }
      f64 tr = rhs[col];
      rhs[col] = rhs[piv];
      rhs[piv] = tr;
    }
    f64 diag = M[(u64)col * (u64)K + (u64)col];
    row = col + 1u;
    while (row < K) {
      f64 f = M[(u64)row * (u64)K + (u64)col] / diag;
      u32 c2 = col + 1u;
      while (c2 < K) {
        M[(u64)row * (u64)K + (u64)c2] =
            M[(u64)row * (u64)K + (u64)c2] - f * M[(u64)col * (u64)K + (u64)c2];
        c2 = c2 + 1u;
      }
      rhs[row] = rhs[row] - f * rhs[col];
      row = row + 1u;
    }
    col = col + 1u;
  }
  u32 back = K;
  while (back > 0u) {
    back = back - 1u;
    f64 s = rhs[back];
    u32 c2 = back + 1u;
    while (c2 < K) {
      s = s - M[(u64)back * (u64)K + (u64)c2] * rhs[c2];
      c2 = c2 + 1u;
    }
    f64 d = M[(u64)back * (u64)K + (u64)back];
    if (!iv_is_finite(d) || d == 0.0) { return false; }
    rhs[back] = s / d;
  }
  return true;
}

/* Compute Celer extrapolated residual theta_ext from r_hist[0..K] */
BWEN_FN bool bwen2_build_dual_extrap(Bwen2SolveState *st, u64 n) {
  if (st->r_hist_len < 3u) { return false; }
  u32 K = st->r_hist_len - 1u;
  f64 *M = st->gram_mat;          /* K*K <= 25 */
  f64 *c = st->gram_mat + 25ULL;  /* K <= 5 */
  u32 a = 0u;
  while (a < K) {
    const f64 *ra1 = st->r_hist + (u64)(a + 1u) * n;
    const f64 *ra0 = st->r_hist + (u64)a * n;
    u32 b = a;
    while (b < K) {
      const f64 *rb1 = st->r_hist + (u64)(b + 1u) * n;
      const f64 *rb0 = st->r_hist + (u64)b * n;
      f64 dot = 0.0;
      u64 i = 0ULL;
      while (i < n) {
        dot = dot + (ra1[i] - ra0[i]) * (rb1[i] - rb0[i]);
        i = i + 1ULL;
      }
      M[(u64)a * (u64)K + (u64)b] = dot;
      M[(u64)b * (u64)K + (u64)a] = dot;
      b = b + 1u;
    }
    a = a + 1u;
  }
  f64 tr = 0.0;
  a = 0u;
  while (a < K) {
    tr = tr + M[(u64)a * (u64)K + (u64)a];
    a = a + 1u;
  }
  if (!(tr > 0.0)) { return false; }
  f64 reg = 1e-12 * tr;
  a = 0u;
  while (a < K) {
    M[(u64)a * (u64)K + (u64)a] = M[(u64)a * (u64)K + (u64)a] + reg;
    a = a + 1u;
  }
  if (!bwen2_solve_small_ones(M, c, K)) { return false; }
  f64 sum_c = 0.0;
  a = 0u;
  while (a < K) {
    sum_c = sum_c + c[a];
    a = a + 1u;
  }
  if (!iv_is_finite(sum_c) || iv_abs(sum_c) < 1e-14) { return false; }
  a = 0u;
  while (a < K) {
    c[a] = c[a] / sum_c;
    a = a + 1u;
  }
  u64 i = 0ULL;
  while (i < n) {
    f64 val = 0.0;
    a = 0u;
    while (a < K) {
      val = val + c[a] * st->r_hist[(u64)(a + 1u) * n + i];
      a = a + 1u;
    }
    if (!iv_is_finite(val)) { return false; }
    st->theta_ext[i] = val;
    i = i + 1ULL;
  }
  return true;
}

/* Fast RN-even primal objective for monotone safeguard */
BWEN_FN f64 bwen2_fast_primal_obj(const Bwen2Prob *prob, const f64 *beta,
                                  const f64 *r) {
  f64 obj = 0.5 * bwen2_dense_dot(r, r, prob->n);
  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen2_grp_start(prob, g);
    u64 g1 = bwen2_grp_end(prob, g);
    u32 kd = bwen2_grp_kind(prob, g);
    f64 gw = bwen2_grp_weight(prob, g);
    f64 l1 = 0.0;
    f64 l2sq = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 bj = beta[j];
      if (bj > 0.0 && prob->lam_pos[j] > 0.0) {
        obj = obj + prob->lam_pos[j] * bj;
      } else if (bj < 0.0 && prob->lam_neg[j] > 0.0) {
        obj = obj + prob->lam_neg[j] * (-bj);
      }
      if (prob->rho[j] > 0.0 && bj != 0.0) {
        obj = obj + 0.5 * prob->rho[j] * bj * bj;
      }
      if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
        l1 = l1 + iv_abs(bj);
      } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
        l2sq = l2sq + bj * bj;
      }
      j = j + 1ULL;
    }
    if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
      obj = obj + 0.5 * gw * l1 * l1;
    } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
      obj = obj + gw * c0_f64_sqrt(l2sq);
    }
    g = g + 1ULL;
  }
  return obj;
}

/* Single sparse coordinate update for pure BWEN coordinate j */
static inline f64 bwen2_update_coord(const Bwen2Prob *prob, u64 j,
                                     Bwen2SolveState *st) {
  u64 c0 = prob->col_ptr[j];
  u64 c1 = prob->col_ptr[j + 1ULL];
  u64 m = c1 - c0;
  f64 old_b = st->beta[j];
  f64 lj2 = st->col_norm2[j];
  f64 a_j = lj2 + prob->rho[j];
  f64 dot = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0, m, st->r);
  f64 c_j = dot + lj2 * old_b;
  f64 new_b = bwen2_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                     prob->lam_neg[j], prob->lo[j], prob->hi[j]);
  f64 diff = new_b - old_b;
  if (diff != 0.0) {
    st->beta[j] = new_b;
    bwen2_fast_axpy_csc(st->r, prob->row_idx + c0, prob->vals + c0, -diff, m);
    return iv_abs(diff);
  }
  return 0.0;
}

/* Sparse monotone covering sweep for Tier 1 + Tier 2 blocks */
BWEN_FN f64 bwen2_monotone_sweep(const Bwen2Prob *prob, Bwen2SolveState *st) {
  f64 max_diff = 0.0;
  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen2_grp_start(prob, g);
    u64 g1 = bwen2_grp_end(prob, g);
    u32 kd = bwen2_grp_kind(prob, g);
    f64 gw = bwen2_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 d = bwen2_update_coord(prob, j, st);
          if (d > max_diff) { max_diff = d; }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_ELITIST) {
      f64 l1 = 0.0;
      u64 j = g0;
      while (j < g1) {
        l1 = l1 + iv_abs(st->beta[j]);
        j = j + 1ULL;
      }
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 old_b = st->beta[j];
          f64 l1_other = l1 - iv_abs(old_b);
          if (l1_other < 0.0) { l1_other = 0.0; }
          u64 c0 = prob->col_ptr[j];
          u64 c1 = prob->col_ptr[j + 1ULL];
          u64 m = c1 - c0;
          f64 lj2 = st->col_norm2[j];
          f64 a_j = lj2 + prob->rho[j] + gw;
          f64 dot = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0, m, st->r);
          f64 c_j = dot + lj2 * old_b;
          f64 lp_eff = prob->lam_pos[j] + gw * l1_other;
          f64 ln_eff = prob->lam_neg[j] + gw * l1_other;
          f64 new_b = bwen2_scalar_prox_step(c_j, a_j, lp_eff, ln_eff,
                                             prob->lo[j], prob->hi[j]);
          f64 diff = new_b - old_b;
          if (diff != 0.0) {
            st->beta[j] = new_b;
            bwen2_fast_axpy_csc(st->r, prob->row_idx + c0, prob->vals + c0, -diff, m);
            l1 = l1_other + iv_abs(new_b);
            f64 ad = iv_abs(diff);
            if (ad > max_diff) { max_diff = ad; }
          }
        }
        j = j + 1ULL;
      }
    } else {
      /* GROUP_SGL: proximal block gradient step with Frobenius Lipschitz bound */
      f64 frob2 = 0.0;
      u64 j = g0;
      while (j < g1) {
        frob2 = frob2 + st->col_norm2[j];
        j = j + 1ULL;
      }
      f64 L = (frob2 > 1e-14) ? frob2 : 1.0;
      f64 invL = 1.0 / L;
      f64 norm2 = 0.0;
      j = g0;
      while (j < g1) {
        u64 c0 = prob->col_ptr[j];
        u64 c1 = prob->col_ptr[j + 1ULL];
        f64 grad = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0,
                                      c1 - c0, st->r);
        f64 z = st->beta[j] + invL * grad;
        f64 lp = prob->lam_pos[j] * invL;
        f64 ln = prob->lam_neg[j] * invL;
        f64 denom = 1.0 + prob->rho[j] * invL;
        f64 s = bwen2_scalar_prox_step(z, denom, lp, ln, prob->lo[j], prob->hi[j]);
        st->beta_prev[j] = s;
        norm2 = norm2 + s * s;
        j = j + 1ULL;
      }
      f64 gn = c0_f64_sqrt(norm2);
      f64 thr = gw * invL;
      f64 scale = (gn > thr) ? (1.0 - thr / gn) : 0.0;
      j = g0;
      while (j < g1) {
        f64 new_b = iv_clamp(scale * st->beta_prev[j], prob->lo[j], prob->hi[j]);
        f64 diff = new_b - st->beta[j];
        if (diff != 0.0) {
          st->beta[j] = new_b;
          u64 c0 = prob->col_ptr[j];
          u64 c1 = prob->col_ptr[j + 1ULL];
          bwen2_fast_axpy_csc(st->r, prob->row_idx + c0, prob->vals + c0,
                              -diff, c1 - c0);
          f64 ad = iv_abs(diff);
          if (ad > max_diff) { max_diff = ad; }
        }
        j = j + 1ULL;
      }
    }
    g = g + 1ULL;
  }
  return max_diff;
}

/* Fast RN-even working-set gap check on active ws_list (O(nnz_ws)) */
BWEN_FN f64 bwen2_ws_fast_gap(const Bwen2Prob *prob, Bwen2SolveState *st) {
  u64 n = prob->n;
  f64 yt = bwen2_dense_dot(prob->y, st->r, n);
  f64 rr = bwen2_dense_dot(st->r, st->r, n);
  f64 alpha = 1.0;
  u64 idx = 0ULL;
  while (idx < st->ws_len) {
    u64 j = st->ws_list[idx];
    if (prob->rho[j] == 0.0 &&
        (!iv_is_finite(prob->hi[j]) || !iv_is_finite(prob->lo[j]))) {
      u64 c0 = prob->col_ptr[j];
      u64 c1 = prob->col_ptr[j + 1ULL];
      f64 vj = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0,
                                  c1 - c0, st->r);
      if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
        f64 aj = (prob->lam_pos[j] > 0.0) ? (prob->lam_pos[j] / vj) : 0.0;
        if (aj < alpha) { alpha = aj; }
      }
      if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
        f64 aj = (prob->lam_neg[j] > 0.0) ? (prob->lam_neg[j] / (-vj)) : 0.0;
        if (aj < alpha) { alpha = aj; }
      }
    }
    idx = idx + 1ULL;
  }
  if (!(alpha > 0.0)) {
    alpha = 0.0;
  } else if (rr > 0.0) {
    f64 a_opt = yt / rr;
    if (a_opt < 0.0) { alpha = 0.0; }
    else if (a_opt < alpha) { alpha = a_opt; }
  }
  f64 p_ws = 0.5 * rr;
  idx = 0ULL;
  while (idx < st->ws_len) {
    u64 j = st->ws_list[idx];
    f64 bj = st->beta[j];
    if (bj > 0.0) {
      p_ws = p_ws + prob->lam_pos[j] * bj;
    } else if (bj < 0.0) {
      p_ws = p_ws + prob->lam_neg[j] * (-bj);
    }
    if (prob->rho[j] > 0.0) {
      p_ws = p_ws + 0.5 * prob->rho[j] * bj * bj;
    }
    idx = idx + 1ULL;
  }
  f64 d_ws = alpha * yt - 0.5 * alpha * alpha * rr;
  f64 gap = p_ws - d_ws;
  return (gap > 0.0) ? gap : 0.0;
}

/* Fast sparse working-set solver core (pure BWEN fast path + Tier-2 fallback) */
BWEN_FN bool bwen2_solve_core(const Bwen2Prob *prob, const Bwen2SolveCfg *cfg,
                              Bwen2SolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  if (!bwen2_validate_csc(prob)) { return false; }
  if (!bwen2_precompute_norms(prob, st)) { return false; }

  bool pure_bwen = true;
  bool pure_unbounded_l1 = true;
  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    if (bwen2_grp_kind(prob, g) != BWEN_KIND_BWEN &&
        bwen2_grp_weight(prob, g) > 0.0) {
      pure_bwen = false;
      pure_unbounded_l1 = false;
      break;
    }
    g = g + 1ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    st->screen[j] = BWEN_SCREEN_ACTIVE;
    st->ws_mark[j] = 0u;
    if (cfg->warm_start == 0u) {
      st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    } else {
      st->beta[j] = iv_clamp(st->beta[j], prob->lo[j], prob->hi[j]);
    }
    if (prob->rho[j] > 0.0 || iv_is_finite(prob->lo[j]) ||
        iv_is_finite(prob->hi[j])) {
      pure_unbounded_l1 = false;
    }
    j = j + 1ULL;
  }

  bwen2_refresh_residual(prob, st->beta, st->r);
  st->ws_len = 0ULL;
  st->iters = 0ULL;
  st->r_hist_len = 0u;

  /* Fast Tier-1 sparse working-set + Celer dual extrapolation + Gap-Safe screening */
  if (pure_bwen) {
    u64 outer = 0ULL;
    while (outer < cfg->max_iters) {
      bwen2_push_r_hist(st, n);
      bool has_ext = (cfg->dual_extrap != 0u && pure_unbounded_l1 &&
                      bwen2_build_dual_extrap(st, n));

      /* Single sparse pass over unscreened columns: v_r[j] (and v_ext) + dual scaling */
      f64 alpha_r = 1.0;
      f64 alpha_ext = 1.0;
      j = 0ULL;
      while (j < p) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          u64 c0 = prob->col_ptr[j];
          u64 c1 = prob->col_ptr[j + 1ULL];
          u64 m = c1 - c0;
          f64 vj = 0.0;
          f64 ve = 0.0;
          if (has_ext) {
            bwen2_fast_dot2_csc(prob->row_idx + c0, prob->vals + c0, m,
                                st->r, st->theta_ext, &st->pair_tmp);
            vj = st->pair_tmp.first;
            ve = st->pair_tmp.second;
          } else {
            vj = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0, m, st->r);
          }
          st->v_r[j] = vj;
          if (prob->rho[j] == 0.0) {
            if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
              f64 aj = (prob->lam_pos[j] > 0.0) ? (prob->lam_pos[j] / vj) : 0.0;
              if (aj < alpha_r) { alpha_r = aj; }
            }
            if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
              f64 aj = (prob->lam_neg[j] > 0.0) ? (prob->lam_neg[j] / (-vj)) : 0.0;
              if (aj < alpha_r) { alpha_r = aj; }
            }
            if (has_ext) {
              if (!iv_is_finite(prob->hi[j]) && ve > prob->lam_pos[j]) {
                f64 ae = (prob->lam_pos[j] > 0.0) ? (prob->lam_pos[j] / ve) : 0.0;
                if (ae < alpha_ext) { alpha_ext = ae; }
              }
              if (!iv_is_finite(prob->lo[j]) && -ve > prob->lam_neg[j]) {
                f64 ae = (prob->lam_neg[j] > 0.0) ? (prob->lam_neg[j] / (-ve)) : 0.0;
                if (ae < alpha_ext) { alpha_ext = ae; }
              }
            }
          }
        }
        j = j + 1ULL;
      }

      /* Pick better dual point (r vs theta_ext) */
      f64 yt_r = bwen2_dense_dot(prob->y, st->r, n);
      f64 rr = bwen2_dense_dot(st->r, st->r, n);
      f64 a_r = alpha_r;
      if (pure_unbounded_l1 && rr > 0.0) {
        f64 a_opt = yt_r / rr;
        if (a_opt < 0.0) { a_r = 0.0; }
        else if (a_opt < a_r) { a_r = a_opt; }
      }
      f64 d_r = a_r * yt_r - 0.5 * a_r * a_r * rr;

      bool use_ext = false;
      f64 d_best = d_r;
      if (has_ext) {
        f64 yt_e = bwen2_dense_dot(prob->y, st->theta_ext, n);
        f64 ee = bwen2_dense_dot(st->theta_ext, st->theta_ext, n);
        f64 a_e = alpha_ext;
        if (ee > 0.0) {
          f64 a_opt = yt_e / ee;
          if (a_opt < 0.0) { a_e = 0.0; }
          else if (a_opt < a_e) { a_e = a_opt; }
        }
        f64 d_e = a_e * yt_e - 0.5 * a_e * a_e * ee;
        if (d_e > d_r) {
          use_ext = true;
          d_best = d_e;
        }
      }

      f64 p_cur = bwen2_fast_primal_obj(prob, st->beta, st->r);
      f64 gap_est = p_cur - d_best;
      if (gap_est < 0.0) { gap_est = 0.0; }

      /* Independent rigorous certification when gap_est is within 2x tol */
      if (gap_est <= 2.0 * cfg->tol) {
        bwen2_refresh_residual(prob, st->beta, st->r);
        const f64 *cand_r = use_ext ? st->theta_ext : st->r;
        if (bwen2_rescale_dual_for_beta(prob, st->beta, cand_r, st->theta, &st->cert) &&
            bwen2_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                       st->work_2n, &st->cert)) {
          return true;
        }
        if (use_ext) {
          if (bwen2_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
              bwen2_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                         st->work_2n, &st->cert)) {
            return true;
          }
        }
      }

      /* Fast heuristic Gap-Safe screening using r (verified at final exit) */
      if (cfg->enable_screen != 0u && pure_unbounded_l1 && gap_est > 0.0 && a_r > 0.0) {
        f64 rad = c0_f64_sqrt(2.0 * gap_est);
        f64 safety = 1.0 + 1e-6;
        f64 rad_s = rad * safety;
        j = 0ULL;
        while (j < p) {
          if (st->screen[j] == BWEN_SCREEN_ACTIVE && st->beta[j] == 0.0) {
            f64 vj_d = a_r * st->v_r[j];
            f64 delta = st->col_norm_hi[j] * rad_s;
            if (vj_d + delta < prob->lam_pos[j] &&
                vj_d - delta > -prob->lam_neg[j]) {
              st->screen[j] = BWEN_SCREEN_ZERO;
            }
          }
          j = j + 1ULL;
        }
      }

      /* Build/grow working set with KKT-violating coordinates */
      f64 max_viol = 0.0;
      j = 0ULL;
      while (j < p) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 bj = st->beta[j];
          f64 gj = st->v_r[j] - prob->rho[j] * bj;
          f64 viol = 0.0;
          if (bj == 0.0) {
            f64 vp = gj - prob->lam_pos[j];
            f64 vn = -gj - prob->lam_neg[j];
            if (vp > viol && prob->hi[j] > 0.0) { viol = vp; }
            if (vn > viol && prob->lo[j] < 0.0) { viol = vn; }
          } else {
            f64 a_j = st->col_norm2[j] + prob->rho[j];
            f64 c_j = st->v_r[j] + st->col_norm2[j] * bj;
            f64 nb = bwen2_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                            prob->lam_neg[j], prob->lo[j], prob->hi[j]);
            viol = iv_abs(nb - bj) * a_j;
          }
          if (viol > max_viol) { max_viol = viol; }
        }
        j = j + 1ULL;
      }

      u64 added = 0ULL;
      u64 add_cap = (st->ws_len < 64ULL) ? 64ULL : st->ws_len;
      f64 thr_v = 0.05 * max_viol;
      j = 0ULL;
      while (j < p && added < add_cap) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE && st->ws_mark[j] == 0u) {
          f64 bj = st->beta[j];
          f64 gj = st->v_r[j] - prob->rho[j] * bj;
          f64 viol = 0.0;
          if (bj == 0.0) {
            f64 vp = gj - prob->lam_pos[j];
            f64 vn = -gj - prob->lam_neg[j];
            if (vp > viol && prob->hi[j] > 0.0) { viol = vp; }
            if (vn > viol && prob->lo[j] < 0.0) { viol = vn; }
          } else {
            viol = max_viol;
          }
          if (viol >= thr_v && viol > 0.0) {
            st->ws_mark[j] = 1u;
            st->ws_list[st->ws_len] = j;
            st->ws_len = st->ws_len + 1ULL;
            added = added + 1ULL;
          }
        }
        j = j + 1ULL;
      }

      /* Inner sparse CCD sweeps on working set */
      if (st->ws_len == 0ULL) {
        bwen2_monotone_sweep(prob, st);
        st->iters = st->iters + 1ULL;
      } else {
        f64 target_ws_gap = 0.3 * gap_est;
        if (target_ws_gap < 0.1 * cfg->tol) { target_ws_gap = 0.1 * cfg->tol; }
        u32 inner = 0u;
        while (inner < 160u) {
          f64 md = 0.0;
          u64 idx = 0ULL;
          while (idx < st->ws_len) {
            u64 cj = st->ws_list[idx];
            if (st->screen[cj] == BWEN_SCREEN_ACTIVE) {
              f64 d = bwen2_update_coord(prob, cj, st);
              if (d > md) { md = d; }
            }
            idx = idx + 1ULL;
          }
          st->iters = st->iters + 1ULL;
          if (md == 0.0) { break; }
          if ((inner & 3u) == 3u && pure_unbounded_l1) {
            f64 wgap = bwen2_ws_fast_gap(prob, st);
            if (wgap <= target_ws_gap) { break; }
          }
          inner = inner + 1u;
        }
      }

      /* Periodic un-screen refresh if heuristic screening was active */
      if ((outer & 15u) == 15u) {
        bwen2_refresh_residual(prob, st->beta, st->r);
      }
      outer = outer + 1ULL;
    }
  } else {
    /* Tier-2 sparse monotone block-coordinate sweeps */
    u64 it = 0ULL;
    while (it < cfg->max_iters) {
      f64 md = bwen2_monotone_sweep(prob, st);
      st->iters = st->iters + 1ULL;
      if (md == 0.0 || ((it + 1ULL) % (u64)cfg->check_freq) == 0ULL) {
        bwen2_refresh_residual(prob, st->beta, st->r);
        if (bwen2_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
            bwen2_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                       st->work_2n, &st->cert)) {
          return true;
        }
      }
      it = it + 1ULL;
    }
  }

  /* Final exact refresh + independent certification */
  bwen2_refresh_residual(prob, st->beta, st->r);
  if (bwen2_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
    return bwen2_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                      st->work_2n, &st->cert);
  }
  return false;
}

/*
 * Canonical 6-arg canon3BufAbi sparse BWN2 solve + certify entrypoint:
 *   prob_buf : BWN2 wire problem buffer (length plen bytes)
 *   aux_buf  : optional config/warm-start buffer (same layout as bwen_solver.h)
 *   work     : caller-provided 8-byte aligned scratch/output buffer:
 *                [0..64)   : header [status, D_lo, P_hi, gap_hi, iters, screened, n, p]
 *                [64..64+8*p) : certified beta[p]
 *                [64+8*p..64+8*(p+n)) : certified theta[n]
 *                [64+8*(p+n)..+align8(p)) : certified screen[p]
 */
BWEN_FN u64 bwen2_solve_and_check_bytes(const u8 *prob_buf, u64 plen,
                                        const u8 *aux_buf, u64 alen,
                                        u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 0ULL);
  bwen_wr_f64(work, 8ULL, iv_ninf());
  bwen_wr_f64(work, 16ULL, iv_pinf());
  bwen_wr_f64(work, 24ULL, iv_pinf());
  bwen_wr_u64(work, 32ULL, 0ULL);
  bwen_wr_u64(work, 40ULL, 0ULL);
  bwen_wr_u64(work, 48ULL, 0ULL);
  bwen_wr_u64(work, 56ULL, 0ULL);

  if (prob_buf == NULL || plen < BWEN2_WIRE_HDR_BYTES ||
      (((u64)prob_buf | plen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (alen > 0ULL && (aux_buf == NULL || (((u64)aux_buf | alen) & 7ULL) != 0ULL)) {
    return 0ULL;
  }

  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_rd_u64(prob_buf, 32ULL);
  u64 nnz = bwen_rd_u64(prob_buf, 40ULL);
  if (bwen2_prob_bytes_size(n, p, ng, nnz) != plen) { return 0ULL; }

  u64 need = bwen2_solver_work_bytes(n, p, ng);
  if (need == 0ULL || wlen < need) { return 0ULL; }

  u64 off = BWEN_OUT_HDR_BYTES;
  f64 *beta = (f64 *)(work + off);
  off = off + p * 8ULL;
  f64 *theta = (f64 *)(work + off);
  off = off + n * 8ULL;
  u8 *screen = work + off;
  off = off + bwen_align8(p);

  Bwen2Prob *prob = (Bwen2Prob *)(work + off);
  off = off + bwen_align8((u64)sizeof(Bwen2Prob));
  Bwen2SolveCfg *cfg = (Bwen2SolveCfg *)(work + off);
  off = off + bwen_align8((u64)sizeof(Bwen2SolveCfg));
  Bwen2SolveState *st = (Bwen2SolveState *)(work + off);
  off = off + bwen_align8((u64)sizeof(Bwen2SolveState));

  if (!bwen2_parse_prob_bytes(prob_buf, plen, prob)) { return 0ULL; }

  st->beta = beta;
  st->theta = theta;
  st->screen = screen;
  st->col_norm2 = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->col_norm_hi = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->r = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  st->beta_prev = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->v_r = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->r_hist = (f64 *)(work + off);
  off = off + (u64)(BWEN2_DUAL_MAX_K + 1u) * n * 8ULL;
  st->theta_ext = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->gram_mat = (f64 *)(work + off);
  off = off + 36ULL * 8ULL;
  st->ws_list = (u64 *)(work + off);
  off = off + p * 8ULL;
  st->ws_mark = work + off;

  cfg->tol = 1e-10;
  cfg->max_iters = 5000ULL;
  cfg->enable_screen = 1u;
  cfg->check_freq = 10u;
  cfg->warm_start = 0u;
  cfg->dual_extrap = 1u;

  if (alen >= 8ULL) { cfg->tol = bwen_rd_f64(aux_buf, 0ULL); }
  if (alen >= 16ULL) {
    u64 mi = bwen_rd_u64(aux_buf, 8ULL);
    if (mi > 0ULL) { cfg->max_iters = mi; }
  }
  if (alen >= 24ULL) {
    u64 fm = bwen_rd_u64(aux_buf, 16ULL);
    cfg->dual_extrap = ((fm & 0xFFULL) != 0ULL) ? 1u : 0u;
    cfg->enable_screen = ((fm & 0x100ULL) == 0ULL) ? 1u : 0u;
    u32 cf = (u32)((fm >> 16ULL) & 0xFFFFULL);
    if (cf > 0u) { cfg->check_freq = cf; }
  }
  if (alen >= 24ULL + p * 8ULL) {
    cfg->warm_start = 1u;
    u64 j = 0ULL;
    while (j < p) {
      st->beta[j] = bwen_rd_f64(aux_buf, 24ULL + j * 8ULL);
      j = j + 1ULL;
    }
  }

  bool final_cert = bwen2_solve_core(prob, cfg, st);
  if (final_cert && cfg->enable_screen != 0u && iv_is_finite(st->cert.rad_hi)) {
    u64 j = 0ULL;
    while (j < p) {
      st->screen[j] = BWEN_SCREEN_ACTIVE;
      j = j + 1ULL;
    }
    bwen2_cert_screen(prob, st->theta, st->col_norm_hi, st->screen, &st->cert);
  }

  bwen_wr_u64(work, 0ULL, final_cert ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, st->cert.D_lo);
  bwen_wr_f64(work, 16ULL, st->cert.P_hi);
  bwen_wr_f64(work, 24ULL, st->cert.gap_hi);
  bwen_wr_u64(work, 32ULL, st->iters);
  bwen_wr_u64(work, 40ULL, st->cert.screened_count);
  bwen_wr_u64(work, 48ULL, n);
  bwen_wr_u64(work, 56ULL, p);
  return final_cert ? 1ULL : 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_CSC_H */
