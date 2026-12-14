#ifndef LEANQBE_NUMOPT_BWEN_CSC_H
#define LEANQBE_NUMOPT_BWEN_CSC_H

/*
 * bwen_csc.h - Dual-compiled C0++/C++17 Sparse CSC (BWN2) wire parser,
 * validator, Cauchy-Schwarz/Rump checker, and Stage-1 sparse CSC solver.
 * Strict C0: <= 6 args, 0 recursion/malloc/&local/local arrays, <= 100 cols.
 */

#include "bwen_checker.h"

#if defined(_OPENMP) && !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
#include <omp.h>
#include <stdlib.h>
#endif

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
  f64 *pcg_buf;     /* 5 * p f64s: pcg_x/viol, pcg_r, pcg_z, pcg_p, pcg_q */
  f64 *chol_buf;    /* chol_cap * (chol_cap + 3) f64s for active-face Cholesky */
  u64 *ws_list;     /* p */
  u64 *f_idx;       /* p: active face indices for polish */
  u8 *ws_mark;      /* p */
  u64 ws_len;
  u64 chol_cap;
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

/* Certified sparse col dot via Cauchy-Schwarz/Rump (zero abs_s) */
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
    sq_hi = f64_add_hi(
        sq_hi, bwen_sgl_term_sq(1.0, out->tmp_lo, out->tmp_hi, lp, ln));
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
      m_sq_hi = f64_add_hi(
          m_sq_hi, bwen_sgl_term_sq(mid, out->tmp_lo, out->tmp_hi,
                                    prob->lam_pos[j], prob->lam_neg[j]));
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
        } else if (screen_out[j] != BWEN_SCREEN_ZERO) {
          all_zero_ok = false;
        }
        j = j + 1ULL;
      }
      if (all_zero_ok && iv_is_finite(grp_sq_hi) && f64_sqrt_hi(grp_sq_hi) < gw) {
        j = g0;
        while (j < g1) {
          if (screen_out[j] == BWEN_SCREEN_ACTIVE) {
            screen_out[j] = BWEN_SCREEN_ZERO;
          }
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

#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
#define BWEN2_FMA(a, b, c) c0_f64_fma((a), (b), (c))
#else
#define BWEN2_FMA(a, b, c) ((a) * (b) + (c))
#endif

/* 4-way unrolled sparse gather dot product: sum vals[k] * v[row_idx[k]] */
static inline f64 bwen2_fast_dot_csc(const u32 *row_idx, const f64 *vals,
                                     u64 nnz_j, const f64 *v) {
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 k = 0ULL;
  u64 m4 = nnz_j & ~3ULL;
  while (k < m4) {
    s0 = BWEN2_FMA(vals[k], v[row_idx[k]], s0);
    s1 = BWEN2_FMA(vals[k + 1ULL], v[row_idx[k + 1ULL]], s1);
    s2 = BWEN2_FMA(vals[k + 2ULL], v[row_idx[k + 2ULL]], s2);
    s3 = BWEN2_FMA(vals[k + 3ULL], v[row_idx[k + 3ULL]], s3);
    k = k + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (k < nnz_j) {
    s = BWEN2_FMA(vals[k], v[row_idx[k]], s);
    k = k + 1ULL;
  }
  return s;
}

/* 4-way unrolled fused 2-vector sparse gather dot: (<x_j, v0>, <x_j, v1>) */
static inline void bwen2_fast_dot2_csc(const u32 *row_idx, const f64 *vals,
                                       u64 nnz_j, const f64 *v0,
                                       const f64 *v1, Bwen2Pair *out) {
  f64 a0 = 0.0;
  f64 a1 = 0.0;
  f64 a2 = 0.0;
  f64 a3 = 0.0;
  f64 b0 = 0.0;
  f64 b1 = 0.0;
  f64 b2 = 0.0;
  f64 b3 = 0.0;
  u64 k = 0ULL;
  u64 m4 = nnz_j & ~3ULL;
  while (k < m4) {
    u32 r0 = row_idx[k];
    u32 r1 = row_idx[k + 1ULL];
    u32 r2 = row_idx[k + 2ULL];
    u32 r3 = row_idx[k + 3ULL];
    f64 x0 = vals[k];
    f64 x1 = vals[k + 1ULL];
    f64 x2 = vals[k + 2ULL];
    f64 x3 = vals[k + 3ULL];
    a0 = BWEN2_FMA(x0, v0[r0], a0);
    b0 = BWEN2_FMA(x0, v1[r0], b0);
    a1 = BWEN2_FMA(x1, v0[r1], a1);
    b1 = BWEN2_FMA(x1, v1[r1], b1);
    a2 = BWEN2_FMA(x2, v0[r2], a2);
    b2 = BWEN2_FMA(x2, v1[r2], b2);
    a3 = BWEN2_FMA(x3, v0[r3], a3);
    b3 = BWEN2_FMA(x3, v1[r3], b3);
    k = k + 4ULL;
  }
  f64 sa = (a0 + a1) + (a2 + a3);
  f64 sb = (b0 + b1) + (b2 + b3);
  while (k < nnz_j) {
    u32 rk = row_idx[k];
    f64 xk = vals[k];
    sa = BWEN2_FMA(xk, v0[rk], sa);
    sb = BWEN2_FMA(xk, v1[rk], sb);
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
    dst[r0] = BWEN2_FMA(scale, vals[k], dst[r0]);
    dst[r1] = BWEN2_FMA(scale, vals[k + 1ULL], dst[r1]);
    dst[r2] = BWEN2_FMA(scale, vals[k + 2ULL], dst[r2]);
    dst[r3] = BWEN2_FMA(scale, vals[k + 3ULL], dst[r3]);
    k = k + 4ULL;
  }
  while (k < nnz_j) {
    u32 rk = row_idx[k];
    dst[rk] = BWEN2_FMA(scale, vals[k], dst[rk]);
    k = k + 1ULL;
  }
}

/* SIMD/FMA dense dot product for length-n vectors */
static inline f64 bwen2_dense_dot(const f64 *a, const f64 *b, u64 n) {
  u64 i = 0ULL;
  f64 s = 0.0;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 16ULL) {
    v4f64 acc0 = c0_v4f64_zero();
    v4f64 acc1 = c0_v4f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      acc0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc0);
      acc1 = c0_v4f64_fma(c0_v4f64_loadu(a + i + 4ULL),
                          c0_v4f64_loadu(b + i + 4ULL), acc1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      acc0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc0);
      i = i + 4ULL;
    }
    s = c0_v4f64_hsum(c0_v4f64_add(acc0, acc1));
  }
#endif
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 rem = n - i;
  u64 r4 = i + (rem & ~3ULL);
  while (i < r4) {
    s0 = BWEN2_FMA(a[i], b[i], s0);
    s1 = BWEN2_FMA(a[i + 1ULL], b[i + 1ULL], s1);
    s2 = BWEN2_FMA(a[i + 2ULL], b[i + 2ULL], s2);
    s3 = BWEN2_FMA(a[i + 3ULL], b[i + 3ULL], s3);
    i = i + 4ULL;
  }
  s = s + (s0 + s1) + (s2 + s3);
  while (i < n) {
    s = BWEN2_FMA(a[i], b[i], s);
    i = i + 1ULL;
  }
  return s;
}

/* SIMD/FMA dense axpy: dst[i] += scale * src[i] */
static inline void bwen2_dense_axpy(f64 *dst, const f64 *src, f64 scale,
                                    u64 n) {
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 16ULL) {
    v4f64 vsc = c0_v4f64_splat(scale);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i),
                              c0_v4f64_loadu(dst + i));
      v4f64 d1 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i + 4ULL),
                              c0_v4f64_loadu(dst + i + 4ULL));
      c0_v4f64_storeu(dst + i, d0);
      c0_v4f64_storeu(dst + i + 4ULL, d1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i),
                              c0_v4f64_loadu(dst + i));
      c0_v4f64_storeu(dst + i, d0);
      i = i + 4ULL;
    }
  }
#endif
  u64 rem = n - i;
  u64 r4 = i + (rem & ~3ULL);
  while (i < r4) {
    dst[i] = BWEN2_FMA(scale, src[i], dst[i]);
    dst[i + 1ULL] = BWEN2_FMA(scale, src[i + 1ULL], dst[i + 1ULL]);
    dst[i + 2ULL] = BWEN2_FMA(scale, src[i + 2ULL], dst[i + 2ULL]);
    dst[i + 3ULL] = BWEN2_FMA(scale, src[i + 3ULL], dst[i + 3ULL]);
    i = i + 4ULL;
  }
  while (i < n) {
    dst[i] = BWEN2_FMA(scale, src[i], dst[i]);
    i = i + 1ULL;
  }
}

/* Dense diff dot: sum (a1[i] - a0[i]) * (b1[i] - b0[i]) */
static inline f64 bwen2_diff_dot(const f64 *a1, const f64 *a0,
                                 const f64 *b1, const f64 *b0, u64 n) {
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 i = 0ULL;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    f64 da0 = a1[i] - a0[i];
    f64 da1 = a1[i + 1ULL] - a0[i + 1ULL];
    f64 da2 = a1[i + 2ULL] - a0[i + 2ULL];
    f64 da3 = a1[i + 3ULL] - a0[i + 3ULL];
    s0 = s0 + da0 * (b1[i] - b0[i]);
    s1 = s1 + da1 * (b1[i + 1ULL] - b0[i + 1ULL]);
    s2 = s2 + da2 * (b1[i + 2ULL] - b0[i + 2ULL]);
    s3 = s3 + da3 * (b1[i + 3ULL] - b0[i + 3ULL]);
    i = i + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (i < n) {
    s = s + (a1[i] - a0[i]) * (b1[i] - b0[i]);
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

static inline u64 bwen2_chol_max_m(u64 n, u64 p) {
  u64 m = (n < 96ULL) ? n : 96ULL;
  if (p < m) { m = p; }
  return m;
}

BWEN_FN u64 bwen2_solver_work_bytes(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM ||
      n_groups > p) {
    return 0ULL;
  }
  u64 ccap = bwen2_chol_max_m(n, p);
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
  sz = sz + 5ULL * p * 8ULL;                           /* pcg_buf */
  sz = sz + (ccap * ccap + 3ULL * ccap) * 8ULL;        /* chol_buf */
  sz = sz + p * 8ULL;                                  /* ws_list */
  sz = sz + p * 8ULL;                                  /* f_idx */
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

/* In-place small SPD Cholesky solve A * x = b */
BWEN_FN bool bwen2_chol_solve(f64 *A, f64 *b, f64 *x, u64 m) {
  u64 i = 0ULL;
  while (i < m) {
    u64 j = 0ULL;
    while (j <= i) {
      f64 sum = A[i * m + j];
      u64 k = 0ULL;
      while (k < j) {
        sum = sum - A[i * m + k] * A[j * m + k];
        k = k + 1ULL;
      }
      if (i == j) {
        if (!iv_is_finite(sum) || !(sum > 1e-30)) { return false; }
        A[i * m + i] = c0_f64_sqrt(sum);
      } else {
        A[i * m + j] = sum / A[j * m + j];
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < m) {
    f64 sum = b[i];
    u64 k = 0ULL;
    while (k < i) {
      sum = sum - A[i * m + k] * x[k];
      k = k + 1ULL;
    }
    x[i] = sum / A[i * m + i];
    if (!iv_is_finite(x[i])) { return false; }
    i = i + 1ULL;
  }
  i = m;
  while (i > 0ULL) {
    i = i - 1ULL;
    f64 sum = x[i];
    u64 k = i + 1ULL;
    while (k < m) {
      sum = sum - A[k * m + i] * x[k];
      k = k + 1ULL;
    }
    x[i] = sum / A[i * m + i];
    if (!iv_is_finite(x[i])) { return false; }
  }
  return true;
}

/* Compute Celer extrapolated residual theta_ext from r_hist[0..K] */
BWEN_FN bool bwen2_build_dual_extrap(Bwen2SolveState *st, u64 n) {
  if (st->r_hist_len < 3u) { return false; }
  u64 K = (u64)(st->r_hist_len - 1u);
  f64 *M = st->gram_mat;          /* K*K <= 25 */
  f64 *rhs = st->gram_mat + 25ULL;
  f64 *c = st->gram_mat + 30ULL;  /* K <= 5 */
  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < K) {
    rhs[a] = 1.0;
    const f64 *ra1 = st->r_hist + (a + 1ULL) * n;
    const f64 *ra0 = st->r_hist + a * n;
    u64 b = 0ULL;
    while (b <= a) {
      const f64 *rb1 = st->r_hist + (b + 1ULL) * n;
      const f64 *rb0 = st->r_hist + b * n;
      f64 dot = bwen2_diff_dot(ra1, ra0, rb1, rb0, n);
      M[a * K + b] = dot;
      M[b * K + a] = dot;
      b = b + 1ULL;
    }
    tr = tr + M[a * K + a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(tr) || !(tr > 0.0)) { return false; }
  f64 reg = 1e-11 * (tr / (f64)K) + 1e-18;
  a = 0ULL;
  while (a < K) {
    M[a * K + a] = M[a * K + a] + reg;
    a = a + 1ULL;
  }
  if (!bwen2_chol_solve(M, rhs, c, K)) { return false; }
  f64 sum_c = 0.0;
  a = 0ULL;
  while (a < K) {
    sum_c = sum_c + c[a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(sum_c) || iv_abs(sum_c) < 1e-14) { return false; }
  u64 i = 0ULL;
  while (i < n) {
    st->theta_ext[i] = 0.0;
    i = i + 1ULL;
  }
  a = 0ULL;
  while (a < K) {
    bwen2_dense_axpy(st->theta_ext, st->r_hist + (a + 1ULL) * n, c[a] / sum_c, n);
    a = a + 1ULL;
  }
  i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(st->theta_ext[i])) { return false; }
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
      /* GROUP_SGL: exact 1D convex prox on t = ||x||_2 under Frobenius L */
      f64 frob2 = 0.0;
      f64 *gbuf = st->pcg_buf;
      f64 s_sq = 0.0;
      f64 t_hi = 0.0;
      f64 t_star = 0.0;
      bool zero_in_box = true;
      u64 j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          frob2 = frob2 + st->col_norm2[j];
          if (prob->lo[j] > 0.0 || prob->hi[j] < 0.0) { zero_in_box = false; }
        } else if (st->beta[j] != 0.0) {
          zero_in_box = false;
        }
        j = j + 1ULL;
      }
      if (!iv_is_finite(frob2)) { return 0.0; }
      f64 L = frob2;
      if (L > 0.0) {
       j = g0;
       while (j < g1) {
         f64 xi = st->beta[j];
         if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
           u64 c0 = prob->col_ptr[j];
           u64 c1 = prob->col_ptr[j + 1ULL];
           f64 gn = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0, c1 - c0, st->r);
           f64 zj = L * st->beta[j] + gn;
           f64 sj = 0.0;
           gbuf[j] = zj;
           if (zj > prob->lam_pos[j]) { sj = zj - prob->lam_pos[j]; }
           else if (zj < -prob->lam_neg[j]) { sj = zj + prob->lam_neg[j]; }
           s_sq = s_sq + sj * sj;
           xi = bwen2_scalar_prox_step(zj, L + prob->rho[j], prob->lam_pos[j],
                                       prob->lam_neg[j], prob->lo[j], prob->hi[j]);
         }
         t_hi = t_hi + xi * xi;
         j = j + 1ULL;
       }
       f64 s_norm = c0_f64_sqrt(s_sq);
       t_hi = c0_f64_sqrt(t_hi);
       if (!(zero_in_box && s_norm <= gw) && t_hi > 0.0) {
         f64 t_lo = 0.0;
         u32 bi = 0u;
         while (bi < 52u) {
           f64 tm = 0.5 * (t_lo + t_hi);
           f64 x2 = 0.0;
           if (tm <= t_lo || tm >= t_hi) { break; }
           j = g0;
           while (j < g1) {
             f64 xi = st->beta[j];
             if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
               xi = bwen2_scalar_prox_step(gbuf[j], L + prob->rho[j] + gw / tm,
                                           prob->lam_pos[j], prob->lam_neg[j],
                                           prob->lo[j], prob->hi[j]);
             }
             x2 = x2 + xi * xi;
             j = j + 1ULL;
           }
           if (c0_f64_sqrt(x2) > tm) { t_lo = tm; } else { t_hi = tm; }
           bi = bi + 1u;
         }
         t_star = 0.5 * (t_lo + t_hi);
       }
      }
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 nb = (t_star > 0.0)
                       ? bwen2_scalar_prox_step(gbuf[j], L + prob->rho[j] + gw / t_star,
                                                prob->lam_pos[j], prob->lam_neg[j],
                                                prob->lo[j], prob->hi[j])
                       : iv_clamp(0.0, prob->lo[j], prob->hi[j]);
          f64 diff = nb - st->beta[j];
          if (diff != 0.0) {
            st->beta[j] = nb;
            u64 c0 = prob->col_ptr[j];
            u64 c1 = prob->col_ptr[j + 1ULL];
            bwen2_fast_axpy_csc(st->r, prob->row_idx + c0, prob->vals + c0, -diff, c1 - c0);
            f64 ad = iv_abs(diff);
            if (ad > max_diff) { max_diff = ad; }
          }
        }
        j = j + 1ULL;
      }
    }
    g = g + 1ULL;
  }
  return max_diff;
}

/* Per-coordinate BWEN penalty: lam_pos*b+ + lam_neg*b- + 0.5*rho*b^2 */
static inline f64 bwen2_coord_pen(const Bwen2Prob *prob, u64 j, f64 b) {
  f64 pen = 0.0;
  if (b > 0.0) {
    pen = prob->lam_pos[j] * b;
  } else if (b < 0.0) {
    pen = prob->lam_neg[j] * (-b);
  }
  if (prob->rho[j] > 0.0 && b != 0.0) {
    pen = pen + 0.5 * prob->rho[j] * b * b;
  }
  return pen;
}

BWEN_FN f64 bwen2_half_conj_rn(f64 c, f64 rj, f64 a, f64 b) {
  if (b == 0.0) { return 0.0; }
  if (rj == 0.0) {
    if (!iv_is_finite(b)) {
      if (c > 0.0) { return iv_pinf(); }
      return (a == 0.0) ? 0.0 : c * a;
    }
    if (c >= 0.0) { return c * b; }
    return (a == 0.0) ? 0.0 : c * a;
  }
  if (c <= rj * a) { return (a == 0.0) ? 0.0 : (c * a - 0.5 * rj * a * a); }
  if (iv_is_finite(b) && c >= rj * b) { return c * b - 0.5 * rj * b * b; }
  return (c * c) / (2.0 * rj);
}

BWEN_FN f64 bwen2_coord_conj_rn(const Bwen2Prob *prob, u64 j, f64 v) {
  f64 lp = prob->lam_pos[j];
  f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j];
  f64 lj = prob->lo[j];
  f64 hj = prob->hi[j];
  bool hp = (hj >= 0.0);
  bool hn = (lj <= 0.0);
  f64 pp = iv_ninf();
  f64 pn = iv_ninf();
  if (hp) {
    f64 ap = (lj > 0.0) ? lj : 0.0;
    pp = bwen2_half_conj_rn(v - lp, rj, ap, hj);
  }
  if (hn) {
    f64 an = (hj < 0.0) ? -hj : 0.0;
    pn = bwen2_half_conj_rn(-v - ln, rj, an, -lj);
  }
  if (hp && hn) { return iv_max(pp, pn); }
  return hp ? pp : pn;
}

/* Active-face support/sign hash: returns (cnt << 48) | (fnv1a_48 & mask) */
BWEN_FN u64 bwen2_face_hash_and_count(const Bwen2Prob *prob,
                                      const Bwen2SolveState *st) {
  u64 wl = st->ws_len;
  u64 h = 1469598103934665603ULL;
  u64 cnt = 0ULL;
  u64 k = 0ULL;
  while (k < wl) {
    u64 j = st->ws_list[k];
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 bj = st->beta[j];
      if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
        u64 tag = (j << 1ULL) | ((bj > 0.0) ? 1ULL : 0ULL);
        h = (h ^ tag) * 1099511628211ULL;
        cnt = cnt + 1ULL;
      }
    }
    k = k + 1ULL;
  }
  return (cnt << 48ULL) | (h & 0x0000FFFFFFFFFFFFULL);
}

/* Cholesky solve with upper-triangle restore & jitter fallback */
BWEN_FN bool bwen2_chol_solve_face(const Bwen2Prob *prob,
                                   const Bwen2SolveState *st,
                                   f64 *H, f64 *rhs, f64 *delta, u64 m) {
  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    u64 ja = st->f_idx[a];
    tr = tr + st->col_norm2[ja] + prob->rho[ja];
    a = a + 1ULL;
  }
  f64 avg_d = (m > 0ULL) ? (tr / (f64)m) : 1.0;
  if (!iv_is_finite(avg_d) || !(avg_d > 0.0)) { avg_d = 1.0; }
  u32 att = 0u;
  while (att < 3u) {
    f64 eps = (att == 0u) ? 1e-14 : ((att == 1u) ? 1e-10 : 1e-7);
    f64 reg = eps * avg_d + eps;
    a = 0ULL;
    while (a < m) {
      u64 ja = st->f_idx[a];
      if (att > 0u) {
        u64 b = 0ULL;
        while (b < a) {
          H[a * m + b] = H[b * m + a];
          b = b + 1ULL;
        }
      }
      H[a * m + a] = st->col_norm2[ja] + prob->rho[ja] + reg;
      a = a + 1ULL;
    }
    if (bwen2_chol_solve(H, rhs, delta, m)) { return true; }
    att = att + 1u;
  }
  return false;
}

/* Build negative gradient rhs on active face f_idx[0..m); returns avg diag */
BWEN_FN f64 bwen2_build_face_rhs(const Bwen2Prob *prob, Bwen2SolveState *st,
                                 u64 m) {
  u64 p = prob->p;
  f64 *rhs = st->pcg_buf + p;
  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    u64 ja = st->f_idx[a];
    u64 c0 = prob->col_ptr[ja];
    u64 c1 = prob->col_ptr[ja + 1ULL];
    f64 bj = st->beta[ja];
    f64 lam_s = (bj > 0.0) ? prob->lam_pos[ja] : (-prob->lam_neg[ja]);
    f64 g = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0,
                               c1 - c0, st->r);
    rhs[a] = g - prob->rho[ja] * bj - lam_s;
    tr = tr + st->col_norm2[ja] + prob->rho[ja];
    a = a + 1ULL;
  }
  f64 avg_d = (m > 0ULL) ? (tr / (f64)m) : 1.0;
  if (!iv_is_finite(avg_d) || !(avg_d > 0.0)) { avg_d = 1.0; }
  return avg_d;
}

/* Sparse-to-dense Cholesky solve for small active face m <= chol_cap */
BWEN_FN bool bwen2_chol_polish_face(const Bwen2Prob *prob, Bwen2SolveState *st,
                                    u64 m) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *H = st->chol_buf;
  f64 *delta = st->pcg_buf;
  f64 *rhs = st->pcg_buf + p;
  f64 *u_n = st->work_2n;
  u64 i = 0ULL;
  while (i < n) {
    u_n[i] = 0.0;
    i = i + 1ULL;
  }
  u64 a = 0ULL;
  while (a < m) {
    u64 ja = st->f_idx[a];
    u64 c0a = prob->col_ptr[ja];
    u64 c1a = prob->col_ptr[ja + 1ULL];
    u64 k = c0a;
    while (k < c1a) {
      u_n[prob->row_idx[k]] = prob->vals[k];
      k = k + 1ULL;
    }
    u64 b = 0ULL;
    while (b < a) {
      u64 jb = st->f_idx[b];
      u64 c0b = prob->col_ptr[jb];
      u64 c1b = prob->col_ptr[jb + 1ULL];
      f64 g = bwen2_fast_dot_csc(prob->row_idx + c0b, prob->vals + c0b,
                                 c1b - c0b, u_n);
      H[a * m + b] = g;
      H[b * m + a] = g;
      b = b + 1ULL;
    }
    k = c0a;
    while (k < c1a) {
      u_n[prob->row_idx[k]] = 0.0;
      k = k + 1ULL;
    }
    H[a * m + a] = st->col_norm2[ja] + prob->rho[ja];
    a = a + 1ULL;
  }
  return bwen2_chol_solve_face(prob, st, H, rhs, delta, m);
}

/* Matrix-free Jacobi-PCG solve on active face m > chol_cap (O(nnz_F) per iter) */
BWEN_FN bool bwen2_pcg_polish_face(const Bwen2Prob *prob, Bwen2SolveState *st,
                                   u64 m, f64 avg_d) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *px = st->pcg_buf;
  f64 *pr = px + p;
  f64 *pz = pr + p;
  f64 *pp = pz + p;
  f64 *pq = pp + p;
  f64 *inv_d = st->beta_prev;
  f64 *u_n = st->work_2n;
  f64 reg = 1e-12 * avg_d + 1e-14;

  f64 rz = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    u64 ja = st->f_idx[a];
    f64 da = st->col_norm2[ja] + prob->rho[ja] + reg;
    f64 id = (da > 0.0) ? (1.0 / da) : 0.0;
    inv_d[a] = id;
    f64 za = pr[a] * id;
    px[a] = 0.0;
    pz[a] = za;
    pp[a] = za;
    rz = rz + pr[a] * za;
    a = a + 1ULL;
  }
  if (!iv_is_finite(rz) || !(rz > 0.0)) { return false; }
  f64 rz0 = rz;

  u32 max_cg = (st->pad0 > 0u) ? st->pad0 : 28u;
#if defined(_OPENMP) && !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
  int omp_nt = (m >= 256ULL) ? omp_get_max_threads() : 1;
  if (omp_nt > 16) { omp_nt = 16; }
  f64 *omp_u = NULL;
  if (omp_nt > 1) {
    omp_u = (f64 *)malloc((size_t)omp_nt * (size_t)n * sizeof(f64));
    if (omp_u == NULL) { omp_nt = 1; }
  }
#endif
  u32 cg = 0u;
  while (cg < max_cg) {
    f64 pq_dot = 0.0;
#if defined(_OPENMP) && !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
    if (omp_nt > 1) {
      #pragma omp parallel num_threads(omp_nt)
      {
        int tid = omp_get_thread_num();
        f64 *lu = omp_u + (u64)tid * n;
        memset(lu, 0, (size_t)n * sizeof(f64));
        #pragma omp for schedule(static)
        for (u64 ka = 0ULL; ka < m; ++ka) {
          f64 pa = pp[ka];
          if (pa != 0.0) {
            u64 ja = st->f_idx[ka];
            u64 c0 = prob->col_ptr[ja];
            u64 c1 = prob->col_ptr[ja + 1ULL];
            bwen2_fast_axpy_csc(lu, prob->row_idx + c0, prob->vals + c0,
                                pa, c1 - c0);
          }
        }
        #pragma omp for schedule(static)
        for (u64 ki = 0ULL; ki < n; ++ki) {
          f64 sum = 0.0;
          for (int t = 0; t < omp_nt; ++t) {
            sum = sum + omp_u[(u64)t * n + ki];
          }
          u_n[ki] = sum;
        }
        #pragma omp for schedule(static) reduction(+:pq_dot)
        for (u64 ka = 0ULL; ka < m; ++ka) {
          u64 ja = st->f_idx[ka];
          u64 c0 = prob->col_ptr[ja];
          u64 c1 = prob->col_ptr[ja + 1ULL];
          f64 qa = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0,
                                      c1 - c0, u_n);
          qa = qa + (prob->rho[ja] + reg) * pp[ka];
          pq[ka] = qa;
          pq_dot = pq_dot + pp[ka] * qa;
        }
      }
    } else
#endif
    {
      u64 i = 0ULL;
      while (i < n) {
        u_n[i] = 0.0;
        i = i + 1ULL;
      }
      a = 0ULL;
      while (a < m) {
        f64 pa = pp[a];
        if (pa != 0.0) {
          u64 ja = st->f_idx[a];
          u64 c0 = prob->col_ptr[ja];
          u64 c1 = prob->col_ptr[ja + 1ULL];
          bwen2_fast_axpy_csc(u_n, prob->row_idx + c0, prob->vals + c0,
                              pa, c1 - c0);
        }
        a = a + 1ULL;
      }
      a = 0ULL;
      while (a < m) {
        u64 ja = st->f_idx[a];
        u64 c0 = prob->col_ptr[ja];
        u64 c1 = prob->col_ptr[ja + 1ULL];
        f64 qa = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0,
                                    c1 - c0, u_n);
        qa = qa + (prob->rho[ja] + reg) * pp[a];
        pq[a] = qa;
        pq_dot = pq_dot + pp[a] * qa;
        a = a + 1ULL;
      }
    }
    if (!iv_is_finite(pq_dot) || !(pq_dot > 1e-30 * rz0)) { break; }
    f64 alpha_cg = rz / pq_dot;
    f64 rz_new = 0.0;
    f64 step_sq = 0.0;
    f64 ov_sq = 0.0;
    a = 0ULL;
    while (a < m) {
      f64 pa_x = px[a] + alpha_cg * pp[a];
      px[a] = pa_x;
      f64 bj = st->beta[st->f_idx[a]];
      f64 nx = bj + pa_x;
      step_sq = step_sq + pa_x * pa_x;
      if ((bj > 0.0 && nx < 0.0) || (bj < 0.0 && nx > 0.0)) {
        ov_sq = ov_sq + nx * nx;
      }
      f64 ra = pr[a] - alpha_cg * pq[a];
      pr[a] = ra;
      f64 za = ra * inv_d[a];
      pz[a] = za;
      rz_new = rz_new + ra * za;
      a = a + 1ULL;
    }
    if (!iv_is_finite(rz_new)) { break; }
    if (rz_new <= 1e-8 * rz0) { break; }
    if (cg >= 16u && ov_sq > 0.35 * step_sq) { break; }
    f64 beta_cg = rz_new / rz;
    a = 0ULL;
    while (a < m) {
      pp[a] = pz[a] + beta_cg * pp[a];
      a = a + 1ULL;
    }
    rz = rz_new;
    cg = cg + 1u;
  }
#if defined(_OPENMP) && !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
  if (omp_u != NULL) { free(omp_u); }
#endif
  return true;
}

/* Exact monotone safeguarded line search (orthant-first projection) */
BWEN_FN bool bwen2_polish_line_search(const Bwen2Prob *prob,
                                      Bwen2SolveState *st, u64 m) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *delta = st->pcg_buf;
  f64 *cand = st->pcg_buf + 2ULL * p;
  f64 *u_n = st->work_2n;

  u32 ls = 0u;
  while (ls < 5u) {
    f64 step = 1.0;
    if (ls == 1u) { step = 0.5; }
    else if (ls == 2u) { step = 0.25; }
    else if (ls == 3u) { step = 0.125; }
    bool orth = (ls < 4u);
    u64 i = 0ULL;
    while (i < n) {
      u_n[i] = 0.0;
      i = i + 1ULL;
    }
    f64 pen_diff = 0.0;
    bool ok_fin = true;
    u64 a = 0ULL;
    while (a < m) {
      u64 ja = st->f_idx[a];
      f64 ob = st->beta[ja];
      f64 cj = ob + step * delta[a];
      if (!iv_is_finite(cj)) {
        ok_fin = false;
        break;
      }
      if (orth) {
        if (ob > 0.0) {
          f64 lo_o = (prob->lo[ja] > 0.0) ? prob->lo[ja] : 0.0;
          cj = iv_clamp(cj, lo_o, prob->hi[ja]);
        } else {
          f64 hi_o = (prob->hi[ja] < 0.0) ? prob->hi[ja] : 0.0;
          cj = iv_clamp(cj, prob->lo[ja], hi_o);
        }
      } else {
        cj = iv_clamp(cj, prob->lo[ja], prob->hi[ja]);
      }
      cand[a] = cj;
      f64 diff = cj - ob;
      if (diff != 0.0) {
        u64 c0 = prob->col_ptr[ja];
        u64 c1 = prob->col_ptr[ja + 1ULL];
        bwen2_fast_axpy_csc(u_n, prob->row_idx + c0, prob->vals + c0,
                            diff, c1 - c0);
        pen_diff = pen_diff + (bwen2_coord_pen(prob, ja, cj) -
                               bwen2_coord_pen(prob, ja, ob));
      }
      a = a + 1ULL;
    }
    if (ok_fin) {
      f64 uu = bwen2_dense_dot(u_n, u_n, n);
      f64 ru = bwen2_dense_dot(st->r, u_n, n);
      f64 dp = 0.5 * uu - ru + pen_diff;
      if (iv_is_finite(dp) && dp < 0.0) {
        a = 0ULL;
        while (a < m) {
          st->beta[st->f_idx[a]] = cand[a];
          a = a + 1ULL;
        }
        bwen2_dense_axpy(st->r, u_n, -1.0, n);
        return true;
      }
    }
    ls = ls + 1u;
  }
  return false;
}

/* Active-face subspace polish: sparse Cholesky (m<=96) or Matrix-Free PCG */
BWEN_FN bool bwen2_active_face_polish(const Bwen2Prob *prob,
                                      Bwen2SolveState *st) {
  u64 wl = st->ws_len;
  u64 m = 0ULL;
  u64 k = 0ULL;
  while (k < wl) {
    u64 j = st->ws_list[k];
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 bj = st->beta[j];
      if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
        st->f_idx[m] = j;
        m = m + 1ULL;
      }
    }
    k = k + 1ULL;
  }
  if (m < 2ULL) { return false; }
  f64 avg_d = bwen2_build_face_rhs(prob, st, m);
  bool ok = (m <= st->chol_cap) ? bwen2_chol_polish_face(prob, st, m)
                                : bwen2_pcg_polish_face(prob, st, m, avg_d);
  if (!ok) { return false; }
  return bwen2_polish_line_search(prob, st, m);
}

static inline f64 bwen2_clamp_alpha(const Bwen2Prob *prob, u64 j,
                                      f64 v, f64 alpha) {
  if (prob->rho[j] == 0.0) {
    if (!iv_is_finite(prob->hi[j]) && v > prob->lam_pos[j]) {
      f64 aj = (prob->lam_pos[j] > 0.0) ? (prob->lam_pos[j] / v) : 0.0;
      if (aj < alpha) { alpha = aj; }
    }
    if (!iv_is_finite(prob->lo[j]) && -v > prob->lam_neg[j]) {
      f64 aj = (prob->lam_neg[j] > 0.0) ? (prob->lam_neg[j] / (-v)) : 0.0;
      if (aj < alpha) { alpha = aj; }
    }
  }
  return alpha;
}

/* Fused working-set gap check on ws_list for r (and optional theta_ext) */
BWEN_FN f64 bwen2_ws_fast_gap2(const Bwen2Prob *prob, Bwen2SolveState *st,
                               u32 has_ext, u32 pzc) {
  u64 n = prob->n;
  f64 yt_r = bwen2_dense_dot(prob->y, st->r, n);
  f64 rr = bwen2_dense_dot(st->r, st->r, n);
  f64 yt_e = (has_ext != 0u) ? bwen2_dense_dot(prob->y, st->theta_ext, n) : 0.0;
  f64 ee = (has_ext != 0u) ? bwen2_dense_dot(st->theta_ext, st->theta_ext, n) : 0.0;
  f64 ar = 1.0;
  f64 ae = 1.0;
  f64 *vj_r = st->pcg_buf;
  f64 *vj_e = st->pcg_buf + prob->p;
  u64 idx = 0ULL;
  while (idx < st->ws_len) {
    u64 j = st->ws_list[idx];
    u64 c0 = prob->col_ptr[j];
    u64 c1 = prob->col_ptr[j + 1ULL];
    f64 vr = 0.0;
    f64 ve = 0.0;
    if (has_ext != 0u) {
      bwen2_fast_dot2_csc(prob->row_idx + c0, prob->vals + c0, c1 - c0,
                          st->r, st->theta_ext, &st->pair_tmp);
      vr = st->pair_tmp.first;
      ve = st->pair_tmp.second;
      vj_e[idx] = ve;
    } else {
      vr = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0,
                              c1 - c0, st->r);
    }
    vj_r[idx] = vr;
    ar = bwen2_clamp_alpha(prob, j, vr, ar);
    if (has_ext != 0u) { ae = bwen2_clamp_alpha(prob, j, ve, ae); }
    idx = idx + 1ULL;
  }
  if (!(ar > 0.0)) { ar = 0.0; }
  else if (pzc != 0u && rr > 0.0) {
    f64 ao = yt_r / rr;
    if (ao < 0.0) { ar = 0.0; }
    else if (ao < ar) { ar = ao; }
  }
  f64 p_ws = 0.5 * rr;
  idx = 0ULL;
  while (idx < st->ws_len) {
    p_ws = p_ws + bwen2_coord_pen(prob, st->ws_list[idx], st->beta[st->ws_list[idx]]);
    idx = idx + 1ULL;
  }
  f64 d_best = ar * yt_r - 0.5 * ar * ar * rr;
  if (pzc == 0u) {
    f64 om = 0.0;
    idx = 0ULL;
    while (idx < st->ws_len) {
      f64 cj = bwen2_coord_conj_rn(prob, st->ws_list[idx], ar * vj_r[idx]);
      if (!iv_is_finite(cj)) { om = iv_pinf(); break; }
      om = om + cj;
      idx = idx + 1ULL;
    }
    d_best = d_best - om;
  }
  if (has_ext != 0u) {
    if (!(ae > 0.0)) { ae = 0.0; }
    else if (pzc != 0u && ee > 0.0) {
      f64 ao = yt_e / ee;
      if (ao < 0.0) { ae = 0.0; }
      else if (ao < ae) { ae = ao; }
    }
    f64 d_e = ae * yt_e - 0.5 * ae * ae * ee;
    if (pzc == 0u) {
      f64 om = 0.0;
      idx = 0ULL;
      while (idx < st->ws_len) {
        f64 cj = bwen2_coord_conj_rn(prob, st->ws_list[idx], ae * vj_e[idx]);
        if (!iv_is_finite(cj)) { om = iv_pinf(); break; }
        om = om + cj;
        idx = idx + 1ULL;
      }
      d_e = d_e - om;
    }
    if (iv_is_finite(d_e) && d_e > d_best) { d_best = d_e; }
  }
  f64 gap = p_ws - d_best;
  return (gap > 0.0) ? gap : 0.0;
}

/* Top-K working-set expansion + pruning of inactive zeroed coordinates */
BWEN_FN void bwen2_expand_ws(const Bwen2Prob *prob, Bwen2SolveState *st,
                             u64 outer) {
  u64 p = prob->p;
  f64 *viol = st->pcg_buf;
  f64 max_v = 0.0;
  u64 n_act = 0ULL;
  u64 n_cand = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (st->screen[j] != BWEN_SCREEN_ACTIVE) {
      st->ws_mark[j] = 0u;
      viol[j] = 0.0;
    } else {
      f64 bj = st->beta[j];
      f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
      if (bj != base) {
        st->ws_mark[j] = 1u;
        viol[j] = 0.0;
        n_act = n_act + 1ULL;
      } else if (st->ws_mark[j] == 0u) {
        f64 lj2 = st->col_norm2[j];
        f64 aj = lj2 + prob->rho[j];
        f64 cj = st->v_r[j] + lj2 * bj;
        f64 nb = bwen2_scalar_prox_step(cj, aj, prob->lam_pos[j],
                                        prob->lam_neg[j],
                                        prob->lo[j], prob->hi[j]);
        f64 vl = iv_abs(nb - bj) * c0_f64_sqrt(aj);
        viol[j] = vl;
        if (vl > 0.0) {
          n_cand = n_cand + 1ULL;
          if (vl > max_v) { max_v = vl; }
        }
      } else {
        viol[j] = 0.0;
      }
    }
    j = j + 1ULL;
  }

  /* Prune inactive non-violating coords on outer > 0 */
  if (outer > 0ULL && n_act > 0ULL) {
    j = 0ULL;
    while (j < p) {
      if (st->ws_mark[j] != 0u) {
        f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
        if (st->beta[j] == base) {
          f64 lj2 = st->col_norm2[j];
          f64 aj = lj2 + prob->rho[j];
          f64 cj = st->v_r[j] + lj2 * base;
          f64 nb = bwen2_scalar_prox_step(cj, aj, prob->lam_pos[j],
                                          prob->lam_neg[j],
                                          prob->lo[j], prob->hi[j]);
          if (nb == base) { st->ws_mark[j] = 0u; }
        }
      }
      j = j + 1ULL;
    }
  }

  u64 k_add = (n_act > 64ULL) ? (2ULL * n_act) : 128ULL;
  if (outer == 0ULL) {
    u64 init_k = prob->n / 4ULL;
    if (init_k < 128ULL) { init_k = 128ULL; }
    if (init_k > 512ULL) { init_k = 512ULL; }
    k_add = (init_k < p) ? init_k : p;
  }

  if (n_cand > 0ULL && max_v > 0.0) {
    f64 thr = 0.0;
    if (n_cand > k_add) {
      f64 lo_t = 0.0;
      f64 hi_t = max_v;
      u32 bi = 0u;
      while (bi < 12u) {
        f64 mid = 0.5 * (lo_t + hi_t);
        u64 cnt = 0ULL;
        j = 0ULL;
        while (j < p) {
          if (viol[j] >= mid) { cnt = cnt + 1ULL; }
          j = j + 1ULL;
        }
        if (cnt > k_add) { lo_t = mid; }
        else { hi_t = mid; }
        bi = bi + 1u;
      }
      thr = hi_t;
    }
    u64 added = 0ULL;
    j = 0ULL;
    while (j < p && added < k_add) {
      if (viol[j] > 0.0 && viol[j] >= thr) {
        st->ws_mark[j] = 1u;
        added = added + 1ULL;
      }
      j = j + 1ULL;
    }
    if (added == 0ULL) {
      j = 0ULL;
      while (j < p && added < k_add) {
        if (viol[j] >= 0.5 * max_v) {
          st->ws_mark[j] = 1u;
          added = added + 1ULL;
        }
        j = j + 1ULL;
      }
    }
  }

  u64 wl = 0ULL;
  j = 0ULL;
  while (j < p) {
    if (st->ws_mark[j] != 0u) {
      st->ws_list[wl] = j;
      wl = wl + 1ULL;
    }
    j = j + 1ULL;
  }
  st->ws_len = wl;
}

/* Compute Rump-safe dual scaling alpha over all p cols for cand_r */
BWEN_FN f64 bwen2_all_alpha_rn(const Bwen2Prob *prob, const Bwen2SolveState *st,
                               const f64 *cand_r, u32 pzc) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 cc = bwen2_dense_dot(cand_r, cand_r, n);
  f64 r_norm_hi = (cc > 0.0) ? (c0_f64_sqrt(cc) * (1.0 + 1e-13)) : 0.0;
  f64 alpha = 1.0;
  u64 j = 0ULL;
  while (j < p) {
    if (prob->rho[j] == 0.0 &&
        (!iv_is_finite(prob->hi[j]) || !iv_is_finite(prob->lo[j]))) {
      u64 c0 = prob->col_ptr[j];
      u64 c1 = prob->col_ptr[j + 1ULL];
      u64 m = c1 - c0;
      f64 vj = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0,
                                  m, cand_r);
      f64 err_j = (f64)(m + 4ULL) * iv_u() * 2.0 * st->col_norm_hi[j] *
                  r_norm_hi + 1e-300;
      if (!iv_is_finite(prob->hi[j]) && vj + err_j > prob->lam_pos[j]) {
        f64 denom = vj + err_j;
        f64 aj = (prob->lam_pos[j] > 0.0 && denom > 0.0)
                     ? f64_next_dn(prob->lam_pos[j] / denom)
                     : 0.0;
        if (aj < alpha) { alpha = aj; }
      }
      if (!iv_is_finite(prob->lo[j]) && -vj + err_j > prob->lam_neg[j]) {
        f64 denom = -vj + err_j;
        f64 aj = (prob->lam_neg[j] > 0.0 && denom > 0.0)
                     ? f64_next_dn(prob->lam_neg[j] / denom)
                     : 0.0;
        if (aj < alpha) { alpha = aj; }
      }
    }
    j = j + 1ULL;
  }
  if (!(alpha > 0.0)) { return 0.0; }
  if (pzc != 0u) {
    f64 yt = bwen2_dense_dot(prob->y, cand_r, n);
    if (cc > 0.0) {
      f64 ao = yt / cc;
      if (ao < 0.0) { alpha = 0.0; }
      else if (ao < alpha) { alpha = ao; }
    } else {
      alpha = 0.0;
    }
  }
  return alpha;
}

BWEN_FN f64 bwen2_eval_conj_rn(const Bwen2Prob *prob, const Bwen2SolveState *st,
                                 const f64 *v, f64 a) {
  f64 om = 0.0;
  u64 j = 0ULL;
  while (j < prob->p) {
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 cj = bwen2_coord_conj_rn(prob, j, a * v[j]);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      om = om + cj;
    }
    j = j + 1ULL;
  }
  return om;
}

/* Fast sparse working-set solver core (pure BWEN fast path + Tier-2 fallback) */
BWEN_FN bool bwen2_solve_core(const Bwen2Prob *prob, const Bwen2SolveCfg *cfg,
                              Bwen2SolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  if (!bwen2_validate_csc(prob)) {
    st->cert.err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  if (!bwen2_precompute_norms(prob, st)) {
    st->cert.err_code = BWEN_ERR_PRIMAL_NONFIN;
    return false;
  }

  bool pure_bwen = true;
  bool pure_zero_conj = true;
  u64 ng = bwen2_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    if (bwen2_grp_kind(prob, g) != BWEN_KIND_BWEN &&
        bwen2_grp_weight(prob, g) > 0.0) {
      pure_bwen = false;
      pure_zero_conj = false;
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
      f64 bj = st->beta[j];
      st->beta[j] = iv_is_finite(bj) ? iv_clamp(bj, prob->lo[j], prob->hi[j])
                                     : iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    }
    if (prob->rho[j] > 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0 ||
        (iv_is_finite(prob->lo[j]) && prob->lo[j] < 0.0) ||
        (iv_is_finite(prob->hi[j]) && prob->hi[j] > 0.0)) {
      pure_zero_conj = false;
    }
    j = j + 1ULL;
  }

  bwen2_refresh_residual(prob, st->beta, st->r);
  st->ws_len = 0ULL;
  st->iters = 0ULL;
  st->r_hist_len = 0u;

  /* Fast Tier-1 sparse working-set + Active-Face Polish + Dual Extrap */
  if (pure_bwen) {
    u32 pzc = pure_zero_conj ? 1u : 0u;
    u64 outer = 0ULL;
    while (outer < cfg->max_iters && st->iters < cfg->max_iters) {
      bwen2_push_r_hist(st, n);
      bool has_ext = (cfg->dual_extrap != 0u &&
                      bwen2_build_dual_extrap(st, n));

      /* Single sparse pass over unscreened columns */
      f64 alpha_r = 1.0;
      f64 alpha_ext = 1.0;
      f64 *v_ext = st->pcg_buf + p;
      bool any_screened = false;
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
            v_ext[j] = ve;
          } else {
            vj = bwen2_fast_dot_csc(prob->row_idx + c0, prob->vals + c0, m,
                                    st->r);
          }
          st->v_r[j] = vj;
          alpha_r = bwen2_clamp_alpha(prob, j, vj, alpha_r);
          if (has_ext) { alpha_ext = bwen2_clamp_alpha(prob, j, ve, alpha_ext); }
        } else {
          any_screened = true;
          v_ext[j] = 0.0;
        }
        j = j + 1ULL;
      }

      /* Evaluate dual lower bound for r and theta_ext */
      f64 yt_r = bwen2_dense_dot(prob->y, st->r, n);
      f64 rr = bwen2_dense_dot(st->r, st->r, n);
      f64 a_r = alpha_r;
      if (pure_zero_conj && rr > 0.0) {
        f64 a_opt = yt_r / rr;
        if (a_opt < 0.0) { a_r = 0.0; }
        else if (a_opt < a_r) { a_r = a_opt; }
      }
      f64 d_r = a_r * yt_r - 0.5 * a_r * a_r * rr;
      if (!pure_zero_conj) { d_r = d_r - bwen2_eval_conj_rn(prob, st, st->v_r, a_r); }

      bool use_ext = false;
      f64 d_best = d_r;
      f64 a_best = a_r;
      const f64 *v_best = st->v_r;
      if (has_ext) {
        f64 yt_e = bwen2_dense_dot(prob->y, st->theta_ext, n);
        f64 ee = bwen2_dense_dot(st->theta_ext, st->theta_ext, n);
        f64 a_e = alpha_ext;
        if (pure_zero_conj && ee > 0.0) {
          f64 a_opt = yt_e / ee;
          if (a_opt < 0.0) { a_e = 0.0; }
          else if (a_opt < a_e) { a_e = a_opt; }
        }
        f64 d_e = a_e * yt_e - 0.5 * a_e * a_e * ee;
        if (!pure_zero_conj) { d_e = d_e - bwen2_eval_conj_rn(prob, st, v_ext, a_e); }
        if (iv_is_finite(d_e) && d_e > d_r) {
          use_ext = true;
          d_best = d_e;
          a_best = a_e;
          v_best = v_ext;
        }
      }

      f64 p_cur = bwen2_fast_primal_obj(prob, st->beta, st->r);
      f64 raw_gap = p_cur - d_best;
      /* R2 P1-3: if dual exceeds primal beyond rounding noise while screened,
       * unscreen all columns so full dual feasibility is restored. */
      if (any_screened && iv_is_finite(raw_gap) &&
          raw_gap < -1e-11 * iv_max(1.0, iv_abs(p_cur))) {
        j = 0ULL;
        while (j < p) {
          st->screen[j] = BWEN_SCREEN_ACTIVE;
          j = j + 1ULL;
        }
        any_screened = false;
        raw_gap = p_cur - d_r;
        use_ext = false;
        d_best = d_r;
        a_best = a_r;
        v_best = st->v_r;
      }
      f64 gap_est = (raw_gap > 0.0) ? raw_gap : 0.0;

      /* Direct single-pass certification when gap_est <= 2x tol */
      if (gap_est <= 2.0 * cfg->tol) {
        bwen2_refresh_residual(prob, st->beta, st->r);
        if (use_ext) {
          f64 a_e_safe = bwen2_all_alpha_rn(prob, st, st->theta_ext, pzc);
          bool worth_it = true;
          if (pure_zero_conj) {
            f64 yte = bwen2_dense_dot(prob->y, st->theta_ext, n);
            f64 eee = bwen2_dense_dot(st->theta_ext, st->theta_ext, n);
            f64 de_all = a_e_safe * yte - 0.5 * a_e_safe * a_e_safe * eee;
            if (p_cur - de_all > 1.05 * cfg->tol) { worth_it = false; }
          }
          if (worth_it) {
            u64 i = 0ULL;
            while (i < n) {
              st->theta[i] = a_e_safe * st->theta_ext[i];
              i = i + 1ULL;
            }
            if (bwen2_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                           st->work_2n, &st->cert)) {
              return true;
            }
          }
        }
        {
          f64 a_r_safe = any_screened ? bwen2_all_alpha_rn(prob, st, st->r, pzc)
                                      : (a_r * (1.0 - 1e-13));
          u64 i = 0ULL;
          while (i < n) {
            st->theta[i] = a_r_safe * st->r[i];
            i = i + 1ULL;
          }
          if (bwen2_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                         st->work_2n, &st->cert)) {
            return true;
          }
        }
        if (bwen2_rescale_dual_for_beta(prob, st->beta, st->r, st->theta,
                                        &st->cert) &&
            bwen2_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                       st->work_2n, &st->cert)) {
          return true;
        }
        if (st->cert.gap_hi > 10.0 * cfg->tol) {
          j = 0ULL;
          while (j < p) {
            st->screen[j] = BWEN_SCREEN_ACTIVE;
            j = j + 1ULL;
          }
        }
      }

      /* #12A + R2 P1-2/P1-3: Consistent extrapolated dual Gap-Safe CSC
       * screening (LASSO + Elastic-Net rho > 0 + one-sided box guards).
       * When any_screened is true, a_e was not clamped on screened cols, so
       * screen conservatively with (a_r, v_r, p_cur - d_r) instead of theta_ext. */
      if (cfg->enable_screen != 0u) {
        bool scr_ext = use_ext && !any_screened;
        f64 scr_a = scr_ext ? a_best : a_r;
        const f64 *scr_v = scr_ext ? v_best : st->v_r;
        f64 scr_gap = scr_ext ? gap_est : (p_cur - d_r);
        if (iv_is_finite(scr_gap) && scr_gap > 0.0 && scr_a > 0.0) {
          f64 pad = 1e-12 * iv_max(1.0, iv_abs(p_cur));
          f64 rad_s = c0_f64_sqrt(2.0 * (scr_gap + pad)) * 1.002 + 1e-12;
          j = 0ULL;
          while (j < p) {
            if (st->screen[j] == BWEN_SCREEN_ACTIVE &&
                prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j]) {
              f64 vj_d = scr_a * scr_v[j];
              f64 delta = st->col_norm_hi[j] * rad_s;
              if ((vj_d + delta < prob->lam_pos[j] || prob->hi[j] <= 0.0) &&
                  (vj_d - delta > -prob->lam_neg[j] || prob->lo[j] >= 0.0)) {
                st->screen[j] = BWEN_SCREEN_ZERO;
                if (st->beta[j] != 0.0) {
                  u64 c0 = prob->col_ptr[j];
                  u64 m = prob->col_ptr[j + 1ULL] - c0;
                  bwen2_fast_axpy_csc(st->r, prob->row_idx + c0,
                                      prob->vals + c0, st->beta[j], m);
                  st->beta[j] = 0.0;
                }
              }
            }
            j = j + 1ULL;
          }
        }
      }

      /* Top-K working-set expansion + pruning */
      bwen2_expand_ws(prob, st, outer);

      /* Inner sparse CCD + Active-Face Polish + Dual Extrap */
      if (st->ws_len == 0ULL) {
        bwen2_monotone_sweep(prob, st);
        st->iters = st->iters + 1ULL;
      } else {
        f64 ws_frac = 0.30;
        u32 inner_cap = 48u;
        if (gap_est < 1e-3) { ws_frac = 0.02; inner_cap = 96u; }
        else if (gap_est < 2e-2) { ws_frac = 0.10; inner_cap = 64u; }
        else if (outer >= 2ULL && st->ws_len <= st->chol_cap) {
          ws_frac = 0.02;
          inner_cap = 80u;
        }
        f64 target_ws_gap = ws_frac * gap_est;
        if (target_ws_gap < 0.1 * cfg->tol) { target_ws_gap = 0.1 * cfg->tol; }
        st->pad0 = (gap_est > 1e-2) ? 24u : ((gap_est > 1e-4) ? 64u : 96u);
        u64 prev_face = 0ULL;
        u32 face_stable = 0u;
        u32 polish_next = 7u;
        u32 inner = 0u;
        while (inner < inner_cap && st->iters < cfg->max_iters) {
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

          if ((inner & 3u) == 3u) {
            u64 fh = bwen2_face_hash_and_count(prob, st);
            u64 fcnt = fh >> 48ULL;
            if (fcnt > 0ULL && fh == prev_face) {
              face_stable = face_stable + 1u;
            } else {
              prev_face = fh;
              face_stable = 0u;
            }
            bool small_face = (fcnt <= st->chol_cap);
            u32 pol_min = small_face ? 7u : 15u;
            bool did_pol = false;
            if (fcnt >= 2ULL && inner >= polish_next && inner >= pol_min &&
                (face_stable >= 1u || inner >= 15u)) {
              if (bwen2_active_face_polish(prob, st)) {
                did_pol = true;
                polish_next = inner + (small_face ? 12u : 32u);
                face_stable = 0u;
              } else {
                polish_next = inner + (small_face ? 16u : 32u);
              }
            }
            if ((inner & 7u) == 7u || did_pol || inner == 3u) {
              u32 got_ext = 0u;
              if (cfg->dual_extrap != 0u && inner >= 31u) {
                bwen2_push_r_hist(st, n);
                if (bwen2_build_dual_extrap(st, n)) { got_ext = 1u; }
              }
              f64 wgap = bwen2_ws_fast_gap2(prob, st, got_ext, pzc);
              if (wgap <= target_ws_gap) { break; }
            }
          }
          inner = inner + 1u;
        }
      }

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
        if (bwen2_rescale_dual_for_beta(prob, st->beta, st->r, st->theta,
                                        &st->cert) &&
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

/* Canonical 6-arg sparse BWN2 solve + certify entrypoint */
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
  if (alen > 0ULL &&
      (aux_buf == NULL || (((u64)aux_buf | alen) & 7ULL) != 0ULL)) {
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

  st->ws_len = 0ULL;
  st->iters = 0ULL;
  st->r_hist_len = 0u;
  st->pad0 = 0u;
  st->pair_tmp.first = 0.0;
  st->pair_tmp.second = 0.0;
  st->cert.D_lo = iv_ninf();
  st->cert.P_hi = iv_pinf();
  st->cert.gap_hi = iv_pinf();
  st->cert.rad_hi = iv_pinf();
  st->cert.tmp_lo = 0.0;
  st->cert.tmp_hi = 0.0;
  st->cert.certified = 0ULL;
  st->cert.screened_count = 0ULL;
  st->cert.err_code = BWEN_ERR_BAD_PROB;
  if (!bwen2_parse_prob_bytes(prob_buf, plen, prob)) { return 0ULL; }

  u64 ccap = bwen2_chol_max_m(n, p);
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
  st->pcg_buf = (f64 *)(work + off);
  off = off + 5ULL * p * 8ULL;
  st->chol_buf = (f64 *)(work + off);
  off = off + (ccap * ccap + 3ULL * ccap) * 8ULL;
  st->ws_list = (u64 *)(work + off);
  off = off + p * 8ULL;
  st->f_idx = (u64 *)(work + off);
  off = off + p * 8ULL;
  st->ws_mark = work + off;
  st->chol_cap = ccap;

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
    if ((fm & 0x400ULL) != 0ULL && iv_is_finite(cfg->tol) && cfg->tol > 0.0) {
      f64 hy = 0.5 * bwen2_dense_dot(prob->y, prob->y, n);
      if (iv_is_finite(hy) && hy > 1.0) { cfg->tol = cfg->tol * hy; }
    }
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
