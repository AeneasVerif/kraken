#ifndef LEANQBE_NUMOPT_BWEN_CSC_CHECKER_H
#define LEANQBE_NUMOPT_BWEN_CSC_CHECKER_H

/*
 * bwen_csc_checker.h - Self-contained C0 verified a posteriori Fenchel-duality
 * checker for BWN2 Compressed Sparse Column (CSC) problems (Tier 1 + Tier 2).
 * C0 rules: <= 6 args/fn, 0 recursion, 0 malloc, 0 &local, 0 local arrays,
 * braced if/while, <= 100 cols.
 */

#include "iv64.h"

#define BWEN_CSC_WIRE_MAGIC      0x324E5742ULL /* "BWN2" little-endian */
#define BWEN_CSC_WIRE_VERSION    2ULL
#define BWEN_CSC_WIRE_HDR_BYTES  64ULL
#define BWEN_CSC_OUT_HDR_BYTES   64ULL
#define BWEN_CSC_MAX_DIM         1048576ULL

#define BWEN_CSC_KIND_BWEN       0u
#define BWEN_CSC_KIND_ELITIST    1u
#define BWEN_CSC_KIND_GROUP_SGL  2u

#define BWEN_CSC_OK                  0ULL
#define BWEN_CSC_ERR_BAD_PROB        1ULL
#define BWEN_CSC_ERR_PRIMAL_INFEAS   2ULL
#define BWEN_CSC_ERR_PRIMAL_NONFIN   3ULL
#define BWEN_CSC_ERR_DUAL_INFEAS     4ULL
#define BWEN_CSC_ERR_DUAL_NONFIN     5ULL
#define BWEN_CSC_ERR_GAP_ABOVE_TOL   6ULL
#define BWEN_CSC_ERR_BAD_BUF         7ULL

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
} BwenCscProb;

/* Byte-for-byte identical layout to BwenCertOut (9 x 8 = 72 bytes) */
typedef struct {
  f64 D_lo;
  f64 P_hi;
  f64 gap_hi;
  f64 rad_hi;
  f64 tmp_lo;
  f64 tmp_hi;
  u64 certified;
  u64 screened_count;
  u64 err_code;
} BwenCscCertOut;

/* Alignment-safe, strict-aliasing-safe byte accessors */
static inline u64 bwen_csc_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)(p + off);
  return q[0ULL];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void bwen_csc_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline f64 bwen_csc_rd_f64(const u8 *p, u64 off) {
  return c0_bits_to_f64(bwen_csc_rd_u64(p, off));
}

static inline void bwen_csc_wr_f64(u8 *p, u64 off, f64 v) {
  bwen_csc_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 bwen_csc_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

static inline u64 bwen_csc_eff_n_groups(const BwenCscProb *prob) {
  return (prob->n_groups == 0ULL) ? 1ULL : prob->n_groups;
}

static inline u64 bwen_csc_grp_start(const BwenCscProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0ULL; }
  return (u64)prob->group_ptr[g];
}

static inline u64 bwen_csc_grp_end(const BwenCscProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return prob->p; }
  return (u64)prob->group_ptr[g + 1ULL];
}

static inline u32 bwen_csc_grp_kind(const BwenCscProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return BWEN_CSC_KIND_BWEN; }
  return prob->group_kind[g];
}

static inline f64 bwen_csc_grp_weight(const BwenCscProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0.0; }
  return prob->group_w[g];
}

/* 1. Compute exact BWN2 wire payload byte length (0 on invalid/overflowing dims) */
BWEN_FN u64 bwen_csc_prob_bytes_size(u64 n, u64 p, u64 n_groups, u64 nnz) {
  if (n == 0ULL || p == 0ULL || n > BWEN_CSC_MAX_DIM || p > BWEN_CSC_MAX_DIM) {
    return 0ULL;
  }
  if (n_groups > p) { return 0ULL; }
  u64 np = n * p;
  if (np / n != p) { return 0ULL; }
  if (nnz > np) { return 0ULL; }
  u64 total = BWEN_CSC_WIRE_HDR_BYTES;
  total = total + (p + 1ULL) * 8ULL;
  total = total + bwen_csc_align8(nnz * 4ULL);
  total = total + nnz * 8ULL;
  total = total + n * 8ULL;
  total = total + p * 40ULL; /* lam_pos, lam_neg, rho, lo, hi */
  if (n_groups > 0ULL) {
    u64 ptr_bytes = bwen_csc_align8((n_groups + 1ULL) * 4ULL);
    u64 kind_bytes = bwen_csc_align8(n_groups * 4ULL);
    u64 w_bytes = n_groups * 8ULL;
    total = total + ptr_bytes + kind_bytes + w_bytes;
  }
  return total;
}

/* 2. Validate CSC structure (col_ptr, strictly increasing row_idx < n, finite vals)
 * plus problem vectors, bounds, and group partition. */
BWEN_FN bool bwen_csc_validate_prob(const BwenCscProb *prob) {
  if (prob == NULL) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 nnz = prob->nnz;
  if (n == 0ULL || p == 0ULL || n > BWEN_CSC_MAX_DIM || p > BWEN_CSC_MAX_DIM) {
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
      if (kd > BWEN_CSC_KIND_GROUP_SGL) { return false; }
      f64 gw = prob->group_w[g];
      if (!iv_is_finite(gw) || !(gw >= 0.0)) { return false; }
      g = g + 1ULL;
    }
    if ((u64)prob->group_ptr[prob->n_groups] != p) { return false; }
  }
  return true;
}

/* 3. Rigorous upper bound on 1D half-line Fenchel conjugate (verbatim bwen_half_conj_hi) */
BWEN_FN f64 bwen_csc_half_conj_hi(f64 bar_c, f64 rho_j, f64 a, f64 b) {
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

/* 4. Rigorous upper bound on per-coordinate BWEN conjugate omega_j^*(v_j) */
BWEN_FN f64 bwen_csc_coord_conj_hi(const BwenCscProb *prob, u64 j,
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
    psi_pos = bwen_csc_half_conj_hi(bar_cp, rj, a_pos, hj);
    if (!iv_is_finite(psi_pos)) { return iv_pinf(); }
  }
  if (has_neg) {
    f64 a_neg = (hj < 0.0) ? -hj : 0.0;
    f64 b_neg = -lj;
    f64 bar_cn = f64_sub_hi(-v_lo, ln);
    psi_neg = bwen_csc_half_conj_hi(bar_cn, rj, a_neg, b_neg);
    if (!iv_is_finite(psi_neg)) { return iv_pinf(); }
  }
  if (has_pos && has_neg) {
    return iv_max(psi_pos, psi_neg);
  }
  return has_pos ? psi_pos : psi_neg;
}

/* 5. Check whether group g has zero ridge and unbounded box (pure group form) */
BWEN_FN bool bwen_csc_group_is_pure(const BwenCscProb *prob, u64 g0, u64 g1) {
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

/* 6. Certified sparse CSC column dot (tight per-column Rump abs-sum, 0 div/sqrt) */
BWEN_FN bool bwen_csc_dot_col(const BwenCscProb *prob, u64 j,
                              const f64 *v, f64 u_over_den_hi,
                              BwenCscCertOut *out) {
  u64 c0 = prob->col_ptr[j];
  u64 c1 = prob->col_ptr[j + 1ULL];
  u64 m = c1 - c0;
  if (m == 0ULL) {
    out->tmp_lo = 0.0;
    out->tmp_hi = 0.0;
    return true;
  }
  const u32 *ridx = prob->row_idx + c0;
  const f64 *vals = prob->vals + c0;
  f64 s = 0.0;
  f64 abs_s = 0.0;
  u64 k = 0ULL;
  while (k < m) {
    u64 rk = (u64)ridx[k];
    f64 pk = vals[k] * v[rk];
    s = s + pk;
    abs_s = abs_s + iv_abs(pk);
    k = k + 1ULL;
  }
  if (!iv_is_finite(s) || !iv_is_finite(abs_s)) {
    out->tmp_lo = iv_ninf();
    out->tmp_hi = iv_pinf();
    return false;
  }
  if (abs_s == 0.0) {
    bool exact_zero = true;
    u64 t = 0ULL;
    while (t < m) {
      u64 rt = (u64)ridx[t];
      if (vals[t] != 0.0 && v[rt] != 0.0) {
        exact_zero = false;
        break;
      }
      t = t + 1ULL;
    }
    if (exact_zero) {
      out->tmp_lo = 0.0;
      out->tmp_hi = 0.0;
      return true;
    }
  }
  f64 coeff_hi = f64_mul_hi((f64)(m + 1ULL), u_over_den_hi);
  f64 m_eta_hi = f64_mul_hi((f64)m, iv_eta());
  f64 err_hi = f64_add_hi(f64_mul_hi(coeff_hi, abs_s), m_eta_hi);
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

/* 7. Certified primal box feasibility & P_hi >= P(beta) (sparse scatter + SIMD norm) */
BWEN_FN bool bwen_csc_primal_upper(const BwenCscProb *prob, const f64 *beta,
                                   f64 *work_2n, BwenCscCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *r_hat = work_2n;
  f64 *abs_hat = work_2n + n;

  u64 j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (!iv_is_finite(bj) || !(prob->lo[j] <= bj && bj <= prob->hi[j])) {
      out->err_code = BWEN_CSC_ERR_PRIMAL_INFEAS;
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
        u64 row = (u64)prob->row_idx[k];
        f64 pk = prob->vals[k] * bj;
        r_hat[row] = r_hat[row] - pk;
        abs_hat[row] = abs_hat[row] + iv_abs(pk);
        k = k + 1ULL;
      }
    }
    j = j + 1ULL;
  }

  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 n_denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(n_denom_lo) || !(n_denom_lo > 0.0)) {
    out->err_code = BWEN_CSC_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  f64 n_coeff_hi = f64_div_hi(nu_hi, n_denom_lo);
  f64 eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), n_denom_lo);
  f64 one_m_c_lo = f64_sub_lo(1.0, n_coeff_hi);
  if (!iv_is_finite(one_m_c_lo) || !(one_m_c_lo > 0.0)) {
    out->err_code = BWEN_CSC_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  f64 inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
  if (!iv_is_finite(inv_1mc_hi) || !iv_is_finite(eta_n)) {
    out->err_code = BWEN_CSC_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }

  if (!iv_dot_and_norm_f64(r_hat, abs_hat, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_CSC_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  f64 r2_raw = out->tmp_hi;
  f64 r2_hi = 0.0;
  if (nnz_beta == 0ULL) {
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
    f64 kf = (f64)(nnz_beta + 1ULL);
    f64 ku_hi = f64_mul_hi(kf, iv_u());
    f64 two_ku_hi = f64_mul_hi(2.0, ku_hi);
    f64 denom_lo = f64_sub_lo(1.0, two_ku_hi);
    if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
      out->err_code = BWEN_CSC_ERR_PRIMAL_NONFIN;
      out->P_hi = iv_pinf();
      return false;
    }
    f64 coeff_hi = f64_div_hi(ku_hi, denom_lo);
    f64 eta_term_hi = f64_mul_hi((f64)nnz_beta, iv_eta());
    if (!iv_dot_and_norm_f64(abs_hat, abs_hat, n, &out->tmp_lo, &out->tmp_hi)) {
      out->err_code = BWEN_CSC_ERR_PRIMAL_NONFIN;
      out->P_hi = iv_pinf();
      return false;
    }
    f64 a2_hi = f64_mul_hi(inv_1mc_hi, f64_add_hi(out->tmp_hi, eta_n));
    f64 r_norm_hi = f64_sqrt_hi(r2_base);
    f64 a_norm_hi = f64_sqrt_hi(a2_hi);
    f64 sqrt_n_hi = f64_sqrt_hi(nf);
    f64 err_norm_hi = f64_add_hi(f64_mul_hi(coeff_hi, a_norm_hi),
                                 f64_mul_hi(sqrt_n_hi, eta_term_hi));
    f64 cross_hi = f64_mul_hi(2.0, f64_mul_hi(r_norm_hi, err_norm_hi));
    f64 err2_hi = f64_mul_hi(err_norm_hi, err_norm_hi);
    r2_hi = f64_add_hi(r2_base, f64_add_hi(cross_hi, err2_hi));
  }
  f64 fit_hi = f64_mul_hi(0.5, r2_hi);

  f64 reg_hi = 0.0;
  u64 ng = bwen_csc_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_csc_grp_start(prob, g);
    u64 g1 = bwen_csc_grp_end(prob, g);
    u32 kd = bwen_csc_grp_kind(prob, g);
    f64 gw = bwen_csc_grp_weight(prob, g);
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
      if (kd == BWEN_CSC_KIND_ELITIST && gw > 0.0) {
        l1_hi = f64_add_hi(l1_hi, iv_abs(bj));
      } else if (kd == BWEN_CSC_KIND_GROUP_SGL && gw > 0.0) {
        l2sq_hi = f64_add_hi(l2sq_hi, f64_mul_hi(bj, bj));
      }
      j = j + 1ULL;
    }

    if (kd == BWEN_CSC_KIND_ELITIST && gw > 0.0) {
      f64 l1_sq = f64_mul_hi(l1_hi, l1_hi);
      reg_hi = f64_add_hi(reg_hi, f64_mul_hi(0.5, f64_mul_hi(gw, l1_sq)));
    } else if (kd == BWEN_CSC_KIND_GROUP_SGL && gw > 0.0) {
      reg_hi = f64_add_hi(reg_hi, f64_mul_hi(gw, f64_sqrt_hi(l2sq_hi)));
    }
    g = g + 1ULL;
  }

  f64 P_hi = f64_add_hi(fit_hi, reg_hi);
  if (!iv_is_finite(P_hi)) {
    out->err_code = BWEN_CSC_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  out->P_hi = P_hi;
  return true;
}

/* 8. Certified block conjugate upper bound Omega_g^*(X_g^T theta) */
BWEN_FN f64 bwen_csc_group_conj_hi(const BwenCscProb *prob, u64 g,
                                   const f64 *beta, const f64 *theta,
                                   BwenCscCertOut *out) {
  u64 n = prob->n;
  u64 g0 = bwen_csc_grp_start(prob, g);
  u64 g1 = bwen_csc_grp_end(prob, g);
  u32 kd = bwen_csc_grp_kind(prob, g);
  f64 gw = bwen_csc_grp_weight(prob, g);

  f64 kf = (f64)(n + 1ULL);
  f64 ku_hi = f64_mul_hi(kf, iv_u());
  f64 two_ku_hi = f64_mul_hi(2.0, ku_hi);
  f64 denom_lo = f64_sub_lo(1.0, two_ku_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    return iv_pinf();
  }
  f64 u_over_den_hi = f64_div_hi(iv_u(), denom_lo);
  if (!iv_is_finite(u_over_den_hi)) {
    return iv_pinf();
  }

  if (kd == BWEN_CSC_KIND_BWEN || gw == 0.0) {
    f64 sum_hi = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) {
        return iv_pinf();
      }
      f64 cj = bwen_csc_coord_conj_hi(prob, j, out->tmp_lo, out->tmp_hi);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      sum_hi = f64_add_hi(sum_hi, cj);
      j = j + 1ULL;
    }
    return sum_hi;
  }

  bool is_pure = bwen_csc_group_is_pure(prob, g0, g1);

  if (kd == BWEN_CSC_KIND_ELITIST) {
    if (is_pure || beta == NULL) {
      f64 m_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) {
          return iv_pinf();
        }
        f64 sp = f64_sub_hi(out->tmp_hi, prob->lam_pos[j]);
        f64 sn = f64_sub_hi(-out->tmp_lo, prob->lam_neg[j]);
        if (!iv_is_finite(sp) || !iv_is_finite(sn)) { return iv_pinf(); }
        f64 sj = iv_max(0.0, iv_max(sp, sn));
        m_hi = iv_max(m_hi, sj);
        j = j + 1ULL;
      }
      f64 two_gw_lo = f64_mul_lo(2.0, gw);
      if (!iv_is_finite(two_gw_lo) || !(two_gw_lo > 0.0)) { return iv_pinf(); }
      return f64_div_hi(f64_mul_hi(m_hi, m_hi), two_gw_lo);
    }
    f64 sg = 0.0;
    u64 j = g0;
    while (j < g1) {
      sg = sg + iv_abs(beta[j]);
      j = j + 1ULL;
    }
    f64 cap = gw * sg;
    if (!iv_is_finite(cap)) { return iv_pinf(); }
    f64 u_max = 0.0;
    f64 h2_hi = 0.0;
    j = g0;
    while (j < g1) {
      if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) {
        return iv_pinf();
      }
      f64 v_lo = out->tmp_lo;
      f64 v_hi = out->tmp_hi;
      f64 uj = 0.0;
      if (beta[j] > 0.0) {
        uj = cap;
      } else if (beta[j] < 0.0) {
        uj = -cap;
      } else {
        f64 vmid = 0.5 * (v_lo + v_hi);
        uj = iv_clamp(vmid, -cap, cap);
      }
      u_max = iv_max(u_max, iv_abs(uj));
      f64 w_lo = f64_sub_lo(v_lo, uj);
      f64 w_hi = f64_sub_hi(v_hi, uj);
      f64 cj = bwen_csc_coord_conj_hi(prob, j, w_lo, w_hi);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      h2_hi = f64_add_hi(h2_hi, cj);
      j = j + 1ULL;
    }
    f64 two_gw_lo = f64_mul_lo(2.0, gw);
    if (!iv_is_finite(two_gw_lo) || !(two_gw_lo > 0.0)) { return iv_pinf(); }
    f64 h1_hi = f64_div_hi(f64_mul_hi(u_max, u_max), two_gw_lo);
    return f64_add_hi(h1_hi, h2_hi);
  }

  /* kd == BWEN_CSC_KIND_GROUP_SGL */
  if (is_pure || beta == NULL) {
    f64 sq_hi = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) {
        return iv_pinf();
      }
      f64 sp = f64_sub_hi(out->tmp_hi, prob->lam_pos[j]);
      f64 sn = f64_sub_hi(-out->tmp_lo, prob->lam_neg[j]);
      if (!iv_is_finite(sp) || !iv_is_finite(sn)) { return iv_pinf(); }
      f64 sj = iv_max(0.0, iv_max(sp, sn));
      sq_hi = f64_add_hi(sq_hi, f64_mul_hi(sj, sj));
      j = j + 1ULL;
    }
    f64 norm_hi = f64_sqrt_hi(sq_hi);
    if (!iv_is_finite(norm_hi) || !(norm_hi <= gw)) {
      return iv_pinf();
    }
    return 0.0;
  }

  /* General Group/SGL via infimal convolution with certified ||u_g||_2 <= gw */
  f64 bnorm2 = 0.0;
  u64 j = g0;
  while (j < g1) {
    bnorm2 = bnorm2 + beta[j] * beta[j];
    j = j + 1ULL;
  }
  f64 scale = 0.0;
  bool use_beta_dir = (bnorm2 > 0.0);
  if (use_beta_dir) {
    f64 bnorm = c0_f64_sqrt(bnorm2);
    scale = (bnorm > 0.0) ? (gw / bnorm) : 0.0;
    u32 tries = 0u;
    while (tries < 6u) {
      f64 usq_hi = 0.0;
      j = g0;
      while (j < g1) {
        f64 uj = scale * beta[j];
        usq_hi = f64_add_hi(usq_hi, f64_mul_hi(uj, uj));
        j = j + 1ULL;
      }
      f64 unorm_hi = f64_sqrt_hi(usq_hi);
      if (iv_is_finite(unorm_hi) && unorm_hi <= gw) {
        break;
      }
      if (!iv_is_finite(unorm_hi) || !(unorm_hi > 0.0)) {
        scale = 0.0;
        break;
      }
      scale = f64_next_dn(f64_mul_lo(scale, f64_div_lo(gw, unorm_hi)));
      tries = tries + 1u;
    }
    f64 usq_chk = 0.0;
    j = g0;
    while (j < g1) {
      f64 uj = scale * beta[j];
      usq_chk = f64_add_hi(usq_chk, f64_mul_hi(uj, uj));
      j = j + 1ULL;
    }
    f64 unorm_chk = f64_sqrt_hi(usq_chk);
    if (!iv_is_finite(unorm_chk) || !(unorm_chk <= gw)) {
      scale = 0.0;
    }
  } else {
    f64 sm_sq = 0.0;
    j = g0;
    while (j < g1) {
      if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) {
        return iv_pinf();
      }
      f64 vm = 0.5 * (out->tmp_lo + out->tmp_hi);
      f64 sm = 0.0;
      if (vm > prob->lam_pos[j]) { sm = vm - prob->lam_pos[j]; }
      else if (vm < -prob->lam_neg[j]) { sm = vm + prob->lam_neg[j]; }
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
        if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) {
          return iv_pinf();
        }
        f64 vm = 0.5 * (out->tmp_lo + out->tmp_hi);
        f64 sm = 0.0;
        if (vm > prob->lam_pos[j]) { sm = vm - prob->lam_pos[j]; }
        else if (vm < -prob->lam_neg[j]) { sm = vm + prob->lam_neg[j]; }
        f64 uj = scale * sm;
        usq_chk = f64_add_hi(usq_chk, f64_mul_hi(uj, uj));
        f64 w_lo = f64_sub_lo(out->tmp_lo, uj);
        f64 w_hi = f64_sub_hi(out->tmp_hi, uj);
        f64 cj = bwen_csc_coord_conj_hi(prob, j, w_lo, w_hi);
        h2_try = f64_add_hi(h2_try, cj);
        j = j + 1ULL;
      }
      f64 unorm_chk = f64_sqrt_hi(usq_chk);
      if (iv_is_finite(unorm_chk) && unorm_chk <= gw) {
        return iv_is_finite(h2_try) ? h2_try : iv_pinf();
      }
      scale = 0.0;
    }
  }

  f64 h2_hi = 0.0;
  j = g0;
  while (j < g1) {
    if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) {
      return iv_pinf();
    }
    f64 uj = 0.0;
    if (use_beta_dir) {
      uj = scale * beta[j];
    }
    f64 w_lo = f64_sub_lo(out->tmp_lo, uj);
    f64 w_hi = f64_sub_hi(out->tmp_hi, uj);
    f64 cj = bwen_csc_coord_conj_hi(prob, j, w_lo, w_hi);
    if (!iv_is_finite(cj)) { return iv_pinf(); }
    h2_hi = f64_add_hi(h2_hi, cj);
    j = j + 1ULL;
  }
  return h2_hi;
}

/* 9. Verify strict dual feasibility of theta and compute certified lower bound D_lo <= D(theta) */
BWEN_FN bool bwen_csc_dual_lower(const BwenCscProb *prob, const f64 *beta,
                                 const f64 *theta, BwenCscCertOut *out) {
  u64 n = prob->n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) {
      out->err_code = BWEN_CSC_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    i = i + 1ULL;
  }

  if (!iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_CSC_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 yt_lo = out->tmp_lo;

  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_CSC_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 tt_hi = out->tmp_hi;
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo)) {
    out->err_code = BWEN_CSC_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 omega_star_hi = 0.0;
  u64 ng = bwen_csc_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    f64 og_hi = bwen_csc_group_conj_hi(prob, g, beta, theta, out);
    if (!iv_is_finite(og_hi)) {
      out->err_code = BWEN_CSC_ERR_DUAL_INFEAS;
      out->D_lo = iv_ninf();
      return false;
    }
    omega_star_hi = f64_add_hi(omega_star_hi, og_hi);
    if (!iv_is_finite(omega_star_hi)) {
      out->err_code = BWEN_CSC_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    g = g + 1ULL;
  }

  f64 D_lo = f64_sub_lo(dual_fit_lo, omega_star_hi);
  if (!iv_is_finite(D_lo)) {
    out->err_code = BWEN_CSC_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  out->D_lo = D_lo;
  return true;
}

/* 10. Sparse SGL dual scaling bisection helper (proposal helper for flags=0 auto-dual) */
BWEN_FN f64 bwen_csc_sgl_bisect_alpha(const BwenCscProb *prob, u64 g,
                                      const f64 *theta, f64 cur_alpha,
                                      BwenCscCertOut *out) {
  u64 n = prob->n;
  u64 g0 = bwen_csc_grp_start(prob, g);
  u64 g1 = bwen_csc_grp_end(prob, g);
  f64 gw = bwen_csc_grp_weight(prob, g);

  f64 kf = (f64)(n + 1ULL);
  f64 ku_hi = f64_mul_hi(kf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, f64_mul_hi(2.0, ku_hi));
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) { return 0.0; }
  f64 u_over_den_hi = f64_div_hi(iv_u(), denom_lo);
  if (!iv_is_finite(u_over_den_hi)) { return 0.0; }

  f64 sq_hi = 0.0;
  bool any_lam = false;
  u64 j = g0;
  while (j < g1) {
    if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) { return 0.0; }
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
      if (!bwen_csc_dot_col(prob, j, theta, u_over_den_hi, out)) { return 0.0; }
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

/* 11. Auto-derive strictly dual-feasible theta_out from residual r (verified by dual_lower) */
BWEN_FN bool bwen_csc_rescale_dual(const BwenCscProb *prob, const f64 *beta,
                                   const f64 *r, f64 *theta_out,
                                   BwenCscCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(r[i])) { return false; }
    theta_out[i] = r[i];
    i = i + 1ULL;
  }

  f64 kf = (f64)(n + 1ULL);
  f64 ku_hi = f64_mul_hi(kf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, f64_mul_hi(2.0, ku_hi));
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) { return false; }
  f64 u_over_den_hi = f64_div_hi(iv_u(), denom_lo);
  if (!iv_is_finite(u_over_den_hi)) { return false; }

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
  u64 ng = bwen_csc_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng && pure_zero_conj) {
    if (bwen_csc_grp_kind(prob, g) == BWEN_CSC_KIND_ELITIST &&
        bwen_csc_grp_weight(prob, g) > 0.0) {
      pure_zero_conj = false;
    }
    g = g + 1ULL;
  }

  f64 alpha = 1.0;
  g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_csc_grp_start(prob, g);
    u64 g1 = bwen_csc_grp_end(prob, g);
    u32 kd = bwen_csc_grp_kind(prob, g);
    f64 gw = bwen_csc_grp_weight(prob, g);
    if (kd == BWEN_CSC_KIND_BWEN || gw == 0.0) {
      j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0 &&
            (!iv_is_finite(prob->hi[j]) || !iv_is_finite(prob->lo[j]))) {
          if (!bwen_csc_dot_col(prob, j, theta_out, u_over_den_hi, out)) {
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
    } else if (kd == BWEN_CSC_KIND_GROUP_SGL && bwen_csc_group_is_pure(prob, g0, g1)) {
      f64 ag = bwen_csc_sgl_bisect_alpha(prob, g, theta_out, alpha, out);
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
  while (retry < 10u) {
    if (bwen_csc_dual_lower(prob, beta, theta_out, out)) {
      return true;
    }
    if (out->err_code != BWEN_CSC_ERR_DUAL_INFEAS) { break; }
    u64 sh = 6ULL + ((u64)retry >> 2ULL) * 6ULL;
    f64 nudge = f64_sub_lo(1.0, f64_mul_hi((f64)(1ULL << sh), iv_u()));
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
  return bwen_csc_dual_lower(prob, beta, theta_out, out);
}

/* 12. Parse BWN2 flat byte buffer into BwenCscProb (zero copy, bounds-checked) */
BWEN_FN bool bwen_csc_parse_prob_bytes(const u8 *buf, u64 blen,
                                       BwenCscProb *prob_out) {
  if (buf == NULL || prob_out == NULL || blen < BWEN_CSC_WIRE_HDR_BYTES) {
    return false;
  }
  if ((((u64)buf | blen) & 7ULL) != 0ULL) { return false; }
  u64 magic = bwen_csc_rd_u64(buf, 0ULL);
  u64 ver = bwen_csc_rd_u64(buf, 8ULL);
  u64 n = bwen_csc_rd_u64(buf, 16ULL);
  u64 p = bwen_csc_rd_u64(buf, 24ULL);
  u64 ng = bwen_csc_rd_u64(buf, 32ULL);
  u64 nnz = bwen_csc_rd_u64(buf, 40ULL);
  u64 flags = bwen_csc_rd_u64(buf, 48ULL);
  u64 total_bytes = bwen_csc_rd_u64(buf, 56ULL);
  if (magic != BWEN_CSC_WIRE_MAGIC || ver != BWEN_CSC_WIRE_VERSION || flags != 0ULL) {
    return false;
  }
  u64 expected = bwen_csc_prob_bytes_size(n, p, ng, nnz);
  if (expected == 0ULL || total_bytes != expected || blen != expected) {
    return false;
  }

  u64 off = BWEN_CSC_WIRE_HDR_BYTES;
  prob_out->n = n;
  prob_out->p = p;
  prob_out->n_groups = ng;
  prob_out->nnz = nnz;
  prob_out->col_ptr = (const u64 *)(buf + off);
  off = off + (p + 1ULL) * 8ULL;
  prob_out->row_idx = (const u32 *)(buf + off);
  off = off + bwen_csc_align8(nnz * 4ULL);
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
    off = off + bwen_csc_align8((ng + 1ULL) * 4ULL);
    prob_out->group_kind = (const u32 *)(buf + off);
    off = off + bwen_csc_align8(ng * 4ULL);
    prob_out->group_w = (const f64 *)(buf + off);
  } else {
    prob_out->group_ptr = NULL;
    prob_out->group_kind = NULL;
    prob_out->group_w = NULL;
  }
  return true;
}

/* 13. Minimum work bytes needed by bwen_csc_check_bytes for n */
BWEN_FN u64 bwen_csc_check_work_bytes(u64 n) {
  u64 sz = BWEN_CSC_OUT_HDR_BYTES;
  sz = sz + bwen_csc_align8((u64)sizeof(BwenCscProb));
  sz = sz + bwen_csc_align8((u64)sizeof(BwenCscCertOut));
  sz = sz + 3ULL * n * 8ULL;
  return sz;
}

/* 14. Finalize gap_hi, rad_hi, certified, err_code (verbatim bwen_finalize_gap) */
BWEN_FN bool bwen_csc_finalize_gap(f64 p_hi, f64 tol, BwenCscCertOut *out) {
  out->P_hi = p_hi;
  f64 gap_hi = f64_sub_hi(p_hi, out->D_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    out->err_code = BWEN_CSC_ERR_DUAL_NONFIN;
    out->gap_hi = iv_pinf();
    return false;
  }
  out->gap_hi = gap_hi;
  out->rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi));
  if (gap_hi <= tol) {
    out->certified = 1ULL;
    out->err_code = BWEN_CSC_OK;
    return true;
  }
  out->err_code = BWEN_CSC_ERR_GAP_ABOVE_TOL;
  return false;
}

/* 15. Canonical 6-arg canon3BufAbi verified BWN2 sparse CSC checker entrypoint */
BWEN_FN u64 bwen_csc_check_bytes(const u8 *prob_buf, u64 plen,
                                 const u8 *cert_buf, u64 clen,
                                 u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_CSC_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_csc_wr_u64(work, 0ULL, 0ULL);
  bwen_csc_wr_f64(work, 8ULL, iv_ninf());
  bwen_csc_wr_f64(work, 16ULL, iv_pinf());
  bwen_csc_wr_f64(work, 24ULL, iv_pinf());
  bwen_csc_wr_u64(work, 32ULL, BWEN_CSC_ERR_BAD_BUF);
  bwen_csc_wr_u64(work, 40ULL, 0ULL);
  bwen_csc_wr_u64(work, 48ULL, 0ULL);
  bwen_csc_wr_u64(work, 56ULL, 0ULL);

  if (prob_buf == NULL || cert_buf == NULL || clen < 16ULL ||
      (((u64)cert_buf | clen) & 7ULL) != 0ULL) {
    return 0ULL;
  }

  u64 off = BWEN_CSC_OUT_HDR_BYTES;
  u64 prob_sz = bwen_csc_align8((u64)sizeof(BwenCscProb));
  u64 out_sz = bwen_csc_align8((u64)sizeof(BwenCscCertOut));
  if (wlen < off + prob_sz + out_sz) { return 0ULL; }

  BwenCscProb *prob = (BwenCscProb *)(work + off);
  off = off + prob_sz;
  BwenCscCertOut *out = (BwenCscCertOut *)(work + off);
  off = off + out_sz;

  if (!bwen_csc_parse_prob_bytes(prob_buf, plen, prob)) {
    bwen_csc_wr_u64(work, 32ULL, BWEN_CSC_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  bwen_csc_wr_u64(work, 48ULL, n);
  bwen_csc_wr_u64(work, 56ULL, p);

  if (wlen < off + 3ULL * n * 8ULL) { return 0ULL; }
  f64 *work_2n = (f64 *)(work + off);
  f64 *theta_tmp = work_2n + 2ULL * n;

  f64 tol = bwen_csc_rd_f64(cert_buf, 0ULL);
  u64 flags = bwen_csc_rd_u64(cert_buf, 8ULL);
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
  out->err_code = BWEN_CSC_OK;

  if (!bwen_csc_validate_prob(prob)) {
    out->err_code = BWEN_CSC_ERR_BAD_PROB;
  } else if (!iv_is_finite(tol) || !(tol >= 0.0)) {
    out->err_code = BWEN_CSC_ERR_BAD_PROB;
  } else if (!has_theta) {
    if (bwen_csc_primal_upper(prob, beta, work_2n, out)) {
      f64 p_hi = out->P_hi;
      if (bwen_csc_rescale_dual(prob, beta, work_2n, theta_tmp, out)) {
        ok = bwen_csc_finalize_gap(p_hi, tol, out);
      }
    }
  } else {
    if (bwen_csc_primal_upper(prob, beta, work_2n, out)) {
      f64 p_hi = out->P_hi;
      if (bwen_csc_dual_lower(prob, beta, theta, out)) {
        ok = bwen_csc_finalize_gap(p_hi, tol, out);
      }
    }
  }

  bwen_csc_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_csc_wr_f64(work, 8ULL, out->D_lo);
  bwen_csc_wr_f64(work, 16ULL, out->P_hi);
  bwen_csc_wr_f64(work, 24ULL, out->gap_hi);
  bwen_csc_wr_u64(work, 32ULL, out->err_code);
  bwen_csc_wr_u64(work, 40ULL, out->screened_count);
  return ok ? 1ULL : 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_CSC_CHECKER_H */
