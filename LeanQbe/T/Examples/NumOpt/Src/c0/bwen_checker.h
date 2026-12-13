#ifndef LEANQBE_NUMOPT_BWEN_CHECKER_H
#define LEANQBE_NUMOPT_BWEN_CHECKER_H

/*
 * bwen_checker.h - Pure C0-compatible verified a posteriori Fenchel-duality
 * and Gap-Safe / box-saturation screening checker.
 *
 * Covers unified Tier 1 + Tier 2 convex optimization problems:
 *   min_{beta in [lo, hi]} 0.5 * ||y - X * beta||_2^2 + sum_g Omega_g(beta_g)
 * where each contiguous disjoint block g has kind:
 *   0 = BWEN_KIND_BWEN      : per-coord lam_pos*b+ + lam_neg*b- + 0.5*rho*b^2 + box
 *   1 = BWEN_KIND_ELITIST   : 0.5 * group_w[g] * (sum_{j in g} |beta_j|)^2 + per-coord
 *   2 = BWEN_KIND_GROUP_SGL : group_w[g] * ||beta_g||_2 + per-coord
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, no f64 in multi-return tuples, <= 100 cols.
 */

#include "iv64.h"

#define BWEN_WIRE_MAGIC      0x314E5742ULL /* "BWN1" little-endian */
#define BWEN_WIRE_VERSION    1ULL
#define BWEN_WIRE_HDR_BYTES  64ULL
#define BWEN_OUT_HDR_BYTES   64ULL
#define BWEN_MAX_DIM         1048576ULL

#define BWEN_KIND_BWEN       0u
#define BWEN_KIND_ELITIST    1u
#define BWEN_KIND_GROUP_SGL  2u

#define BWEN_SCREEN_ACTIVE   0u
#define BWEN_SCREEN_ZERO     1u
#define BWEN_SCREEN_LO       2u
#define BWEN_SCREEN_HI       3u

#define BWEN_OK                  0ULL
#define BWEN_ERR_BAD_PROB        1ULL
#define BWEN_ERR_PRIMAL_INFEAS   2ULL
#define BWEN_ERR_PRIMAL_NONFIN   3ULL
#define BWEN_ERR_DUAL_INFEAS     4ULL
#define BWEN_ERR_DUAL_NONFIN     5ULL
#define BWEN_ERR_GAP_ABOVE_TOL   6ULL
#define BWEN_ERR_BAD_BUF         7ULL

typedef struct {
  u64 n;
  u64 p;
  u64 n_groups;
  const f64 *X;          /* column-major n * p */
  const f64 *y;          /* length n */
  const f64 *lam_pos;    /* length p, >= 0 */
  const f64 *lam_neg;    /* length p, >= 0 */
  const f64 *rho;        /* length p, >= 0 */
  const f64 *lo;         /* length p, <= hi[j], may be -Inf */
  const f64 *hi;         /* length p, >= lo[j], may be +Inf */
  const u32 *group_ptr;  /* length n_groups + 1 (NULL if n_groups == 0) */
  const u32 *group_kind; /* length n_groups (NULL if n_groups == 0) */
  const f64 *group_w;    /* length n_groups (NULL if n_groups == 0) */
} BwenProb;

typedef struct {
  f64 D_lo;
  f64 P_hi;
  f64 gap_hi;
  f64 rad_hi;
  f64 tmp_lo;            /* internal dot-product scratch (avoids &local in C0) */
  f64 tmp_hi;            /* internal dot-product scratch (avoids &local in C0) */
  u64 certified;
  u64 screened_count;
  u64 err_code;
} BwenCertOut;

/* Alignment-safe, strict-aliasing-safe byte accessors */
static inline u64 bwen_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)(p + off);
  return q[0ULL];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void bwen_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline f64 bwen_rd_f64(const u8 *p, u64 off) {
  return c0_bits_to_f64(bwen_rd_u64(p, off));
}

static inline void bwen_wr_f64(u8 *p, u64 off, f64 v) {
  bwen_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 bwen_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

static inline u64 bwen_eff_n_groups(const BwenProb *prob) {
  return (prob->n_groups == 0ULL) ? 1ULL : prob->n_groups;
}

static inline u64 bwen_grp_start(const BwenProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0ULL; }
  return (u64)prob->group_ptr[g];
}

static inline u64 bwen_grp_end(const BwenProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return prob->p; }
  return (u64)prob->group_ptr[g + 1ULL];
}

static inline u32 bwen_grp_kind(const BwenProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return BWEN_KIND_BWEN; }
  return prob->group_kind[g];
}

static inline f64 bwen_grp_weight(const BwenProb *prob, u64 g) {
  if (prob->n_groups == 0ULL) { return 0.0; }
  return prob->group_w[g];
}

/* Compute exact BWN1 wire payload byte length (0 on invalid/overflowing dims) */
BWEN_FN u64 bwen_prob_bytes_size(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return 0ULL;
  }
  if (n_groups > p) { return 0ULL; }
  u64 np = n * p;
  if (np / n != p) { return 0ULL; }
  u64 total = BWEN_WIRE_HDR_BYTES;
  total = total + np * 8ULL;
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

/* Validate problem dimensions, finiteness, bounds, and group partition */
BWEN_FN bool bwen_validate_prob(const BwenProb *prob) {
  if (prob == NULL) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return false;
  }
  if (n >= IV64_DOT_MAX_N || p >= IV64_DOT_MAX_N - 2ULL) {
    return false;
  }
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
  u64 j = 0ULL;
  while (j < p) {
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
    const f64 *xj = prob->X + j * n;
    u64 k = 0ULL;
    while (k < n) {
      if (!iv_is_finite(xj[k])) { return false; }
      k = k + 1ULL;
    }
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

/*
 * Rigorous upper bound on 1D half-line Fenchel conjugate:
 *   psi(c) = sup_{x in [a, b]} (c * x - 0.5 * rho_j * x^2)
 * where 0 <= a <= b <= +Inf, rho_j >= 0, and bar_c >= c.
 * Returns +Inf on dual infeasibility (rho_j == 0, b == +Inf, bar_c > 0).
 */
BWEN_FN f64 bwen_half_conj_hi(f64 bar_c, f64 rho_j, f64 a, f64 b) {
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
        return iv_pinf(); /* dual infeasible */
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
  /* rho_j > 0.0: strictly concave quadratic on [a, b] */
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
  /* Interior (or within 1 ULP of endpoint): bar_c^2 / (2 * rho_j) >= max everywhere */
  f64 two_rho_lo = f64_mul_lo(2.0, rho_j);
  if (!iv_is_finite(two_rho_lo) || !(two_rho_lo > 0.0)) {
    return iv_pinf();
  }
  return f64_div_hi(f64_mul_hi(bar_c, bar_c), two_rho_lo);
}

/*
 * Rigorous upper bound on per-coordinate BWEN conjugate omega_j^*(v_j)
 * for any v_j in [v_lo, v_hi]. Returns +Inf if dual infeasible.
 */
BWEN_FN f64 bwen_coord_conj_hi_p(const BwenProb *prob, u64 j,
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

/* Check whether group g has zero ridge and unbounded box (pure group form) */
BWEN_FN bool bwen_group_is_pure(const BwenProb *prob, u64 g0, u64 g1) {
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

/*
 * Verify primal box feasibility and compute certified upper bound P_hi >= P(beta).
 * work_2n must have space for at least 2 * n f64s; on return work_2n[0..n-1]
 * holds the RN-even residual r_hat = y - X * beta.
 */
BWEN_FN bool bwen_primal_upper(const BwenProb *prob, const f64 *beta,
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
      if (n >= 256ULL) {
        v8f64 vbj = c0_v8f64_splat(bj);
        u64 n16 = n & ~15ULL;
        while (k < n16) {
          v8f64 p0 = c0_v8f64_mul(c0_v8f64_loadu(xj + k), vbj);
          c0_v8f64_storeu(r_hat + k, c0_v8f64_sub(c0_v8f64_loadu(r_hat + k), p0));
          c0_v8f64_storeu(abs_hat + k,
                          c0_v8f64_add(c0_v8f64_loadu(abs_hat + k), c0_v8f64_abs(p0)));
          v8f64 p1 = c0_v8f64_mul(c0_v8f64_loadu(xj + k + 8ULL), vbj);
          c0_v8f64_storeu(r_hat + k + 8ULL,
                          c0_v8f64_sub(c0_v8f64_loadu(r_hat + k + 8ULL), p1));
          c0_v8f64_storeu(abs_hat + k + 8ULL,
                          c0_v8f64_add(c0_v8f64_loadu(abs_hat + k + 8ULL), c0_v8f64_abs(p1)));
          k = k + 16ULL;
        }
        u64 n8 = n & ~7ULL;
        while (k < n8) {
          v8f64 p0 = c0_v8f64_mul(c0_v8f64_loadu(xj + k), vbj);
          c0_v8f64_storeu(r_hat + k, c0_v8f64_sub(c0_v8f64_loadu(r_hat + k), p0));
          c0_v8f64_storeu(abs_hat + k,
                          c0_v8f64_add(c0_v8f64_loadu(abs_hat + k), c0_v8f64_abs(p0)));
          k = k + 8ULL;
        }
      } else if (n >= 128ULL) {
        v4f64 vbj = c0_v4f64_splat(bj);
        u64 n8 = n & ~7ULL;
        while (k < n8) {
          v4f64 p0 = c0_v4f64_mul(c0_v4f64_loadu(xj + k), vbj);
          c0_v4f64_storeu(r_hat + k, c0_v4f64_sub(c0_v4f64_loadu(r_hat + k), p0));
          c0_v4f64_storeu(abs_hat + k,
                          c0_v4f64_add(c0_v4f64_loadu(abs_hat + k), c0_v4f64_abs(p0)));
          v4f64 p1 = c0_v4f64_mul(c0_v4f64_loadu(xj + k + 4ULL), vbj);
          c0_v4f64_storeu(r_hat + k + 4ULL,
                          c0_v4f64_sub(c0_v4f64_loadu(r_hat + k + 4ULL), p1));
          c0_v4f64_storeu(abs_hat + k + 4ULL,
                          c0_v4f64_add(c0_v4f64_loadu(abs_hat + k + 4ULL), c0_v4f64_abs(p1)));
          k = k + 8ULL;
        }
        u64 n4 = n & ~3ULL;
        while (k < n4) {
          v4f64 p0 = c0_v4f64_mul(c0_v4f64_loadu(xj + k), vbj);
          c0_v4f64_storeu(r_hat + k, c0_v4f64_sub(c0_v4f64_loadu(r_hat + k), p0));
          c0_v4f64_storeu(abs_hat + k,
                          c0_v4f64_add(c0_v4f64_loadu(abs_hat + k), c0_v4f64_abs(p0)));
          k = k + 4ULL;
        }
      } else {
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
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  f64 n_coeff_hi = f64_div_hi(nu_hi, n_denom_lo);
  f64 eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), n_denom_lo);
  f64 one_m_c_lo = f64_sub_lo(1.0, n_coeff_hi);
  if (!iv_is_finite(one_m_c_lo) || !(one_m_c_lo > 0.0)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  f64 inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
  if (!iv_is_finite(inv_1mc_hi) || !iv_is_finite(eta_n)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }

  if (!iv_dot_and_norm_f64(r_hat, abs_hat, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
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
    f64 kf = (f64)(nnz + 1ULL);
    f64 ku_hi = f64_mul_hi(kf, iv_u());
    f64 two_ku_hi = f64_mul_hi(2.0, ku_hi);
    f64 denom_lo = f64_sub_lo(1.0, two_ku_hi);
    if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
      out->err_code = BWEN_ERR_PRIMAL_NONFIN;
      out->P_hi = iv_pinf();
      return false;
    }
    f64 coeff_hi = f64_div_hi(ku_hi, denom_lo);
    f64 eta_term_hi = f64_mul_hi((f64)nnz, iv_eta());
    if (!iv_dot_and_norm_f64(abs_hat, abs_hat, n, &out->tmp_lo, &out->tmp_hi)) {
      out->err_code = BWEN_ERR_PRIMAL_NONFIN;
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
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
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

/*
 * Rigorous upper bound on block conjugate Omega_g^*(X_g^T theta) for group g.
 * Returns +Inf on dual infeasibility or non-finite intermediate.
 */
BWEN_FN f64 bwen_group_conj_hi(const BwenProb *prob, u64 g,
                               const f64 *beta, const f64 *theta,
                               BwenCertOut *out, f64 tau_hi) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u32 kd = bwen_grp_kind(prob, g);
  f64 gw = bwen_grp_weight(prob, g);

  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    return iv_pinf();
  }
  f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
  f64 eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
  f64 one_m_c_lo = f64_sub_lo(1.0, coeff_hi);
  if (!iv_is_finite(one_m_c_lo) || !(one_m_c_lo > 0.0)) {
    return iv_pinf();
  }
  f64 inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
  f64 ct_hi = f64_mul_hi(coeff_hi, tau_hi);
  if (!iv_is_finite(inv_1mc_hi) || !iv_is_finite(eta_n) || !iv_is_finite(ct_hi)) {
    return iv_pinf();
  }

  if (kd == BWEN_KIND_BWEN || gw == 0.0) {
    f64 sum_hi = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 cj = iv_pinf();
      if (iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) &&
          iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
        cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
      }
      if (!iv_is_finite(cj) || cj != 0.0) {
        if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
          return iv_pinf();
        }
        cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
        if (!iv_is_finite(cj)) { return iv_pinf(); }
      }
      sum_hi = f64_add_hi(sum_hi, cj);
      j = j + 1ULL;
    }
    return sum_hi;
  }

  bool is_pure = bwen_group_is_pure(prob, g0, g1);

  if (kd == BWEN_KIND_ELITIST) {
    if (is_pure || beta == NULL) {
      f64 m_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) ||
            !iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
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
    /* General Elitist (with rho > 0 or finite box) via infimal convolution */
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
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) ||
          !iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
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
      f64 cj = bwen_coord_conj_hi_p(prob, j, w_lo, w_hi);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      h2_hi = f64_add_hi(h2_hi, cj);
      j = j + 1ULL;
    }
    f64 two_gw_lo = f64_mul_lo(2.0, gw);
    if (!iv_is_finite(two_gw_lo) || !(two_gw_lo > 0.0)) { return iv_pinf(); }
    f64 h1_hi = f64_div_hi(f64_mul_hi(u_max, u_max), two_gw_lo);
    return f64_add_hi(h1_hi, h2_hi);
  }

  /* kd == BWEN_KIND_GROUP_SGL */
  if (is_pure || beta == NULL) {
    f64 sq_hi = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) ||
          !iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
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
      return iv_pinf(); /* dual infeasible */
    }
    return 0.0;
  }

  /* General Group/SGL (with rho > 0 or finite box) via infimal convolution */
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
    /* beta_g == 0: project soft-thresholded v_mid onto B_2(gw) */
    f64 sm_sq = 0.0;
    j = g0;
    while (j < g1) {
      if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) ||
          !iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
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
      /* Single-pass certified L2 norm <= gw and coordinate conjugate sum */
      f64 usq_chk = 0.0;
      f64 h2_try = 0.0;
      j = g0;
      while (j < g1) {
        if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) ||
            !iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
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
        f64 cj = bwen_coord_conj_hi_p(prob, j, w_lo, w_hi);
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
    if (!iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) ||
        !iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
      return iv_pinf();
    }
    f64 uj = 0.0;
    if (use_beta_dir) {
      uj = scale * beta[j];
    }
    f64 w_lo = f64_sub_lo(out->tmp_lo, uj);
    f64 w_hi = f64_sub_hi(out->tmp_hi, uj);
    f64 cj = bwen_coord_conj_hi_p(prob, j, w_lo, w_hi);
    if (!iv_is_finite(cj)) { return iv_pinf(); }
    h2_hi = f64_add_hi(h2_hi, cj);
    j = j + 1ULL;
  }
  return h2_hi;
}

/*
 * Verify strict dual feasibility of theta and compute certified lower bound
 * D_lo <= D(theta) = <y, theta> - 0.5*||theta||_2^2 - sum_g Omega_g^*(X_g^T theta).
 */
BWEN_FN bool bwen_dual_lower(const BwenProb *prob, const f64 *beta,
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
  f64 tau_hi = f64_sqrt_hi(tt_hi);
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(tau_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 omega_star_hi = 0.0;
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    f64 og_hi = bwen_group_conj_hi(prob, g, beta, theta, out, tau_hi);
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

BWEN_FN f64 bwen_sgl_term_sq(f64 a, f64 vlo, f64 vhi, f64 lp, f64 ln) {
  f64 mv_hi = f64_mul_hi(a, vhi);
  f64 mv_lo = f64_mul_lo(a, vlo);
  f64 sp = f64_sub_hi(mv_hi, lp);
  f64 sn = f64_sub_hi(-mv_lo, ln);
  f64 sj = iv_max(0.0, iv_max(sp, sn));
  return f64_mul_hi(sj, sj);
}

/*
 * Compute certified outward-rounded dual scaling ratio alpha in [0, 1]
 * such that alpha * theta is strictly dual feasible across all blocks.
 * Hoists [v_lo, v_hi] outside the 52-step bisection loop for groups of size <= 8.
 */
BWEN_FN f64 bwen_sgl_bisect_alpha(const BwenProb *prob, u64 g,
                                        const f64 *theta, f64 cur_alpha,
                                        BwenCertOut *out) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);

  f64 sq_hi = 0.0;
  bool any_lam = false;
  u64 j = g0;
  while (j < g1) {
    if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
      return 0.0;
    }
    f64 vlo = out->tmp_lo;
    f64 vhi = out->tmp_hi;
    f64 lp = prob->lam_pos[j];
    f64 ln = prob->lam_neg[j];
    if (lp > 0.0 || ln > 0.0) { any_lam = true; }
    f64 sp = f64_sub_hi(vhi, lp);
    f64 sn = f64_sub_hi(-vlo, ln);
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
  if (!any_lam) {
    return f64_next_dn(a_lo);
  }
  if (a_lo >= cur_alpha) {
    return cur_alpha;
  }

  /* SGL: bisect a in [a_lo, cur_alpha] using certified upper bound on ||S(a*v)||_2 */
  f64 a_hi = cur_alpha;
  f64 c_sq_hi = 0.0;
  j = g0;
  while (j < g1) {
    if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
      return 0.0;
    }
    c_sq_hi = f64_add_hi(
        c_sq_hi,
        bwen_sgl_term_sq(a_hi, out->tmp_lo, out->tmp_hi, prob->lam_pos[j], prob->lam_neg[j]));
    j = j + 1ULL;
  }
  if (f64_sqrt_hi(c_sq_hi) <= gw) {
    return cur_alpha;
  }

  u32 it = 0u;
  while (it < 52u) {
    f64 mid = 0.5 * (a_lo + a_hi);
    if (mid <= a_lo || mid >= a_hi) { break; }
    f64 m_sq_hi = 0.0;
    j = g0;
    while (j < g1) {
      if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
        return 0.0;
      }
      m_sq_hi = f64_add_hi(
          m_sq_hi,
          bwen_sgl_term_sq(mid, out->tmp_lo, out->tmp_hi, prob->lam_pos[j], prob->lam_neg[j]));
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

/*
 * Auto-derive a strictly dual-feasible theta_out from residual r = y - X*beta
 * using outward-rounded rescaling (plus Kaczmarz half-space projection for
 * unbounded zero-lambda NNLS-style coordinates).
 */
/*
 * Phase 1 of dual rescaling: cyclic Kaczmarz half-space projection for
 * unbounded zero-lambda coordinates (e.g., NNLS). Mutates theta_out[0..n-1]
 * and out->tmp_{lo,hi} in place.
 */
BWEN_FN void bwen_rescale_kaczmarz_project(const BwenProb *prob,
                                           f64 *theta_out,
                                           BwenCertOut *out) {
  u64 n = prob->n;
  /* Check for unbounded zero-lambda coordinates (e.g., NNLS) needing projection */
  bool has_zero_lam_unb = false;
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0) {
          if ((!iv_is_finite(prob->hi[j]) && prob->lam_pos[j] == 0.0) ||
              (!iv_is_finite(prob->lo[j]) && prob->lam_neg[j] == 0.0)) {
            has_zero_lam_unb = true;
          }
        }
        j = j + 1ULL;
      }
    }
    g = g + 1ULL;
  }

  /* Cyclic Kaczmarz half-space projection for zero-lambda unbounded coords */
  if (has_zero_lam_unb) {
    u32 sw = 0u;
    while (sw < 24u) {
      bool any_viol = false;
      g = 0ULL;
      while (g < ng) {
        u64 g0 = bwen_grp_start(prob, g);
        u64 g1 = bwen_grp_end(prob, g);
        u32 kd = bwen_grp_kind(prob, g);
        f64 gw = bwen_grp_weight(prob, g);
        if (kd == BWEN_KIND_BWEN || gw == 0.0) {
          u64 j = g0;
          while (j < g1) {
            if (prob->rho[j] == 0.0) {
              bool unb_pos = (!iv_is_finite(prob->hi[j]) && prob->lam_pos[j] == 0.0);
              bool unb_neg = (!iv_is_finite(prob->lo[j]) && prob->lam_neg[j] == 0.0);
              if (unb_pos || unb_neg) {
                const f64 *xj = prob->X + j * n;
                if (!iv_dot_f64(xj, theta_out, n, &out->tmp_lo, &out->tmp_hi)) {
                  break;
                }
                f64 v_lo = out->tmp_lo;
                f64 v_hi = out->tmp_hi;
                f64 half_w = 0.5 * (v_hi - v_lo);
                f64 margin = (half_w > 1e-14) ? (8.0 * half_w) : 1e-13;
                f64 shift = 0.0;
                if (unb_pos && v_hi > 0.0) {
                  shift = v_hi + margin;
                } else if (unb_neg && v_lo < 0.0) {
                  shift = v_lo - margin;
                }
                if (shift != 0.0) {
                  any_viol = true;
                  f64 x2 = 0.0;
                  u64 k = 0ULL;
                  while (k < n) {
                    x2 = x2 + xj[k] * xj[k];
                    k = k + 1ULL;
                  }
                  if (x2 > 0.0) {
                    f64 step = shift / x2;
                    k = 0ULL;
                    while (k < n) {
                      theta_out[k] = theta_out[k] - step * xj[k];
                      k = k + 1ULL;
                    }
                  }
                }
              }
            }
            j = j + 1ULL;
          }
        }
        g = g + 1ULL;
      }
      if (!any_viol) { break; }
      sw = sw + 1u;
    }
  }
}

/*
 * Phase 2 of dual rescaling: compute certified maximal feasible scaling factor
 * alpha in [0, 1] (and optimal line-search alpha when all blocks have Omega_g^* == 0).
 * Read-only on theta_out; uses out->tmp_{lo,hi} as scratch.
 */
BWEN_FN f64 bwen_rescale_compute_alpha(const BwenProb *prob,
                                       const f64 *theta_out,
                                       BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);

  /* Check if all blocks have Omega_g^* == 0 on dual domain (allows optimal alpha) */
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
  u64 g = 0ULL;
  while (g < ng && pure_zero_conj) {
    if (bwen_grp_kind(prob, g) == BWEN_KIND_ELITIST && bwen_grp_weight(prob, g) > 0.0) {
      pure_zero_conj = false;
    }
    g = g + 1ULL;
  }

  /* Compute certified maximal feasible scaling factor alpha in [0, 1] */
  f64 alpha = 1.0;
  g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0 &&
            (!iv_is_finite(prob->hi[j]) || !iv_is_finite(prob->lo[j]))) {
          if (!iv_dot_f64(prob->X + j * n, theta_out, n, &out->tmp_lo, &out->tmp_hi)) {
            alpha = 0.0;
            break;
          }
          if (!iv_is_finite(prob->hi[j]) && out->tmp_hi > prob->lam_pos[j]) {
            if (prob->lam_pos[j] == 0.0) {
              alpha = 0.0;
            } else {
              f64 aj = f64_next_dn(f64_next_dn(f64_div_lo(prob->lam_pos[j], out->tmp_hi)));
              if (aj < alpha) { alpha = aj; }
            }
          }
          if (!iv_is_finite(prob->lo[j]) && -out->tmp_lo > prob->lam_neg[j]) {
            if (prob->lam_neg[j] == 0.0) {
              alpha = 0.0;
            } else {
              f64 aj = f64_next_dn(f64_next_dn(f64_div_lo(prob->lam_neg[j], -out->tmp_lo)));
              if (aj < alpha) { alpha = aj; }
            }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && bwen_group_is_pure(prob, g0, g1)) {
      f64 ag = bwen_sgl_bisect_alpha(prob, g, theta_out, alpha, out);
      if (ag < alpha) { alpha = ag; }
    }
    g = g + 1ULL;
  }

  if (!(alpha > 0.0)) {
    alpha = 0.0;
  } else if (pure_zero_conj) {
    /* Maximize D(a * theta) = a * <y, theta> - 0.5 * a^2 * ||theta||^2 on [0, alpha] */
    f64 yt = 0.0;
    f64 tt = 0.0;
    u64 i = 0ULL;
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
  return alpha;
}

BWEN_FN bool bwen_rescale_dual_for_beta(const BwenProb *prob, const f64 *beta,
                                        const f64 *r, f64 *theta_out,
                                        BwenCertOut *out) {
  u64 n = prob->n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(r[i])) {
      out->err_code = BWEN_ERR_PRIMAL_NONFIN;
      return false;
    }
    theta_out[i] = r[i];
    i = i + 1ULL;
  }

  bwen_rescale_kaczmarz_project(prob, theta_out, out);
  f64 alpha = bwen_rescale_compute_alpha(prob, theta_out, out);

  i = 0ULL;
  while (i < n) {
    theta_out[i] = alpha * theta_out[i];
    i = i + 1ULL;
  }

  /* Verify and nudge down progressively if rounding or Cauchy-Schwarz slack overshoots */
  u32 retry = 0u;
  while (retry < 10u) {
    if (bwen_dual_lower(prob, beta, theta_out, out)) {
      return true;
    }
    if (out->err_code != BWEN_ERR_DUAL_INFEAS) {
      break;
    }
    u64 sh = 6ULL + ((u64)retry >> 2ULL) * 6ULL;
    f64 nudge = f64_sub_lo(1.0, f64_mul_hi((f64)(1ULL << sh), iv_u()));
    i = 0ULL;
    while (i < n) {
      theta_out[i] = nudge * theta_out[i];
      i = i + 1ULL;
    }
    retry = retry + 1u;
  }

  /* Guaranteed-feasible fallback: theta = 0 */
  i = 0ULL;
  while (i < n) {
    theta_out[i] = 0.0;
    i = i + 1ULL;
  }
  return bwen_dual_lower(prob, beta, theta_out, out);
}

BWEN_FN bool bwen_rescale_dual(const BwenProb *prob, const f64 *r,
                                     f64 *theta_out, BwenCertOut *out) {
  return bwen_rescale_dual_for_beta(prob, NULL, r, theta_out, out);
}

/*
 * Fast-path checker assuming prob has ALREADY passed bwen_validate_prob(prob).
 * Public bwen_check_cert always validates prob from scratch.
 */
BWEN_FN bool bwen_check_cert_validated(const BwenProb *prob,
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
  if (!bwen_primal_upper(prob, beta, work_2n, out)) {
    return false;
  }
  if (!bwen_dual_lower(prob, beta, theta, out)) {
    return false;
  }
  f64 gap_hi = f64_sub_hi(out->P_hi, out->D_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->gap_hi = iv_pinf();
    return false;
  }
  out->gap_hi = gap_hi;
  out->rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi));
  if (gap_hi <= tol) {
    out->certified = 1ULL;
    out->err_code = BWEN_OK;
    return true;
  }
  out->err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

/*
 * Master a posteriori optimality certificate verifier:
 *   - Validates problem metadata & finiteness
 *   - Verifies primal box feasibility & computes P_hi >= P(beta)
 *   - Verifies strict dual feasibility of theta & computes D_lo <= D(theta)
 *   - Certifies gap_hi = f64_sub_hi(P_hi, D_lo) >= P(beta) - P(beta*)
 *   - Sets rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi)) for Gap-Safe screening
 *   - Returns true iff gap_hi <= tol (strictly finite and non-negative).
 * Note: work_2n must hold >= 2 * n f64s.
 */
BWEN_FN bool bwen_check_cert(const BwenProb *prob, const f64 *beta,
                                   const f64 *theta, f64 tol,
                                   f64 *work_2n, BwenCertOut *out) {
  out->screened_count = 0ULL;
  if (!bwen_validate_prob(prob)) {
    out->D_lo = iv_ninf();
    out->P_hi = iv_pinf();
    out->gap_hi = iv_pinf();
    out->rad_hi = iv_pinf();
    out->certified = 0ULL;
    out->err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  return bwen_check_cert_validated(prob, beta, theta, tol, work_2n, out);
}

/*
 * Certified Gap-Safe & box-saturation screening pass:
 *   Given certified out->rad_hi >= ||theta - theta*||_2 and certified column
 *   norm upper bounds col_norm_hi[j] >= ||X[:, j]||_2, updates screen_out[j]
 *   monotonically with:
 *     BWEN_SCREEN_ZERO (1): certified beta*_j = 0
 *     BWEN_SCREEN_LO   (2): certified beta*_j = lo[j]
 *     BWEN_SCREEN_HI   (3): certified beta*_j = hi[j]
 *   Returns total count of screened coordinates across [0..p-1].
 */
BWEN_FN u64 bwen_cert_screen(const BwenProb *prob, const f64 *theta,
                                   const f64 *col_norm_hi, u8 *screen_out,
                                   BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 rad_hi = out->rad_hi;
  if (!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)) {
    u64 cnt = 0ULL;
    u64 j = 0ULL;
    while (j < p) {
      if (screen_out[j] != BWEN_SCREEN_ACTIVE) { cnt = cnt + 1ULL; }
      j = j + 1ULL;
    }
    out->screened_count = cnt;
    return cnt;
  }

  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);

    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (screen_out[j] == BWEN_SCREEN_ACTIVE) {
          f64 lj = prob->lo[j];
          f64 hj = prob->hi[j];
          if (lj == hj) {
            screen_out[j] = (lj == 0.0) ? BWEN_SCREEN_ZERO : BWEN_SCREEN_LO;
          } else if (iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
            f64 delta = f64_mul_hi(col_norm_hi[j], rad_hi);
            f64 vlo_s = f64_sub_lo(out->tmp_lo, delta);
            f64 vhi_s = f64_add_hi(out->tmp_hi, delta);
            f64 lp = prob->lam_pos[j];
            f64 ln = prob->lam_neg[j];
            f64 rj = prob->rho[j];
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              /* Rule 1: Zero screening (0 in [lo, hi]) */
              if (lj <= 0.0 && 0.0 <= hj &&
                  (vhi_s < lp || hj <= 0.0) &&
                  (vlo_s > -ln || lj >= 0.0)) {
                screen_out[j] = BWEN_SCREEN_ZERO;
              } else if (iv_is_finite(lj)) {
                /* Rule 2: Lower box saturation */
                f64 base_l = (lj >= 0.0) ? lp : -ln;
                f64 thr_lo = f64_add_lo(base_l, f64_mul_lo(rj, lj));
                if (iv_is_finite(thr_lo) && vhi_s < thr_lo) {
                  screen_out[j] = BWEN_SCREEN_LO;
                }
              }
              if (screen_out[j] == BWEN_SCREEN_ACTIVE && iv_is_finite(hj)) {
                /* Rule 3: Upper box saturation */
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
      /* Group & coordinate screening for Group / SGL blocks */
      bool all_zero_ok = true;
      f64 grp_sq_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] != 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
          all_zero_ok = false;
        }
        u8 scj = screen_out[j];
        if (scj == BWEN_SCREEN_ACTIVE) {
          if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
            all_zero_ok = false;
          } else {
            f64 delta = f64_mul_hi(col_norm_hi[j], rad_hi);
            f64 vlo_s = f64_sub_lo(out->tmp_lo, delta);
            f64 vhi_s = f64_add_hi(out->tmp_hi, delta);
            f64 lp = prob->lam_pos[j];
            f64 ln = prob->lam_neg[j];
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              /* Coordinate-level SGL screening */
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
        } else if (scj != BWEN_SCREEN_ZERO) {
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
    } else if (kd == BWEN_KIND_ELITIST) {
      /* Exact Gap-Safe zero screening for Elitist blocks:
       *   For pure Elitist (rho == 0, unbounded box), KKT yields
       *   lam_g * ||beta*_g||_1 >= M_g* = max_{k in g} max(0, v*_k - lp_k, -v*_k - ln_k).
       *   Any j with v*_j_hi - lp_j < M_g_lo and -v*_j_lo - ln_j < M_g_lo has beta*_j = 0! */
      f64 mg_lo = 0.0;
      if (bwen_group_is_pure(prob, g0, g1)) {
        u64 k = g0;
        while (k < g1) {
          if (iv_dot_f64(prob->X + k * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
            f64 delta = f64_mul_hi(col_norm_hi[k], rad_hi);
            f64 vlo_s = f64_sub_lo(out->tmp_lo, delta);
            f64 vhi_s = f64_add_hi(out->tmp_hi, delta);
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
        if (screen_out[j] == BWEN_SCREEN_ACTIVE &&
            prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j]) {
          if (iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
            f64 delta = f64_mul_hi(col_norm_hi[j], rad_hi);
            f64 vlo_s = f64_sub_lo(out->tmp_lo, delta);
            f64 vhi_s = f64_add_hi(out->tmp_hi, delta);
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              f64 ub_p = f64_sub_hi(vhi_s, prob->lam_pos[j]);
              f64 ub_n = f64_sub_hi(-vlo_s, prob->lam_neg[j]);
              if (iv_is_finite(ub_p) && iv_is_finite(ub_n) &&
                  ub_p < mg_lo && ub_n < mg_lo) {
                screen_out[j] = BWEN_SCREEN_ZERO;
              }
            }
          }
        }
        j = j + 1ULL;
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

/* Parse BWN1 flat byte buffer into BwenProb (zero copy, bounds-checked) */
BWEN_FN bool bwen_parse_prob_bytes(const u8 *buf, u64 blen,
                                         BwenProb *prob_out) {
  if (buf == NULL || prob_out == NULL || blen < BWEN_WIRE_HDR_BYTES) {
    return false;
  }
  if ((((u64)buf | blen) & 7ULL) != 0ULL) { return false; }
  u64 magic = bwen_rd_u64(buf, 0ULL);
  u64 ver = bwen_rd_u64(buf, 8ULL);
  u64 n = bwen_rd_u64(buf, 16ULL);
  u64 p = bwen_rd_u64(buf, 24ULL);
  u64 ng = bwen_rd_u64(buf, 32ULL);
  u64 flags = bwen_rd_u64(buf, 40ULL);
  u64 total_bytes = bwen_rd_u64(buf, 56ULL);
  if (magic != BWEN_WIRE_MAGIC || ver != BWEN_WIRE_VERSION || flags != 0ULL) {
    return false;
  }
  u64 expected = bwen_prob_bytes_size(n, p, ng);
  if (expected == 0ULL || total_bytes != expected || blen != expected) {
    return false;
  }

  u64 off = BWEN_WIRE_HDR_BYTES;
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

/* Minimum work bytes needed by bwen_check_bytes for (n, p) */
BWEN_FN u64 bwen_check_work_bytes(u64 n) {
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + bwen_align8((u64)sizeof(BwenProb));
  sz = sz + bwen_align8((u64)sizeof(BwenCertOut));
  sz = sz + 3ULL * n * 8ULL; /* work_2n + optional derived theta */
  return sz;
}

/* Finalize gap_hi, rad_hi, certified, err_code from certified p_hi and out->D_lo */
BWEN_FN bool bwen_finalize_gap(f64 p_hi, f64 tol, BwenCertOut *out) {
  out->P_hi = p_hi;
  f64 gap_hi = f64_sub_hi(p_hi, out->D_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->gap_hi = iv_pinf();
    return false;
  }
  out->gap_hi = gap_hi;
  out->rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi));
  if (gap_hi <= tol) {
    out->certified = 1ULL;
    out->err_code = BWEN_OK;
    return true;
  }
  out->err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

/*
 * Canonical 6-arg canon3BufAbi pure-checker entrypoint:
 *   cert layout:
 *     [0..8)   : tol (f64 bits)
 *     [8..16)  : flags (bit 0: 1 = explicit theta follows beta; 0 = auto-derive)
 *     [16..16+8*p) : beta[p]
 *     optional [16+8*p..16+8*(p+n)) : theta[n]
 *   work[0..64) output header:
 *     [0] status (1 = certified), [8] D_lo, [16] P_hi, [24] gap_hi,
 *     [32] err_code, [40] screened_count, [48] n, [56] p
 *   Returns 1ULL iff certified gap_hi <= tol, else 0ULL.
 */
BWEN_FN u64 bwen_check_bytes(const u8 *prob_buf, u64 plen,
                                   const u8 *cert_buf, u64 clen,
                                   u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES || (((u64)work | wlen) & 7ULL) != 0ULL) {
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
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 out_sz = bwen_align8((u64)sizeof(BwenCertOut));
  if (wlen < off + prob_sz + out_sz) { return 0ULL; }

  BwenProb *prob = (BwenProb *)(work + off);
  off = off + prob_sz;
  BwenCertOut *out = (BwenCertOut *)(work + off);
  off = off + out_sz;

  if (!bwen_parse_prob_bytes(prob_buf, plen, prob)) {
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
  if (!has_theta) {
    out->D_lo = iv_ninf();
    out->P_hi = iv_pinf();
    out->gap_hi = iv_pinf();
    out->rad_hi = iv_pinf();
    out->certified = 0ULL;
    out->screened_count = 0ULL;
    out->err_code = BWEN_OK;
    if (!bwen_validate_prob(prob) || !iv_is_finite(tol) || !(tol >= 0.0)) {
      out->err_code = BWEN_ERR_BAD_PROB;
    } else if (bwen_primal_upper(prob, beta, work_2n, out)) {
      f64 p_hi = out->P_hi;
      if (bwen_rescale_dual_for_beta(prob, beta, work_2n, theta_tmp, out)) {
        ok = bwen_finalize_gap(p_hi, tol, out);
      }
    }
  } else {
    ok = bwen_check_cert(prob, beta, theta, tol, work_2n, out);
  }

  bwen_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, out->D_lo);
  bwen_wr_f64(work, 16ULL, out->P_hi);
  bwen_wr_f64(work, 24ULL, out->gap_hi);
  bwen_wr_u64(work, 32ULL, out->err_code);
  bwen_wr_u64(work, 40ULL, out->screened_count);
  return ok ? 1ULL : 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_CHECKER_H */
