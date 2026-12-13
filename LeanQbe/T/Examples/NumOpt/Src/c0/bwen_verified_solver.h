#ifndef LEANQBE_NUMOPT_BWEN_VERIFIED_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_VERIFIED_SOLVER_H

/*
 * bwen_verified_solver.h - Pure C0-compatible safeguarded monotone Tier-1 + Tier-2
 * solver with certified interval warm-start gate and independent a posteriori
 * Fenchel-duality & Gap-Safe screening certification.
 *
 * Designed as Stage 2 of the Two-Tier Verified NumOpt Architecture:
 *   - Reuses all 31 functions of iv64.h + bwen_checker.h verbatim via #include.
 *   - Adds exactly 16 clean BWEN_FN functions (33 C0 loops, max depth 2):
 *       zero dynamic scratch pools, zero working-set lists, zero recursion,
 *       zero dynamic allocation, zero address-of-local, zero local arrays,
 *       zero comma decls, braced if/while, <= 6 args, <= 100 cols.
 *   - Fast 0-cycle single-pass certification when Stage-1 (e.g. Celer v2 in
 *     bwen_solver.h) provides (beta_prop, theta_prop) via warm_start == 2u.
 *   - Certified interval safeguard gate P_hi(beta_prop) <= P_lo(beta_0) rejects
 *     any non-finite, box-infeasible, or suboptimal Stage-1 proposal and falls back
 *     to exact duplicate-free monotone covering cycles (`bwen_vsolv_monotone_ccd_cycle`
 *     / `bwen_vsolv_monotone_block_cycle`).
 */

#include "bwen_checker.h"

typedef struct {
  f64 tol;
  u64 max_iters;
  u32 enable_screen;
  u32 check_freq;
  u32 warm_start;
  u32 reserved;
} BwenVsolvCfg;

typedef struct {
  BwenCertOut cert;
  f64 *beta;
  f64 *theta;
  u8 *screen;
  f64 *col_norm2;
  f64 *col_norm_hi;
  f64 *grp_frob;
  f64 *r;
  f64 *work_2n;
  f64 *beta_prev;
  f64 *beta_tmp;
  f64 *r_tmp;
  u64 iters;
} BwenVsolvState;

/* Exact 1D scalar coordinate prox step with effective (lp, ln, a_j, box) */
static inline f64 bwen_vsolv_scalar_prox_step(f64 c_j, f64 a_j, f64 lp, f64 ln,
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

/* 1. Exact 8-byte-aligned scratch buffer size in bytes (0 on invalid dims) */
BWEN_FN u64 bwen_vsolv_work_bytes(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return 0ULL;
  }
  if (n_groups > p) {
    return 0ULL;
  }
  u64 ng = (n_groups == 0ULL) ? 1ULL : n_groups;
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + p * 8ULL;                                  /* beta */
  sz = sz + n * 8ULL;                                  /* theta */
  sz = sz + bwen_align8(p);                            /* screen */
  sz = sz + bwen_align8((u64)sizeof(BwenProb));        /* prob */
  sz = sz + bwen_align8((u64)sizeof(BwenVsolvCfg));    /* cfg */
  sz = sz + bwen_align8((u64)sizeof(BwenVsolvState));  /* st */
  sz = sz + p * 8ULL;                                  /* col_norm2 */
  sz = sz + p * 8ULL;                                  /* col_norm_hi */
  sz = sz + ng * 8ULL;                                 /* grp_frob */
  sz = sz + n * 8ULL;                                  /* r */
  sz = sz + 2ULL * n * 8ULL;                           /* work_2n */
  sz = sz + p * 8ULL;                                  /* beta_prev */
  sz = sz + p * 8ULL;                                  /* beta_tmp */
  sz = sz + n * 8ULL;                                  /* r_tmp */
  return sz;
}

/* 2. 3-tier vectorized dot product (`v8f64` >= 256, `v4f64` >= 128, 4x scalar < 128) */
BWEN_FN f64 bwen_vsolv_dot(const f64 *a, const f64 *b, u64 n) {
  f64 s = 0.0;
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || \
    defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 256ULL) {
    v8f64 acc0 = c0_v8f64_zero();
    v8f64 acc1 = c0_v8f64_zero();
    u64 n16 = n & ~15ULL;
    while (i < n16) {
      acc0 = c0_v8f64_fma(c0_v8f64_loadu(a + i), c0_v8f64_loadu(b + i), acc0);
      acc1 = c0_v8f64_fma(c0_v8f64_loadu(a + i + 8ULL),
                          c0_v8f64_loadu(b + i + 8ULL), acc1);
      i = i + 16ULL;
    }
    v8f64 acc = c0_v8f64_add(acc0, acc1);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      acc = c0_v8f64_fma(c0_v8f64_loadu(a + i), c0_v8f64_loadu(b + i), acc);
      i = i + 8ULL;
    }
    s = c0_v8f64_hsum(acc);
  } else if (n >= 128ULL) {
    v4f64 acc0 = c0_v4f64_zero();
    v4f64 acc1 = c0_v4f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      acc0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc0);
      acc1 = c0_v4f64_fma(c0_v4f64_loadu(a + i + 4ULL),
                          c0_v4f64_loadu(b + i + 4ULL), acc1);
      i = i + 8ULL;
    }
    v4f64 acc = c0_v4f64_add(acc0, acc1);
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      acc = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc);
      i = i + 4ULL;
    }
    s = c0_v4f64_hsum(acc);
  } else {
    f64 s0 = 0.0;
    f64 s1 = 0.0;
    f64 s2 = 0.0;
    f64 s3 = 0.0;
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      s0 = c0_f64_fma(a[i], b[i], s0);
      s1 = c0_f64_fma(a[i + 1ULL], b[i + 1ULL], s1);
      s2 = c0_f64_fma(a[i + 2ULL], b[i + 2ULL], s2);
      s3 = c0_f64_fma(a[i + 3ULL], b[i + 3ULL], s3);
      i = i + 4ULL;
    }
    s = (s0 + s1) + (s2 + s3);
  }
  while (i < n) {
    s = c0_f64_fma(a[i], b[i], s);
    i = i + 1ULL;
  }
  return s;
#else
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    s0 = s0 + a[i] * b[i];
    s1 = s1 + a[i + 1ULL] * b[i + 1ULL];
    s2 = s2 + a[i + 2ULL] * b[i + 2ULL];
    s3 = s3 + a[i + 3ULL] * b[i + 3ULL];
    i = i + 4ULL;
  }
  s = (s0 + s1) + (s2 + s3);
  while (i < n) {
    s = s + a[i] * b[i];
    i = i + 1ULL;
  }
  return s;
#endif
}

/* 3. 3-tier vectorized AXPY: dst[i] += scale * src[i] */
BWEN_FN void bwen_vsolv_axpy(f64 *dst, const f64 *src, f64 scale, u64 n) {
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || \
    defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 256ULL) {
    v8f64 vsc = c0_v8f64_splat(scale);
    u64 n16 = n & ~15ULL;
    while (i < n16) {
      v8f64 d0 = c0_v8f64_fma(vsc, c0_v8f64_loadu(src + i), c0_v8f64_loadu(dst + i));
      v8f64 d1 = c0_v8f64_fma(vsc, c0_v8f64_loadu(src + i + 8ULL),
                              c0_v8f64_loadu(dst + i + 8ULL));
      c0_v8f64_storeu(dst + i, d0);
      c0_v8f64_storeu(dst + i + 8ULL, d1);
      i = i + 16ULL;
    }
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v8f64 d0 = c0_v8f64_fma(vsc, c0_v8f64_loadu(src + i), c0_v8f64_loadu(dst + i));
      c0_v8f64_storeu(dst + i, d0);
      i = i + 8ULL;
    }
  } else if (n >= 128ULL) {
    v4f64 vsc = c0_v4f64_splat(scale);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i), c0_v4f64_loadu(dst + i));
      v4f64 d1 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i + 4ULL),
                              c0_v4f64_loadu(dst + i + 4ULL));
      c0_v4f64_storeu(dst + i, d0);
      c0_v4f64_storeu(dst + i + 4ULL, d1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i), c0_v4f64_loadu(dst + i));
      c0_v4f64_storeu(dst + i, d0);
      i = i + 4ULL;
    }
  } else {
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      dst[i] = c0_f64_fma(scale, src[i], dst[i]);
      dst[i + 1ULL] = c0_f64_fma(scale, src[i + 1ULL], dst[i + 1ULL]);
      dst[i + 2ULL] = c0_f64_fma(scale, src[i + 2ULL], dst[i + 2ULL]);
      dst[i + 3ULL] = c0_f64_fma(scale, src[i + 3ULL], dst[i + 3ULL]);
      i = i + 4ULL;
    }
  }
  while (i < n) {
    dst[i] = c0_f64_fma(scale, src[i], dst[i]);
    i = i + 1ULL;
  }
#else
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    dst[i] = dst[i] + scale * src[i];
    dst[i + 1ULL] = dst[i + 1ULL] + scale * src[i + 1ULL];
    dst[i + 2ULL] = dst[i + 2ULL] + scale * src[i + 2ULL];
    dst[i + 3ULL] = dst[i + 3ULL] + scale * src[i + 3ULL];
    i = i + 4ULL;
  }
  while (i < n) {
    dst[i] = dst[i] + scale * src[i];
    i = i + 1ULL;
  }
#endif
}

/* 4. Sparse-aware residual refresh: r = y - X * beta */
BWEN_FN void bwen_vsolv_refresh_residual(const BwenProb *prob,
                                         const f64 *beta, f64 *r) {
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
      bwen_vsolv_axpy(r, prob->X + j * n, -bj, n);
    }
    j = j + 1ULL;
  }
}

/*
 * 5. Certified outward-rounded primal lower bound P_lo <= P(beta):
 *   - Verifies finiteness and box feasibility beta[j] in [lo[j], hi[j]].
 *   - Uses sparse residual accumulation + Rump/Higham error enclosure with
 *     subnormal-safe nonnegative clamping on every nonnegative term.
 *   - Zero-Real sound for GROUP_SGL via f64_sqrt_lo (l2sq_lo <= ||beta_g||_2^2).
 *   - Fails closed returning -Inf on infeasibility or non-finite intermediate.
 */
BWEN_FN f64 bwen_vsolv_primal_lower(const BwenProb *prob, const f64 *beta,
                                    f64 *work_2n) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *r_hat = work_2n;
  f64 *abs_hat = work_2n + n;

  u64 j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (!iv_is_finite(bj) || !(prob->lo[j] <= bj && bj <= prob->hi[j])) {
      return iv_ninf();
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
      while (k < n) {
        f64 pk = xj[k] * bj;
        r_hat[k] = r_hat[k] - pk;
        abs_hat[k] = abs_hat[k] + iv_abs(pk);
        k = k + 1ULL;
      }
    }
    j = j + 1ULL;
  }

  f64 coeff_hi = 0.0;
  f64 eta_term_hi = 0.0;
  if (nnz > 0ULL) {
    f64 kf = (f64)(nnz + 1ULL);
    f64 ku_hi = f64_mul_hi(kf, iv_u());
    f64 two_ku_hi = f64_mul_hi(2.0, ku_hi);
    f64 denom_lo = f64_sub_lo(1.0, two_ku_hi);
    if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
      return iv_ninf();
    }
    coeff_hi = f64_div_hi(ku_hi, denom_lo);
    eta_term_hi = f64_mul_hi((f64)nnz, iv_eta());
  }

  f64 r2_lo = 0.0;
  i = 0ULL;
  while (i < n) {
    f64 ri = r_hat[i];
    f64 ai = abs_hat[i];
    if (!iv_is_finite(ri) || !iv_is_finite(ai)) {
      return iv_ninf();
    }
    f64 r_abs_lo = iv_abs(ri);
    if (nnz > 0ULL) {
      f64 err_i = f64_add_hi(f64_mul_hi(coeff_hi, ai), eta_term_hi);
      if (!iv_is_finite(err_i)) {
        return iv_ninf();
      }
      r_abs_lo = f64_sub_lo(r_abs_lo, err_i);
      if (!iv_is_finite(r_abs_lo)) {
        return iv_ninf();
      }
    }
    if (r_abs_lo > 0.0) {
      f64 sq_lo = f64_mul_lo(r_abs_lo, r_abs_lo);
      if (iv_is_finite(sq_lo) && sq_lo > 0.0) {
        r2_lo = f64_add_lo(r2_lo, sq_lo);
        if (!iv_is_finite(r2_lo)) {
          return iv_ninf();
        }
        if (r2_lo < 0.0) {
          r2_lo = 0.0;
        }
      }
    }
    i = i + 1ULL;
  }
  f64 fit_lo = f64_mul_lo(0.5, r2_lo);
  if (!iv_is_finite(fit_lo)) {
    return iv_ninf();
  }
  if (fit_lo < 0.0) {
    fit_lo = 0.0;
  }

  f64 reg_lo = 0.0;
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    f64 l1_lo = 0.0;
    f64 l2sq_lo = 0.0;

    j = g0;
    while (j < g1) {
      f64 bj = beta[j];
      if (bj > 0.0 && prob->lam_pos[j] > 0.0) {
        f64 t = f64_mul_lo(prob->lam_pos[j], bj);
        if (iv_is_finite(t) && t > 0.0) {
          reg_lo = f64_add_lo(reg_lo, t);
        }
      } else if (bj < 0.0 && prob->lam_neg[j] > 0.0) {
        f64 t = f64_mul_lo(prob->lam_neg[j], -bj);
        if (iv_is_finite(t) && t > 0.0) {
          reg_lo = f64_add_lo(reg_lo, t);
        }
      }
      if (prob->rho[j] > 0.0 && bj != 0.0) {
        f64 b2 = f64_mul_lo(bj, bj);
        if (iv_is_finite(b2) && b2 > 0.0) {
          f64 rb2 = f64_mul_lo(prob->rho[j], b2);
          if (iv_is_finite(rb2) && rb2 > 0.0) {
            f64 t = f64_mul_lo(0.5, rb2);
            if (iv_is_finite(t) && t > 0.0) {
              reg_lo = f64_add_lo(reg_lo, t);
            }
          }
        }
      }
      if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
        f64 nl1 = f64_add_lo(l1_lo, iv_abs(bj));
        if (iv_is_finite(nl1) && nl1 > 0.0) {
          l1_lo = nl1;
        }
      } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
        f64 b2 = f64_mul_lo(bj, bj);
        if (iv_is_finite(b2) && b2 > 0.0) {
          f64 nl2 = f64_add_lo(l2sq_lo, b2);
          if (iv_is_finite(nl2) && nl2 > 0.0) {
            l2sq_lo = nl2;
          }
        }
      }
      if (!iv_is_finite(reg_lo)) {
        return iv_ninf();
      }
      j = j + 1ULL;
    }

    if (kd == BWEN_KIND_ELITIST && gw > 0.0 && l1_lo > 0.0) {
      f64 l1_sq = f64_mul_lo(l1_lo, l1_lo);
      if (iv_is_finite(l1_sq) && l1_sq > 0.0) {
        f64 gl1 = f64_mul_lo(gw, l1_sq);
        if (iv_is_finite(gl1) && gl1 > 0.0) {
          f64 t = f64_mul_lo(0.5, gl1);
          if (iv_is_finite(t) && t > 0.0) {
            reg_lo = f64_add_lo(reg_lo, t);
          }
        }
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0 && l2sq_lo > 0.0) {
      f64 sn_lo = f64_sqrt_lo(l2sq_lo);
      if (iv_is_finite(sn_lo) && sn_lo > 0.0) {
        f64 t = f64_mul_lo(gw, sn_lo);
        if (iv_is_finite(t) && t > 0.0) {
          reg_lo = f64_add_lo(reg_lo, t);
        }
      }
    }
    if (!iv_is_finite(reg_lo)) {
      return iv_ninf();
    }
    g = g + 1ULL;
  }

  f64 P_lo = f64_add_lo(fit_lo, reg_lo);
  if (!iv_is_finite(P_lo)) {
    return iv_ninf();
  }
  return P_lo;
}

/*
 * 6. Precompute column norms and certified upper bounds:
 *   - col_norm2[j]  ~= ||X_j||_2^2 via bwen_vsolv_dot
 *   - col_norm_hi[j] >= ||X_j||_2 via iv_norm2_sq_f64 + f64_sqrt_hi
 *   - grp_frob[g]    >= ||X_g||_F^2 >= ||X_g||_2^2 via f64_mul_hi + f64_add_hi
 */
BWEN_FN bool bwen_vsolv_precompute_norms(const BwenProb *prob,
                                         BwenVsolvState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  f64 eta_n = iv_pinf();
  f64 inv_1mc_hi = iv_pinf();
  if (iv_is_finite(denom_lo) && denom_lo > 0.0) {
    f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
    eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
    f64 one_m_c_lo = f64_sub_lo(1.0, coeff_hi);
    if (iv_is_finite(one_m_c_lo) && one_m_c_lo > 0.0) {
      inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
    }
  }
  bool have_bound = iv_is_finite(inv_1mc_hi) && iv_is_finite(eta_n);

  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    f64 c2 = bwen_vsolv_dot(xj, xj, n);
    if (!iv_is_finite(c2) || c2 < 0.0) {
      return false;
    }
    st->col_norm2[j] = c2;
    f64 cn_hi = iv_pinf();
    if (have_bound) {
      f64 c2_hi = f64_mul_hi(inv_1mc_hi, f64_add_hi(c2, eta_n));
      f64 s_hi = f64_sqrt_hi(c2_hi);
      if (iv_is_finite(s_hi)) {
        cn_hi = s_hi;
      }
    }
    st->col_norm_hi[j] = cn_hi;
    j = j + 1ULL;
  }

  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    f64 frob_hi = 0.0;
    j = g0;
    while (j < g1) {
      f64 cn = st->col_norm_hi[j];
      f64 sq_hi = f64_mul_hi(cn, cn);
      frob_hi = f64_add_hi(frob_hi, sq_hi);
      j = j + 1ULL;
    }
    st->grp_frob[g] = iv_is_finite(frob_hi) ? frob_hi : iv_pinf();
    g = g + 1ULL;
  }
  return true;
}

/*
 * 7. Standalone exact duplicate-free covering CCD cycle over j = 0 .. p-1.
 * Refreshes residual at entry for zero inter-cycle drift.
 */
BWEN_FN f64 bwen_vsolv_monotone_ccd_cycle(const BwenProb *prob, f64 *beta,
                                          f64 *r, const f64 *col_norm2) {
  u64 n = prob->n;
  u64 p = prob->p;
  bwen_vsolv_refresh_residual(prob, beta, r);
  f64 max_diff = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    f64 old_b = beta[j];
    f64 lj2 = col_norm2[j];
    f64 a_j = lj2 + prob->rho[j];
    f64 c_j = bwen_vsolv_dot(xj, r, n) + lj2 * old_b;
    f64 new_b = bwen_vsolv_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                            prob->lam_neg[j], prob->lo[j],
                                            prob->hi[j]);
    f64 diff = new_b - old_b;
    if (diff != 0.0) {
      beta[j] = new_b;
      bwen_vsolv_axpy(r, xj, -diff, n);
      f64 ad = iv_abs(diff);
      if (ad > max_diff) {
        max_diff = ad;
      }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

/* 8. Exact Tier-2 Elitist L_{1,2} (and BWEN block when eff_gw == 0) sweep */
BWEN_FN f64 bwen_vsolv_update_group_elitist(const BwenProb *prob,
                                            BwenVsolvState *st, u64 g) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u32 kd = bwen_grp_kind(prob, g);
  f64 eff_gw = (kd == BWEN_KIND_BWEN) ? 0.0 : bwen_grp_weight(prob, g);

  f64 s_g = 0.0;
  u64 j = g0;
  if (eff_gw > 0.0) {
    while (j < g1) {
      s_g = s_g + iv_abs(st->beta[j]);
      j = j + 1ULL;
    }
  }

  f64 max_diff = 0.0;
  j = g0;
  while (j < g1) {
    const f64 *xj = prob->X + j * n;
    f64 old_b = st->beta[j];
    f64 s_other = 0.0;
    if (eff_gw > 0.0) {
      s_other = s_g - iv_abs(old_b);
      if (s_other < 0.0) {
        s_other = 0.0;
      }
    }
    f64 lj2 = st->col_norm2[j];
    f64 a_j = lj2 + prob->rho[j] + eff_gw;
    f64 c_j = bwen_vsolv_dot(xj, st->r, n) + lj2 * old_b;
    f64 add_l1 = eff_gw * s_other;
    f64 new_b = bwen_vsolv_scalar_prox_step(c_j, a_j, prob->lam_pos[j] + add_l1,
                                            prob->lam_neg[j] + add_l1,
                                            prob->lo[j], prob->hi[j]);
    f64 diff = new_b - old_b;
    if (diff != 0.0) {
      st->beta[j] = new_b;
      bwen_vsolv_axpy(st->r, xj, -diff, n);
      if (eff_gw > 0.0) {
        s_g = s_other + iv_abs(new_b);
      }
      f64 ad = iv_abs(diff);
      if (ad > max_diff) {
        max_diff = ad;
      }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

/*
 * 9. Factored 52-step 1D bisection for heterogeneous-box / heterogeneous-rho
 * GROUP_SGL proximal block subproblem: finds t* = ||x(t*)||_2 in (0, t_hi].
 * Expects st->beta_tmp[g0..g1) to hold grad_neg = X_g^T r.
 */
BWEN_FN f64 bwen_vsolv_sgl_bisect_t(const BwenProb *prob,
                                    const BwenVsolvState *st, u64 g,
                                    f64 Lg, f64 t_hi) {
  if (!iv_is_finite(t_hi) || !(t_hi > 0.0)) {
    return 0.0;
  }
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  const f64 *grad_neg = st->beta_tmp + g0;

  f64 lo_t = 0.0;
  f64 hi_t = t_hi;
  u32 bi = 0u;
  while (bi < 52u) {
    f64 tm = 0.5 * (lo_t + hi_t);
    if (tm <= lo_t || tm >= hi_t || !(tm > 0.0)) {
      break;
    }
    f64 x2 = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
      f64 xj_v = bwen_vsolv_scalar_prox_step(zj, Lg + prob->rho[j] + gw / tm,
                                             prob->lam_pos[j], prob->lam_neg[j],
                                             prob->lo[j], prob->hi[j]);
      x2 = x2 + xj_v * xj_v;
      j = j + 1ULL;
    }
    if (c0_f64_sqrt(x2) > tm) {
      lo_t = tm;
    } else {
      hi_t = tm;
    }
    bi = bi + 1u;
  }
  return 0.5 * (lo_t + hi_t);
}

/*
 * 10. Clean proximal-gradient block update for GROUP_SGL using certified
 * sound majorization Lipschitz constant Lg = st->grp_frob[g] >= ||X_g||_F^2.
 */
BWEN_FN f64 bwen_vsolv_update_group_sgl(const BwenProb *prob,
                                        BwenVsolvState *st, u64 g) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  if (gw == 0.0) {
    return bwen_vsolv_update_group_elitist(prob, st, g);
  }
  if (g1 - g0 == 1ULL) {
    u64 j = g0;
    const f64 *xj = prob->X + j * n;
    f64 old_b = st->beta[j];
    f64 lj2 = st->col_norm2[j];
    f64 a_j = lj2 + prob->rho[j];
    f64 c_j = bwen_vsolv_dot(xj, st->r, n) + lj2 * old_b;
    f64 new_b = bwen_vsolv_scalar_prox_step(c_j, a_j, prob->lam_pos[j] + gw,
                                            prob->lam_neg[j] + gw,
                                            prob->lo[j], prob->hi[j]);
    f64 diff = new_b - old_b;
    if (diff != 0.0) {
      st->beta[j] = new_b;
      bwen_vsolv_axpy(st->r, xj, -diff, n);
    }
    return iv_abs(diff);
  }

  f64 Lg = st->grp_frob[g];
  if (!iv_is_finite(Lg) || Lg < 0.0) {
    return 0.0;
  }
  bool uniform_unb = (Lg > 0.0);
  bool zero_in_box = true;
  f64 rho0 = prob->rho[g0];
  f64 *grad_neg = st->beta_tmp + g0;
  f64 s_sq = 0.0;
  f64 t_hi_sq = 0.0;

  u64 j = g0;
  while (j < g1) {
    if (prob->rho[j] != rho0 || iv_is_finite(prob->lo[j]) ||
        iv_is_finite(prob->hi[j])) {
      uniform_unb = false;
    }
    if (prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
      zero_in_box = false;
    }
    f64 gj = (Lg > 0.0) ? bwen_vsolv_dot(prob->X + j * n, st->r, n) : 0.0;
    grad_neg[j - g0] = gj;
    f64 zj = Lg * st->beta[j] + gj;
    f64 sj = 0.0;
    if (zj > prob->lam_pos[j]) {
      sj = zj - prob->lam_pos[j];
    } else if (zj < -prob->lam_neg[j]) {
      sj = zj + prob->lam_neg[j];
    }
    s_sq = s_sq + sj * sj;
    f64 x_inf = bwen_vsolv_scalar_prox_step(zj, Lg + prob->rho[j],
                                            prob->lam_pos[j], prob->lam_neg[j],
                                            prob->lo[j], prob->hi[j]);
    t_hi_sq = t_hi_sq + x_inf * x_inf;
    j = j + 1ULL;
  }

  f64 s_norm = c0_f64_sqrt(s_sq);
  f64 t_hi = c0_f64_sqrt(t_hi_sq);
  f64 scale = 0.0;
  f64 t_star = 0.0;
  if (uniform_unb) {
    if (s_norm > gw) {
      scale = (1.0 - gw / s_norm) / (Lg + rho0);
    }
  } else if (Lg > 0.0 && !(zero_in_box && s_norm <= gw) && t_hi > 0.0) {
    t_star = bwen_vsolv_sgl_bisect_t(prob, st, g, Lg, t_hi);
  }

  f64 max_diff = 0.0;
  j = g0;
  while (j < g1) {
    f64 old_b = st->beta[j];
    f64 nb = 0.0;
    if (uniform_unb) {
      f64 zj = Lg * old_b + grad_neg[j - g0];
      f64 sj = 0.0;
      if (zj > prob->lam_pos[j]) {
        sj = zj - prob->lam_pos[j];
      } else if (zj < -prob->lam_neg[j]) {
        sj = zj + prob->lam_neg[j];
      }
      nb = scale * sj;
    } else if (t_star > 0.0) {
      f64 zj = Lg * old_b + grad_neg[j - g0];
      nb = bwen_vsolv_scalar_prox_step(zj, Lg + prob->rho[j] + gw / t_star,
                                       prob->lam_pos[j], prob->lam_neg[j],
                                       prob->lo[j], prob->hi[j]);
    } else {
      nb = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    }
    f64 diff = nb - old_b;
    if (diff != 0.0) {
      st->beta[j] = nb;
      bwen_vsolv_axpy(st->r, prob->X + j * n, -diff, n);
      f64 ad = iv_abs(diff);
      if (ad > max_diff) {
        max_diff = ad;
      }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

/* 11. Monotone covering sweep across all Tier-1 coords or all Tier-2 blocks */
BWEN_FN f64 bwen_vsolv_monotone_block_cycle(const BwenProb *prob,
                                            BwenVsolvState *st) {
  if (prob->n_groups == 0ULL) {
    return bwen_vsolv_monotone_ccd_cycle(prob, st->beta, st->r, st->col_norm2);
  }
  bwen_vsolv_refresh_residual(prob, st->beta, st->r);
  u64 ng = bwen_eff_n_groups(prob);
  f64 max_diff = 0.0;
  u64 g = 0ULL;
  while (g < ng) {
    u32 kd = bwen_grp_kind(prob, g);
    f64 d = 0.0;
    if (kd == BWEN_KIND_GROUP_SGL) {
      d = bwen_vsolv_update_group_sgl(prob, st, g);
    } else {
      d = bwen_vsolv_update_group_elitist(prob, st, g);
    }
    if (d > max_diff) {
      max_diff = d;
    }
    g = g + 1ULL;
  }
  return max_diff;
}

/* 12. Snap certified screened coordinates to exact optimal values */
BWEN_FN bool bwen_vsolv_apply_screen_pins(const BwenProb *prob,
                                          BwenVsolvState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  bool any_changed = false;
  u64 j = 0ULL;
  while (j < p) {
    u8 sc = st->screen[j];
    if (sc != BWEN_SCREEN_ACTIVE) {
      f64 target = 0.0;
      if (sc == BWEN_SCREEN_LO) {
        target = prob->lo[j];
      } else if (sc == BWEN_SCREEN_HI) {
        target = prob->hi[j];
      }
      f64 diff = target - st->beta[j];
      if (diff != 0.0) {
        st->beta[j] = target;
        bwen_vsolv_axpy(st->r, prob->X + j * n, -diff, n);
        any_changed = true;
      }
    }
    j = j + 1ULL;
  }
  return any_changed;
}

/* 13. Initialize BwenVsolvState carving disjoint 8-byte-aligned arrays */
BWEN_FN bool bwen_vsolv_init_state(const BwenProb *prob, u8 *work,
                                   u64 wlen, BwenVsolvState *st) {
  if (prob == NULL || work == NULL || st == NULL) {
    return false;
  }
  if ((((u64)work | wlen) & 7ULL) != 0ULL) {
    return false;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  u64 need = bwen_vsolv_work_bytes(n, p, prob->n_groups);
  if (need == 0ULL || wlen < need) {
    return false;
  }

  u64 off = BWEN_OUT_HDR_BYTES;
  st->beta = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->theta = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->screen = (u8 *)(work + off);
  off = off + bwen_align8(p);

  /* Skip prob/cfg/st struct slots reserved in wire entrypoint */
  off = off + bwen_align8((u64)sizeof(BwenProb));
  off = off + bwen_align8((u64)sizeof(BwenVsolvCfg));
  off = off + bwen_align8((u64)sizeof(BwenVsolvState));

  st->col_norm2 = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->col_norm_hi = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->grp_frob = (f64 *)(work + off);
  off = off + ng * 8ULL;
  st->r = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  st->beta_prev = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->beta_tmp = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->r_tmp = (f64 *)(work + off);

  st->iters = 0ULL;
  st->cert.D_lo = iv_ninf();
  st->cert.P_hi = iv_pinf();
  st->cert.gap_hi = iv_pinf();
  st->cert.rad_hi = iv_pinf();
  st->cert.tmp_lo = 0.0;
  st->cert.tmp_hi = 0.0;
  st->cert.certified = 0ULL;
  st->cert.screened_count = 0ULL;
  st->cert.err_code = BWEN_OK;
  return true;
}

/*
 * 14. Certified warm-start fast exit & interval safeguard gate:
 *   - Attempts 0-cycle certification by refreshing residual & rescaling dual
 *     (note warm_start == 2u's direct (beta, theta) check already ran in solve_core).
 *   - Otherwise evaluates certified P_lo(beta_0) and P_hi(beta_prop); keeps
 *     st->beta iff box-feasible and P_hi(beta_prop) <= P_lo(beta_0), else
 *     rolls back st->beta := beta_0 (zero-clamped to [lo, hi]).
 */
BWEN_FN bool bwen_vsolv_safeguarded_start(const BwenProb *prob,
                                          const BwenVsolvCfg *cfg,
                                          BwenVsolvState *st) {
  bwen_vsolv_refresh_residual(prob, st->beta, st->r);
  if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
      bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                st->work_2n, &st->cert)) {
    return true;
  }

  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    st->beta_prev[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    j = j + 1ULL;
  }

  f64 P_lo_0 = bwen_vsolv_primal_lower(prob, st->beta_prev, st->work_2n);
  bool ok_hi = bwen_primal_upper(prob, st->beta, st->work_2n, &st->cert);
  if (!(iv_is_finite(P_lo_0) && ok_hi && st->cert.P_hi <= P_lo_0)) {
    j = 0ULL;
    while (j < p) {
      st->beta[j] = st->beta_prev[j];
      j = j + 1ULL;
    }
  }
  return false;
}

/*
 * 15. Core safeguarded monotone solver + independent a posteriori certification.
 * Returns true iff independently certified gap_hi <= cfg->tol.
 */
BWEN_FN bool bwen_vsolv_solve_core(const BwenProb *prob,
                                   const BwenVsolvCfg *cfg,
                                   BwenVsolvState *st) {
  if (!bwen_validate_prob(prob) || cfg == NULL || st == NULL) {
    if (st != NULL) {
      st->cert.err_code = BWEN_ERR_BAD_PROB;
    }
    return false;
  }
  if (!iv_is_finite(cfg->tol) || !(cfg->tol >= 0.0)) {
    st->cert.err_code = BWEN_ERR_BAD_PROB;
    return false;
  }

  u64 p = prob->p;
  u64 max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters;
  u64 check_freq = (cfg->check_freq == 0u) ? 10ULL : (u64)cfg->check_freq;
  st->iters = 0ULL;

  u64 j = 0ULL;
  while (j < p) {
    st->screen[j] = BWEN_SCREEN_ACTIVE;
    if (cfg->warm_start == 0u) {
      st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    }
    j = j + 1ULL;
  }

  /* Fast 0-cycle exit on warm_start == 2u: skip bwen_vsolv_precompute_norms! */
  if (cfg->warm_start == 2u) {
    if (bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                  st->work_2n, &st->cert)) {
      return true;
    }
  }

  if (!bwen_vsolv_precompute_norms(prob, st)) {
    st->cert.err_code = BWEN_ERR_PRIMAL_NONFIN;
    return false;
  }

  if (cfg->warm_start != 0u) {
    if (bwen_vsolv_safeguarded_start(prob, cfg, st)) {
      return true;
    }
  } else {
    bwen_vsolv_refresh_residual(prob, st->beta, st->r);
    if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
        bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                  st->work_2n, &st->cert)) {
      return true;
    }
  }

  u64 since_chk = 0ULL;
  while (st->iters < max_iters) {
    f64 md = bwen_vsolv_monotone_block_cycle(prob, st);
    st->iters = st->iters + 1ULL;
    since_chk = since_chk + 1ULL;
    if (since_chk >= check_freq || md <= 1e-15) {
      since_chk = 0ULL;
      bwen_vsolv_refresh_residual(prob, st->beta, st->r);
      if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
          bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                    st->work_2n, &st->cert)) {
        return true;
      }
    }
  }

  bwen_vsolv_refresh_residual(prob, st->beta, st->r);
  if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
    return bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                     st->work_2n, &st->cert);
  }
  return false;
}

/*
 * 16. Arena-safe zero-copy BWN1 parser (skips pointer NULL / alignment bit-checks;
 *     checks lengths & wire header integrity for QbeCallSpec arena callers).
 */
BWEN_FN bool bwen_vsolv_parse_prob_arena(const u8 *buf, u64 blen,
                                         BwenProb *prob_out) {
  if (prob_out == NULL || blen < BWEN_WIRE_HDR_BYTES || (blen & 7ULL) != 0ULL) {
    return false;
  }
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

/*
 * 17. Arena-safe BwenVsolvState initializer (skips pointer NULL / alignment bit-checks;
 *     checks only wlen multiple-of-8 and sufficient scratch capacity).
 */
BWEN_FN bool bwen_vsolv_init_state_arena(const BwenProb *prob, u8 *work,
                                         u64 wlen, BwenVsolvState *st) {
  if (prob == NULL || st == NULL || (wlen & 7ULL) != 0ULL) {
    return false;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  u64 need = bwen_vsolv_work_bytes(n, p, prob->n_groups);
  if (need == 0ULL || wlen < need) {
    return false;
  }

  u64 off = BWEN_OUT_HDR_BYTES;
  st->beta = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->theta = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->screen = (u8 *)(work + off);
  off = off + bwen_align8(p);

  off = off + bwen_align8((u64)sizeof(BwenProb));
  off = off + bwen_align8((u64)sizeof(BwenVsolvCfg));
  off = off + bwen_align8((u64)sizeof(BwenVsolvState));

  st->col_norm2 = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->col_norm_hi = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->grp_frob = (f64 *)(work + off);
  off = off + ng * 8ULL;
  st->r = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  st->beta_prev = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->beta_tmp = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->r_tmp = (f64 *)(work + off);

  st->iters = 0ULL;
  st->cert.D_lo = iv_ninf();
  st->cert.P_hi = iv_pinf();
  st->cert.gap_hi = iv_pinf();
  st->cert.rad_hi = iv_pinf();
  st->cert.tmp_lo = 0.0;
  st->cert.tmp_hi = 0.0;
  st->cert.certified = 0ULL;
  st->cert.screened_count = 0ULL;
  st->cert.err_code = BWEN_OK;
  return true;
}

/*
 * 18. Arena 6-arg flat-bytes entrypoint (zero pointer NULL / alignment bit-checks;
 *     QbeCallSpec guarantees disjoint non-wrapping arena buffers).
 */
BWEN_FN u64 bwen_verified_solve_arena(const u8 *prob_buf, u64 plen,
                                      const u8 *aux_buf, u64 alen,
                                      u8 *work, u64 wlen) {
  if (wlen < BWEN_OUT_HDR_BYTES || (wlen & 7ULL) != 0ULL) {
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

  if (alen > 0ULL && (alen & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (plen < BWEN_WIRE_HDR_BYTES || (plen & 7ULL) != 0ULL) {
    return 0ULL;
  }

  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_rd_u64(prob_buf, 32ULL);
  if (bwen_prob_bytes_size(n, p, ng) != plen) {
    return 0ULL;
  }
  u64 need = bwen_vsolv_work_bytes(n, p, ng);
  if (need == 0ULL || wlen < need) {
    return 0ULL;
  }

  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 cfg_sz = bwen_align8((u64)sizeof(BwenVsolvCfg));

  BwenProb *prob = (BwenProb *)(work + hdr_and_out);
  BwenVsolvCfg *cfg = (BwenVsolvCfg *)(work + hdr_and_out + prob_sz);
  BwenVsolvState *st = (BwenVsolvState *)(work + hdr_and_out + prob_sz + cfg_sz);

  if (!bwen_vsolv_parse_prob_arena(prob_buf, plen, prob)) {
    return 0ULL;
  }

  cfg->tol = 1e-10;
  cfg->max_iters = 5000ULL;
  cfg->enable_screen = 1u;
  cfg->check_freq = 10u;
  cfg->warm_start = 0u;
  cfg->reserved = 0u;

  if (alen >= 8ULL) {
    cfg->tol = bwen_rd_f64(aux_buf, 0ULL);
  }
  if (alen >= 16ULL) {
    u64 mi = bwen_rd_u64(aux_buf, 8ULL);
    if (mi > 0ULL) {
      cfg->max_iters = mi;
    }
  }
  if (alen >= 24ULL) {
    u64 fm = bwen_rd_u64(aux_buf, 16ULL);
    cfg->enable_screen = ((fm & 0x100ULL) == 0ULL) ? 1u : 0u;
    u32 cf = (u32)((fm >> 16ULL) & 0xFFFFULL);
    if (cf > 0u) {
      cfg->check_freq = cf;
    }
  }

  if (!bwen_vsolv_init_state_arena(prob, work, wlen, st)) {
    return 0ULL;
  }

  if (alen >= 24ULL + p * 8ULL) {
    cfg->warm_start = 1u;
    u64 j = 0ULL;
    while (j < p) {
      st->beta[j] = bwen_rd_f64(aux_buf, 24ULL + j * 8ULL);
      j = j + 1ULL;
    }
    if (alen >= 24ULL + p * 8ULL + n * 8ULL) {
      cfg->warm_start = 2u;
      u64 i = 0ULL;
      while (i < n) {
        st->theta[i] = bwen_rd_f64(aux_buf, 24ULL + p * 8ULL + i * 8ULL);
        i = i + 1ULL;
      }
    }
  }

  bool final_cert = bwen_vsolv_solve_core(prob, cfg, st);
  if (final_cert && cfg->enable_screen != 0u &&
      !(cfg->warm_start == 2u && st->iters == 0ULL) &&
      iv_is_finite(st->cert.rad_hi)) {
    u64 j = 0ULL;
    while (j < p) {
      st->beta_prev[j] = st->beta[j];
      st->screen[j] = BWEN_SCREEN_ACTIVE;
      j = j + 1ULL;
    }
    bwen_cert_screen(prob, st->theta, st->col_norm_hi, st->screen, &st->cert);
    if (bwen_vsolv_apply_screen_pins(prob, st)) {
      f64 saved_D_lo = st->cert.D_lo;
      f64 saved_P_hi = st->cert.P_hi;
      f64 saved_gap_hi = st->cert.gap_hi;
      f64 saved_rad_hi = st->cert.rad_hi;
      u64 saved_cert = st->cert.certified;
      u64 saved_err = st->cert.err_code;
      if (!bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                     st->work_2n, &st->cert)) {
        u64 i = 0ULL;
        while (i < n) {
          st->r_tmp[i] = st->theta[i];
          i = i + 1ULL;
        }
        bwen_vsolv_refresh_residual(prob, st->beta, st->r);
        bool pin_cert = false;
        if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
          pin_cert = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                               st->work_2n, &st->cert);
        }
        if (!pin_cert) {
          j = 0ULL;
          while (j < p) {
            st->beta[j] = st->beta_prev[j];
            j = j + 1ULL;
          }
          i = 0ULL;
          while (i < n) {
            st->theta[i] = st->r_tmp[i];
            i = i + 1ULL;
          }
          st->cert.D_lo = saved_D_lo;
          st->cert.P_hi = saved_P_hi;
          st->cert.gap_hi = saved_gap_hi;
          st->cert.rad_hi = saved_rad_hi;
          st->cert.certified = saved_cert;
          st->cert.err_code = saved_err;
        }
      }
    }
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

/*
 * 19. Canonical 6-arg flat-bytes entrypoint matching BWN1 + aux protocol (C/ABI
 *     wrapper preserving NULL and 8-byte alignment checks before delegating to
 *     bwen_verified_solve_arena).
 */
BWEN_FN u64 bwen_vsolv_solve_and_check_bytes(const u8 *prob_buf, u64 plen,
                                             const u8 *aux_buf, u64 alen,
                                             u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (prob_buf == NULL ||
      (alen > 0ULL && (aux_buf == NULL || (((u64)aux_buf | alen) & 7ULL) != 0ULL)) ||
      plen < BWEN_WIRE_HDR_BYTES || (((u64)prob_buf | plen) & 7ULL) != 0ULL) {
    bwen_wr_u64(work, 0ULL, 0ULL);
    bwen_wr_f64(work, 8ULL, iv_ninf());
    bwen_wr_f64(work, 16ULL, iv_pinf());
    bwen_wr_f64(work, 24ULL, iv_pinf());
    bwen_wr_u64(work, 32ULL, 0ULL);
    bwen_wr_u64(work, 40ULL, 0ULL);
    bwen_wr_u64(work, 48ULL, 0ULL);
    bwen_wr_u64(work, 56ULL, 0ULL);
    return 0ULL;
  }
  return bwen_verified_solve_arena(prob_buf, plen, aux_buf, alen, work, wlen);
}

#endif /* LEANQBE_NUMOPT_BWEN_VERIFIED_SOLVER_H */
