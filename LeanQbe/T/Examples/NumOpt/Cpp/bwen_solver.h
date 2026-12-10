#ifndef LEANQBE_NUMOPT_BWEN_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_SOLVER_H

/*
 * bwen_solver.h - Drop-in dual-compiled C0++/C++17 multi-tier solver for unified
 * Tier 1 (BWEN) and Tier 2 (ELITIST_L12, GROUP_SGL_L2) convex optimization.
 *
 * Architecture:
 *   - Fast Tier: Single-pass RN-even outer gap/screening/KKT + Celer dual
 *     extrapolation (K <= 5 residuals, fused 2-vector dot) + compact working-set
 *     convergence (gap_ws <= 0.3 * global_gap) + compact working-set-only primal
 *     Anderson (m <= 5, dim |W|) + smart lazy active-set Gram updates (O(|W|)) +
 *     lazy group spectral norms + guarded c0_f64_fma for LeanQbe C0.
 *   - Safeguarded Monotone Tier: Standalone duplicate-free covering sweep
 *     `bwen_monotone_ccd_cycle` (and `bwen_monotone_block_cycle` for Tier 2).
 *     Every outer epoch enforces monotone primal descent: if the fast tier fails
 *     to strictly decrease P (or when anderson_m == 0), reverts to beta_prev and
 *     runs an exact monotone cycle, matching `BwenConvergence`.
 *   - Certified Exit: Independent a posteriori certification via `bwen_checker.h`
 *     (`bwen_check_cert` + `bwen_cert_screen`).
 *
 * Strictly obeys LeanQbe C0/C0++ rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, 0 comma-separated decls, braced if/while, <= 100 cols.
 */

#include "bwen_checker.h"

#define BWEN_AA_MAX_M       5u
#define BWEN_AA_MAX_WS    600ULL
#define BWEN_COV_MAX_CAP   96ULL

typedef struct {
  f64 tol;
  u64 max_iters;
  u32 anderson_m;
  u32 enable_screen;
  u32 check_freq;
  u32 warm_start;
} BwenSolveCfg;

/* Exact 264-byte layout matching Cases.lean bwenSolverWorkBytes (464 = 64+104+32+264) */
typedef struct {
  BwenCertOut cert;
  f64 *beta;
  f64 *theta;
  u8 *screen;
  f64 *col_norm2;
  f64 *col_norm_hi;
  f64 *grp_lip;
  f64 *grp_frob;
  f64 *r;
  f64 *work_2n;
  f64 *beta_prev;
  f64 *beta_tmp;
  f64 *r_tmp;
  u8 *ws_grp;
  u8 *ws_coord;
  u8 *extra_pool;
  f64 *aa_mat;
  f64 *v_r;
  u64 *ws_list;
  u64 extra_bytes;
  u64 ws_len;
  u64 iters;
  f64 alpha_tmp;
  u32 aa_cap;
  u32 aa_len;
  u32 r_hist_len;
  u32 dual_k_cap;
} BwenSolveState;

/* Core minimum scratch size (m == 0), byte-identical to Cases.lean */
BWEN_FN u64 bwen_solver_core_bytes(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return 0ULL;
  }
  u64 ng = (n_groups == 0ULL) ? 1ULL : n_groups;
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + p * 8ULL;                                 /* beta */
  sz = sz + n * 8ULL;                                 /* theta */
  sz = sz + bwen_align8(p);                           /* screen */
  sz = sz + bwen_align8((u64)sizeof(BwenProb));       /* prob */
  sz = sz + bwen_align8((u64)sizeof(BwenSolveCfg));   /* cfg */
  sz = sz + bwen_align8((u64)sizeof(BwenSolveState)); /* st */
  sz = sz + p * 8ULL;                                 /* col_norm2 */
  sz = sz + p * 8ULL;                                 /* col_norm_hi */
  sz = sz + ng * 8ULL;                                /* grp_lip */
  sz = sz + ng * 8ULL;                                /* grp_frob */
  sz = sz + n * 8ULL;                                 /* r */
  sz = sz + 2ULL * n * 8ULL;                          /* work_2n */
  sz = sz + p * 8ULL;                                 /* beta_prev */
  sz = sz + p * 8ULL;                                 /* beta_tmp */
  sz = sz + n * 8ULL;                                 /* r_tmp */
  sz = sz + bwen_align8(ng);                          /* ws_grp */
  sz = sz + bwen_align8(p);                           /* ws_coord */
  return sz;
}

/*
 * Exact scratch size in bytes for bwen_solve_and_check_bytes / bwen_solve_buf.
 * Byte-identical to Cases.lean bwenSolverWorkBytes for all m == 0 and all n <= p.
 * For n > p with m > 0, requests extra space for dual extrapolation + Gram cache.
 */
BWEN_FN u64 bwen_solver_work_bytes(u64 n, u64 p, u64 n_groups,
                                   u32 anderson_m) {
  u64 sz = bwen_solver_core_bytes(n, p, n_groups);
  if (sz == 0ULL) {
    return 0ULL;
  }
  u64 m = (anderson_m > BWEN_AA_MAX_M) ? (u64)BWEN_AA_MAX_M : (u64)anderson_m;
  if (m > 0ULL) {
    u64 std_extra = (2ULL * (m + 1ULL) * p + m * m + 2ULL * m) * 8ULL;
    if (n > p) {
      u64 cap_d = (p < 512ULL) ? p : 512ULL;
      u64 cov_words = BWEN_COV_MAX_CAP * BWEN_COV_MAX_CAP + BWEN_COV_MAX_CAP;
      u64 aa_words = (2ULL * (m + 1ULL) + 2ULL) * cap_d;
      u64 n_extra = (3ULL * p + 35ULL + 7ULL * n + cov_words + aa_words) * 8ULL;
      if (n_extra > std_extra) {
        std_extra = n_extra;
      }
    }
    sz = sz + std_extra;
  }
  return sz;
}

/* Deterministic extra-pool layout helpers (all carved inside st->extra_pool) */
BWEN_FN u64 bwen_pool_mat_bytes(u64 extra_bytes, u64 p) {
  u64 full_mat = 35ULL * 8ULL;
  if (extra_bytes >= full_mat + 3ULL * p * 8ULL) {
    return full_mat;
  }
  return 0ULL;
}

BWEN_FN u64 bwen_pool_dual_off(u64 p) {
  return 35ULL * 8ULL + 3ULL * p * 8ULL;
}

BWEN_FN u32 bwen_pool_dual_k(const BwenSolveState *st, u64 n, u64 p) {
  u64 base = bwen_pool_dual_off(p);
  if (st->extra_pool == NULL || st->extra_bytes < base) {
    return 0u;
  }
  u64 rem = st->extra_bytes - base;
  if (rem >= 7ULL * n * 8ULL) {
    return 5u;
  }
  if (rem >= 4ULL * n * 8ULL) {
    return 2u;
  }
  return 0u;
}

BWEN_FN u64 bwen_pool_cov_off(const BwenSolveState *st, u64 n, u64 p) {
  u64 base = bwen_pool_dual_off(p);
  u64 dk = (u64)st->dual_k_cap;
  if (dk > 0ULL) {
    base = base + (dk + 2ULL) * n * 8ULL;
  }
  return base;
}

BWEN_FN u64 bwen_pool_cov_cap(const BwenProb *prob, const BwenSolveState *st) {
  if (prob->n_groups != 0ULL || prob->n < 256ULL || st->extra_pool == NULL) {
    return 0ULL;
  }
  u64 off = bwen_pool_cov_off(st, prob->n, prob->p);
  if (st->extra_bytes <= off) {
    return 0ULL;
  }
  u64 rem = st->extra_bytes - off;
  u64 aa_reserve = 14ULL * 64ULL * 8ULL;
  u64 c96 = (96ULL * 96ULL + 96ULL) * 8ULL;
  u64 c64 = (64ULL * 64ULL + 64ULL) * 8ULL;
  if (rem >= c96 + aa_reserve) {
    return 96ULL;
  }
  if (rem >= c64 + aa_reserve) {
    return 64ULL;
  }
  return 0ULL;
}

BWEN_FN u64 bwen_pool_aa_off(const BwenProb *prob, const BwenSolveState *st) {
  u64 off = bwen_pool_cov_off(st, prob->n, prob->p);
  u64 cc = bwen_pool_cov_cap(prob, st);
  if (cc > 0ULL) {
    off = off + (cc * cc + cc) * 8ULL;
  }
  return off;
}

BWEN_FN u64 bwen_pool_aa_max_dim(const BwenProb *prob, const BwenSolveState *st) {
  if (st->aa_cap == 0u || st->extra_pool == NULL) {
    return 0ULL;
  }
  u64 off = bwen_pool_aa_off(prob, st);
  if (st->extra_bytes <= off) {
    return 0ULL;
  }
  u64 rem = st->extra_bytes - off;
  u64 stride = (2ULL * ((u64)st->aa_cap + 1ULL) + 2ULL) * 8ULL;
  u64 d = rem / stride;
  if (d > prob->p) {
    d = prob->p;
  }
  if (d > BWEN_AA_MAX_WS) {
    d = BWEN_AA_MAX_WS;
  }
  return d;
}

/*
 * 4-way unrolled dot product:
 *   - Under LeanQbe C0: explicit c0_f64_fma -> hardware vfmadd231sd.
 *   - Under host GCC/Clang: clean mul+add so -O3 never calls libm fma()
 *     and -O3 -march=native auto-vectorizes cleanly to AVX2.
 */
BWEN_FN f64 bwen_fast_dot(const f64 *a, const f64 *b, u64 n) {
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 i = 0ULL;
  u64 n4 = n & ~3ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  while (i < n4) {
    s0 = c0_f64_fma(a[i], b[i], s0);
    s1 = c0_f64_fma(a[i + 1ULL], b[i + 1ULL], s1);
    s2 = c0_f64_fma(a[i + 2ULL], b[i + 2ULL], s2);
    s3 = c0_f64_fma(a[i + 3ULL], b[i + 3ULL], s3);
    i = i + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (i < n) {
    s = c0_f64_fma(a[i], b[i], s);
    i = i + 1ULL;
  }
  return s;
#else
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
#endif
}

/* Fused 2-vector dot product: computes <a, b0> and <a, b1> in ONE read of a */
BWEN_FN void bwen_fast_dot2(const f64 *a, const f64 *b0, const f64 *b1, u64 n,
                            f64 *o0, f64 *o1) {
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 t0 = 0.0;
  f64 t1 = 0.0;
  u64 i = 0ULL;
  u64 n2 = n & ~1ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  while (i < n2) {
    f64 a0 = a[i];
    f64 a1 = a[i + 1ULL];
    s0 = c0_f64_fma(a0, b0[i], s0);
    s1 = c0_f64_fma(a1, b0[i + 1ULL], s1);
    t0 = c0_f64_fma(a0, b1[i], t0);
    t1 = c0_f64_fma(a1, b1[i + 1ULL], t1);
    i = i + 2ULL;
  }
  f64 s = s0 + s1;
  f64 t = t0 + t1;
  while (i < n) {
    f64 ai = a[i];
    s = c0_f64_fma(ai, b0[i], s);
    t = c0_f64_fma(ai, b1[i], t);
    i = i + 1ULL;
  }
#else
  while (i < n2) {
    f64 a0 = a[i];
    f64 a1 = a[i + 1ULL];
    s0 = s0 + a0 * b0[i];
    s1 = s1 + a1 * b0[i + 1ULL];
    t0 = t0 + a0 * b1[i];
    t1 = t1 + a1 * b1[i + 1ULL];
    i = i + 2ULL;
  }
  f64 s = s0 + s1;
  f64 t = t0 + t1;
  while (i < n) {
    f64 ai = a[i];
    s = s + ai * b0[i];
    t = t + ai * b1[i];
    i = i + 1ULL;
  }
#endif
  o0[0ULL] = s;
  o1[0ULL] = t;
}

/* 4-way unrolled AXPY: dst[i] += scale * src[i] */
BWEN_FN void bwen_fast_axpy(f64 *dst, const f64 *src, f64 scale, u64 n) {
  u64 i = 0ULL;
  u64 n4 = n & ~3ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  while (i < n4) {
    dst[i] = c0_f64_fma(scale, src[i], dst[i]);
    dst[i + 1ULL] = c0_f64_fma(scale, src[i + 1ULL], dst[i + 1ULL]);
    dst[i + 2ULL] = c0_f64_fma(scale, src[i + 2ULL], dst[i + 2ULL]);
    dst[i + 3ULL] = c0_f64_fma(scale, src[i + 3ULL], dst[i + 3ULL]);
    i = i + 4ULL;
  }
  while (i < n) {
    dst[i] = c0_f64_fma(scale, src[i], dst[i]);
    i = i + 1ULL;
  }
#else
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

/* Exact residual refresh: r = y - X * beta (sparse-aware over beta[j] != 0) */
BWEN_FN void bwen_refresh_residual(const BwenProb *prob,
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
      bwen_fast_axpy(r, prob->X + j * n, -bj, n);
    }
    j = j + 1ULL;
  }
}

/* Fast RN-even primal objective evaluation (for monotone safeguard) */
BWEN_FN f64 bwen_eval_primal_fast(const BwenProb *prob,
                                  const f64 *beta, const f64 *r) {
  u64 n = prob->n;
  f64 obj = 0.5 * bwen_fast_dot(r, r, n);
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    f64 l1 = 0.0;
    f64 l2sq = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 bj = beta[j];
      if (bj > 0.0) {
        obj = obj + prob->lam_pos[j] * bj;
      } else if (bj < 0.0) {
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

/* Exact 1D scalar coordinate update with effective (lp, ln, rho_eff) */
static inline f64 bwen_scalar_prox_step(f64 c_j, f64 a_j, f64 lp, f64 ln,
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

/*
 * Standalone exact duplicate-free covering CCD cycle over j = 0 .. p-1.
 * Directly implements `ccdCycle` for the safeguarded monotone tier
 * (`BwenConvergence.certifiedSafeguarded_contractive_floor`).
 */
BWEN_FN f64 bwen_monotone_ccd_cycle(const BwenProb *prob, f64 *beta,
                                    f64 *r, const f64 *col_norm2) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 max_diff = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    f64 old_b = beta[j];
    f64 lj2 = col_norm2[j];
    f64 a_j = lj2 + prob->rho[j];
    f64 c_j = bwen_fast_dot(xj, r, n) + lj2 * old_b;
    f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                      prob->lam_neg[j], prob->lo[j], prob->hi[j]);
    f64 diff = new_b - old_b;
    if (diff != 0.0) {
      beta[j] = new_b;
      bwen_fast_axpy(r, xj, -diff, n);
      f64 ad = iv_abs(diff);
      if (ad > max_diff) {
        max_diff = ad;
      }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

/* Precompute column norms (with sound closed-form upper bound) and group Frobenius norms */
BWEN_FN bool bwen_precompute_norms(const BwenProb *prob,
                                   BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 nu_hi = f64_mul_hi((f64)(n + 1ULL), iv_u());
  f64 two_nu_hi = f64_mul_hi(2.0, nu_hi);
  f64 den_lo = f64_sub_lo(1.0, two_nu_hi);
  if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) {
    return false;
  }
  f64 eta_n = f64_mul_hi((f64)n, iv_eta());

  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    f64 c2 = bwen_fast_dot(xj, xj, n);
    if (!iv_is_finite(c2) || c2 < 0.0) {
      return false;
    }
    st->col_norm2[j] = c2;
    /* Every term x_i^2 >= 0 => exact ||x||_2^2 <= c2 / (1 - 2*(n+1)*u) + n*eta */
    f64 c2_hi = f64_add_hi(f64_div_hi(c2, den_lo), eta_n);
    st->col_norm_hi[j] = f64_sqrt_hi(c2_hi);
    if (!iv_is_finite(st->col_norm_hi[j])) {
      return false;
    }
    j = j + 1ULL;
  }

  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 frob = 0.0;
    j = g0;
    while (j < g1) {
      frob = frob + st->col_norm2[j];
      j = j + 1ULL;
    }
    st->grp_frob[g] = frob;
    /* Lazy spectral norm for GROUP_SGL: defer power iteration until group activates */
    if (kd == BWEN_KIND_GROUP_SGL && (g1 - g0) >= 2ULL && frob > 0.0) {
      st->grp_lip[g] = -1.0;
    } else {
      st->grp_lip[g] = frob;
    }
    g = g + 1ULL;
  }
  return true;
}

/* Lazy power iteration for tighter spectral norm ||X_g||_2^2 on GROUP_SGL blocks */
BWEN_FN f64 bwen_compute_grp_lip(const BwenProb *prob,
                                 BwenSolveState *st, u64 g) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u64 dg = g1 - g0;
  f64 frob = st->grp_frob[g];
  if (dg <= 1ULL || !(frob > 0.0)) {
    return frob;
  }
  f64 *v = st->beta_tmp + g0;
  f64 *u = st->r_tmp;
  f64 inv_s = 1.0 / c0_f64_sqrt((f64)dg);
  u64 k = 0ULL;
  while (k < dg) {
    v[k] = inv_s;
    k = k + 1ULL;
  }
  f64 eig = frob;
  u32 it = 0u;
  while (it < 16u) {
    u64 i = 0ULL;
    while (i < n) {
      u[i] = 0.0;
      i = i + 1ULL;
    }
    k = 0ULL;
    while (k < dg) {
      if (v[k] != 0.0) {
        bwen_fast_axpy(u, prob->X + (g0 + k) * n, v[k], n);
      }
      k = k + 1ULL;
    }
    f64 u2 = bwen_fast_dot(u, u, n);
    if (!(u2 > 0.0)) {
      eig = 0.0;
      break;
    }
    eig = u2;
    f64 w2 = 0.0;
    k = 0ULL;
    while (k < dg) {
      f64 wk = bwen_fast_dot(prob->X + (g0 + k) * n, u, n);
      v[k] = wk;
      w2 = w2 + wk * wk;
      k = k + 1ULL;
    }
    if (!(w2 > 0.0)) {
      break;
    }
    f64 inv_w = 1.0 / c0_f64_sqrt(w2);
    k = 0ULL;
    while (k < dg) {
      v[k] = v[k] * inv_w;
      k = k + 1ULL;
    }
    it = it + 1u;
  }
  f64 est = 1.02 * eig;
  if (est < 1e-12 * frob) {
    est = frob;
  }
  return (est < frob) ? est : frob;
}

/* Exact BWEN coordinate j update (respecting screen mask); returns |delta| */
BWEN_FN f64 bwen_update_coord_bwen(const BwenProb *prob,
                                   BwenSolveState *st, u64 j) {
  if (st->screen[j] != BWEN_SCREEN_ACTIVE) {
    return 0.0;
  }
  u64 n = prob->n;
  const f64 *xj = prob->X + j * n;
  f64 old_b = st->beta[j];
  f64 lj2 = st->col_norm2[j];
  f64 a_j = lj2 + prob->rho[j];
  f64 c_j = bwen_fast_dot(xj, st->r, n) + lj2 * old_b;
  f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                    prob->lam_neg[j], prob->lo[j], prob->hi[j]);
  f64 diff = new_b - old_b;
  if (diff != 0.0) {
    st->beta[j] = new_b;
    bwen_fast_axpy(st->r, xj, -diff, n);
  }
  return iv_abs(diff);
}

/* Exact scalar CCD update for ELITIST_L12 block g maintaining s_g = sum |beta_j| */
BWEN_FN f64 bwen_update_group_elitist(const BwenProb *prob,
                                      BwenSolveState *st, u64 g,
                                      u32 ignore_screen) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  if (gw == 0.0) {
    f64 md = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
        const f64 *xj = prob->X + j * n;
        f64 ob = st->beta[j];
        f64 lj2 = st->col_norm2[j];
        f64 cj = bwen_fast_dot(xj, st->r, n) + lj2 * ob;
        f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[j], prob->lam_pos[j],
                                       prob->lam_neg[j], prob->lo[j], prob->hi[j]);
        f64 d = nb - ob;
        if (d != 0.0) {
          st->beta[j] = nb;
          bwen_fast_axpy(st->r, xj, -d, n);
          f64 ad = iv_abs(d);
          if (ad > md) {
            md = ad;
          }
        }
      }
      j = j + 1ULL;
    }
    return md;
  }

  f64 s_g = 0.0;
  u64 j = g0;
  while (j < g1) {
    s_g = s_g + iv_abs(st->beta[j]);
    j = j + 1ULL;
  }

  f64 max_diff = 0.0;
  j = g0;
  while (j < g1) {
    if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
      const f64 *xj = prob->X + j * n;
      f64 old_b = st->beta[j];
      f64 s_other = s_g - iv_abs(old_b);
      if (s_other < 0.0) {
        s_other = 0.0;
      }
      f64 lj2 = st->col_norm2[j];
      f64 a_j = lj2 + prob->rho[j] + gw;
      f64 c_j = bwen_fast_dot(xj, st->r, n) + lj2 * old_b;
      f64 add_l1 = gw * s_other;
      f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j] + add_l1,
                                        prob->lam_neg[j] + add_l1,
                                        prob->lo[j], prob->hi[j]);
      f64 diff = new_b - old_b;
      if (diff != 0.0) {
        st->beta[j] = new_b;
        bwen_fast_axpy(st->r, xj, -diff, n);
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

/* Proximal block majorization update for GROUP_SGL_L2 block g (lazy Lip + fast skip) */
BWEN_FN f64 bwen_update_group_sgl(const BwenProb *prob,
                                  BwenSolveState *st, u64 g,
                                  u32 ignore_screen) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  if (gw == 0.0) {
    return bwen_update_group_elitist(prob, st, g, ignore_screen);
  }
  if (g1 - g0 == 1ULL) {
    u64 j = g0;
    if (ignore_screen == 0u && st->screen[j] != BWEN_SCREEN_ACTIVE) {
      return 0.0;
    }
    const f64 *xj = prob->X + j * n;
    f64 old_b = st->beta[j];
    f64 lj2 = st->col_norm2[j];
    f64 a_j = lj2 + prob->rho[j];
    f64 c_j = bwen_fast_dot(xj, st->r, n) + lj2 * old_b;
    f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j] + gw,
                                      prob->lam_neg[j] + gw,
                                      prob->lo[j], prob->hi[j]);
    f64 diff = new_b - old_b;
    if (diff != 0.0) {
      st->beta[j] = new_b;
      bwen_fast_axpy(st->r, xj, -diff, n);
    }
    return iv_abs(diff);
  }

  bool any_active = false;
  bool all_zero_old = true;
  bool uniform_unb = true;
  f64 rho0 = prob->rho[g0];
  u64 j = g0;
  while (j < g1) {
    if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
      any_active = true;
    }
    if (st->beta[j] != 0.0) {
      all_zero_old = false;
    }
    if (prob->rho[j] != rho0 || iv_is_finite(prob->lo[j]) ||
        iv_is_finite(prob->hi[j])) {
      uniform_unb = false;
    }
    j = j + 1ULL;
  }
  if (!any_active) {
    return 0.0;
  }

  if (st->grp_lip[g] < 0.0) {
    st->grp_lip[g] = bwen_compute_grp_lip(prob, st, g);
  }
  f64 frob = st->grp_frob[g];
  f64 Lg = st->grp_lip[g];
  if (!(Lg > 0.0)) {
    f64 max_diff = 0.0;
    j = g0;
    while (j < g1) {
      if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 nb = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
        f64 d = iv_abs(nb - st->beta[j]);
        st->beta[j] = nb;
        if (d > max_diff) {
          max_diff = d;
        }
      }
      j = j + 1ULL;
    }
    return max_diff;
  }

  f64 *grad_neg = st->beta_tmp + g0;
  f64 s_sq0 = 0.0;
  j = g0;
  while (j < g1) {
    if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 gj = bwen_fast_dot(prob->X + j * n, st->r, n);
      grad_neg[j - g0] = gj;
      f64 zj = Lg * st->beta[j] + gj;
      f64 sj = 0.0;
      if (zj > prob->lam_pos[j]) {
        sj = zj - prob->lam_pos[j];
      } else if (zj < -prob->lam_neg[j]) {
        sj = zj + prob->lam_neg[j];
      }
      s_sq0 = s_sq0 + sj * sj;
    } else {
      grad_neg[j - g0] = 0.0;
    }
    j = j + 1ULL;
  }

  /* Fast zero-skip for uniform unbounded inactive group */
  if (uniform_unb && all_zero_old && c0_f64_sqrt(s_sq0) <= gw) {
    return 0.0;
  }

  u32 retry = 0u;
  while (retry < 6u) {
    f64 s_sq = s_sq0;
    if (retry > 0u) {
      s_sq = 0.0;
      j = g0;
      while (j < g1) {
        if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
          f64 sj = 0.0;
          if (zj > prob->lam_pos[j]) {
            sj = zj - prob->lam_pos[j];
          } else if (zj < -prob->lam_neg[j]) {
            sj = zj + prob->lam_neg[j];
          }
          s_sq = s_sq + sj * sj;
        }
        j = j + 1ULL;
      }
    }
    f64 s_norm = c0_f64_sqrt(s_sq);

    u64 i = 0ULL;
    while (i < n) {
      st->r_tmp[i] = 0.0;
      i = i + 1ULL;
    }
    f64 d_sq = 0.0;
    f64 max_diff = 0.0;

    if (uniform_unb) {
      f64 scale = 0.0;
      if (s_norm > gw) {
        scale = (1.0 - gw / s_norm) / (Lg + rho0);
      }
      j = g0;
      while (j < g1) {
        if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
          f64 sj = 0.0;
          if (zj > prob->lam_pos[j]) {
            sj = zj - prob->lam_pos[j];
          } else if (zj < -prob->lam_neg[j]) {
            sj = zj + prob->lam_neg[j];
          }
          f64 nb = scale * sj;
          f64 diff = nb - st->beta[j];
          d_sq = d_sq + diff * diff;
          if (iv_abs(diff) > max_diff) {
            max_diff = iv_abs(diff);
          }
          if (diff != 0.0) {
            bwen_fast_axpy(st->r_tmp, prob->X + j * n, diff, n);
          }
        }
        j = j + 1ULL;
      }
      f64 u_sq = bwen_fast_dot(st->r_tmp, st->r_tmp, n);
      if (d_sq == 0.0 || u_sq <= (Lg * (1.0 + 1e-12)) * d_sq || Lg >= frob) {
        j = g0;
        while (j < g1) {
          if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
            f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
            f64 sj = 0.0;
            if (zj > prob->lam_pos[j]) {
              sj = zj - prob->lam_pos[j];
            } else if (zj < -prob->lam_neg[j]) {
              sj = zj + prob->lam_neg[j];
            }
            st->beta[j] = scale * sj;
          }
          j = j + 1ULL;
        }
        if (d_sq > 0.0) {
          bwen_fast_axpy(st->r, st->r_tmp, -1.0, n);
        }
        st->grp_lip[g] = Lg;
        return max_diff;
      }
      f64 needed = 1.05 * (u_sq / d_sq);
      Lg = (2.0 * Lg > needed) ? (2.0 * Lg) : needed;
      if (Lg > frob) {
        Lg = frob;
      }
    } else {
      /* General Group/SGL (heterogeneous rho or finite box): 1D bisection on t = ||x||_2 */
      bool zero_in_box = true;
      f64 t_hi = 0.0;
      j = g0;
      while (j < g1) {
        if (prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
          zero_in_box = false;
        }
        f64 x_inf = st->beta[j];
        if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
          x_inf = bwen_scalar_prox_step(zj, Lg + prob->rho[j],
                                        prob->lam_pos[j], prob->lam_neg[j],
                                        prob->lo[j], prob->hi[j]);
        }
        t_hi = t_hi + x_inf * x_inf;
        j = j + 1ULL;
      }
      t_hi = c0_f64_sqrt(t_hi);
      f64 t_star = 0.0;
      if (!(zero_in_box && s_norm <= gw) && t_hi > 0.0) {
        f64 t_lo = 0.0;
        u32 bi = 0u;
        while (bi < 52u) {
          f64 tm = 0.5 * (t_lo + t_hi);
          if (tm <= t_lo || tm >= t_hi) {
            break;
          }
          f64 x2 = 0.0;
          j = g0;
          while (j < g1) {
            f64 xj_v = st->beta[j];
            if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
              f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
              xj_v = bwen_scalar_prox_step(zj, Lg + prob->rho[j] + gw / tm,
                                           prob->lam_pos[j], prob->lam_neg[j],
                                           prob->lo[j], prob->hi[j]);
            }
            x2 = x2 + xj_v * xj_v;
            j = j + 1ULL;
          }
          if (c0_f64_sqrt(x2) > tm) {
            t_lo = tm;
          } else {
            t_hi = tm;
          }
          bi = bi + 1u;
        }
        t_star = 0.5 * (t_lo + t_hi);
      }

      j = g0;
      while (j < g1) {
        if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 nb = 0.0;
          if (t_star > 0.0) {
            f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
            nb = bwen_scalar_prox_step(zj, Lg + prob->rho[j] + gw / t_star,
                                       prob->lam_pos[j], prob->lam_neg[j],
                                       prob->lo[j], prob->hi[j]);
          } else {
            nb = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
          }
          f64 diff = nb - st->beta[j];
          d_sq = d_sq + diff * diff;
          if (iv_abs(diff) > max_diff) {
            max_diff = iv_abs(diff);
          }
          if (diff != 0.0) {
            bwen_fast_axpy(st->r_tmp, prob->X + j * n, diff, n);
          }
        }
        j = j + 1ULL;
      }
      f64 u_sq = bwen_fast_dot(st->r_tmp, st->r_tmp, n);
      if (d_sq == 0.0 || u_sq <= (Lg * (1.0 + 1e-12)) * d_sq || Lg >= frob) {
        j = g0;
        while (j < g1) {
          if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
            if (t_star > 0.0) {
              f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
              st->beta[j] = bwen_scalar_prox_step(zj, Lg + prob->rho[j] + gw / t_star,
                                                  prob->lam_pos[j], prob->lam_neg[j],
                                                  prob->lo[j], prob->hi[j]);
            } else {
              st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
            }
          }
          j = j + 1ULL;
        }
        if (d_sq > 0.0) {
          bwen_fast_axpy(st->r, st->r_tmp, -1.0, n);
        }
        st->grp_lip[g] = Lg;
        return max_diff;
      }
      f64 needed = 1.05 * (u_sq / d_sq);
      Lg = (2.0 * Lg > needed) ? (2.0 * Lg) : needed;
      if (Lg > frob) {
        Lg = frob;
      }
    }
    retry = retry + 1u;
  }
  st->grp_lip[g] = frob;
  return 0.0;
}

/* Monotone covering sweep across all Tier-1 coords or all Tier-2 blocks */
BWEN_FN f64 bwen_monotone_block_cycle(const BwenProb *prob,
                                      BwenSolveState *st) {
  if (prob->n_groups == 0ULL) {
    return bwen_monotone_ccd_cycle(prob, st->beta, st->r, st->col_norm2);
  }
  u64 ng = bwen_eff_n_groups(prob);
  f64 max_diff = 0.0;
  u64 g = 0ULL;
  while (g < ng) {
    u32 kd = bwen_grp_kind(prob, g);
    f64 d = 0.0;
    if (kd == BWEN_KIND_BWEN) {
      d = bwen_update_group_elitist(prob, st, g, 1u);
    } else if (kd == BWEN_KIND_ELITIST) {
      d = bwen_update_group_elitist(prob, st, g, 1u);
    } else {
      d = bwen_update_group_sgl(prob, st, g, 1u);
    }
    if (d > max_diff) {
      max_diff = d;
    }
    g = g + 1ULL;
  }
  return max_diff;
}

/* In-place small SPD Cholesky solve A * x = b (m <= BWEN_AA_MAX_M) */
BWEN_FN bool bwen_chol_solve(f64 *A, f64 *b, f64 *x, u64 m) {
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
        if (!iv_is_finite(sum) || !(sum > 1e-30)) {
          return false;
        }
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
    if (!iv_is_finite(x[i])) {
      return false;
    }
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
    if (!iv_is_finite(x[i])) {
      return false;
    }
  }
  return true;
}

/* Fast RN-even conjugate helpers for single-pass outer gap evaluation */
BWEN_FN f64 bwen_half_conj_rn(f64 c, f64 rj, f64 a, f64 b) {
  if (b == 0.0) {
    return 0.0;
  }
  if (rj == 0.0) {
    if (!iv_is_finite(b)) {
      if (c > 0.0) {
        return iv_pinf();
      }
      return (a == 0.0) ? 0.0 : c * a;
    }
    if (c >= 0.0) {
      return c * b;
    }
    return (a == 0.0) ? 0.0 : c * a;
  }
  if (c <= rj * a) {
    return (a == 0.0) ? 0.0 : (c * a - 0.5 * rj * a * a);
  }
  if (iv_is_finite(b) && c >= rj * b) {
    return c * b - 0.5 * rj * b * b;
  }
  return (c * c) / (2.0 * rj);
}

BWEN_FN f64 bwen_coord_conj_rn(const BwenProb *prob, u64 j, f64 v) {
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
    pp = bwen_half_conj_rn(v - lp, rj, ap, hj);
  }
  if (hn) {
    f64 an = (hj < 0.0) ? -hj : 0.0;
    pn = bwen_half_conj_rn(-v - ln, rj, an, -lj);
  }
  if (hp && hn) {
    return iv_max(pp, pn);
  }
  return hp ? pp : pn;
}

/* Classify problem structure once at start of bwen_solve_core:
 *   bit 0: pure_zero_conj (Omega* == 0 on dual domain)
 *   bit 1: has_zero_lam_unb (unbounded zero-lambda NNLS-style coords)
 *   bit 2: has_hybrid_grp (Tier-2 Elitist/Group/SGL with rho>0 or finite box) */
BWEN_FN u32 bwen_classify_prob(const BwenProb *prob) {
  bool pzc = true;
  bool zero_lam_unb = false;
  bool hybrid_grp = false;
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    if (prob->rho[j] > 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0 ||
        (iv_is_finite(prob->lo[j]) && prob->lo[j] < 0.0) ||
        (iv_is_finite(prob->hi[j]) && prob->hi[j] > 0.0)) {
      pzc = false;
    }
    j = j + 1ULL;
  }
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0) {
          if ((!iv_is_finite(prob->hi[j]) && prob->lam_pos[j] == 0.0) ||
              (!iv_is_finite(prob->lo[j]) && prob->lam_neg[j] == 0.0)) {
            zero_lam_unb = true;
          }
        }
        j = j + 1ULL;
      }
    } else {
      if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
        pzc = false;
      }
      if (!bwen_group_is_pure(prob, g0, g1)) {
        hybrid_grp = true;
      }
    }
    g = g + 1ULL;
  }
  u32 mask = 0u;
  if (pzc) {
    mask = mask | 1u;
  }
  if (zero_lam_unb) {
    mask = mask | 2u;
  }
  if (hybrid_grp) {
    mask = mask | 4u;
  }
  return mask;
}

/* Single-pass RN-even dual scaling & evaluation from precomputed v = X^T th */
BWEN_FN f64 bwen_dual_from_v(const BwenProb *prob, const f64 *th,
                             const f64 *v, u32 pzc, BwenSolveState *st) {
  u64 n = prob->n;
  u64 ng = bwen_eff_n_groups(prob);
  f64 alpha = 1.0;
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
          f64 vj = v[j];
          if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
            f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : (prob->lam_pos[j] / vj);
            if (aj < alpha) {
              alpha = aj;
            }
          }
          if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
            f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : (prob->lam_neg[j] / (-vj));
            if (aj < alpha) {
              alpha = aj;
            }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && bwen_group_is_pure(prob, g0, g1)) {
      f64 sq = 0.0;
      bool any_lam = false;
      u64 j = g0;
      while (j < g1) {
        if (prob->lam_pos[j] > 0.0 || prob->lam_neg[j] > 0.0) {
          any_lam = true;
        }
        f64 sp = v[j] - prob->lam_pos[j];
        f64 sn = -v[j] - prob->lam_neg[j];
        f64 sj = iv_max(0.0, iv_max(sp, sn));
        sq = sq + sj * sj;
        j = j + 1ULL;
      }
      f64 sn_val = c0_f64_sqrt(sq);
      if (sn_val > gw) {
        if (!any_lam) {
          f64 ag = gw / sn_val;
          if (ag < alpha) {
            alpha = ag;
          }
        } else {
          f64 csq = 0.0;
          j = g0;
          while (j < g1) {
            f64 av = alpha * v[j];
            f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                        -av - prob->lam_neg[j]));
            csq = csq + sj * sj;
            j = j + 1ULL;
          }
          if (c0_f64_sqrt(csq) > gw) {
            f64 alo = gw / sn_val;
            f64 ahi = alpha;
            u32 bi = 0u;
            while (bi < 46u) {
              f64 mid = 0.5 * (alo + ahi);
              f64 msq = 0.0;
              j = g0;
              while (j < g1) {
                f64 av = mid * v[j];
                f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                            -av - prob->lam_neg[j]));
                msq = msq + sj * sj;
                j = j + 1ULL;
              }
              if (c0_f64_sqrt(msq) <= gw) {
                alo = mid;
              } else {
                ahi = mid;
              }
              bi = bi + 1u;
            }
            alpha = alo;
          }
        }
      }
    }
    g = g + 1ULL;
  }

  if (!(alpha > 0.0)) {
    alpha = 0.0;
  }
  f64 yt = bwen_fast_dot(prob->y, th, n);
  f64 tt = bwen_fast_dot(th, th, n);
  if (pzc != 0u && tt > 0.0) {
    f64 a_opt = yt / tt;
    if (a_opt < 0.0) {
      alpha = 0.0;
    } else if (a_opt < alpha) {
      alpha = a_opt;
    }
  }
  st->alpha_tmp = alpha;
  f64 df = alpha * yt - 0.5 * alpha * alpha * tt;
  if (pzc != 0u) {
    return df;
  }

  f64 om = 0.0;
  g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        f64 cj = bwen_coord_conj_rn(prob, j, alpha * v[j]);
        if (!iv_is_finite(cj)) {
          return iv_ninf();
        }
        om = om + cj;
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_ELITIST) {
      f64 mv = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 av = alpha * v[j];
        f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                    -av - prob->lam_neg[j]));
        if (sj > mv) {
          mv = sj;
        }
        j = j + 1ULL;
      }
      om = om + (mv * mv) / (2.0 * gw);
    }
    g = g + 1ULL;
  }
  return df - om;
}

/* Celer dual extrapolation history push */
BWEN_FN void bwen_dual_hist_push(BwenSolveState *st, u64 n, u64 p) {
  u32 dk = st->dual_k_cap;
  if (dk == 0u || st->extra_pool == NULL) {
    return;
  }
  f64 *r_hist = (f64 *)(st->extra_pool + bwen_pool_dual_off(p) + n * 8ULL);
  u32 cap = dk + 1u;
  if (st->r_hist_len >= cap) {
    u32 s = 0u;
    while (s + 1u < cap) {
      f64 *dst = r_hist + (u64)s * n;
      const f64 *src = r_hist + (u64)(s + 1u) * n;
      u64 i = 0ULL;
      while (i < n) {
        dst[i] = src[i];
        i = i + 1ULL;
      }
      s = s + 1u;
    }
    st->r_hist_len = cap - 1u;
  }
  f64 *dst = r_hist + (u64)st->r_hist_len * n;
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = st->r[i];
    i = i + 1ULL;
  }
  st->r_hist_len = st->r_hist_len + 1u;
}

/* Celer dual extrapolation: solve (U^T U + reg*I) z = 1 -> theta_ext = sum c_k r_k */
BWEN_FN bool bwen_build_dual_extrap(BwenSolveState *st, u64 n, u64 p) {
  if (st->dual_k_cap == 0u || st->r_hist_len < 3u || st->aa_mat == NULL) {
    return false;
  }
  u64 k = (u64)(st->r_hist_len - 1u);
  if (k > (u64)st->dual_k_cap) {
    k = (u64)st->dual_k_cap;
  }
  u64 doff = bwen_pool_dual_off(p);
  f64 *theta_ext = (f64 *)(st->extra_pool + doff);
  const f64 *r_hist = theta_ext + n;
  f64 *M = st->aa_mat;
  f64 *rhs = st->aa_mat + 25ULL;
  f64 *z = st->aa_mat + 30ULL;

  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < k) {
    rhs[a] = 1.0;
    const f64 *ra0 = r_hist + a * n;
    const f64 *ra1 = r_hist + (a + 1ULL) * n;
    u64 b = 0ULL;
    while (b <= a) {
      const f64 *rb0 = r_hist + b * n;
      const f64 *rb1 = r_hist + (b + 1ULL) * n;
      f64 s = 0.0;
      u64 i = 0ULL;
      while (i < n) {
        s = s + (ra1[i] - ra0[i]) * (rb1[i] - rb0[i]);
        i = i + 1ULL;
      }
      M[a * k + b] = s;
      M[b * k + a] = s;
      b = b + 1ULL;
    }
    tr = tr + M[a * k + a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(tr) || !(tr > 0.0)) {
    return false;
  }
  f64 reg = 1e-11 * (tr / (f64)k) + 1e-18;
  a = 0ULL;
  while (a < k) {
    M[a * k + a] = M[a * k + a] + reg;
    a = a + 1ULL;
  }
  if (!bwen_chol_solve(M, rhs, z, k)) {
    return false;
  }
  f64 zsum = 0.0;
  a = 0ULL;
  while (a < k) {
    zsum = zsum + z[a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(zsum) || iv_abs(zsum) < 1e-14) {
    return false;
  }
  u64 i = 0ULL;
  while (i < n) {
    theta_ext[i] = 0.0;
    i = i + 1ULL;
  }
  a = 0ULL;
  while (a < k) {
    f64 ca = z[a] / zsum;
    bwen_fast_axpy(theta_ext, r_hist + (a + 1ULL) * n, ca, n);
    a = a + 1ULL;
  }
  return true;
}

/* Compact Working-Set-ONLY Primal Anderson push (dim d <= aa_max_dim) */
BWEN_FN void bwen_ws_aa_push(const BwenProb *prob, BwenSolveState *st, u64 d) {
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_x = (f64 *)(st->extra_pool + base);
  f64 *aa_g = aa_x + mp1 * d;
  f64 *aa_prev = aa_g + mp1 * d;

  u32 cap = st->aa_cap + 1u;
  if (st->aa_len >= cap) {
    u32 s = 0u;
    while (s + 1u < cap) {
      f64 *dx = aa_x + (u64)s * d;
      const f64 *sx = aa_x + (u64)(s + 1u) * d;
      f64 *dg = aa_g + (u64)s * d;
      const f64 *sg = aa_g + (u64)(s + 1u) * d;
      u64 k = 0ULL;
      while (k < d) {
        dx[k] = sx[k];
        dg[k] = sg[k];
        k = k + 1ULL;
      }
      s = s + 1u;
    }
    st->aa_len = cap - 1u;
  }
  u64 slot = (u64)st->aa_len;
  f64 *dx = aa_x + slot * d;
  f64 *dg = aa_g + slot * d;
  u64 k = 0ULL;
  if (prob->n_groups == 0ULL && st->ws_list != NULL) {
    while (k < d) {
      u64 j = st->ws_list[k];
      dx[k] = aa_prev[k];
      dg[k] = st->beta[j] - aa_prev[k];
      k = k + 1ULL;
    }
  } else {
    u64 j = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        dx[k] = aa_prev[k];
        dg[k] = st->beta[j] - aa_prev[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  st->aa_len = st->aa_len + 1u;
}

/* Compact Working-Set-ONLY Primal Anderson safeguarded step */
BWEN_FN bool bwen_ws_aa_step(const BwenProb *prob, BwenSolveState *st,
                             u64 d, u32 use_cov) {
  if (st->aa_len < 2u || d == 0ULL || st->aa_mat == NULL) {
    return false;
  }
  u64 n = prob->n;
  u64 m = (u64)(st->aa_len - 1u);
  if (m > (u64)st->aa_cap) {
    m = (u64)st->aa_cap;
  }
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_x = (f64 *)(st->extra_pool + base);
  f64 *aa_g = aa_x + mp1 * d;
  f64 *aa_prev = aa_g + mp1 * d;
  f64 *cand = aa_prev + d;

  const f64 *g_last = aa_g + m * d;
  f64 *H = st->aa_mat;
  f64 *rhs = st->aa_mat + 25ULL;
  f64 *gam = st->aa_mat + 30ULL;

  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    const f64 *ga0 = aa_g + a * d;
    const f64 *ga1 = aa_g + (a + 1ULL) * d;
    f64 ra = 0.0;
    u64 k = 0ULL;
    while (k < d) {
      ra = ra + (ga1[k] - ga0[k]) * g_last[k];
      k = k + 1ULL;
    }
    rhs[a] = ra;
    u64 b = 0ULL;
    while (b <= a) {
      const f64 *gb0 = aa_g + b * d;
      const f64 *gb1 = aa_g + (b + 1ULL) * d;
      f64 hab = 0.0;
      k = 0ULL;
      while (k < d) {
        hab = hab + (ga1[k] - ga0[k]) * (gb1[k] - gb0[k]);
        k = k + 1ULL;
      }
      H[a * m + b] = hab;
      H[b * m + a] = hab;
      b = b + 1ULL;
    }
    tr = tr + H[a * m + a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(tr) || !(tr > 0.0)) {
    st->aa_len = 0u;
    return false;
  }
  f64 reg = 1e-10 * (tr / (f64)m) + 1e-18;
  a = 0ULL;
  while (a < m) {
    H[a * m + a] = H[a * m + a] + reg;
    a = a + 1ULL;
  }
  if (!bwen_chol_solve(H, rhs, gam, m)) {
    st->aa_len = 0u;
    return false;
  }

  bool ws_idx = (prob->n_groups == 0ULL && st->ws_list != NULL);
  u64 k = 0ULL;
  if (ws_idx) {
    while (k < d) {
      cand[k] = st->beta[st->ws_list[k]];
      k = k + 1ULL;
    }
  } else {
    u64 j = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        cand[k] = st->beta[j];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  a = 0ULL;
  while (a < m) {
    f64 gk = gam[a];
    const f64 *xa0 = aa_x + a * d;
    const f64 *xa1 = aa_x + (a + 1ULL) * d;
    const f64 *ga0 = aa_g + a * d;
    const f64 *ga1 = aa_g + (a + 1ULL) * d;
    k = 0ULL;
    while (k < d) {
      f64 df = (xa1[k] - xa0[k]) + (ga1[k] - ga0[k]);
      cand[k] = cand[k] - gk * df;
      k = k + 1ULL;
    }
    a = a + 1ULL;
  }

  if (use_cov != 0u) {
    bwen_refresh_residual(prob, st->beta, st->r);
  }
  u64 i = 0ULL;
  while (i < n) {
    st->r_tmp[i] = st->r[i];
    i = i + 1ULL;
  }
  f64 p_base = bwen_eval_primal_fast(prob, st->beta, st->r);

  if (ws_idx) {
    k = 0ULL;
    while (k < d) {
      u64 j = st->ws_list[k];
      f64 cj = cand[k];
      if (!iv_is_finite(cj)) {
        st->aa_len = 0u;
        return false;
      }
      u8 sc = st->screen[j];
      if (sc == BWEN_SCREEN_ZERO) {
        cj = 0.0;
      } else if (sc == BWEN_SCREEN_LO) {
        cj = prob->lo[j];
      } else if (sc == BWEN_SCREEN_HI) {
        cj = prob->hi[j];
      } else {
        cj = iv_clamp(cj, prob->lo[j], prob->hi[j]);
      }
      cand[k] = cj;
      f64 diff = cj - st->beta[j];
      if (diff != 0.0) {
        bwen_fast_axpy(st->r_tmp, prob->X + j * n, -diff, n);
      }
      aa_prev[k] = st->beta[j];
      k = k + 1ULL;
    }
    k = 0ULL;
    while (k < d) {
      st->beta[st->ws_list[k]] = cand[k];
      k = k + 1ULL;
    }
  } else {
    u64 j = 0ULL;
    k = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        f64 cj = cand[k];
        if (!iv_is_finite(cj)) {
          st->aa_len = 0u;
          return false;
        }
        u8 sc = st->screen[j];
        if (sc == BWEN_SCREEN_ZERO) {
          cj = 0.0;
        } else if (sc == BWEN_SCREEN_LO) {
          cj = prob->lo[j];
        } else if (sc == BWEN_SCREEN_HI) {
          cj = prob->hi[j];
        } else {
          cj = iv_clamp(cj, prob->lo[j], prob->hi[j]);
        }
        cand[k] = cj;
        f64 diff = cj - st->beta[j];
        if (diff != 0.0) {
          bwen_fast_axpy(st->r_tmp, prob->X + j * n, -diff, n);
        }
        aa_prev[k] = st->beta[j];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
    j = 0ULL;
    k = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        st->beta[j] = cand[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  f64 p_cand = bwen_eval_primal_fast(prob, st->beta, st->r_tmp);
  if (iv_is_finite(p_cand) && iv_is_finite(p_base) && p_cand < p_base) {
    i = 0ULL;
    while (i < n) {
      st->r[i] = st->r_tmp[i];
      i = i + 1ULL;
    }
    if (use_cov != 0u) {
      u64 cc = bwen_pool_cov_cap(prob, st);
      f64 *cov_G = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, prob->p));
      f64 *cov_grad = cov_G + cc * cc;
      k = 0ULL;
      while (k < d) {
        cov_grad[k] = bwen_fast_dot(prob->X + st->ws_list[k] * n, st->r, n);
        k = k + 1ULL;
      }
    }
    return true;
  }
  if (ws_idx) {
    k = 0ULL;
    while (k < d) {
      st->beta[st->ws_list[k]] = aa_prev[k];
      k = k + 1ULL;
    }
  } else {
    u64 j = 0ULL;
    k = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        st->beta[j] = aa_prev[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  st->aa_len = 0u;
  return false;
}

/* Build active working-set Gram matrix G_W for O(|W|) covariance updates */
BWEN_FN void bwen_build_cov_gram(const BwenProb *prob, BwenSolveState *st) {
  u64 n = prob->n;
  u64 wl = st->ws_len;
  u64 cc = bwen_pool_cov_cap(prob, st);
  f64 *cov_G = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, prob->p));
  f64 *cov_grad = cov_G + cc * cc;
  u64 s = 0ULL;
  while (s < wl) {
    u64 js = st->ws_list[s];
    const f64 *xs = prob->X + js * n;
    cov_G[s * wl + s] = st->col_norm2[js];
    u64 t = 0ULL;
    while (t < s) {
      u64 jt = st->ws_list[t];
      f64 g = bwen_fast_dot(xs, prob->X + jt * n, n);
      cov_G[s * wl + t] = g;
      cov_G[t * wl + s] = g;
      t = t + 1ULL;
    }
    cov_grad[s] = bwen_fast_dot(xs, st->r, n);
    s = s + 1ULL;
  }
}

/* Single inner CD sweep over ws_list using O(|W|) Gram updates */
BWEN_FN f64 bwen_sweep_ws_cov(const BwenProb *prob, BwenSolveState *st) {
  u64 wl = st->ws_len;
  u64 cc = bwen_pool_cov_cap(prob, st);
  f64 *cov_G = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, prob->n, prob->p));
  f64 *cov_grad = cov_G + cc * cc;
  f64 md = 0.0;
  u64 s = 0ULL;
  while (s < wl) {
    u64 j = st->ws_list[s];
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 ob = st->beta[j];
      f64 lj2 = st->col_norm2[j];
      f64 cj = cov_grad[s] + lj2 * ob;
      f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[j],
                                     prob->lam_pos[j], prob->lam_neg[j],
                                     prob->lo[j], prob->hi[j]);
      f64 d = nb - ob;
      if (d != 0.0) {
        st->beta[j] = nb;
        bwen_fast_axpy(cov_grad, cov_G + s * wl, -d, wl);
        f64 ad = iv_abs(d);
        if (ad > md) {
          md = ad;
        }
      }
    }
    s = s + 1ULL;
  }
  return md;
}

/* Single inner CD/BCD sweep over compact ws_list using residual r */
BWEN_FN f64 bwen_sweep_ws_res(const BwenProb *prob, BwenSolveState *st) {
  u64 wl = st->ws_len;
  f64 md = 0.0;
  if (prob->n_groups == 0ULL) {
    u64 s = 0ULL;
    while (s < wl) {
      f64 d = bwen_update_coord_bwen(prob, st, st->ws_list[s]);
      if (d > md) {
        md = d;
      }
      s = s + 1ULL;
    }
    return md;
  }
  u64 s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u32 kd = bwen_grp_kind(prob, g);
    f64 d = 0.0;
    if (kd == BWEN_KIND_BWEN || kd == BWEN_KIND_ELITIST) {
      d = bwen_update_group_elitist(prob, st, g, 0u);
    } else {
      d = bwen_update_group_sgl(prob, st, g, 0u);
    }
    if (d > md) {
      md = d;
    }
    s = s + 1ULL;
  }
  return md;
}

/* Evaluate working-set subproblem duality gap (O(n * |W|)) for Celer inner stopping */
BWEN_FN f64 bwen_ws_gap(const BwenProb *prob, BwenSolveState *st,
                        const f64 *th, u32 pzc) {
  u64 n = prob->n;
  u64 wl = st->ws_len;
  f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
  f64 a = 1.0;
  f64 yt = bwen_fast_dot(prob->y, th, n);
  f64 tt = bwen_fast_dot(th, th, n);

  if (prob->n_groups == 0ULL) {
    u64 s = 0ULL;
    while (s < wl) {
      u64 j = st->ws_list[s];
      f64 vj = bwen_fast_dot(prob->X + j * n, th, n);
      st->beta_tmp[s] = vj;
      if (prob->rho[j] == 0.0) {
        if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
          f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : prob->lam_pos[j] / vj;
          if (aj < a) {
            a = aj;
          }
        }
        if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
          f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : prob->lam_neg[j] / (-vj);
          if (aj < a) {
            a = aj;
          }
        }
      }
      s = s + 1ULL;
    }
    if (!(a > 0.0)) {
      a = 0.0;
    }
    if (pzc != 0u && tt > 0.0) {
      f64 ao = yt / tt;
      if (ao < 0.0) {
        a = 0.0;
      } else if (ao < a) {
        a = ao;
      }
    }
    f64 df = a * yt - 0.5 * a * a * tt;
    if (pzc != 0u) {
      return (P > df) ? (P - df) : 0.0;
    }
    f64 om = 0.0;
    s = 0ULL;
    while (s < wl) {
      f64 cj = bwen_coord_conj_rn(prob, st->ws_list[s], a * st->beta_tmp[s]);
      if (!iv_is_finite(cj)) {
        return iv_pinf();
      }
      om = om + cj;
      s = s + 1ULL;
    }
    f64 D = df - om;
    return (P > D) ? (P - D) : 0.0;
  }

  /* Grouped working-set dual */
  u64 s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    f64 sq = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 vj = bwen_fast_dot(prob->X + j * n, th, n);
      st->beta_tmp[j] = vj;
      if (kd == BWEN_KIND_BWEN || gw == 0.0) {
        if (prob->rho[j] == 0.0) {
          if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
            f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : prob->lam_pos[j] / vj;
            if (aj < a) {
              a = aj;
            }
          }
          if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
            f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : prob->lam_neg[j] / (-vj);
            if (aj < a) {
              a = aj;
            }
          }
        }
      } else if (kd == BWEN_KIND_GROUP_SGL) {
        f64 sj = iv_max(0.0, iv_max(vj - prob->lam_pos[j],
                                    -vj - prob->lam_neg[j]));
        sq = sq + sj * sj;
      }
      j = j + 1ULL;
    }
    if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0 && bwen_group_is_pure(prob, g0, g1)) {
      f64 sn = c0_f64_sqrt(sq);
      if (sn > gw && sn > 0.0) {
        f64 ag = gw / sn;
        if (ag < a) {
          a = ag;
        }
      }
    }
    s = s + 1ULL;
  }
  if (!(a > 0.0)) {
    a = 0.0;
  }
  if (pzc != 0u && tt > 0.0) {
    f64 ao = yt / tt;
    if (ao < 0.0) {
      a = 0.0;
    } else if (ao < a) {
      a = ao;
    }
  }
  f64 df = a * yt - 0.5 * a * a * tt;
  if (pzc != 0u) {
    return (P > df) ? (P - df) : 0.0;
  }
  f64 om = 0.0;
  s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        f64 cj = bwen_coord_conj_rn(prob, j, a * st->beta_tmp[j]);
        if (!iv_is_finite(cj)) {
          return iv_pinf();
        }
        om = om + cj;
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_ELITIST) {
      f64 mv = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 av = a * st->beta_tmp[j];
        f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                    -av - prob->lam_neg[j]));
        if (sj > mv) {
          mv = sj;
        }
        j = j + 1ULL;
      }
      om = om + (mv * mv) / (2.0 * gw);
    }
    s = s + 1ULL;
  }
  f64 D = df - om;
  return (P > D) ? (P - D) : 0.0;
}

/* C0-strict O(p) bounded top-K working set expansion from ALREADY-computed st->v_r */
BWEN_FN void bwen_expand_working_set(const BwenProb *prob,
                                     BwenSolveState *st, u64 outer) {
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  bool pure_bwen = (prob->n_groups == 0ULL);
  u64 n_units = pure_bwen ? p : ng;
  u8 *in_ws = pure_bwen ? st->ws_coord : st->ws_grp;
  f64 *viol = st->beta_tmp;

  f64 max_v = 0.0;
  u64 n_act = 0ULL;
  u64 n_cand = 0ULL;
  u64 u = 0ULL;
  while (u < n_units) {
    bool is_act = false;
    bool any_unscr = false;
    if (pure_bwen) {
      if (st->screen[u] == BWEN_SCREEN_ACTIVE) {
        any_unscr = true;
        f64 base = iv_clamp(0.0, prob->lo[u], prob->hi[u]);
        is_act = (st->beta[u] != base);
      }
    } else {
      u64 g0 = bwen_grp_start(prob, u);
      u64 g1 = bwen_grp_end(prob, u);
      u64 j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          any_unscr = true;
        }
        f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
        if (st->beta[j] != base) {
          is_act = true;
        }
        j = j + 1ULL;
      }
    }
    if (!any_unscr) {
      in_ws[u] = 0u;
      viol[u] = 0.0;
    } else if (is_act) {
      in_ws[u] = 1u;
      viol[u] = 0.0;
      n_act = n_act + 1ULL;
    } else if (in_ws[u] == 0u) {
      f64 vl = 0.0;
      if (pure_bwen) {
        f64 lj2 = st->col_norm2[u];
        f64 cj = st->v_r[u] + lj2 * st->beta[u];
        f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[u],
                                       prob->lam_pos[u], prob->lam_neg[u],
                                       prob->lo[u], prob->hi[u]);
        vl = iv_abs(nb - st->beta[u]) * c0_f64_sqrt(lj2 + prob->rho[u]);
      } else {
        u64 g0 = bwen_grp_start(prob, u);
        u64 g1 = bwen_grp_end(prob, u);
        u32 kd = bwen_grp_kind(prob, u);
        f64 gw = bwen_grp_weight(prob, u);
        if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
          f64 sq = 0.0;
          u64 j = g0;
          while (j < g1) {
            if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
              f64 sj = iv_max(0.0, iv_max(st->v_r[j] - prob->lam_pos[j],
                                          -st->v_r[j] - prob->lam_neg[j]));
              sq = sq + sj * sj;
            }
            j = j + 1ULL;
          }
          f64 sn = c0_f64_sqrt(sq);
          vl = (sn > gw) ? (sn - gw) : 0.0;
        } else {
          u64 j = g0;
          while (j < g1) {
            if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
              f64 sj = iv_max(0.0, iv_max(st->v_r[j] - prob->lam_pos[j],
                                          -st->v_r[j] - prob->lam_neg[j]));
              if (sj > vl) {
                vl = sj;
              }
            }
            j = j + 1ULL;
          }
        }
      }
      viol[u] = vl;
      if (vl > 0.0) {
        n_cand = n_cand + 1ULL;
        if (vl > max_v) {
          max_v = vl;
        }
      }
    } else {
      viol[u] = 0.0;
    }
    u = u + 1ULL;
  }

  /* Prune inactive non-violating coords on outer > 0 to keep working set tight */
  if (outer > 0ULL && pure_bwen && n_act > 0ULL) {
    u = 0ULL;
    while (u < n_units) {
      f64 base = iv_clamp(0.0, prob->lo[u], prob->hi[u]);
      if (in_ws[u] != 0u && st->beta[u] == base) {
        f64 lj2 = st->col_norm2[u];
        f64 cj = st->v_r[u] + lj2 * base;
        f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[u],
                                       prob->lam_pos[u], prob->lam_neg[u],
                                       prob->lo[u], prob->hi[u]);
        if (nb == base) {
          in_ws[u] = 0u;
        }
      }
      u = u + 1ULL;
    }
  }

  u64 k_add = pure_bwen ? ((n_act > 32ULL) ? n_act : 32ULL)
                        : ((n_act > 16ULL) ? n_act : 16ULL);
  if (outer == 0ULL) {
    u64 init_k = pure_bwen ? ((prob->n / 4ULL > 48ULL) ? prob->n / 4ULL : 48ULL)
                           : ((ng / 10ULL > 24ULL) ? ng / 10ULL : 24ULL);
    if (init_k > 128ULL && pure_bwen) {
      init_k = 128ULL;
    }
    k_add = (init_k < n_units) ? init_k : n_units;
  }

  if (n_cand > 0ULL && max_v > 0.0) {
    f64 thr = 0.0;
    if (n_cand > k_add) {
      f64 lo_t = 0.0;
      f64 hi_t = max_v;
      u32 bi = 0u;
      while (bi < 18u) {
        f64 mid = 0.5 * (lo_t + hi_t);
        u64 cnt = 0ULL;
        u = 0ULL;
        while (u < n_units) {
          if (viol[u] >= mid) {
            cnt = cnt + 1ULL;
          }
          u = u + 1ULL;
        }
        if (cnt > k_add) {
          lo_t = mid;
        } else {
          hi_t = mid;
        }
        bi = bi + 1u;
      }
      thr = hi_t;
    }
    u64 added = 0ULL;
    u = 0ULL;
    while (u < n_units && added < k_add) {
      if (viol[u] > 0.0 && viol[u] >= thr) {
        in_ws[u] = 1u;
        added = added + 1ULL;
      }
      u = u + 1ULL;
    }
    if (added == 0ULL) {
      u = 0ULL;
      while (u < n_units && added < k_add) {
        if (viol[u] >= 0.5 * max_v) {
          in_ws[u] = 1u;
          added = added + 1ULL;
        }
        u = u + 1ULL;
      }
    }
  }

  u64 wl = 0ULL;
  u = 0ULL;
  while (u < n_units) {
    if (in_ws[u] != 0u) {
      st->ws_list[wl] = u;
      wl = wl + 1ULL;
    }
    u = u + 1ULL;
  }
  if (wl == 0ULL) {
    u = 0ULL;
    while (u < n_units) {
      if (!pure_bwen || st->screen[u] == BWEN_SCREEN_ACTIVE) {
        in_ws[u] = 1u;
        st->ws_list[wl] = u;
        wl = wl + 1ULL;
      }
      u = u + 1ULL;
    }
  }
  st->ws_len = wl;
}

/* Snap any newly certified screened coordinates to their exact optimal pin values */
BWEN_FN bool bwen_apply_screen_pins(const BwenProb *prob,
                                    BwenSolveState *st) {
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
        bwen_fast_axpy(st->r, prob->X + j * n, -diff, n);
        any_changed = true;
      }
    }
    j = j + 1ULL;
  }
  return any_changed;
}

/* Fast Gap-Safe screening inside untrusted solver loop (0 extra dot products!) */
BWEN_FN void bwen_fast_screen(const BwenProb *prob, BwenSolveState *st,
                              const f64 *v_best, f64 a_best,
                              f64 global_gap, f64 P) {
  if (!iv_is_finite(global_gap) || !iv_is_finite(a_best)) {
    return;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  f64 pad = 1e-12 * iv_max(1.0, iv_abs(P));
  f64 rad = c0_f64_sqrt(2.0 * (global_gap + pad)) * 1.002 + 1e-12;
  if (!iv_is_finite(rad)) {
    return;
  }

  if (prob->n_groups == 0ULL) {
    u64 j = 0ULL;
    while (j < p) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 lj = prob->lo[j];
        f64 hj = prob->hi[j];
        if (lj == hj && lj == 0.0) {
          st->screen[j] = BWEN_SCREEN_ZERO;
        } else if (lj <= 0.0 && 0.0 <= hj) {
          f64 vj = a_best * v_best[j];
          f64 d = st->col_norm_hi[j] * rad;
          if ((vj + d < prob->lam_pos[j] || hj <= 0.0) &&
              (vj - d > -prob->lam_neg[j] || lj >= 0.0)) {
            st->screen[j] = BWEN_SCREEN_ZERO;
            if (st->beta[j] != 0.0) {
              bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
              st->beta[j] = 0.0;
            }
          }
        }
      }
      j = j + 1ULL;
    }
    return;
  }

  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
      f64 gsq = 0.0;
      bool ok0 = true;
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] != 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
          ok0 = false;
        }
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 vj = a_best * v_best[j];
          f64 d = st->col_norm_hi[j] * rad;
          f64 sj = iv_max(0.0, iv_max((vj + d) - prob->lam_pos[j],
                                      -(vj - d) - prob->lam_neg[j]));
          gsq = gsq + sj * sj;
        }
        j = j + 1ULL;
      }
      if (ok0 && c0_f64_sqrt(gsq) < gw) {
        j = g0;
        while (j < g1) {
          if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
            st->screen[j] = BWEN_SCREEN_ZERO;
            if (st->beta[j] != 0.0) {
              bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
              st->beta[j] = 0.0;
            }
          }
          j = j + 1ULL;
        }
      }
    } else if (kd == BWEN_KIND_ELITIST && gw > 0.0 && bwen_group_is_pure(prob, g0, g1)) {
      f64 mg_lo = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 vj = a_best * v_best[j];
        f64 d = st->col_norm_hi[j] * rad;
        f64 lb = iv_max(0.0, iv_max((vj - d) - prob->lam_pos[j],
                                    -(vj + d) - prob->lam_neg[j]));
        if (lb > mg_lo) {
          mg_lo = lb;
        }
        j = j + 1ULL;
      }
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 vj = a_best * v_best[j];
          f64 d = st->col_norm_hi[j] * rad;
          if ((vj + d) - prob->lam_pos[j] < mg_lo &&
              -(vj - d) - prob->lam_neg[j] < mg_lo) {
            st->screen[j] = BWEN_SCREEN_ZERO;
            if (st->beta[j] != 0.0) {
              bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
              st->beta[j] = 0.0;
            }
          }
        }
        j = j + 1ULL;
      }
    }
    g = g + 1ULL;
  }
}

/* Initialize BwenSolveState carving disjoint aligned regions from work */
BWEN_FN bool bwen_solve_init_state(const BwenProb *prob, u8 *work,
                                   u64 wlen, u32 anderson_m,
                                   BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  u32 m = (anderson_m > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : anderson_m;

  u64 core_need = bwen_solver_core_bytes(n, p, prob->n_groups);
  if (core_need == 0ULL || wlen < core_need) {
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
  off = off + bwen_align8((u64)sizeof(BwenSolveCfg));
  off = off + bwen_align8((u64)sizeof(BwenSolveState));

  st->col_norm2 = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->col_norm_hi = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->grp_lip = (f64 *)(work + off);
  off = off + ng * 8ULL;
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
  off = off + n * 8ULL;
  st->ws_grp = (u8 *)(work + off);
  off = off + bwen_align8(ng);
  st->ws_coord = (u8 *)(work + off);
  off = off + bwen_align8(p);

  u64 extra = (wlen > off) ? (wlen - off) : 0ULL;
  st->extra_pool = NULL;
  st->aa_mat = NULL;
  st->v_r = st->beta_tmp;
  st->ws_list = NULL;
  st->extra_bytes = 0ULL;
  st->aa_cap = 0u;
  st->dual_k_cap = 0u;

  if (m > 0u && bwen_pool_mat_bytes(extra, p) > 0ULL) {
    st->extra_pool = work + off;
    st->extra_bytes = extra;
    st->aa_mat = (f64 *)(st->extra_pool);
    st->v_r = (f64 *)(st->extra_pool + 35ULL * 8ULL);
    st->ws_list = (u64 *)(st->extra_pool + 35ULL * 8ULL + p * 8ULL);
    st->aa_cap = m;
    st->dual_k_cap = bwen_pool_dual_k(st, n, p);
  }

  st->ws_len = 0ULL;
  st->iters = 0ULL;
  st->alpha_tmp = 1.0;
  st->aa_len = 0u;
  st->r_hist_len = 0u;
  st->cert.D_lo = iv_ninf();
  st->cert.P_hi = iv_pinf();
  st->cert.gap_hi = iv_pinf();
  st->cert.rad_hi = iv_pinf();
  st->cert.certified = 0ULL;
  st->cert.screened_count = 0ULL;
  st->cert.err_code = BWEN_OK;
  return true;
}

/*
 * Core safeguarded multi-tier solver + independent a posteriori checker.
 * Writes certified beta, theta, screen into work, populates st->cert,
 * and returns true iff independently certified gap_hi <= cfg->tol.
 */
BWEN_FN bool bwen_solve_core(const BwenProb *prob,
                             const BwenSolveCfg *cfg,
                             BwenSolveState *st) {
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

  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  bool pure_bwen = (prob->n_groups == 0ULL);
  u64 max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters;
  u32 check_freq = (cfg->check_freq == 0u) ? 10u : cfg->check_freq;

  u64 j = 0ULL;
  while (j < p) {
    st->screen[j] = BWEN_SCREEN_ACTIVE;
    st->ws_coord[j] = 0u;
    if (cfg->warm_start == 0u) {
      st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    } else {
      f64 bj = st->beta[j];
      st->beta[j] = iv_is_finite(bj) ? iv_clamp(bj, prob->lo[j], prob->hi[j])
                                     : iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    }
    j = j + 1ULL;
  }
  u64 g = 0ULL;
  while (g < ng) {
    st->ws_grp[g] = 0u;
    g = g + 1ULL;
  }

  if (!bwen_precompute_norms(prob, st)) {
    st->cert.err_code = BWEN_ERR_PRIMAL_NONFIN;
    return false;
  }

  u32 cls = bwen_classify_prob(prob);
  u32 pzc = cls & 1u;
  bool use_exact_dual = ((cls & 6u) != 0u);
  bool use_fast_tier = (cfg->anderson_m > 0u) && (st->extra_pool != NULL);

  /* Pure monotone tier (anderson_m == 0 or core-only work buffer):
   * Runs exact duplicate-free covering cycles with periodic certified gap check. */
  if (!use_fast_tier) {
    bwen_refresh_residual(prob, st->beta, st->r);
    if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
        bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                  st->work_2n, &st->cert)) {
      return true;
    }
    f64 tol_m = 0.5 * cfg->tol;
    while (st->iters < max_iters) {
      u32 inner = 0u;
      while (inner < check_freq && st->iters < max_iters) {
        f64 md = bwen_monotone_block_cycle(prob, st);
        st->iters = st->iters + 1ULL;
        if (md <= 1e-15) {
          break;
        }
        inner = inner + 1u;
      }
      bwen_refresh_residual(prob, st->beta, st->r);
      if (use_exact_dual) {
        if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
            bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                      st->work_2n, &st->cert)) {
          return true;
        }
      } else {
        f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
        j = 0ULL;
        while (j < p) {
          st->beta_tmp[j] = bwen_fast_dot(prob->X + j * n, st->r, n);
          j = j + 1ULL;
        }
        f64 D = bwen_dual_from_v(prob, st->r, st->beta_tmp, pzc, st);
        f64 gap = (P > D) ? (P - D) : 0.0;
        if (gap <= tol_m) {
          f64 nudge = 1.0 - 256.0 * (f64)(n + 1ULL) * iv_u();
          if (nudge < 0.99999999) {
            nudge = 0.99999999;
          }
          f64 a_s = (pzc != 0u) ? (st->alpha_tmp * nudge) : st->alpha_tmp;
          u64 i = 0ULL;
          while (i < n) {
            st->theta[i] = a_s * st->r[i];
            i = i + 1ULL;
          }
          bool ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                              st->work_2n, &st->cert);
          if (!ok && bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
            ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                           st->work_2n, &st->cert);
          }
          if (ok) {
            return true;
          }
          tol_m = iv_max(1e-15, tol_m * 0.2);
        }
      }
    }
    bwen_refresh_residual(prob, st->beta, st->r);
    if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
      return bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                       st->work_2n, &st->cert);
    }
    return false;
  }

  /* Fast Tier + Code-Level Monotone Safeguard */
  f64 *v_ext = (f64 *)(st->extra_pool + 35ULL * 8ULL + 2ULL * p * 8ULL);
  f64 *theta_ext = (st->dual_k_cap > 0u)
                       ? (f64 *)(st->extra_pool + bwen_pool_dual_off(p))
                       : NULL;
  if (theta_ext != NULL) {
    u64 i = 0ULL;
    while (i < n) {
      theta_ext[i] = 0.0;
      i = i + 1ULL;
    }
  }

  f64 global_gap = iv_pinf();
  f64 prev_gap = iv_pinf();
  f64 tol_int = 0.5 * cfg->tol;
  u64 outer = 0ULL;
  u64 cov_cap = bwen_pool_cov_cap(prob, st);
  u64 aa_max_dim = bwen_pool_aa_max_dim(prob, st);
  f64 prev_primal = iv_pinf();

  while (st->iters < max_iters && outer < 800ULL) {
    bwen_refresh_residual(prob, st->beta, st->r);
    f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
    f64 p_eps = 64.0 * iv_u() * iv_max(1.0, iv_abs(prev_primal));

    /* If fast tier genuinely regressed beyond FP rounding noise (or non-finite),
     * roll back to beta_prev and execute one exact monotone covering cycle. */
    bool did_mono_fallback = false;
    if (outer > 0ULL && (!iv_is_finite(P) || P > prev_primal + p_eps)) {
      j = 0ULL;
      while (j < p) {
        st->beta[j] = st->beta_prev[j];
        st->screen[j] = BWEN_SCREEN_ACTIVE;
        j = j + 1ULL;
      }
      bwen_refresh_residual(prob, st->beta, st->r);
      bwen_monotone_block_cycle(prob, st);
      st->iters = st->iters + 1ULL;
      bwen_refresh_residual(prob, st->beta, st->r);
      P = bwen_eval_primal_fast(prob, st->beta, st->r);
      did_mono_fallback = true;
      if (theta_ext != NULL) {
        u64 i = 0ULL;
        while (i < n) {
          theta_ext[i] = 0.0;
          i = i + 1ULL;
        }
      }
    }

    /* Single fused pass over X: computes v_r = X^T r (and v_ext = X^T theta_ext) */
    bool has_ext = (theta_ext != NULL) && (outer > 0ULL) &&
                   (bwen_fast_dot(theta_ext, theta_ext, n) > 0.0);
    j = 0ULL;
    while (j < p) {
      if (st->screen[j] == BWEN_SCREEN_ZERO && prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j]) {
        st->v_r[j] = 0.0;
        v_ext[j] = 0.0;
      } else if (has_ext) {
        bwen_fast_dot2(prob->X + j * n, st->r, theta_ext, n, st->v_r + j, v_ext + j);
      } else {
        st->v_r[j] = bwen_fast_dot(prob->X + j * n, st->r, n);
        v_ext[j] = 0.0;
      }
      j = j + 1ULL;
    }

    if (use_exact_dual) {
      /* Exact dual witness path for NNLS (zero-lambda unbounded) or hybrid grouped blocks */
      if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
          bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                    st->work_2n, &st->cert)) {
        return true;
      }
      global_gap = st->cert.gap_hi;
    } else {
      f64 D_r = bwen_dual_from_v(prob, st->r, st->v_r, pzc, st);
      f64 a_r = st->alpha_tmp;
      f64 D_best = D_r;
      f64 a_best = a_r;
      bool use_ext = false;
      if (has_ext) {
        f64 D_ext = bwen_dual_from_v(prob, theta_ext, v_ext, pzc, st);
        f64 a_ext = st->alpha_tmp;
        if (D_ext > D_best) {
          D_best = D_ext;
          a_best = a_ext;
          use_ext = true;
        }
      }
      const f64 *th_src = use_ext ? theta_ext : st->r;
      const f64 *v_best = use_ext ? v_ext : st->v_r;
      f64 nudge = 1.0 - 256.0 * (f64)(n + 1ULL) * iv_u();
      if (nudge < 0.99999999) {
        nudge = 0.99999999;
      }
      f64 a_safe = (pzc != 0u) ? (a_best * nudge) : a_best;
      u64 i = 0ULL;
      while (i < n) {
        st->theta[i] = a_safe * th_src[i];
        i = i + 1ULL;
      }
      global_gap = (P > D_best) ? (P - D_best) : 0.0;

      if (cfg->enable_screen != 0u) {
        bwen_fast_screen(prob, st, v_best, a_best, global_gap, P);
      }

      if (global_gap <= tol_int || cfg->tol == 0.0) {
        bool cert_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                                 st->work_2n, &st->cert);
        if (!cert_ok) {
          if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
            cert_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                                st->work_2n, &st->cert);
          }
        }
        if (cert_ok) {
          return true;
        }
        if (st->cert.gap_hi > 10.0 * cfg->tol) {
          j = 0ULL;
          while (j < p) {
            st->screen[j] = BWEN_SCREEN_ACTIVE;
            j = j + 1ULL;
          }
        }
        tol_int = iv_max(1e-15, tol_int * 0.2);
      }
    }

    /* Stall safeguard: if not yet certified AND BOTH primal P and duality gap
     * stalled, unscreen and run one exact monotone covering cycle. */
    if (outer > 0ULL && !did_mono_fallback &&
        !(P < prev_primal - p_eps) && !(global_gap < 0.9 * prev_gap)) {
      j = 0ULL;
      while (j < p) {
        st->screen[j] = BWEN_SCREEN_ACTIVE;
        j = j + 1ULL;
      }
      bwen_monotone_block_cycle(prob, st);
      st->iters = st->iters + 1ULL;
      bwen_refresh_residual(prob, st->beta, st->r);
      P = bwen_eval_primal_fast(prob, st->beta, st->r);
      j = 0ULL;
      while (j < p) {
        st->v_r[j] = bwen_fast_dot(prob->X + j * n, st->r, n);
        j = j + 1ULL;
      }
    }
    prev_primal = P;
    prev_gap = global_gap;

    /* Save current iterate before fast epoch for code-level monotone safeguard */
    j = 0ULL;
    while (j < p) {
      st->beta_prev[j] = st->beta[j];
      j = j + 1ULL;
    }

    /* Expand compact working set using already-computed st->v_r */
    bwen_expand_working_set(prob, st, outer);

    /* Optional smart lazy active-set Gram cache (O(|W|) inner updates when |W| << n) */
    bool use_cov = pure_bwen && (cov_cap > 0ULL) &&
                   (st->ws_len > 0ULL) && (st->ws_len <= cov_cap) &&
                   (st->ws_len * 4ULL <= n) &&
                   (outer > 0ULL || st->ws_len <= 48ULL);
    if (use_cov) {
      bwen_build_cov_gram(prob, st);
    }

    /* Compact Working-Set-ONLY Primal Anderson (dim |W| <= aa_max_dim, stride 4) */
    u64 aa_dim = st->ws_len;
    if (!pure_bwen) {
      aa_dim = 0ULL;
      j = 0ULL;
      while (j < p) {
        st->ws_coord[j] = 0u;
        j = j + 1ULL;
      }
      u64 s = 0ULL;
      while (s < st->ws_len) {
        u64 gg = st->ws_list[s];
        u64 g0 = bwen_grp_start(prob, gg);
        u64 g1 = bwen_grp_end(prob, gg);
        j = g0;
        while (j < g1) {
          if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
            st->ws_coord[j] = 1u;
            aa_dim = aa_dim + 1ULL;
          }
          j = j + 1ULL;
        }
        s = s + 1ULL;
      }
    }
    bool allow_aa = (aa_dim > 0ULL) && (aa_dim <= aa_max_dim);
    u64 aa_stride = 4ULL;

    st->aa_len = 0u;
    st->r_hist_len = 0u;
    if (theta_ext != NULL) {
      u64 i = 0ULL;
      while (i < n) {
        theta_ext[i] = 0.0;
        i = i + 1ULL;
      }
    }

    f64 ws_target = iv_max(0.3 * global_gap, 0.25 * tol_int);
    u64 n_units = pure_bwen ? p : ng;
    u64 max_inner = (st->ws_len * 4ULL < n_units) ? 300ULL : 120ULL;
    u64 inner_chk = (u64)check_freq;

    u64 it = 1ULL;
    while (it <= max_inner && st->iters < max_iters) {
      if (allow_aa) {
        u64 base = bwen_pool_aa_off(prob, st);
        u64 mp1 = (u64)st->aa_cap + 1ULL;
        f64 *aa_prev = (f64 *)(st->extra_pool + base) + 2ULL * mp1 * aa_dim;
        u64 k = 0ULL;
        if (pure_bwen) {
          while (k < aa_dim) {
            aa_prev[k] = st->beta[st->ws_list[k]];
            k = k + 1ULL;
          }
        } else {
          j = 0ULL;
          while (j < p && k < aa_dim) {
            if (st->ws_coord[j] != 0u) {
              aa_prev[k] = st->beta[j];
              k = k + 1ULL;
            }
            j = j + 1ULL;
          }
        }
      }

      f64 md = use_cov ? bwen_sweep_ws_cov(prob, st) : bwen_sweep_ws_res(prob, st);
      st->iters = st->iters + 1ULL;
      if (md <= 1e-15) {
        break;
      }

      if (allow_aa && it >= 2ULL) {
        bwen_ws_aa_push(prob, st, aa_dim);
        if (st->aa_len >= 3u && (it % aa_stride) == 0ULL) {
          bwen_ws_aa_step(prob, st, aa_dim, use_cov ? 1u : 0u);
        }
      }

      if ((it % inner_chk) == 0ULL) {
        if (use_cov) {
          bwen_refresh_residual(prob, st->beta, st->r);
        }
        bool got_ext = false;
        if (theta_ext != NULL) {
          bwen_dual_hist_push(st, n, p);
          got_ext = bwen_build_dual_extrap(st, n, p);
        }
        if (!use_exact_dual) {
          f64 gw = bwen_ws_gap(prob, st, st->r, pzc);
          if (got_ext && theta_ext != NULL) {
            f64 ge = bwen_ws_gap(prob, st, theta_ext, pzc);
            if (ge < gw) {
              gw = ge;
            }
          }
          if (gw <= ws_target) {
            break;
          }
        } else {
          break;
        }
      }
      it = it + 1ULL;
    }
    outer = outer + 1ULL;
  }

  /* Final exact refresh + independent certification attempt */
  bwen_refresh_residual(prob, st->beta, st->r);
  if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
    return bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                     st->work_2n, &st->cert);
  }
  return false;
}

/*
 * Canonical 6-arg canon3BufAbi flat-bytes entrypoint:
 *   prob_buf : BWN1 wire problem buffer (length plen bytes)
 *   aux_buf  : optional config/warm-start buffer (length alen bytes)
 *   work     : caller-provided 8-byte aligned scratch/output buffer:
 *                [0..64)   : header [status, D_lo, P_hi, gap_hi, iters, screened, n, p]
 *                [64..64+8*p) : certified beta[p]
 *                [64+8*p..64+8*(p+n)) : certified theta[n]
 *                [64+8*(p+n)..+align8(p)) : certified screen[p]
 *   Returns 1ULL iff independently certified gap_hi <= tol, else 0ULL.
 */
BWEN_FN u64 bwen_solve_and_check_bytes(const u8 *prob_buf, u64 plen,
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

  if (prob_buf == NULL) {
    return 0ULL;
  }
  if (alen > 0ULL && (aux_buf == NULL || (((u64)aux_buf | alen) & 7ULL) != 0ULL)) {
    return 0ULL;
  }

  if (plen < BWEN_WIRE_HDR_BYTES || (((u64)prob_buf | plen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_rd_u64(prob_buf, 32ULL);
  if (bwen_prob_bytes_size(n, p, ng) != plen) {
    return 0ULL;
  }

  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 cfg_sz = bwen_align8((u64)sizeof(BwenSolveCfg));
  u64 st_sz = bwen_align8((u64)sizeof(BwenSolveState));
  if (wlen < hdr_and_out + prob_sz + cfg_sz + st_sz) {
    return 0ULL;
  }

  BwenProb *prob = (BwenProb *)(work + hdr_and_out);
  BwenSolveCfg *cfg = (BwenSolveCfg *)(work + hdr_and_out + prob_sz);
  BwenSolveState *st = (BwenSolveState *)(work + hdr_and_out + prob_sz + cfg_sz);

  if (!bwen_parse_prob_bytes(prob_buf, plen, prob)) {
    return 0ULL;
  }

  cfg->tol = 1e-10;
  cfg->max_iters = 5000ULL;
  cfg->anderson_m = BWEN_AA_MAX_M;
  cfg->enable_screen = 1u;
  cfg->check_freq = 10u;
  cfg->warm_start = 0u;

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
    u32 m_req = (u32)(fm & 0xFFULL);
    cfg->anderson_m = (m_req > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : m_req;
    cfg->enable_screen = ((fm & 0x100ULL) == 0ULL) ? 1u : 0u;
    u32 cf = (u32)((fm >> 16ULL) & 0xFFFFULL);
    if (cf > 0u) {
      cfg->check_freq = cf;
    }
  }

  if (!bwen_solve_init_state(prob, work, wlen, cfg->anderson_m, st)) {
    return 0ULL;
  }

  if (alen >= 24ULL + p * 8ULL) {
    cfg->warm_start = 1u;
    u64 j = 0ULL;
    while (j < p) {
      st->beta[j] = bwen_rd_f64(aux_buf, 24ULL + j * 8ULL);
      j = j + 1ULL;
    }
  }

  /* bwen_solve_core already ends with certified bwen_check_cert_validated on
   * validated prob. Compute certified screen[] and snap any exact certified pins. */
  bool final_cert = bwen_solve_core(prob, cfg, st);
  if (final_cert && cfg->enable_screen != 0u && iv_is_finite(st->cert.rad_hi)) {
    u64 j = 0ULL;
    while (j < p) {
      st->screen[j] = BWEN_SCREEN_ACTIVE;
      j = j + 1ULL;
    }
    bwen_cert_screen(prob, st->theta, st->col_norm_hi, st->screen, &st->cert);
    if (bwen_apply_screen_pins(prob, st)) {
      /* Re-certify if snapping a certified boundary pin adjusted beta by ~1e-16 */
      if (!bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                     st->work_2n, &st->cert)) {
        bwen_refresh_residual(prob, st->beta, st->r);
        if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
          final_cert = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                                 st->work_2n, &st->cert);
        } else {
          final_cert = false;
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

#endif /* LEANQBE_NUMOPT_BWEN_SOLVER_H */
