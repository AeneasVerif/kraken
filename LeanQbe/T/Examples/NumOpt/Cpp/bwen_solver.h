#ifndef LEANQBE_NUMOPT_BWEN_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_SOLVER_H

/*
 * bwen_solver.h - Dual-compiled C0++/C0/C++17 multi-tier solver for unified
 * Tier 1 (BWEN) and Tier 2 (ELITIST_L12, GROUP_SGL_L2) convex optimization.
 *
 * Architecture:
 *   - Fast Tier: Working-set + Active-set + Anderson-Accelerated Cyclic Block
 *     Coordinate Descent (m <= 5, regularized Gram solve via small Cholesky) +
 *     certified Gap-Safe & box-saturation screening + 4-way unrolled dot/axpy +
 *     periodic exact residual refresh.
 *   - Safeguarded Monotone Tier: Cycle-level monotone objective check guarding
 *     every Anderson proposal against the monotone base BCD sweep, plus
 *     outer-epoch verified fallback.
 *   - Canonical 6-arg canon3BufAbi entrypoint `bwen_solve_and_check_bytes`
 *     independently verified by `bwen_checker.h`.
 *
 * Strictly obeys LeanQbe C0/C0++ rules: <= 6 args per fn, 0 recursion,
 * 0 malloc, 0 &local, 0 local arrays, no f64 in multi-return tuples, <= 100 cols.
 */

#include "bwen_checker.h"

#define BWEN_AA_MAX_M  5u

typedef struct {
  f64 tol;
  u64 max_iters;
  u32 anderson_m;
  u32 enable_screen;
  u32 check_freq;
  u32 warm_start;
} BwenSolveCfg;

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
  f64 *aa_x;       /* (aa_cap + 1) * p */
  f64 *aa_g;       /* (aa_cap + 1) * p */
  f64 *aa_mat;     /* aa_cap * aa_cap */
  f64 *aa_rhs;     /* aa_cap */
  f64 *aa_gamma;   /* aa_cap */
  u32 aa_cap;
  u32 aa_len;
  u64 iters;
  u64 aa_accepted;
  u64 aa_rejected;
  u64 safeguard_fallbacks;
} BwenSolveState;

/* Exact scratch size in bytes for bwen_solve_and_check_bytes / bwen_solve_buf */
static inline u64 bwen_solver_work_bytes(u64 n, u64 p, u64 n_groups,
                                         u32 anderson_m) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return 0ULL;
  }
  u64 ng = (n_groups == 0ULL) ? 1ULL : n_groups;
  u64 m = (anderson_m > BWEN_AA_MAX_M) ? (u64)BWEN_AA_MAX_M : (u64)anderson_m;

  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + p * 8ULL;                                /* beta */
  sz = sz + n * 8ULL;                                /* theta */
  sz = sz + bwen_align8(p);                          /* screen */
  sz = sz + bwen_align8((u64)sizeof(BwenProb));      /* prob */
  sz = sz + bwen_align8((u64)sizeof(BwenSolveCfg));  /* cfg */
  sz = sz + bwen_align8((u64)sizeof(BwenSolveState));/* st */
  sz = sz + p * 8ULL;                                /* col_norm2 */
  sz = sz + p * 8ULL;                                /* col_norm_hi */
  sz = sz + ng * 8ULL;                               /* grp_lip */
  sz = sz + ng * 8ULL;                               /* grp_frob */
  sz = sz + n * 8ULL;                                /* r */
  sz = sz + 2ULL * n * 8ULL;                         /* work_2n */
  sz = sz + p * 8ULL;                                /* beta_prev */
  sz = sz + p * 8ULL;                                /* beta_tmp */
  sz = sz + n * 8ULL;                                /* r_tmp */
  sz = sz + bwen_align8(ng);                         /* ws_grp */
  sz = sz + bwen_align8(p);                          /* ws_coord */
  if (m > 0ULL) {
    sz = sz + (m + 1ULL) * p * 8ULL;                 /* aa_x */
    sz = sz + (m + 1ULL) * p * 8ULL;                 /* aa_g */
    sz = sz + (m * m + 2ULL * m) * 8ULL;             /* aa_mat, aa_rhs, aa_gamma */
  }
  return sz;
}

/* 4-way unrolled dot product */
static inline f64 bwen_fast_dot(const f64 *a, const f64 *b, u64 n) {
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

/* 4-way unrolled AXPY: dst[i] += scale * src[i] */
static inline void bwen_fast_axpy(f64 *dst, const f64 *src, f64 scale, u64 n) {
  u64 i = 0ULL;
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
}

/* Exact residual refresh: r = y - X * beta (sparse-aware over beta[j] != 0) */
static inline void bwen_refresh_residual(const BwenProb *prob,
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

/* Fast RN-even primal objective evaluation (for Anderson monotone safeguard) */
static inline f64 bwen_eval_primal_fast(const BwenProb *prob,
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

/* Precompute certified column norms and block Lipschitz constants */
static inline bool bwen_precompute_norms(const BwenProb *prob,
                                         BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    st->col_norm2[j] = bwen_fast_dot(xj, xj, n);
    if (!iv_norm2_sq_f64(xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      return false;
    }
    st->col_norm_hi[j] = f64_sqrt_hi(st->cert.tmp_hi);
    if (!iv_is_finite(st->col_norm_hi[j])) { return false; }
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
    st->grp_lip[g] = frob;

    /* Power iteration for tighter spectral norm ||X_g||_2^2 on GROUP_SGL blocks */
    if (kd == BWEN_KIND_GROUP_SGL && (g1 - g0) >= 2ULL && frob > 0.0) {
      u64 dg = g1 - g0;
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
        while (i < n) { u[i] = 0.0; i = i + 1ULL; }
        k = 0ULL;
        while (k < dg) {
          if (v[k] != 0.0) {
            bwen_fast_axpy(u, prob->X + (g0 + k) * n, v[k], n);
          }
          k = k + 1ULL;
        }
        f64 u2 = bwen_fast_dot(u, u, n);
        if (!(u2 > 0.0)) { eig = 0.0; break; }
        eig = u2;
        f64 w2 = 0.0;
        k = 0ULL;
        while (k < dg) {
          f64 wk = bwen_fast_dot(prob->X + (g0 + k) * n, u, n);
          v[k] = wk;
          w2 = w2 + wk * wk;
          k = k + 1ULL;
        }
        if (!(w2 > 0.0)) { break; }
        f64 inv_w = 1.0 / c0_f64_sqrt(w2);
        k = 0ULL;
        while (k < dg) {
          v[k] = v[k] * inv_w;
          k = k + 1ULL;
        }
        it = it + 1u;
      }
      f64 est = 1.02 * eig;
      if (est < 1e-12 * frob) { est = frob; }
      st->grp_lip[g] = (est < frob) ? est : frob;
    }
    g = g + 1ULL;
  }
  return true;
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

/* Exact BWEN coordinate j update; returns |delta| */
static inline f64 bwen_update_coord_bwen(const BwenProb *prob,
                                         BwenSolveState *st, u64 j) {
  if (st->screen[j] != BWEN_SCREEN_ACTIVE) { return 0.0; }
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
static inline f64 bwen_update_group_elitist(const BwenProb *prob,
                                            BwenSolveState *st, u64 g) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  if (gw == 0.0) {
    f64 md = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 d = bwen_update_coord_bwen(prob, st, j);
      if (d > md) { md = d; }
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
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      const f64 *xj = prob->X + j * n;
      f64 old_b = st->beta[j];
      f64 s_other = s_g - iv_abs(old_b);
      if (s_other < 0.0) { s_other = 0.0; }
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
      if (ad > max_diff) { max_diff = ad; }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

/* Proximal block majorization update for GROUP_SGL_L2 block g (with L_g check) */
static inline f64 bwen_update_group_sgl(const BwenProb *prob,
                                        BwenSolveState *st, u64 g) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  if (gw == 0.0) {
    f64 md = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 d = bwen_update_coord_bwen(prob, st, j);
      if (d > md) { md = d; }
      j = j + 1ULL;
    }
    return md;
  }
  /* Singleton group: w_g * |beta_j| is exact extra symmetric L1 weight */
  if (g1 - g0 == 1ULL) {
    u64 j = g0;
    if (st->screen[j] != BWEN_SCREEN_ACTIVE) { return 0.0; }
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

  /* Check if all coordinates in group g are already screened */
  bool any_active = false;
  bool uniform_unb = true;
  f64 rho0 = prob->rho[g0];
  u64 j = g0;
  while (j < g1) {
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) { any_active = true; }
    if (prob->rho[j] != rho0 || iv_is_finite(prob->lo[j]) ||
        iv_is_finite(prob->hi[j])) {
      uniform_unb = false;
    }
    j = j + 1ULL;
  }
  if (!any_active) { return 0.0; }

  /* Store gradient g_neg[j] = <X_j, r> in work_2n or compute directly.
   * Use beta_tmp[g0..g1-1] for grad_neg = <X_j, r> (stays valid across L_g retries). */
  f64 *grad_neg = st->beta_tmp + g0;
  j = g0;
  while (j < g1) {
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      grad_neg[j - g0] = bwen_fast_dot(prob->X + j * n, st->r, n);
    } else {
      grad_neg[j - g0] = 0.0;
    }
    j = j + 1ULL;
  }

  f64 frob = st->grp_frob[g];
  f64 Lg = st->grp_lip[g];
  if (!(Lg > 0.0)) {
    /* Zero design block: pure regularizer minimization */
    f64 max_diff = 0.0;
    j = g0;
    while (j < g1) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 nb = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
        f64 d = iv_abs(nb - st->beta[j]);
        st->beta[j] = nb;
        if (d > max_diff) { max_diff = d; }
      }
      j = j + 1ULL;
    }
    return max_diff;
  }

  /* Majorization-checked proximal block step (at most 6 L_g bumps) */
  u32 retry = 0u;
  while (retry < 6u) {
    f64 s_sq = 0.0;
    j = g0;
    while (j < g1) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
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
    f64 s_norm = c0_f64_sqrt(s_sq);

    /* Compute proposed delta_g and accumulate u = X_g * delta_g in r_tmp */
    u64 i = 0ULL;
    while (i < n) { st->r_tmp[i] = 0.0; i = i + 1ULL; }
    f64 d_sq = 0.0;
    f64 max_diff = 0.0;

    if (uniform_unb) {
      f64 scale = 0.0;
      if (s_norm > gw) {
        scale = (1.0 - gw / s_norm) / (Lg + rho0);
      }
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
          f64 sj = 0.0;
          if (zj > prob->lam_pos[j]) { sj = zj - prob->lam_pos[j]; }
          else if (zj < -prob->lam_neg[j]) { sj = zj + prob->lam_neg[j]; }
          f64 nb = scale * sj;
          f64 diff = nb - st->beta[j];
          d_sq = d_sq + diff * diff;
          if (iv_abs(diff) > max_diff) { max_diff = iv_abs(diff); }
          if (diff != 0.0) {
            bwen_fast_axpy(st->r_tmp, prob->X + j * n, diff, n);
          }
        }
        j = j + 1ULL;
      }
      f64 u_sq = bwen_fast_dot(st->r_tmp, st->r_tmp, n);
      if (d_sq == 0.0 || u_sq <= (Lg * (1.0 + 1e-12)) * d_sq || Lg >= frob) {
        /* Accept step and commit beta_g & residual r -= u */
        j = g0;
        while (j < g1) {
          if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
            f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
            f64 sj = 0.0;
            if (zj > prob->lam_pos[j]) { sj = zj - prob->lam_pos[j]; }
            else if (zj < -prob->lam_neg[j]) { sj = zj + prob->lam_neg[j]; }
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
      if (Lg > frob) { Lg = frob; }
    } else {
      /* General Group/SGL (heterogeneous rho or finite box): 1D bisection on t = ||x||_2 */
      bool zero_in_box = true;
      f64 t_hi = 0.0;
      j = g0;
      while (j < g1) {
        if (prob->lo[j] > 0.0 || prob->hi[j] < 0.0) { zero_in_box = false; }
        f64 x_inf = st->beta[j];
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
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
          if (tm <= t_lo || tm >= t_hi) { break; }
          f64 x2 = 0.0;
          j = g0;
          while (j < g1) {
            f64 xj_v = st->beta[j];
            if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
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
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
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
          if (iv_abs(diff) > max_diff) { max_diff = iv_abs(diff); }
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
          if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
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
      if (Lg > frob) { Lg = frob; }
    }
    retry = retry + 1u;
  }
  st->grp_lip[g] = frob;
  return 0.0;
}

/* Perform one full or working-set cyclic block sweep; returns max |delta_j| */
static inline f64 bwen_sweep_blocks(const BwenProb *prob,
                                    BwenSolveState *st, u32 ws_only) {
  u64 ng = bwen_eff_n_groups(prob);
  f64 max_diff = 0.0;
  u64 g = 0ULL;
  while (g < ng) {
    if (ws_only != 0u && st->ws_grp[g] == 0u) {
      g = g + 1ULL;
      continue;
    }
    u32 kd = bwen_grp_kind(prob, g);
    f64 d = 0.0;
    if (kd == BWEN_KIND_BWEN) {
      u64 g0 = bwen_grp_start(prob, g);
      u64 g1 = bwen_grp_end(prob, g);
      u64 j = g0;
      while (j < g1) {
        if (ws_only == 0u || st->ws_coord[j] != 0u) {
          f64 dj = bwen_update_coord_bwen(prob, st, j);
          if (dj > d) { d = dj; }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_ELITIST) {
      d = bwen_update_group_elitist(prob, st, g);
    } else {
      d = bwen_update_group_sgl(prob, st, g);
    }
    if (d > max_diff) { max_diff = d; }
    g = g + 1ULL;
  }
  return max_diff;
}

/* Snap any newly Gap-Safe screened coordinate to its certified optimal value */
static inline bool bwen_apply_screen_pins(const BwenProb *prob,
                                          BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  bool any_changed = false;
  u64 j = 0ULL;
  while (j < p) {
    u8 sc = st->screen[j];
    if (sc != BWEN_SCREEN_ACTIVE) {
      f64 target = 0.0;
      if (sc == BWEN_SCREEN_LO) { target = prob->lo[j]; }
      else if (sc == BWEN_SCREEN_HI) { target = prob->hi[j]; }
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

/* Build coordinate & block working set using Gauss-Southwell-q KKT violations.
 * Returns true if working set is strictly smaller than full unscreened set. */
static inline bool bwen_build_working_set(const BwenProb *prob,
                                          BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);

  u64 unscreened_coords = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      st->ws_coord[j] = 1u;
      unscreened_coords = unscreened_coords + 1ULL;
    } else {
      st->ws_coord[j] = 0u;
    }
    j = j + 1ULL;
  }

  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    bool has_act = false;
    j = g0;
    while (j < g1) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) { has_act = true; break; }
      j = j + 1ULL;
    }
    st->ws_grp[g] = has_act ? (u8)1u : (u8)0u;
    g = g + 1ULL;
  }

  if (unscreened_coords <= 128ULL) {
    return false;
  }

  /* Large unscreened count: keep active support + top KKT violators */
  f64 max_viol = 0.0;
  g = 0ULL;
  while (g < ng) {
    if (st->ws_grp[g] == 0u) { g = g + 1ULL; continue; }
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);

    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
          if (st->beta[j] != base) {
            st->beta_tmp[j] = -1.0; /* always keep in working set */
          } else {
            f64 lj2 = st->col_norm2[j];
            f64 a_j = lj2 + prob->rho[j];
            f64 c_j = bwen_fast_dot(prob->X + j * n, st->r, n) + lj2 * st->beta[j];
            f64 nb = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                           prob->lam_neg[j], prob->lo[j], prob->hi[j]);
            f64 viol = iv_abs(nb - st->beta[j]) * c0_f64_sqrt(a_j);
            st->beta_tmp[j] = viol;
            if (viol > max_viol) { max_viol = viol; }
          }
        } else {
          st->beta_tmp[j] = 0.0;
        }
        j = j + 1ULL;
      }
    } else {
      bool is_nz = false;
      f64 viol = 0.0;
      f64 sq_v = 0.0;
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
          if (st->beta[j] != base) { is_nz = true; }
          f64 vj = bwen_fast_dot(prob->X + j * n, st->r, n);
          f64 sp = vj - prob->lam_pos[j];
          f64 sn = -vj - prob->lam_neg[j];
          f64 sj = iv_max(0.0, iv_max(sp, sn));
          if (kd == BWEN_KIND_GROUP_SGL) {
            sq_v = sq_v + sj * sj;
          } else if (sj > viol) {
            viol = sj;
          }
        }
        j = j + 1ULL;
      }
      if (kd == BWEN_KIND_GROUP_SGL) {
        f64 sn = c0_f64_sqrt(sq_v);
        viol = (sn > gw) ? (sn - gw) : 0.0;
      }
      f64 mark = is_nz ? -1.0 : viol;
      j = g0;
      while (j < g1) {
        st->beta_tmp[j] = mark;
        j = j + 1ULL;
      }
      if (!is_nz && viol > max_viol) { max_viol = viol; }
    }
    g = g + 1ULL;
  }

  f64 thr = 0.25 * max_viol;
  u64 ws_coords = 0ULL;
  g = 0ULL;
  while (g < ng) {
    if (st->ws_grp[g] == 0u) { g = g + 1ULL; continue; }
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    bool grp_any = false;
    j = g0;
    while (j < g1) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 mark = st->beta_tmp[j];
        if (mark < 0.0 || (max_viol > 0.0 && mark >= thr)) {
          st->ws_coord[j] = 1u;
          ws_coords = ws_coords + 1ULL;
          grp_any = true;
        } else {
          st->ws_coord[j] = 0u;
        }
      }
      j = j + 1ULL;
    }
    st->ws_grp[g] = grp_any ? (u8)1u : (u8)0u;
    g = g + 1ULL;
  }

  if (ws_coords == 0ULL) {
    /* All viol == 0: fall back to full unscreened sweep */
    j = 0ULL;
    while (j < p) {
      st->ws_coord[j] = (st->screen[j] == BWEN_SCREEN_ACTIVE) ? (u8)1u : (u8)0u;
      j = j + 1ULL;
    }
    g = 0ULL;
    while (g < ng) {
      u64 g0 = bwen_grp_start(prob, g);
      u64 g1 = bwen_grp_end(prob, g);
      bool has_act = false;
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) { has_act = true; break; }
        j = j + 1ULL;
      }
      st->ws_grp[g] = has_act ? (u8)1u : (u8)0u;
      g = g + 1ULL;
    }
    return false;
  }
  return ws_coords < unscreened_coords;
}

/*
 * In-place small SPD Cholesky solve A * x = b (m <= BWEN_AA_MAX_M),
 * zero stack arrays, zero recursion. Overwrites lower triangle of A with L.
 */
static inline bool bwen_chol_solve(f64 *A, f64 *b, f64 *x, u64 m) {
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
  /* Forward solve L * y = b (store y in x) */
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
  /* Backward solve L^T * x = y */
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

/*
 * Record fixed-point pair (x_in, g = x_out - x_in) into Anderson history
 * (shifting window when full).
 */
static inline void bwen_aa_push(BwenSolveState *st, u64 p,
                                const f64 *x_in, const f64 *x_out) {
  if (st->aa_cap == 0u) { return; }
  u32 cap_pts = st->aa_cap + 1u;
  if (st->aa_len >= cap_pts) {
    /* Shift slots [1..cap_pts-1] down to [0..cap_pts-2] */
    u32 s = 0u;
    while (s + 1u < cap_pts) {
      f64 *dx = st->aa_x + (u64)s * p;
      const f64 *sx = st->aa_x + (u64)(s + 1u) * p;
      f64 *dg = st->aa_g + (u64)s * p;
      const f64 *sg = st->aa_g + (u64)(s + 1u) * p;
      u64 j = 0ULL;
      while (j < p) {
        dx[j] = sx[j];
        dg[j] = sg[j];
        j = j + 1ULL;
      }
      s = s + 1u;
    }
    st->aa_len = cap_pts - 1u;
  }
  u64 slot = (u64)st->aa_len;
  f64 *dst_x = st->aa_x + slot * p;
  f64 *dst_g = st->aa_g + slot * p;
  u64 j = 0ULL;
  while (j < p) {
    dst_x[j] = x_in[j];
    dst_g[j] = x_out[j] - x_in[j];
    j = j + 1ULL;
  }
  st->aa_len = st->aa_len + 1u;
}

/*
 * Anderson Type-II extrapolation with cycle-level monotone safeguard:
 *   Forms regularized normal equations (dG^T dG + reg*I) * gamma = dG^T g_last,
 *   solves via small Cholesky, projects candidate onto box + screen pins,
 *   and accepts ONLY if P(beta_cand) < P(beta_current).
 *   On rejection, retains the guaranteed-monotone base iterate and resets history.
 */
static inline bool bwen_anderson_safeguarded_step(const BwenProb *prob,
                                                  BwenSolveState *st) {
  if (st->aa_cap == 0u || st->aa_len < 2u) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 m = (u64)(st->aa_len - 1u);
  if (m > (u64)st->aa_cap) { m = (u64)st->aa_cap; }

  const f64 *g_last = st->aa_g + m * p;
  f64 *H = st->aa_mat;
  f64 *rhs = st->aa_rhs;
  f64 *gamma = st->aa_gamma;

  f64 trace = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    const f64 *ga0 = st->aa_g + a * p;
    const f64 *ga1 = st->aa_g + (a + 1ULL) * p;
    f64 r_a = 0.0;
    u64 j = 0ULL;
    while (j < p) {
      f64 dga = ga1[j] - ga0[j];
      r_a = r_a + dga * g_last[j];
      j = j + 1ULL;
    }
    rhs[a] = r_a;

    u64 b = 0ULL;
    while (b <= a) {
      const f64 *gb0 = st->aa_g + b * p;
      const f64 *gb1 = st->aa_g + (b + 1ULL) * p;
      f64 hab = 0.0;
      j = 0ULL;
      while (j < p) {
        hab = hab + (ga1[j] - ga0[j]) * (gb1[j] - gb0[j]);
        j = j + 1ULL;
      }
      H[a * m + b] = hab;
      H[b * m + a] = hab;
      b = b + 1ULL;
    }
    trace = trace + H[a * m + a];
    a = a + 1ULL;
  }

  if (!iv_is_finite(trace) || !(trace > 0.0)) {
    st->aa_len = 0u;
    return false;
  }
  f64 reg = 1e-10 * (trace / (f64)m) + 1e-18;
  a = 0ULL;
  while (a < m) {
    H[a * m + a] = H[a * m + a] + reg;
    a = a + 1ULL;
  }

  if (!bwen_chol_solve(H, rhs, gamma, m)) {
    st->aa_rejected = st->aa_rejected + 1ULL;
    st->safeguard_fallbacks = st->safeguard_fallbacks + 1ULL;
    st->aa_len = 0u;
    return false;
  }

  /* Construct candidate beta_cand = T(x_last) - sum_k gamma_k * (dx_k + dg_k) */
  f64 *cand = st->beta_tmp;
  u64 j = 0ULL;
  while (j < p) {
    cand[j] = st->beta[j];
    j = j + 1ULL;
  }
  a = 0ULL;
  while (a < m) {
    f64 gk = gamma[a];
    const f64 *xa0 = st->aa_x + a * p;
    const f64 *xa1 = st->aa_x + (a + 1ULL) * p;
    const f64 *ga0 = st->aa_g + a * p;
    const f64 *ga1 = st->aa_g + (a + 1ULL) * p;
    j = 0ULL;
    while (j < p) {
      f64 df = (xa1[j] - xa0[j]) + (ga1[j] - ga0[j]);
      cand[j] = cand[j] - gk * df;
      j = j + 1ULL;
    }
    a = a + 1ULL;
  }

  /* Enforce primal box feasibility and certified screen pins */
  j = 0ULL;
  while (j < p) {
    u8 sc = st->screen[j];
    if (sc == BWEN_SCREEN_ZERO) {
      cand[j] = 0.0;
    } else if (sc == BWEN_SCREEN_LO) {
      cand[j] = prob->lo[j];
    } else if (sc == BWEN_SCREEN_HI) {
      cand[j] = prob->hi[j];
    } else {
      f64 cj = cand[j];
      if (!iv_is_finite(cj)) {
        st->aa_rejected = st->aa_rejected + 1ULL;
        st->safeguard_fallbacks = st->safeguard_fallbacks + 1ULL;
        st->aa_len = 0u;
        return false;
      }
      cand[j] = iv_clamp(cj, prob->lo[j], prob->hi[j]);
    }
    j = j + 1ULL;
  }

  /* Cycle-level monotone safeguard: compare exact objectives P(cand) < P(base) */
  bwen_refresh_residual(prob, cand, st->r_tmp);
  f64 p_cand = bwen_eval_primal_fast(prob, cand, st->r_tmp);
  f64 p_base = bwen_eval_primal_fast(prob, st->beta, st->r);

  if (iv_is_finite(p_cand) && iv_is_finite(p_base) && p_cand < p_base) {
    j = 0ULL;
    while (j < p) { st->beta[j] = cand[j]; j = j + 1ULL; }
    u64 i = 0ULL;
    while (i < n) { st->r[i] = st->r_tmp[i]; i = i + 1ULL; }
    st->aa_accepted = st->aa_accepted + 1ULL;
    return true;
  }

  st->aa_rejected = st->aa_rejected + 1ULL;
  st->safeguard_fallbacks = st->safeguard_fallbacks + 1ULL;
  st->aa_len = 0u;
  return false;
}

/* Build optimal dual witness theta from current (beta, r) */
static inline bool bwen_build_dual_witness(const BwenProb *prob,
                                           BwenSolveState *st) {
  return bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert);
}

/* Initialize BwenSolveState carving disjoint aligned regions from work */
static inline bool bwen_solve_init_state(const BwenProb *prob, u8 *work,
                                         u64 wlen, u32 anderson_m,
                                         BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  u32 m = (anderson_m > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : anderson_m;

  u64 need = bwen_solver_work_bytes(n, p, prob->n_groups, m);
  if (need == 0ULL || wlen < need) {
    /* Fall back to m = 0 if work has room for pure monotone BCD */
    m = 0u;
    need = bwen_solver_work_bytes(n, p, prob->n_groups, 0u);
    if (need == 0ULL || wlen < need) { return false; }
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

  st->aa_cap = m;
  st->aa_len = 0u;
  if (m > 0u) {
    u64 mu = (u64)m;
    st->aa_x = (f64 *)(work + off);
    off = off + (mu + 1ULL) * p * 8ULL;
    st->aa_g = (f64 *)(work + off);
    off = off + (mu + 1ULL) * p * 8ULL;
    st->aa_mat = (f64 *)(work + off);
    off = off + mu * mu * 8ULL;
    st->aa_rhs = (f64 *)(work + off);
    off = off + mu * 8ULL;
    st->aa_gamma = (f64 *)(work + off);
  } else {
    st->aa_x = NULL;
    st->aa_g = NULL;
    st->aa_mat = NULL;
    st->aa_rhs = NULL;
    st->aa_gamma = NULL;
  }

  st->iters = 0ULL;
  st->aa_accepted = 0ULL;
  st->aa_rejected = 0ULL;
  st->safeguard_fallbacks = 0ULL;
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
 * Core multi-tier solver + independent a posteriori checker.
 * Writes certified beta, theta, screen into work, populates st->cert,
 * and returns true iff independently certified gap_hi <= cfg->tol.
 */
static inline bool bwen_solve_core(const BwenProb *prob,
                                   const BwenSolveCfg *cfg,
                                   BwenSolveState *st) {
  if (!bwen_validate_prob(prob) || cfg == NULL || st == NULL) {
    if (st != NULL) { st->cert.err_code = BWEN_ERR_BAD_PROB; }
    return false;
  }
  if (!iv_is_finite(cfg->tol) || !(cfg->tol >= 0.0)) {
    st->cert.err_code = BWEN_ERR_BAD_PROB;
    return false;
  }

  u64 p = prob->p;
  u64 max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters;
  u32 check_freq = (cfg->check_freq == 0u) ? 10u : cfg->check_freq;

  /* Initialize screening array and feasible primal beta */
  u64 j = 0ULL;
  while (j < p) {
    st->screen[j] = BWEN_SCREEN_ACTIVE;
    if (cfg->warm_start == 0u) {
      st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    } else {
      f64 bj = st->beta[j];
      st->beta[j] = iv_is_finite(bj) ? iv_clamp(bj, prob->lo[j], prob->hi[j])
                                     : iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    }
    j = j + 1ULL;
  }

  if (!bwen_precompute_norms(prob, st)) {
    st->cert.err_code = BWEN_ERR_PRIMAL_NONFIN;
    return false;
  }

  bwen_refresh_residual(prob, st->beta, st->r);

  /* Iteration 0 certificate check (instant exit for y == 0 or optimal warm start) */
  if (bwen_build_dual_witness(prob, st) &&
      bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                st->work_2n, &st->cert)) {
    if (cfg->enable_screen != 0u) {
      bwen_cert_screen(prob, st->theta, st->col_norm_hi, st->screen, &st->cert);
    }
    return true;
  }
  if (cfg->enable_screen != 0u && iv_is_finite(st->cert.rad_hi)) {
    bwen_cert_screen(prob, st->theta, st->col_norm_hi, st->screen, &st->cert);
    bwen_apply_screen_pins(prob, st);
  }

  f64 best_P_hi = st->cert.P_hi;
  u32 monotone_cooldown = 0u;

  while (st->iters < max_iters) {
    /* Refresh working set at the start of each outer epoch */
    bool use_ws = bwen_build_working_set(prob, st);
    st->aa_len = 0u;

    /* Inner working-set epoch with Anderson + cycle-level monotone safeguard */
    u32 inner_lim = check_freq;
    u32 inner = 0u;
    while (inner < inner_lim && st->iters < max_iters) {
      j = 0ULL;
      while (j < p) { st->beta_prev[j] = st->beta[j]; j = j + 1ULL; }

      f64 step_max = bwen_sweep_blocks(prob, st, use_ws ? 1u : 0u);
      st->iters = st->iters + 1ULL;

      if (st->aa_cap > 0u && monotone_cooldown == 0u && step_max > 0.0) {
        bwen_aa_push(st, p, st->beta_prev, st->beta);
        if (st->aa_len >= 2u && ((inner & 1u) == 1u || st->aa_len > st->aa_cap)) {
          bwen_anderson_safeguarded_step(prob, st);
        }
      } else if (monotone_cooldown > 0u) {
        monotone_cooldown = monotone_cooldown - 1u;
      }

      if (step_max <= 1e-15) {
        break;
      }
      inner = inner + 1u;
    }

    /* Full unscreened sweep before duality check when working set was active */
    if (use_ws && st->iters < max_iters) {
      bwen_sweep_blocks(prob, st, 0u);
      st->iters = st->iters + 1ULL;
    }

    /* Periodic exact residual refresh + certified duality check + screening */
    bwen_refresh_residual(prob, st->beta, st->r);
    bwen_build_dual_witness(prob, st);
    bool cert_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                             st->work_2n, &st->cert);

    if (cfg->enable_screen != 0u && iv_is_finite(st->cert.rad_hi)) {
      u64 prev_sc = st->cert.screened_count;
      u64 new_sc = bwen_cert_screen(prob, st->theta, st->col_norm_hi,
                                    st->screen, &st->cert);
      if (new_sc > prev_sc && bwen_apply_screen_pins(prob, st)) {
        st->aa_len = 0u;
        bwen_refresh_residual(prob, st->beta, st->r);
        bwen_build_dual_witness(prob, st);
        cert_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                            st->work_2n, &st->cert);
      }
    }

    if (cert_ok) {
      return true;
    }

    /* Outer-epoch monotone safeguard: if certified P_hi stalled/regressed, cooldown AA */
    if (iv_is_finite(st->cert.P_hi)) {
      if (st->cert.P_hi > best_P_hi) {
        monotone_cooldown = 4u;
        st->aa_len = 0u;
        st->safeguard_fallbacks = st->safeguard_fallbacks + 1ULL;
      } else {
        best_P_hi = st->cert.P_hi;
      }
    }
  }

  /* Final exact refresh + independent check after hitting max_iters */
  bwen_refresh_residual(prob, st->beta, st->r);
  bwen_build_dual_witness(prob, st);
  return bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                   st->work_2n, &st->cert);
}

/*
 * Canonical 6-arg canon3BufAbi flat-bytes entrypoint:
 *   prob_buf : BWN1 wire problem buffer (length plen bytes)
 *   aux_buf  : optional config/warm-start buffer (length alen bytes):
 *                alen == 0 : default tol=1e-10, max_iters=5000, m=5, screen=1
 *                [0..8)    : tol (f64 bits)
 *                [8..16)   : max_iters (u64, 0 => 5000)
 *                [16..24)  : flags_and_m (bits 0..7: anderson_m; bit 8: no_screen;
 *                            bits 16..31: check_freq)
 *                [24..24+8*p) : optional warm-start beta[p]
 *   work     : caller-provided 8-byte aligned scratch/output buffer (>= bwen_solver_work_bytes):
 *                [0..64)   : header [status, D_lo, P_hi, gap_hi, iters, screened, n, p]
 *                [64..64+8*p) : certified beta[p]
 *                [64+8*p..64+8*(p+n)) : certified theta[n]
 *                [64+8*(p+n)..+align8(p)) : screen[p]
 *   Returns 1ULL iff independently certified gap_hi <= tol, else 0ULL.
 */
static inline u64 bwen_solve_and_check_bytes(const u8 *prob_buf, u64 plen,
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

  if (prob_buf == NULL) { return 0ULL; }
  if (alen > 0ULL && (aux_buf == NULL || (((u64)aux_buf | alen) & 7ULL) != 0ULL)) {
    return 0ULL;
  }

  /* Peek n, p, n_groups from BWN1 header to locate internal struct slots */
  if (plen < BWEN_WIRE_HDR_BYTES || (((u64)prob_buf | plen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_rd_u64(prob_buf, 32ULL);
  if (bwen_prob_bytes_size(n, p, ng) != plen) { return 0ULL; }

  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 cfg_sz = bwen_align8((u64)sizeof(BwenSolveCfg));
  u64 st_sz = bwen_align8((u64)sizeof(BwenSolveState));
  if (wlen < hdr_and_out + prob_sz + cfg_sz + st_sz) { return 0ULL; }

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
    if (mi > 0ULL) { cfg->max_iters = mi; }
  }
  if (alen >= 24ULL) {
    u64 fm = bwen_rd_u64(aux_buf, 16ULL);
    u32 m_req = (u32)(fm & 0xFFULL);
    cfg->anderson_m = (m_req > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : m_req;
    cfg->enable_screen = ((fm & 0x100ULL) == 0ULL) ? 1u : 0u;
    u32 cf = (u32)((fm >> 16ULL) & 0xFFFFULL);
    if (cf > 0u) { cfg->check_freq = cf; }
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

  bool ok = bwen_solve_core(prob, cfg, st);

  /* Independent final a posteriori certification check */
  bool final_cert = false;
  if (ok) {
    final_cert = bwen_check_cert(prob, st->beta, st->theta, cfg->tol,
                                 st->work_2n, &st->cert);
    if (cfg->enable_screen != 0u && iv_is_finite(st->cert.rad_hi)) {
      bwen_cert_screen(prob, st->theta, st->col_norm_hi, st->screen, &st->cert);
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
