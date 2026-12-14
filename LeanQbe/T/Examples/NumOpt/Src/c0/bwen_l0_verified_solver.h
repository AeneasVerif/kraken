#ifndef LEANQBE_NUMOPT_BWEN_L0_VERIFIED_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_L0_VERIFIED_SOLVER_H

/*
 * bwen_l0_verified_solver.h - Direct verified in-place C0 l0 Branch-and-Bound
 * solver for l0-regularized Box-Constrained Weighted Elastic Net (L0-BWEN).
 *
 * Reuses all 39 verified functions of iv64.h + bwen_checker.h verbatim via
 * #include, and adds 8 clean BWEN_FN functions:
 *   - Explicit O(p^2)-byte DFS stack of open boxes (0 recursion, 0 tree I/O).
 *   - Fast bounded-fuel node-relaxation proposal helper (memory-safety only).
 *   - Verified incumbent update, verified outward-rounded D_lo(assign, theta)
 *     pruning, verified Simultaneous Node Screening, and verified binary
 *     branching directly prove global exact l0-optimality when stack empties.
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, no f64 in multi-return tuples, <= 100 cols.
 */

#include "bwen_checker.h"

#define L0_VSOLV_MAX_P          4096ULL
#define L0_VSOLV_CFG_HDR        24ULL
#define L0_VSOLV_DEF_NODES      65536ULL
#define L0_VSOLV_DEF_LEAF_ITERS 256ULL
#define L0_VSOLV_MAX_LEAF_ITERS 4294967296ULL

#define L0_VSOLV_UNDEC      0u
#define L0_VSOLV_FIXED0     1u
#define L0_VSOLV_FIXED1     2u

typedef struct {
  BwenCertOut cert;
  f64 *beta_best;
  f64 *beta_cand;
  f64 *theta_cand;
  f64 *r_cand;
  f64 *work_2n;
  u8 *cur_assign;
  u8 *stack_buf;
  f64 best_P_hi;
  f64 min_D_lo;
  f64 max_gap_hi;
  u64 nodes_explored;
} BwenL0VsolvState;

/* 1. Exact 8-byte-aligned scratch buffer size in bytes (0 on invalid dims) */
BWEN_FN u64 bwen_l0_vsolv_work_bytes(u64 n, u64 p) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > L0_VSOLV_MAX_P) {
    return 0ULL;
  }
  u64 stride = bwen_align8(p);
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + p * 8ULL;                                    /* beta_best */
  sz = sz + bwen_align8((u64)sizeof(BwenProb));          /* prob */
  sz = sz + bwen_align8((u64)sizeof(BwenL0VsolvState));  /* st */
  sz = sz + 2ULL * n * 8ULL;                             /* work_2n */
  sz = sz + p * 8ULL;                                    /* beta_cand */
  sz = sz + n * 8ULL;                                    /* theta_cand */
  sz = sz + n * 8ULL;                                    /* r_cand */
  sz = sz + stride;                                      /* cur_assign */
  sz = sz + (p + 2ULL) * stride;                         /* stack_buf */
  return sz;
}

/* 2. Validate L0-BWEN problem: BWN1 with n_groups == 0, 0 in [lo, hi], lam0 >= 0 */
BWEN_FN bool bwen_l0_vsolv_validate_prob(const BwenProb *prob, const f64 *lam0) {
  if (!bwen_validate_prob(prob) || prob->n_groups != 0ULL ||
      prob->p > L0_VSOLV_MAX_P || lam0 == NULL) {
    return false;
  }
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    f64 lj = prob->lo[j];
    f64 hj = prob->hi[j];
    f64 l0 = lam0[j];
    if (!(lj <= 0.0 && 0.0 <= hj)) { return false; }
    if (!iv_is_finite(l0) || !(l0 >= 0.0)) { return false; }
    j = j + 1ULL;
  }
  return true;
}

/* 3. Certified primal upper bound P_hi >= P_l0(beta) */
BWEN_FN bool bwen_l0_vsolv_primal_upper(const BwenProb *prob, const f64 *lam0,
                                        const f64 *beta, f64 *work_2n,
                                        BwenCertOut *out) {
  if (!bwen_primal_upper(prob, beta, work_2n, out)) {
    return false;
  }
  u64 p = prob->p;
  f64 l0_hi = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    if (beta[j] != 0.0) {
      l0_hi = f64_add_hi(l0_hi, lam0[j]);
    }
    j = j + 1ULL;
  }
  f64 p_hi = f64_add_hi(out->P_hi, l0_hi);
  if (!iv_is_finite(p_hi)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  out->P_hi = p_hi;
  return true;
}

/* 4. Certified outward-rounded node dual lower bound D_lo <= D_node(assign, theta) */
BWEN_FN bool bwen_l0_vsolv_node_dual_lower(const BwenProb *prob, const f64 *lam0,
                                           const u8 *assign, const f64 *theta,
                                           BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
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
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 fixed_lam0_lo = 0.0;
  f64 conj_hi = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    u8 st = assign[j];
    if (st != L0_VSOLV_FIXED0) {
      if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
        out->err_code = BWEN_ERR_DUAL_INFEAS;
        out->D_lo = iv_ninf();
        return false;
      }
      f64 cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
      if (!iv_is_finite(cj)) {
        out->err_code = BWEN_ERR_DUAL_INFEAS;
        out->D_lo = iv_ninf();
        return false;
      }
      if (st == L0_VSOLV_FIXED1) {
        fixed_lam0_lo = f64_add_lo(fixed_lam0_lo, lam0[j]);
        conj_hi = f64_add_hi(conj_hi, cj);
      } else {
        f64 diff_hi = f64_sub_hi(cj, lam0[j]);
        if (!iv_is_finite(diff_hi)) {
          out->err_code = BWEN_ERR_DUAL_NONFIN;
          out->D_lo = iv_ninf();
          return false;
        }
        if (diff_hi > 0.0) {
          conj_hi = f64_add_hi(conj_hi, diff_hi);
        }
      }
      if (!iv_is_finite(fixed_lam0_lo) || !iv_is_finite(conj_hi)) {
        out->err_code = BWEN_ERR_DUAL_NONFIN;
        out->D_lo = iv_ninf();
        return false;
      }
    }
    j = j + 1ULL;
  }

  f64 base_lo = f64_add_lo(dual_fit_lo, fixed_lam0_lo);
  f64 D_lo = f64_sub_lo(base_lo, conj_hi);
  if (!iv_is_finite(D_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  out->D_lo = D_lo;
  return true;
}

/*
 * 5. Certified Simultaneous Node Screening:
 *    For each undecided coordinate j, if conj_hi(X_j^T theta) + gap_hi < lam0[j],
 *    soundly fixes assign[j] = L0_VSOLV_FIXED0. Returns count newly fixed.
 */
BWEN_FN u64 bwen_l0_vsolv_screen_node(const BwenProb *prob, const f64 *lam0,
                                      u8 *assign, const f64 *theta,
                                      f64 gap_hi, BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 fixed = 0ULL;
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    return 0ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    if (assign[j] == L0_VSOLV_UNDEC) {
      if (iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
        f64 cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
        if (iv_is_finite(cj)) {
          f64 sum_hi = f64_add_hi(cj, gap_hi);
          if (iv_is_finite(sum_hi) && sum_hi < lam0[j]) {
            assign[j] = L0_VSOLV_FIXED0;
            fixed = fixed + 1ULL;
          }
        }
      }
    }
    j = j + 1ULL;
  }
  return fixed;
}

/*
 * 6. Fast bounded-fuel node-relaxation proposal helper (memory-safety only):
 *    Runs 24 sweeps of l0 coordinate descent respecting assign, producing
 *    candidate primal beta_cand and residual dual theta_cand.
 */
BWEN_FN void bwen_l0_vsolv_node_propose(const BwenProb *prob, const f64 *lam0,
                                        const u8 *assign, f64 *beta_cand,
                                        f64 *theta_cand, f64 *r_cand) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    beta_cand[j] = 0.0;
    j = j + 1ULL;
  }
  u64 i = 0ULL;
  while (i < n) {
    r_cand[i] = prob->y[i];
    i = i + 1ULL;
  }

  u32 sw = 0u;
  while (sw < 24u) {
    j = 0ULL;
    while (j < p) {
      u8 st = assign[j];
      if (st != L0_VSOLV_FIXED0) {
        const f64 *xj = prob->X + j * n;
        f64 x2 = 0.0;
        f64 xr = 0.0;
        i = 0ULL;
        while (i < n) {
          f64 xv = xj[i];
          x2 = x2 + xv * xv;
          xr = xr + xv * r_cand[i];
          i = i + 1ULL;
        }
        f64 curv = x2 + prob->rho[j];
        if (iv_is_finite(curv) && curv > 0.0) {
          f64 bold = beta_cand[j];
          f64 g = x2 * bold + xr;
          f64 lp = prob->lam_pos[j];
          f64 ln = prob->lam_neg[j];
          f64 xunc = 0.0;
          if (g > lp) {
            xunc = (g - lp) / curv;
          } else if (g < -ln) {
            xunc = (g + ln) / curv;
          }
          f64 z1 = xunc;
          if (z1 < prob->lo[j]) { z1 = prob->lo[j]; }
          if (z1 > prob->hi[j]) { z1 = prob->hi[j]; }
          f64 bnew = z1;
          if (st == L0_VSOLV_UNDEC && z1 != 0.0) {
            f64 pen1 = (z1 > 0.0) ? (lp * z1) : (ln * (-z1));
            f64 obj1 = 0.5 * curv * z1 * z1 - g * z1 + pen1 + lam0[j];
            if (!(obj1 < 0.0)) {
              bnew = 0.0;
            }
          }
          if (iv_is_finite(bnew) && bnew != bold) {
            f64 delta = bold - bnew;
            beta_cand[j] = bnew;
            i = 0ULL;
            while (i < n) {
              r_cand[i] = r_cand[i] + delta * xj[i];
              i = i + 1ULL;
            }
          }
        }
      }
      j = j + 1ULL;
    }
    sw = sw + 1u;
  }

  i = 0ULL;
  while (i < n) {
    theta_cand[i] = r_cand[i];
    i = i + 1ULL;
  }
}

/*
 * 7. Certified outward-rounded & tight 1D half-line Fenchel conjugate on [0, b]
 *    for rho_j > 0 using only f64_next_up / f64_next_dn (sound and tight).
 */
BWEN_FN f64 bwen_l0_vsolv_half_conj_hi(f64 bar_c, f64 rho_j, f64 b) {
  if (!iv_is_finite(bar_c) || !iv_is_finite(rho_j) || !(rho_j > 0.0) ||
      !iv_is_finite(b) || !(b >= 0.0)) {
    return iv_pinf();
  }
  if (bar_c <= 0.0 || b == 0.0) {
    return 0.0;
  }
  f64 rb_hi = f64_next_up(rho_j * b);
  if (iv_is_finite(rb_hi) && bar_c >= rb_hi) {
    f64 lin_hi = f64_next_up(bar_c * b);
    f64 b2_lo = f64_next_dn(b * b);
    f64 rb2_lo = f64_next_dn(rho_j * b2_lo);
    f64 q_lo = f64_next_dn(0.5 * rb2_lo);
    return f64_next_up(lin_hi - q_lo);
  }
  f64 two_rho_lo = f64_next_dn(2.0 * rho_j);
  if (!iv_is_finite(two_rho_lo) || !(two_rho_lo > 0.0)) {
    return iv_pinf();
  }
  f64 c2_hi = f64_next_up(bar_c * bar_c);
  return f64_next_up(c2_hi / two_rho_lo);
}

/*
 * 8. Certified outward-rounded & tight primal upper bound P_hi >= P_l0(beta)
 *    using only f64_next_up / f64_next_dn (both sound and tight under regime).
 */
BWEN_FN bool bwen_l0_vsolv_leaf_primal_upper(const BwenProb *prob, const f64 *lam0,
                                             const f64 *beta, BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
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

  f64 fit_hi = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    f64 r_lo = prob->y[i];
    f64 r_hi = r_lo;
    j = 0ULL;
    while (j < p) {
      f64 bj = beta[j];
      if (bj != 0.0) {
        f64 pv = prob->X[j * n + i] * bj;
        f64 p_lo = f64_next_dn(pv);
        f64 p_hi = f64_next_up(pv);
        r_lo = f64_next_dn(r_lo - p_hi);
        r_hi = f64_next_up(r_hi - p_lo);
        if (!iv_is_finite(p_lo) || !iv_is_finite(p_hi) ||
            !iv_is_finite(r_lo) || !iv_is_finite(r_hi)) {
          out->err_code = BWEN_ERR_PRIMAL_NONFIN;
          out->P_hi = iv_pinf();
          return false;
        }
      }
      j = j + 1ULL;
    }
    f64 a_lo = iv_abs(r_lo);
    f64 a_hi = iv_abs(r_hi);
    f64 r_abs = (a_lo > a_hi) ? a_lo : a_hi;
    f64 r2_i = f64_next_up(r_abs * r_abs);
    fit_hi = f64_next_up(fit_hi + r2_i);
    if (!iv_is_finite(r2_i) || !iv_is_finite(fit_hi)) {
      out->err_code = BWEN_ERR_PRIMAL_NONFIN;
      out->P_hi = iv_pinf();
      return false;
    }
    i = i + 1ULL;
  }
  f64 half_fit_hi = f64_next_up(0.5 * fit_hi);
  if (!iv_is_finite(half_fit_hi)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }

  f64 pen_hi = 0.0;
  j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (bj != 0.0) {
      if (bj > 0.0) {
        f64 l1_j = f64_next_up(prob->lam_pos[j] * bj);
        pen_hi = f64_next_up(pen_hi + l1_j);
      } else {
        f64 l1_j = f64_next_up(prob->lam_neg[j] * (-bj));
        pen_hi = f64_next_up(pen_hi + l1_j);
      }
      f64 b2_hi = f64_next_up(bj * bj);
      f64 rb2_hi = f64_next_up(prob->rho[j] * b2_hi);
      f64 q_hi = f64_next_up(0.5 * rb2_hi);
      pen_hi = f64_next_up(pen_hi + q_hi);
      pen_hi = f64_next_up(pen_hi + lam0[j]);
    }
    if (!iv_is_finite(pen_hi)) {
      out->err_code = BWEN_ERR_PRIMAL_NONFIN;
      out->P_hi = iv_pinf();
      return false;
    }
    j = j + 1ULL;
  }

  f64 p_hi = f64_next_up(half_fit_hi + pen_hi);
  if (!iv_is_finite(p_hi)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    out->P_hi = iv_pinf();
    return false;
  }
  out->P_hi = p_hi;
  return true;
}

/*
 * 9. Certified outward-rounded & tight leaf dual lower bound
 *    D_lo <= D_node(assign, theta) for L0L2 leaves (assign[j] != UNDEC,
 *    rho[j] > 0, finite box) using only f64_next_up / f64_next_dn.
 */
BWEN_FN bool bwen_l0_vsolv_leaf_dual_lower(const BwenProb *prob, const f64 *lam0,
                                           const u8 *assign, const f64 *theta,
                                           BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 yt_lo = 0.0;
  f64 tt_hi = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    f64 ti = theta[i];
    if (!iv_is_finite(ti)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    f64 p_yt = f64_next_dn(prob->y[i] * ti);
    f64 p_tt = f64_next_up(ti * ti);
    yt_lo = f64_next_dn(yt_lo + p_yt);
    tt_hi = f64_next_up(tt_hi + p_tt);
    if (!iv_is_finite(p_yt) || !iv_is_finite(p_tt) ||
        !iv_is_finite(yt_lo) || !iv_is_finite(tt_hi)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    i = i + 1ULL;
  }
  f64 half_tt_hi = f64_next_up(0.5 * tt_hi);
  f64 dual_fit_lo = f64_next_dn(yt_lo - half_tt_hi);
  if (!iv_is_finite(half_tt_hi) || !iv_is_finite(dual_fit_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 fixed_lam0_lo = 0.0;
  f64 conj_hi = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    u8 st = assign[j];
    if (st == L0_VSOLV_FIXED1) {
      f64 rho_j = prob->rho[j];
      f64 lo_j = prob->lo[j];
      f64 hi_j = prob->hi[j];
      if (!(rho_j > 0.0) || !iv_is_finite(lo_j) || !iv_is_finite(hi_j)) {
        out->err_code = BWEN_ERR_DUAL_INFEAS;
        out->D_lo = iv_ninf();
        return false;
      }
      const f64 *xj = prob->X + j * n;
      f64 v_lo = 0.0;
      f64 v_hi = 0.0;
      i = 0ULL;
      while (i < n) {
        f64 pv = xj[i] * theta[i];
        f64 pv_lo = f64_next_dn(pv);
        f64 pv_hi = f64_next_up(pv);
        v_lo = f64_next_dn(v_lo + pv_lo);
        v_hi = f64_next_up(v_hi + pv_hi);
        if (!iv_is_finite(pv_lo) || !iv_is_finite(pv_hi) ||
            !iv_is_finite(v_lo) || !iv_is_finite(v_hi)) {
          out->err_code = BWEN_ERR_DUAL_NONFIN;
          out->D_lo = iv_ninf();
          return false;
        }
        i = i + 1ULL;
      }
      f64 bar_cp = f64_next_up(v_hi - prob->lam_pos[j]);
      f64 bar_cn = f64_next_up((-v_lo) - prob->lam_neg[j]);
      f64 psi_p = bwen_l0_vsolv_half_conj_hi(bar_cp, rho_j, hi_j);
      f64 psi_n = bwen_l0_vsolv_half_conj_hi(bar_cn, rho_j, -lo_j);
      if (!iv_is_finite(psi_p) || !iv_is_finite(psi_n)) {
        out->err_code = BWEN_ERR_DUAL_INFEAS;
        out->D_lo = iv_ninf();
        return false;
      }
      f64 cj = (psi_p > psi_n) ? psi_p : psi_n;
      fixed_lam0_lo = f64_next_dn(fixed_lam0_lo + lam0[j]);
      conj_hi = f64_next_up(conj_hi + cj);
      if (!iv_is_finite(fixed_lam0_lo) || !iv_is_finite(conj_hi)) {
        out->err_code = BWEN_ERR_DUAL_NONFIN;
        out->D_lo = iv_ninf();
        return false;
      }
    } else if (st != L0_VSOLV_FIXED0) {
      out->err_code = BWEN_ERR_DUAL_INFEAS;
      out->D_lo = iv_ninf();
      return false;
    }
    j = j + 1ULL;
  }

  f64 base_lo = f64_next_dn(dual_fit_lo + fixed_lam0_lo);
  f64 D_lo = f64_next_dn(base_lo - conj_hi);
  if (!iv_is_finite(base_lo) || !iv_is_finite(D_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  out->D_lo = D_lo;
  return true;
}

/* 10. Exact RN-even row residual refresh: r_out[i] = y[i] - sum_j X[j*n+i]*beta[j] */
BWEN_FN void bwen_l0_vsolv_refresh_res(const BwenProb *prob, const f64 *beta,
                                       f64 *r_out) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 i = 0ULL;
  while (i < n) {
    f64 s = prob->y[i];
    u64 j = 0ULL;
    while (j < p) {
      f64 bj = beta[j];
      if (bj != 0.0) {
        s = s - prob->X[j * n + i] * bj;
      }
      j = j + 1ULL;
    }
    r_out[i] = s;
    i = i + 1ULL;
  }
}

/*
 * 11. Verified strongly-convex leaf CCD solver on fixed support
 *     S = {j : assign[j] != FIXED0} with per-sweep residual refresh and final
 *     residual refresh into theta_cand.
 */
BWEN_FN void bwen_l0_vsolv_leaf_ccd(const BwenProb *prob, const u8 *assign,
                                    f64 *beta_cand, f64 *theta_cand,
                                    f64 *r_cand, u64 max_iters) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    beta_cand[j] = 0.0;
    j = j + 1ULL;
  }

  u64 sw = 0ULL;
  while (sw < max_iters) {
    bwen_l0_vsolv_refresh_res(prob, beta_cand, r_cand);
    j = 0ULL;
    while (j < p) {
      if (assign[j] != L0_VSOLV_FIXED0) {
        const f64 *xj = prob->X + j * n;
        f64 x2 = 0.0;
        f64 xr = 0.0;
        u64 i = 0ULL;
        while (i < n) {
          f64 xv = xj[i];
          x2 = x2 + xv * xv;
          xr = xr + xv * r_cand[i];
          i = i + 1ULL;
        }
        f64 curv = x2 + prob->rho[j];
        if (iv_is_finite(curv) && curv > 0.0) {
          f64 bold = beta_cand[j];
          f64 g = xr + x2 * bold;
          f64 lp = prob->lam_pos[j];
          f64 ln = prob->lam_neg[j];
          f64 xunc = 0.0;
          if (g > lp) {
            xunc = (g - lp) / curv;
          } else if (g < -ln) {
            xunc = (g + ln) / curv;
          }
          f64 bnew = xunc;
          if (bnew < prob->lo[j]) { bnew = prob->lo[j]; }
          if (bnew > prob->hi[j]) { bnew = prob->hi[j]; }
          if (iv_is_finite(bnew)) {
            f64 diff = bnew - bold;
            if (iv_is_finite(diff) && diff != 0.0) {
              beta_cand[j] = bnew;
              i = 0ULL;
              while (i < n) {
                r_cand[i] = r_cand[i] - diff * xj[i];
                i = i + 1ULL;
              }
            }
          }
        }
      }
      j = j + 1ULL;
    }
    sw = sw + 1ULL;
  }

  bwen_l0_vsolv_refresh_res(prob, beta_cand, theta_cand);
}

/*
 * 12. Verified leaf refinement & certification:
 *     Runs leaf_iters sweeps of leaf CCD, updates incumbent if improved (falling
 *     back to bwen_l0_vsolv_primal_upper if leaf_primal_upper rejects), certifies
 *     outward-rounded leaf dual lower bound D_lo (falling back to
 *     bwen_l0_vsolv_node_dual_lower when rho[j] == 0 or box bounds are infinite),
 *     and returns true iff gap_hi = f64_next_up(best_P_hi - D_lo) <= tol.
 */
BWEN_FN bool bwen_l0_vsolv_leaf_certify(const BwenProb *prob, const f64 *lam0,
                                        BwenL0VsolvState *st, f64 tol,
                                        u64 leaf_iters) {
  u64 p = prob->p;
  bwen_l0_vsolv_leaf_ccd(prob, st->cur_assign, st->beta_cand,
                         st->theta_cand, st->r_cand, leaf_iters);

  bool p_ok = bwen_l0_vsolv_leaf_primal_upper(prob, lam0, st->beta_cand, &st->cert);
  if (!p_ok) {
    p_ok = bwen_l0_vsolv_primal_upper(prob, lam0, st->beta_cand,
                                      st->work_2n, &st->cert);
  }
  if (p_ok) {
    if (st->cert.P_hi < st->best_P_hi) {
      st->best_P_hi = st->cert.P_hi;
      u64 j = 0ULL;
      while (j < p) {
        st->beta_best[j] = st->beta_cand[j];
        j = j + 1ULL;
      }
    }
  }

  bool d_ok = bwen_l0_vsolv_leaf_dual_lower(prob, lam0, st->cur_assign,
                                            st->theta_cand, &st->cert);
  if (!d_ok) {
    d_ok = bwen_l0_vsolv_node_dual_lower(prob, lam0, st->cur_assign,
                                         st->theta_cand, &st->cert);
  }
  if (d_ok) {
    f64 gap_hi = f64_next_up(st->best_P_hi - st->cert.D_lo);
    if (iv_is_finite(gap_hi) && gap_hi <= tol) {
      if (st->cert.D_lo < st->min_D_lo) { st->min_D_lo = st->cert.D_lo; }
      if (gap_hi > st->max_gap_hi) { st->max_gap_hi = gap_hi; }
      return true;
    }
  }
  return false;
}

/*
 * 13. Direct verified in-place DFS Branch-and-Bound core:
 *     Maintains explicit open-stack partition invariant in st->stack_buf.
 *     Returns true iff the DFS stack empties (global l0-optimality certified).
 *     flags bit 0: enable simultaneous node screening;
 *     flags >> 16: leaf_max_iters (0 => 256, capped at L0_VSOLV_MAX_LEAF_ITERS = 2^32).
 */
BWEN_FN bool bwen_l0_vsolv_dfs_core(const BwenProb *prob, const f64 *lam0,
                                    BwenL0VsolvState *st, f64 tol,
                                    u64 max_nodes, u64 flags) {
  u64 p = prob->p;
  u64 stride = bwen_align8(p);
  u64 stack_cap = p + 2ULL;
  u64 leaf_iters = flags >> 16ULL;
  if (leaf_iters == 0ULL) { leaf_iters = L0_VSOLV_DEF_LEAF_ITERS; }
  if (leaf_iters > L0_VSOLV_MAX_LEAF_ITERS) { leaf_iters = L0_VSOLV_MAX_LEAF_ITERS; }

  u64 j = 0ULL;
  while (j < p) {
    st->beta_best[j] = 0.0;
    st->stack_buf[j] = L0_VSOLV_UNDEC;
    j = j + 1ULL;
  }

  if (!bwen_l0_vsolv_leaf_primal_upper(prob, lam0, st->beta_best, &st->cert)) {
    st->best_P_hi = iv_pinf();
    st->min_D_lo = iv_ninf();
    st->max_gap_hi = iv_pinf();
    st->nodes_explored = 0ULL;
    return false;
  }
  st->best_P_hi = st->cert.P_hi;
  st->min_D_lo = iv_pinf();
  st->max_gap_hi = 0.0;
  st->nodes_explored = 0ULL;

  u64 sp = 1ULL;
  while (sp > 0ULL && st->nodes_explored < max_nodes) {
    sp = sp - 1ULL;
    u8 *slot = st->stack_buf + sp * stride;
    j = 0ULL;
    while (j < p) {
      st->cur_assign[j] = slot[j];
      j = j + 1ULL;
    }
    st->nodes_explored = st->nodes_explored + 1ULL;

    bwen_l0_vsolv_node_propose(prob, lam0, st->cur_assign,
                               st->beta_cand, st->theta_cand, st->r_cand);

    if (bwen_l0_vsolv_primal_upper(prob, lam0, st->beta_cand, st->work_2n, &st->cert)) {
      if (st->cert.P_hi < st->best_P_hi) {
        st->best_P_hi = st->cert.P_hi;
        j = 0ULL;
        while (j < p) {
          st->beta_best[j] = st->beta_cand[j];
          j = j + 1ULL;
        }
      }
    }

    bool pruned = false;
    if (bwen_l0_vsolv_node_dual_lower(prob, lam0, st->cur_assign,
                                      st->theta_cand, &st->cert)) {
      f64 gap_hi = f64_sub_hi(st->best_P_hi, st->cert.D_lo);
      if (iv_is_finite(gap_hi) && gap_hi <= tol) {
        if (st->cert.D_lo < st->min_D_lo) { st->min_D_lo = st->cert.D_lo; }
        if (gap_hi > st->max_gap_hi) { st->max_gap_hi = gap_hi; }
        pruned = true;
      } else if ((flags & 1ULL) != 0ULL && iv_is_finite(gap_hi) && gap_hi >= 0.0) {
        (void)bwen_l0_vsolv_screen_node(prob, lam0, st->cur_assign,
                                        st->theta_cand, gap_hi, &st->cert);
      }
    }

    if (!pruned) {
      u64 best_j = p;
      f64 best_mag = -1.0;
      j = 0ULL;
      while (j < p) {
        if (st->cur_assign[j] == L0_VSOLV_UNDEC) {
          f64 mag = iv_abs(st->beta_cand[j]);
          if (best_j == p || (iv_is_finite(mag) && mag > best_mag)) {
            best_j = j;
            best_mag = iv_is_finite(mag) ? mag : 0.0;
          }
        }
        j = j + 1ULL;
      }

      if (best_j >= p) {
        if (!bwen_l0_vsolv_leaf_certify(prob, lam0, st, tol, leaf_iters)) {
          st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL;
          return false;
        }
      } else {
        if (sp + 2ULL > stack_cap) {
          st->cert.err_code = BWEN_ERR_BAD_BUF;
          return false;
        }

        u8 *child1 = st->stack_buf + sp * stride;
        u8 *child0 = st->stack_buf + (sp + 1ULL) * stride;
        j = 0ULL;
        while (j < p) {
          u8 v = st->cur_assign[j];
          child1[j] = v;
          child0[j] = v;
          j = j + 1ULL;
        }
        child1[best_j] = L0_VSOLV_FIXED1;
        child0[best_j] = L0_VSOLV_FIXED0;
        sp = sp + 2ULL;
      }
    }
  }

  if (sp == 0ULL) {
    st->cert.certified = 1ULL;
    st->cert.err_code = BWEN_OK;
    return true;
  }
  st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

/*
 * 14. Arena-safe zero-copy BWN1 parser (skips pointer NULL / alignment bit-checks;
 *     checks lengths & wire header integrity for QbeCallSpec arena callers).
 */
BWEN_FN bool bwen_l0_parse_prob_arena(const u8 *buf, u64 blen,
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
 * 15. Arena 6-arg canon3BufAbi direct verified in-place l0 BnB solver
 *     (zero pointer NULL / alignment bit-checks; QbeCallSpec guarantees disjoint
 *     non-wrapping arena buffers).
 */
BWEN_FN u64 bwen_l0_verified_solve_arena(const u8 *prob_buf, u64 plen,
                                         const u8 *cfg_buf, u64 clen,
                                         u8 *work, u64 wlen) {
  if (wlen < BWEN_OUT_HDR_BYTES || (wlen & 7ULL) != 0ULL) {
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

  if (clen < L0_VSOLV_CFG_HDR || (plen & 7ULL) != 0ULL || (clen & 7ULL) != 0ULL) {
    return 0ULL;
  }

  u64 off = BWEN_OUT_HDR_BYTES;
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 st_sz = bwen_align8((u64)sizeof(BwenL0VsolvState));
  if (wlen < off + prob_sz) { return 0ULL; }

  BwenProb *tmp_prob = (BwenProb *)(work + off);
  if (!bwen_l0_parse_prob_arena(prob_buf, plen, tmp_prob)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = tmp_prob->n;
  u64 p = tmp_prob->p;
  bwen_wr_u64(work, 48ULL, n);
  bwen_wr_u64(work, 56ULL, p);

  u64 need_wlen = bwen_l0_vsolv_work_bytes(n, p);
  if (need_wlen == 0ULL || wlen < need_wlen) { return 0ULL; }
  if (clen != L0_VSOLV_CFG_HDR + p * 8ULL) { return 0ULL; }

  f64 tol = bwen_rd_f64(cfg_buf, 0ULL);
  u64 max_nodes = bwen_rd_u64(cfg_buf, 8ULL);
  u64 flags = bwen_rd_u64(cfg_buf, 16ULL);
  if (!iv_is_finite(tol) || !(tol >= 0.0)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  if (max_nodes == 0ULL) { max_nodes = L0_VSOLV_DEF_NODES; }
  const f64 *lam0 = (const f64 *)(cfg_buf + L0_VSOLV_CFG_HDR);

  u64 stride = bwen_align8(p);
  f64 *beta_best = (f64 *)(work + off);
  off = off + p * 8ULL;
  BwenProb *prob = (BwenProb *)(work + off);
  off = off + prob_sz;
  BwenL0VsolvState *st = (BwenL0VsolvState *)(work + off);
  off = off + st_sz;
  f64 *work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  f64 *beta_cand = (f64 *)(work + off);
  off = off + p * 8ULL;
  f64 *theta_cand = (f64 *)(work + off);
  off = off + n * 8ULL;
  f64 *r_cand = (f64 *)(work + off);
  off = off + n * 8ULL;
  u8 *cur_assign = work + off;
  off = off + stride;
  u8 *stack_buf = work + off;

  if (!bwen_l0_parse_prob_arena(prob_buf, plen, prob) ||
      !bwen_l0_vsolv_validate_prob(prob, lam0)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }

  st->cert.D_lo = iv_ninf();
  st->cert.P_hi = iv_pinf();
  st->cert.gap_hi = iv_pinf();
  st->cert.rad_hi = iv_pinf();
  st->cert.tmp_lo = 0.0;
  st->cert.tmp_hi = 0.0;
  st->cert.certified = 0ULL;
  st->cert.screened_count = 0ULL;
  st->cert.err_code = BWEN_OK;
  st->beta_best = beta_best;
  st->beta_cand = beta_cand;
  st->theta_cand = theta_cand;
  st->r_cand = r_cand;
  st->work_2n = work_2n;
  st->cur_assign = cur_assign;
  st->stack_buf = stack_buf;
  st->best_P_hi = iv_pinf();
  st->min_D_lo = iv_ninf();
  st->max_gap_hi = iv_pinf();
  st->nodes_explored = 0ULL;

  bool ok = bwen_l0_vsolv_dfs_core(prob, lam0, st, tol, max_nodes, flags);

  bwen_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, st->min_D_lo);
  bwen_wr_f64(work, 16ULL, st->best_P_hi);
  bwen_wr_f64(work, 24ULL, st->max_gap_hi);
  bwen_wr_u64(work, 32ULL, st->cert.err_code);
  bwen_wr_u64(work, 40ULL, st->nodes_explored);
  return ok ? 1ULL : 0ULL;
}

/*
 * 16. Canonical 6-arg canon3BufAbi direct verified in-place l0 BnB solver
 *     (C/ABI wrapper preserving NULL and 8-byte alignment checks before
 *     delegating to bwen_l0_verified_solve_arena).
 */
BWEN_FN u64 bwen_l0_vsolv_solve_and_check_bytes(const u8 *prob_buf, u64 plen,
                                                const u8 *cfg_buf, u64 clen,
                                                u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (prob_buf == NULL || cfg_buf == NULL || clen < L0_VSOLV_CFG_HDR ||
      (((u64)prob_buf | plen) & 7ULL) != 0ULL ||
      (((u64)cfg_buf | clen) & 7ULL) != 0ULL) {
    bwen_wr_u64(work, 0ULL, 0ULL);
    bwen_wr_f64(work, 8ULL, iv_ninf());
    bwen_wr_f64(work, 16ULL, iv_pinf());
    bwen_wr_f64(work, 24ULL, iv_pinf());
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_BUF);
    bwen_wr_u64(work, 40ULL, 0ULL);
    bwen_wr_u64(work, 48ULL, 0ULL);
    bwen_wr_u64(work, 56ULL, 0ULL);
    return 0ULL;
  }
  return bwen_l0_verified_solve_arena(prob_buf, plen, cfg_buf, clen, work, wlen);
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_VERIFIED_SOLVER_H */
