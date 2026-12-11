#ifndef LEANQBE_NUMOPT_BWEN_L0_VERIFIED_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_L0_VERIFIED_SOLVER_H

/*
 * bwen_l0_verified_solver.h - Direct verified in-place C0 l0 Branch-and-Bound
 * solver for l0-regularized Box-Constrained Weighted Elastic Net (L0-BWEN).
 *
 * Reuses all 31 verified functions of iv64.h + bwen_checker.h verbatim via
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

#define L0_VSOLV_MAX_P      4096ULL
#define L0_VSOLV_CFG_HDR    24ULL
#define L0_VSOLV_DEF_NODES  65536ULL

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
 * 7. Direct verified in-place DFS Branch-and-Bound core:
 *    Maintains explicit open-stack partition invariant in st->stack_buf.
 *    Returns true iff the DFS stack empties (global l0-optimality certified).
 */
BWEN_FN bool bwen_l0_vsolv_dfs_core(const BwenProb *prob, const f64 *lam0,
                                    BwenL0VsolvState *st, f64 tol,
                                    u64 max_nodes, u64 flags) {
  u64 p = prob->p;
  u64 stride = bwen_align8(p);
  u64 stack_cap = p + 2ULL;

  u64 j = 0ULL;
  while (j < p) {
    st->beta_best[j] = 0.0;
    st->stack_buf[j] = L0_VSOLV_UNDEC;
    j = j + 1ULL;
  }

  if (!bwen_l0_vsolv_primal_upper(prob, lam0, st->beta_best, st->work_2n, &st->cert)) {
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

      if (best_j >= p || sp + 2ULL > stack_cap) {
        st->cert.err_code = (best_j >= p) ? BWEN_ERR_GAP_ABOVE_TOL : BWEN_ERR_BAD_BUF;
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

  if (sp == 0ULL) {
    st->cert.certified = 1ULL;
    st->cert.err_code = BWEN_OK;
    return true;
  }
  st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

/*
 * 8. Canonical 6-arg canon3BufAbi direct verified in-place l0 BnB solver:
 *    cfg_buf layout (8-byte aligned):
 *      [0..8)   : tol (f64 >= 0 finite)
 *      [8..16)  : max_nodes (u64; 0 => L0_VSOLV_DEF_NODES)
 *      [16..24) : flags (bit 0: enable simultaneous node screening)
 *      [24..24+8*p) : lam0[p] (f64 >= 0 finite)
 *    work[0..64) output header:
 *      [0] status (1 = globally certified), [8] min_D_lo, [16] best_P_hi,
 *      [24] max_gap_hi, [32] err_code, [40] nodes_explored, [48] n, [56] p
 *    work[64..64+8*p): certified globally optimal beta_best[p].
 *    Returns 1ULL iff globally certified, else 0ULL.
 */
BWEN_FN u64 bwen_l0_vsolv_solve_and_check_bytes(const u8 *prob_buf, u64 plen,
                                                const u8 *cfg_buf, u64 clen,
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

  if (prob_buf == NULL || cfg_buf == NULL || clen < L0_VSOLV_CFG_HDR ||
      (((u64)cfg_buf | clen) & 7ULL) != 0ULL) {
    return 0ULL;
  }

  u64 off = BWEN_OUT_HDR_BYTES;
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 st_sz = bwen_align8((u64)sizeof(BwenL0VsolvState));
  if (wlen < off + prob_sz) { return 0ULL; }

  /* Temporarily parse prob at work + 64 to read (n, p), then place in final slot */
  BwenProb *tmp_prob = (BwenProb *)(work + off);
  if (!bwen_parse_prob_bytes(prob_buf, plen, tmp_prob)) {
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

  if (!bwen_parse_prob_bytes(prob_buf, plen, prob) ||
      !bwen_l0_vsolv_validate_prob(prob, lam0)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }

  st->cert.D_lo = iv_ninf();
  st->cert.P_hi = iv_pinf();
  st->cert.gap_hi = iv_pinf();
  st->cert.rad_hi = iv_pinf();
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

  bool ok = bwen_l0_vsolv_dfs_core(prob, lam0, st, tol, max_nodes, flags);

  bwen_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, st->min_D_lo);
  bwen_wr_f64(work, 16ULL, st->best_P_hi);
  bwen_wr_f64(work, 24ULL, st->max_gap_hi);
  bwen_wr_u64(work, 32ULL, st->cert.err_code);
  bwen_wr_u64(work, 40ULL, st->nodes_explored);
  return ok ? 1ULL : 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_VERIFIED_SOLVER_H */
