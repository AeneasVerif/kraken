#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_SOLVER_H

/*
 * bwen_l0_card_solver.h - Unified verified in-place C0 Branch-and-Bound solver
 * for cardinality-constrained l0-BWEN (||beta||_0 <= K and exact ||beta||_0 = K),
 * globally-optimal cardinality-capped paths (||beta||_0 <= q, q = 1..Q), and single-pass
 * Rashomon Top-M diverse solution pools (M in [1, 64]) with optional untrusted Stage-1 seed.
 *
 * Reuses all 39 verified functions of iv64.h + bwen_checker.h verbatim via
 * #include, and adds 13 clean BWEN_FN functions:
 *   1. bwen_l0_card_work_bytes      : overflow-safe scratch sizing
 *   2. bwen_l0_card_validate_prob   : BWN1 (n_groups == 0) + 0 in [lo,hi] + lam0 >= 0
 *   3. bwen_l0_card_primal_upper    : outward-rounded P_hi >= P_l0(beta)
 *   4. bwen_l0_card_pool_insert     : verified sorted pairwise-distinct Top-M pool
 *   5. bwen_l0_card_try_close_leaf  : verified Clause-1 complete-leaf closure
 *   6. bwen_l0_card_compute_conj    : verified per-coord Fenchel upper bounds cj_buf
 *   7. bwen_l0_card_select_mu       : untrusted O(p) Quickselect for mu = g_(r+1) >= 0
 *   8. bwen_l0_card_node_dual_lower : verified mu-shifted TopSum_r dual D_lo
 *   9. bwen_l0_card_screen_node     : verified simultaneous fix-0 & fix-1 screening
 *  10. bwen_l0_card_node_propose    : untrusted node/leaf CCD + q=1 singleton proposal
 *  11. bwen_l0_card_dfs_core        : unified verified DFS BnB maintaining L0TopMPoolInv
 *  12. bwen_l0_card_solve_bytes     : canonical 6-arg entry for Ext 1 (M=1) & Ext 3 (Top-M)
 *  13. bwen_l0_card_path_bytes      : canonical 6-arg entry for Ext 2 (path q = 1..Q)
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 for loops, 0 &local, 0 local arrays, no f64 in multi-return tuples, <= 100 cols.
 */

#include "bwen_checker.h"

#define L0_CARD_MAX_P        4096ULL
#define L0_CARD_MAX_M        64ULL
#define L0_CARD_CFG_HDR      32ULL
#define L0_CARD_DEF_NODES    65536ULL
#define L0_CARD_DEF_LEAF_IT  256ULL
#define L0_CARD_MAX_LEAF_IT  4096ULL

#define L0_CARD_FLAG_EXACT      1ULL
#define L0_CARD_FLAG_NO_SCREEN  2ULL
#define L0_CARD_FLAG_WARM_POOL  4ULL
#define L0_CARD_FLAG_PATH_MODE  8ULL

#define L0_CARD_UNDEC        0u
#define L0_CARD_FIXED0       1u
#define L0_CARD_FIXED1       2u

typedef struct {
  BwenCertOut cert;      /* [0..8]  9 words (72 bytes) */
  f64 *pool_pHi;         /* [9]     length M (or 1 in path step) */
  f64 *pool_beta;        /* [10]    length M * p */
  f64 *beta_cand;        /* [11]    length p */
  f64 *theta_cand;       /* [12]    length n */
  f64 *r_cand;           /* [13]    length n */
  f64 *work_2n;          /* [14]    length 2 * n */
  f64 *cj_buf;           /* [15]    length p */
  f64 *g_buf;            /* [16]    length p */
  u8  *cur_assign;       /* [17]    length stride */
  u8  *stack_buf;        /* [18]    length (p + 2) * stride */
  u64 card_K;            /* [19]    cardinality cap K <= p */
  u64 pool_M;            /* [20]    pool capacity M in [1, 64] */
  u64 pool_len;          /* [21]    current pool length in [0, M] */
  f64 min_D_lo;          /* [22]    min dual lower bound across pruned nodes */
  u64 nodes_explored;    /* [23]    nodes visited in current solve */
} BwenL0CardState;

/* 1. Exact 8-byte-aligned scratch buffer size in bytes (0 on invalid dims) */
BWEN_FN u64 bwen_l0_card_work_bytes(u64 n, u64 p, u64 slots, u64 flags) {
  if (n == 0ULL || p == 0ULL || slots == 0ULL ||
      n > BWEN_MAX_DIM || p > L0_CARD_MAX_P) {
    return 0ULL;
  }
  if ((flags & L0_CARD_FLAG_PATH_MODE) == 0ULL) {
    if (slots > L0_CARD_MAX_M) { return 0ULL; }
  } else {
    if (slots > p) { return 0ULL; }
  }
  u64 stride = bwen_align8(p);
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + slots * 8ULL;                                /* pool_pHi / path_pHi */
  sz = sz + slots * p * 8ULL;                            /* pool_beta / path_beta */
  sz = sz + bwen_align8((u64)sizeof(BwenProb));          /* prob (104) */
  sz = sz + bwen_align8((u64)sizeof(BwenL0CardState));   /* st (192) */
  sz = sz + 2ULL * n * 8ULL;                             /* work_2n */
  sz = sz + p * 8ULL;                                    /* beta_cand */
  sz = sz + n * 8ULL;                                    /* theta_cand */
  sz = sz + n * 8ULL;                                    /* r_cand */
  sz = sz + p * 8ULL;                                    /* cj_buf */
  sz = sz + p * 8ULL;                                    /* g_buf */
  sz = sz + stride;                                      /* cur_assign */
  sz = sz + (p + 2ULL) * stride;                         /* stack_buf */
  return sz;
}

/* 2. Validate L0-BWEN problem: BWN1 with n_groups == 0, 0 in [lo, hi], lam0 >= 0 */
BWEN_FN bool bwen_l0_card_validate_prob(const BwenProb *prob, const f64 *lam0) {
  if (!bwen_validate_prob(prob) || prob->n_groups != 0ULL ||
      prob->p > L0_CARD_MAX_P || lam0 == NULL) {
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
BWEN_FN bool bwen_l0_card_primal_upper(const BwenProb *prob, const f64 *lam0,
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

/*
 * 4. Verified sorted pairwise-distinct Top-M pool insertion / same-support update.
 *    Exact array-backed counterpart of poolInsertDistinct / poolUpdateSameSupp.
 *    Caller ensures p_hi is finite, beta[0..p) is finite & feasible, pool_len <= M.
 */
BWEN_FN u64 bwen_l0_card_pool_insert(BwenL0CardState *st, const f64 *beta,
                                     f64 p_hi, u64 p, u64 M) {
  u64 len = st->pool_len;
  if (M == 0ULL || len > M || !iv_is_finite(p_hi)) {
    return len;
  }

  /* Scan existing entries for an exact support match */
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
    if (same && match_idx == len) {
      match_idx = a;
    }
    a = a + 1ULL;
  }

  u64 new_len = len;
  u64 pos = 0ULL;
  if (match_idx < len) {
    if (!(p_hi < st->pool_pHi[match_idx])) {
      return len;
    }
    pos = match_idx;
  } else {
    if (len == M) {
      if (!(p_hi < st->pool_pHi[M - 1ULL])) {
        return len;
      }
      new_len = M;
      pos = M - 1ULL;
    } else {
      new_len = len + 1ULL;
      pos = len;
    }
  }

  /* Shift entries with p_hi <= pool_pHi[pos - 1] right by 1 to match insertSorted */
  while (pos > 0ULL && p_hi <= st->pool_pHi[pos - 1ULL]) {
    st->pool_pHi[pos] = st->pool_pHi[pos - 1ULL];
    f64 *dst = st->pool_beta + pos * p;
    const f64 *src = st->pool_beta + (pos - 1ULL) * p;
    u64 j = 0ULL;
    while (j < p) {
      dst[j] = src[j];
      j = j + 1ULL;
    }
    pos = pos - 1ULL;
  }

  st->pool_pHi[pos] = p_hi;
  f64 *out_b = st->pool_beta + pos * p;
  u64 j = 0ULL;
  while (j < p) {
    out_b[j] = beta[j];
    j = j + 1ULL;
  }
  st->pool_len = new_len;
  return new_len;
}

/*
 * 5. Verified Clause-1 complete-leaf closure check:
 *    Returns true iff some pool entry a < pool_len is consistent with cur_assign
 *    and satisfies f64_sub_hi(pool_pHi[a], D_lo) <= tol (finite).
 */
BWEN_FN bool bwen_l0_card_try_close_leaf(const BwenL0CardState *st, f64 D_lo,
                                         f64 tol, u64 p) {
  u64 len = st->pool_len;
  u64 a = 0ULL;
  while (a < len) {
    const f64 *pb = st->pool_beta + a * p;
    bool cons = true;
    u64 j = 0ULL;
    while (j < p) {
      u8 s = st->cur_assign[j];
      if (s == L0_CARD_FIXED0 && pb[j] != 0.0) { cons = false; }
      if (s == L0_CARD_FIXED1 && pb[j] == 0.0) { cons = false; }
      j = j + 1ULL;
    }
    if (cons) {
      f64 gap_hi = f64_sub_hi(st->pool_pHi[a], D_lo);
      if (iv_is_finite(gap_hi) && gap_hi <= tol) {
        return true;
      }
    }
    a = a + 1ULL;
  }
  return false;
}

/*
 * 6. Certified per-coordinate Fenchel upper bounds cj_buf[0..p):
 *    Verifies theta[0..n) finite and computes cj_buf[j] >= h_j*(X_j^T theta)
 *    for every j with assign[j] != FIXED0 (0.0 for FIXED0).
 */
BWEN_FN bool bwen_l0_card_compute_conj(const BwenProb *prob, const u8 *assign,
                                       const f64 *theta, f64 *cj_buf,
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
  u64 j = 0ULL;
  while (j < p) {
    if (assign[j] == L0_CARD_FIXED0) {
      cj_buf[j] = 0.0;
    } else {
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
      cj_buf[j] = cj;
    }
    j = j + 1ULL;
  }
  return true;
}

/*
 * 7. Untrusted O(p) iterative Quickselect for mu = g_(r+1) >= 0 (memory-safety only):
 *    Collects positive undecided gains g_j = cj_buf[j] - lam0[j] into g_buf and
 *    selects the (r+1)-th largest (index r in 0-based descending order).
 */
BWEN_FN f64 bwen_l0_card_select_mu(const f64 *lam0, const u8 *assign,
                                   const f64 *cj_buf, f64 *g_buf,
                                   u64 p, u64 r) {
  u64 cnt = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (assign[j] == L0_CARD_UNDEC) {
      f64 g = cj_buf[j] - lam0[j];
      if (iv_is_finite(g) && g > 0.0) {
        g_buf[cnt] = g;
        cnt = cnt + 1ULL;
      }
    }
    j = j + 1ULL;
  }
  if (cnt <= r) {
    return 0.0;
  }
  u64 lo = 0ULL;
  u64 hi = cnt;
  u64 iter = 0ULL;
  while (lo + 1ULL < hi && iter < cnt) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    f64 piv = g_buf[mid];
    g_buf[mid] = g_buf[hi - 1ULL];
    g_buf[hi - 1ULL] = piv;
    u64 store = lo;
    u64 k = lo;
    while (k + 1ULL < hi) {
      if (g_buf[k] > piv) {
        f64 tmp = g_buf[store];
        g_buf[store] = g_buf[k];
        g_buf[k] = tmp;
        store = store + 1ULL;
      }
      k = k + 1ULL;
    }
    g_buf[hi - 1ULL] = g_buf[store];
    g_buf[store] = piv;
    if (store == r) {
      lo = store;
      hi = store + 1ULL;
    } else if (store < r) {
      lo = store + 1ULL;
    } else {
      hi = store;
    }
    iter = iter + 1ULL;
  }
  f64 mu = g_buf[r];
  if (!iv_is_finite(mu) || !(mu >= 0.0)) {
    return 0.0;
  }
  return mu;
}

/*
 * 8. Certified outward-rounded mu-shifted TopSum_r node dual lower bound:
 *    D_lo <= <y, theta> - 0.5 ||theta||^2 - (K - |S_1|) * mu
 *            + sum_{j in S_1} (lam0[j] - C_j)
 *            - sum_{j in S_u} max(0, C_j - lam0[j] - mu)
 *    using C_j = st->cj_buf[j] pre-certified by bwen_l0_card_compute_conj.
 */
BWEN_FN bool bwen_l0_card_node_dual_lower(const BwenProb *prob, const f64 *lam0,
                                          BwenL0CardState *st, u64 K, f64 mu) {
  u64 n = prob->n;
  u64 p = prob->p;
  if (!iv_is_finite(mu) || !(mu >= 0.0)) {
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
    st->cert.D_lo = iv_ninf();
    return false;
  }

  if (!iv_dot_f64(prob->y, st->theta_cand, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
    st->cert.D_lo = iv_ninf();
    return false;
  }
  f64 yt_lo = st->cert.tmp_lo;

  if (!iv_norm2_sq_f64(st->theta_cand, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
    st->cert.D_lo = iv_ninf();
    return false;
  }
  f64 tt_hi = st->cert.tmp_hi;
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo)) {
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
    st->cert.D_lo = iv_ninf();
    return false;
  }

  f64 fixed_lam0_lo = 0.0;
  f64 conj_hi = 0.0;
  u64 k1 = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    u8 s = st->cur_assign[j];
    if (s == L0_CARD_FIXED1) {
      f64 cj = st->cj_buf[j];
      if (!iv_is_finite(cj)) {
        st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
        st->cert.D_lo = iv_ninf();
        return false;
      }
      k1 = k1 + 1ULL;
      fixed_lam0_lo = f64_add_lo(fixed_lam0_lo, lam0[j]);
      conj_hi = f64_add_hi(conj_hi, cj);
    } else if (s != L0_CARD_FIXED0) {
      f64 cj = st->cj_buf[j];
      f64 shift_lo = f64_add_lo(lam0[j], mu);
      if (!iv_is_finite(cj) || !iv_is_finite(shift_lo)) {
        st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
        st->cert.D_lo = iv_ninf();
        return false;
      }
      f64 diff_hi = f64_sub_hi(cj, shift_lo);
      if (!iv_is_finite(diff_hi)) {
        st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
        st->cert.D_lo = iv_ninf();
        return false;
      }
      if (diff_hi > 0.0) {
        conj_hi = f64_add_hi(conj_hi, diff_hi);
      }
    }
    if (!iv_is_finite(fixed_lam0_lo) || !iv_is_finite(conj_hi)) {
      st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
      st->cert.D_lo = iv_ninf();
      return false;
    }
    j = j + 1ULL;
  }

  if (k1 > K) {
    st->cert.err_code = BWEN_ERR_DUAL_INFEAS;
    st->cert.D_lo = iv_ninf();
    return false;
  }
  u64 r = K - k1;
  f64 r_mu_hi = f64_mul_hi((f64)r, mu);
  if (!iv_is_finite(r_mu_hi)) {
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
    st->cert.D_lo = iv_ninf();
    return false;
  }
  f64 sub_hi = f64_add_hi(conj_hi, r_mu_hi);
  f64 base_lo = f64_add_lo(dual_fit_lo, fixed_lam0_lo);
  f64 D_lo = f64_sub_lo(base_lo, sub_hi);
  if (!iv_is_finite(D_lo)) {
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
    st->cert.D_lo = iv_ninf();
    return false;
  }
  st->cert.D_lo = D_lo;
  return true;
}

/*
 * 9. Certified strengthened simultaneous node screening (both FIXED0 & FIXED1):
 *    Using the exact same cj_buf[0..p) certified in D_lo:
 *      - cj + gap_hi < lam0[j] + mu  ==>  FIXED0 (works even at lam0 = 0!)
 *      - lam0[j] + mu + gap_hi < cj  ==>  FIXED1 (top-r excess mandatory active!)
 */
BWEN_FN u64 bwen_l0_card_screen_node(const f64 *lam0, u8 *assign,
                                     const f64 *cj_buf, u64 p,
                                     f64 mu, f64 gap_hi) {
  if (!iv_is_finite(mu) || !(mu >= 0.0) ||
      !iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    return 0ULL;
  }
  u64 fixed = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (assign[j] == L0_CARD_UNDEC) {
      f64 cj = cj_buf[j];
      if (iv_is_finite(cj)) {
        f64 lhs_hi = f64_add_hi(cj, gap_hi);
        f64 rhs_lo = f64_add_lo(lam0[j], mu);
        if (iv_is_finite(lhs_hi) && iv_is_finite(rhs_lo) && lhs_hi < rhs_lo) {
          assign[j] = L0_CARD_FIXED0;
          fixed = fixed + 1ULL;
        } else {
          f64 rhs_hi = f64_add_hi(lam0[j], mu);
          f64 cut_hi = f64_add_hi(rhs_hi, gap_hi);
          if (iv_is_finite(rhs_hi) && iv_is_finite(cut_hi) && cut_hi < cj) {
            assign[j] = L0_CARD_FIXED1;
            fixed = fixed + 1ULL;
          }
        }
      }
    }
    j = j + 1ULL;
  }
  return fixed;
}

/* 10. Untrusted bounded-fuel node/leaf proposal helper (memory-safety only) */
BWEN_FN void bwen_l0_card_node_propose(const BwenProb *prob, const f64 *lam0,
                                       BwenL0CardState *st, u64 u,
                                       u64 sweeps_flags, f64 tol) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 K = st->card_K;
  bool exact_card = ((sweeps_flags & 65536ULL) != 0ULL);
  u64 sweeps = sweeps_flags & 65535ULL;
  u64 j = 0ULL;
  while (j < p) {
    st->beta_cand[j] = 0.0;
    j = j + 1ULL;
  }
  u64 i = 0ULL;
  while (i < n) {
    st->r_cand[i] = prob->y[i];
    i = i + 1ULL;
  }

  /* Phase 0: cyclic l0 CCD; at internal nodes, prune to <= K then Phase 1 polish */
  u64 max_sw0 = (u == 0ULL) ? sweeps : 24ULL;
  if (max_sw0 == 0ULL) { max_sw0 = L0_CARD_DEF_LEAF_IT; }
  if (max_sw0 > L0_CARD_MAX_LEAF_IT) { max_sw0 = L0_CARD_MAX_LEAF_IT; }
  u64 n_phases = (u > 0ULL) ? 2ULL : 1ULL;
  u64 phase = 0ULL;
  while (phase < n_phases) {
    u64 max_sw = (phase == 0ULL) ? max_sw0 : 12ULL;
    u64 sw = 0ULL;
    while (sw < max_sw) {
      f64 max_delta = 0.0;
      j = 0ULL;
      while (j < p) {
        u8 s = st->cur_assign[j];
        bool active = (phase == 0ULL)
          ? (s != L0_CARD_FIXED0)
          : (s == L0_CARD_FIXED1 || st->beta_cand[j] != 0.0);
        if (active) {
          const f64 *xj = prob->X + j * n;
          f64 x2 = 0.0;
          f64 xr = 0.0;
          i = 0ULL;
          while (i < n) {
            f64 xv = xj[i];
            x2 = x2 + xv * xv;
            xr = xr + xv * st->r_cand[i];
            i = i + 1ULL;
          }
          f64 curv = x2 + prob->rho[j];
          if (iv_is_finite(curv) && curv > 0.0) {
            f64 bold = st->beta_cand[j];
            f64 g = x2 * bold + xr;
            f64 lp = prob->lam_pos[j];
            f64 ln = prob->lam_neg[j];
            f64 z1 = (g > lp) ? ((g - lp) / curv)
                              : ((g < -ln) ? ((g + ln) / curv) : 0.0);
            if (z1 < prob->lo[j]) { z1 = prob->lo[j]; }
            if (z1 > prob->hi[j]) { z1 = prob->hi[j]; }
            f64 bnew = z1;
            if (phase == 0ULL && s == L0_CARD_UNDEC && z1 != 0.0) {
              f64 pen1 = (z1 > 0.0) ? (lp * z1) : (ln * (-z1));
              f64 obj1 = 0.5 * curv * z1 * z1 - g * z1 + pen1 + lam0[j];
              if (!(obj1 < 0.0)) { bnew = 0.0; }
            }
            if (iv_is_finite(bnew) && bnew != bold) {
              f64 delta = bold - bnew;
              f64 ad = iv_abs(delta);
              if (iv_is_finite(ad) && ad > max_delta) { max_delta = ad; }
              st->beta_cand[j] = bnew;
              i = 0ULL;
              while (i < n) {
                st->r_cand[i] = st->r_cand[i] + delta * xj[i];
                i = i + 1ULL;
              }
            }
          }
        }
        j = j + 1ULL;
      }
      sw = sw + 1ULL;
      if (max_delta < 1e-13) { sw = max_sw; }
    }
    if (phase == 0ULL && u > 0ULL) {
      u64 nz = 0ULL;
      j = 0ULL;
      while (j < p) {
        if (st->beta_cand[j] != 0.0) { nz = nz + 1ULL; }
        j = j + 1ULL;
      }
      u64 drop_iter = 0ULL;
      while (nz > K && drop_iter < p) {
        u64 min_j = p;
        f64 min_mag = iv_pinf();
        j = 0ULL;
        while (j < p) {
          if (st->cur_assign[j] == L0_CARD_UNDEC && st->beta_cand[j] != 0.0) {
            f64 mag = iv_abs(st->beta_cand[j]);
            if (min_j == p || (iv_is_finite(mag) && mag < min_mag)) {
              min_j = j;
              min_mag = mag;
            }
          }
          j = j + 1ULL;
        }
        if (min_j < p) {
          f64 bold = st->beta_cand[min_j];
          st->beta_cand[min_j] = 0.0;
          const f64 *xj = prob->X + min_j * n;
          i = 0ULL;
          while (i < n) {
            st->r_cand[i] = st->r_cand[i] + bold * xj[i];
            i = i + 1ULL;
          }
          nz = nz - 1ULL;
        }
        drop_iter = drop_iter + 1ULL;
      }
    }
    phase = phase + 1ULL;
  }

  /* Refresh r_cand = y - X * beta_cand (eliminating CCD drift) BEFORE any leaf nudge */
  i = 0ULL;
  while (i < n) {
    f64 ri = prob->y[i];
    j = 0ULL;
    while (j < p) {
      f64 bj = st->beta_cand[j];
      if (bj != 0.0) {
        ri = ri - prob->X[j * n + i] * bj;
      }
      j = j + 1ULL;
    }
    st->r_cand[i] = ri;
    st->theta_cand[i] = ri;
    i = i + 1ULL;
  }

  /* At complete leaves needing exact-support closure (exact_card or Top-M M > 1),
   * nudge zero FIXED1 coords inside [lo, hi] by min(1e-12, tol / (4 * (p + 1) * L_j)),
   * floored at 2^-900. Skipped for M == 1 atMost-K (avoids spurious +lam0). */
  if (u == 0ULL && (exact_card || st->pool_M > 1ULL)) {
    f64 min_e = c0_bits_to_f64(0x07B0000000000000ULL);
    f64 denom_p = 4.0 * (f64)(p + 1ULL);
    j = 0ULL;
    while (j < p) {
      if (st->cur_assign[j] == L0_CARD_FIXED1 && st->beta_cand[j] == 0.0) {
        const f64 *xj = prob->X + j * n;
        f64 x2 = 0.0;
        f64 xr = 0.0;
        i = 0ULL;
        while (i < n) {
          f64 xv = xj[i];
          x2 = x2 + xv * xv;
          xr = xr + xv * st->r_cand[i];
          i = i + 1ULL;
        }
        f64 lp = prob->lam_pos[j];
        f64 ln = prob->lam_neg[j];
        f64 lam_m = (lp > ln) ? lp : ln;
        f64 L_j = 1.0 + iv_abs(xr) + lam_m + x2 + prob->rho[j];
        f64 e = 1e-12;
        if (iv_is_finite(tol) && tol > 0.0 && iv_is_finite(L_j) && L_j > 0.0) {
          f64 den = denom_p * L_j;
          if (iv_is_finite(den) && den > 0.0) {
            f64 scaled = tol / den;
            if (iv_is_finite(scaled) && scaled < e) { e = scaled; }
          } else {
            e = min_e;
          }
        } else {
          e = min_e;
        }
        if (!iv_is_finite(e) || e < min_e) { e = min_e; }
        if (prob->hi[j] > 0.0) {
          if (e > prob->hi[j]) { e = prob->hi[j]; }
          st->beta_cand[j] = e;
        } else if (prob->lo[j] < 0.0) {
          f64 ne = -e;
          if (ne < prob->lo[j]) { ne = prob->lo[j]; }
          st->beta_cand[j] = ne;
        }
      }
      j = j + 1ULL;
    }
  }
}

/*
 * 11. Unified verified in-place DFS BnB core:
 *     Maintains L0TopMPoolInv (specializes to M=1 cardinality-capped/exact AND
 *     M in [2, 64] Rashomon Top-M pool). Accepts any pre-validated initial pool
 *     in st->pool_pHi[0..pool_len) / st->pool_beta[0..pool_len*p).
 *     Returns true iff stack empties (global optimality certified!).
 */
BWEN_FN bool bwen_l0_card_dfs_core(const BwenProb *prob, const f64 *lam0,
                                   BwenL0CardState *st, f64 tol,
                                   u64 max_nodes, u64 flags) {
  u64 p = prob->p;
  u64 K = st->card_K;
  u64 M = st->pool_M;
  u64 stride = bwen_align8(p);
  u64 stack_cap = p + 2ULL;
  bool exact_card = ((flags & L0_CARD_FLAG_EXACT) != 0ULL);
  bool screen_on = ((flags & L0_CARD_FLAG_NO_SCREEN) == 0ULL);
  u64 leaf_iters = (flags >> 16ULL) & 65535ULL;
  if (leaf_iters == 0ULL) { leaf_iters = L0_CARD_DEF_LEAF_IT; }
  if (leaf_iters > L0_CARD_MAX_LEAF_IT) { leaf_iters = L0_CARD_MAX_LEAF_IT; }
  if (exact_card) { leaf_iters = leaf_iters | 65536ULL; }

  /* Seed zero vector when pool is empty and mode is atMost K (0 is always feasible) */
  if (!exact_card && st->pool_len == 0ULL) {
    u64 jz = 0ULL;
    while (jz < p) {
      st->beta_cand[jz] = 0.0;
      jz = jz + 1ULL;
    }
    if (!bwen_l0_card_primal_upper(prob, lam0, st->beta_cand, st->work_2n, &st->cert)) {
      return false;
    }
    (void)bwen_l0_card_pool_insert(st, st->beta_cand, st->cert.P_hi, p, M);
  }

  /* Push root node (all UNDEC) */
  u64 j = 0ULL;
  while (j < p) {
    st->stack_buf[j] = L0_CARD_UNDEC;
    j = j + 1ULL;
  }
  st->min_D_lo = iv_pinf();
  st->nodes_explored = 0ULL;

  u64 sp = 1ULL;
  while (sp > 0ULL && st->nodes_explored < max_nodes) {
    sp = sp - 1ULL;
    u8 *slot = st->stack_buf + sp * stride;
    u64 k1 = 0ULL;
    u64 u = 0ULL;
    bool zero_conflict = false;
    j = 0ULL;
    while (j < p) {
      u8 s = slot[j];
      st->cur_assign[j] = s;
      if (s == L0_CARD_FIXED1) {
        k1 = k1 + 1ULL;
        if (prob->lo[j] == 0.0 && prob->hi[j] == 0.0) { zero_conflict = true; }
      } else if (s != L0_CARD_FIXED0) {
        u = u + 1ULL;
      }
      j = j + 1ULL;
    }
    st->nodes_explored = st->nodes_explored + 1ULL;

    bool pruned = false;
    /* Step A: O(1) infeasibility pruning */
    if (zero_conflict || k1 > K || (exact_card && k1 + u < K)) {
      pruned = true;
    }

    /* Step B: Exact leaf collapse */
    if (!pruned && u > 0ULL) {
      if (k1 == K) {
        j = 0ULL;
        while (j < p) {
          if (st->cur_assign[j] != L0_CARD_FIXED0 &&
              st->cur_assign[j] != L0_CARD_FIXED1) {
            st->cur_assign[j] = L0_CARD_FIXED0;
          }
          j = j + 1ULL;
        }
        u = 0ULL;
      } else if (exact_card && k1 + u == K) {
        j = 0ULL;
        while (j < p) {
          if (st->cur_assign[j] != L0_CARD_FIXED0 &&
              st->cur_assign[j] != L0_CARD_FIXED1) {
            st->cur_assign[j] = L0_CARD_FIXED1;
            if (prob->lo[j] == 0.0 && prob->hi[j] == 0.0) {
              zero_conflict = true;
            }
          }
          j = j + 1ULL;
        }
        k1 = K;
        u = 0ULL;
        if (zero_conflict) { pruned = true; }
      }
    }

    bool was_leaf = (u == 0ULL);

    /* Step C: Propose candidate & update verified Top-M pool */
    if (!pruned) {
      bwen_l0_card_node_propose(prob, lam0, st, u, leaf_iters, tol);
      if (bwen_l0_card_primal_upper(prob, lam0, st->beta_cand, st->work_2n, &st->cert)) {
        u64 supp = 0ULL;
        j = 0ULL;
        while (j < p) {
          if (st->beta_cand[j] != 0.0) { supp = supp + 1ULL; }
          j = j + 1ULL;
        }
        bool card_ok = exact_card ? (supp == K) : (supp <= K);
        if (card_ok) {
          (void)bwen_l0_card_pool_insert(st, st->beta_cand, st->cert.P_hi, p, M);
        }
      }

      /* Step D: Verified mu-shifted dual lower bound + pruning + screening + leaf closure */
      bool dual_ok = bwen_l0_card_compute_conj(prob, st->cur_assign,
                                               st->theta_cand, st->cj_buf, &st->cert);
      if (dual_ok) {
        f64 mu = 0.0;
        if (u > 0ULL) {
          mu = bwen_l0_card_select_mu(lam0, st->cur_assign, st->cj_buf,
                                      st->g_buf, p, K - k1);
          if (!iv_is_finite(mu) || !(mu >= 0.0)) { mu = 0.0; }
        }
        if (bwen_l0_card_node_dual_lower(prob, lam0, st, K, mu)) {
          f64 D_lo = st->cert.D_lo;
          if (st->pool_len == M) {
            f64 U_M = st->pool_pHi[M - 1ULL];
            f64 gap_hi = f64_sub_hi(U_M, D_lo);
            if (iv_is_finite(gap_hi) && gap_hi <= tol) {
              if (D_lo < st->min_D_lo) { st->min_D_lo = D_lo; }
              pruned = true;
            } else if (u > 0ULL && screen_on &&
                       iv_is_finite(gap_hi) && gap_hi >= 0.0) {
              (void)bwen_l0_card_screen_node(lam0, st->cur_assign,
                                             st->cj_buf, p, mu, gap_hi);
            }
          }
          if (!pruned && u == 0ULL) {
            if (bwen_l0_card_try_close_leaf(st, D_lo, tol, p)) {
              if (D_lo < st->min_D_lo) { st->min_D_lo = D_lo; }
              pruned = true;
            }
          }
        }
      }
    }

    /* Step E: Post-screening recount & branching */
    if (!pruned) {
      if (was_leaf) {
        st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL;
        return false;
      }
      u64 k1_post = 0ULL;
      u64 u_post = 0ULL;
      bool zc_post = false;
      u64 best_j = p;
      f64 best_score = -1.0;
      j = 0ULL;
      while (j < p) {
        u8 s = st->cur_assign[j];
        if (s == L0_CARD_FIXED1) {
          k1_post = k1_post + 1ULL;
          if (prob->lo[j] == 0.0 && prob->hi[j] == 0.0) { zc_post = true; }
        } else if (s != L0_CARD_FIXED0) {
          u_post = u_post + 1ULL;
          f64 mag = iv_abs(st->beta_cand[j]);
          f64 sc = iv_is_finite(mag) ? mag : 0.0;
          if (best_j == p || sc > best_score) {
            best_j = j;
            best_score = sc;
          }
        }
        j = j + 1ULL;
      }

      if (zc_post || k1_post > K || (exact_card && k1_post + u_post < K)) {
        pruned = true;
      } else if (u_post == 0ULL) {
        /* Screening resolved all undecided coords -> re-push as complete leaf */
        if (sp + 1ULL > stack_cap) {
          st->cert.err_code = BWEN_ERR_BAD_BUF;
          return false;
        }
        u8 *leaf_slot = st->stack_buf + sp * stride;
        j = 0ULL;
        while (j < p) {
          leaf_slot[j] = st->cur_assign[j];
          j = j + 1ULL;
        }
        sp = sp + 1ULL;
        pruned = true;
      }

      if (!pruned) {
        if (best_j >= p || sp + 2ULL > stack_cap) {
          st->cert.err_code = (best_j >= p) ? BWEN_ERR_GAP_ABOVE_TOL : BWEN_ERR_BAD_BUF;
          return false;
        }
        u8 *child_a = st->stack_buf + sp * stride;
        u8 *child_b = st->stack_buf + (sp + 1ULL) * stride;
        j = 0ULL;
        while (j < p) {
          u8 v = st->cur_assign[j];
          child_a[j] = v;
          child_b[j] = v;
          j = j + 1ULL;
        }
        if (st->beta_cand[best_j] != 0.0) {
          child_a[best_j] = L0_CARD_FIXED0;
          child_b[best_j] = L0_CARD_FIXED1;
        } else {
          child_a[best_j] = L0_CARD_FIXED1;
          child_b[best_j] = L0_CARD_FIXED0;
        }
        sp = sp + 2ULL;
      }
    }
  }

  if (sp == 0ULL && st->pool_len > 0ULL && iv_is_finite(st->min_D_lo)) {
    st->cert.certified = 1ULL;
    st->cert.err_code = BWEN_OK;
    return true;
  }
  st->cert.certified = 0ULL;
  st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

/*
 * 12. Arena-safe zero-copy BWN1 parser (skips pointer NULL / alignment bit-checks;
 *     checks lengths & wire header integrity for QbeCallSpec arena callers).
 */
BWEN_FN bool bwen_l0_card_parse_prob_arena(const u8 *buf, u64 blen,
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
 * 13. Arena 6-arg buf2Out entry for Extension 1 (M = 1) & Extension 3 (Top-M)
 *     (zero pointer NULL / alignment bit-checks; QbeCallSpec guarantees disjoint
 *     non-wrapping arena buffers).
 */
BWEN_FN u64 bwen_l0_card_solve_arena(const u8 *prob_buf, u64 plen,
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

  if (clen < L0_CARD_CFG_HDR || (clen & 7ULL) != 0ULL) {
    return 0ULL;
  }

  u64 off = BWEN_OUT_HDR_BYTES;
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 st_sz = bwen_align8((u64)sizeof(BwenL0CardState));
  if (wlen < off + prob_sz) { return 0ULL; }

  BwenProb *tmp_prob = (BwenProb *)(work + off);
  if (!bwen_l0_card_parse_prob_arena(prob_buf, plen, tmp_prob)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = tmp_prob->n;
  u64 p = tmp_prob->p;

  f64 tol = bwen_rd_f64(cfg_buf, 0ULL);
  u64 max_nodes = bwen_rd_u64(cfg_buf, 8ULL);
  u64 flags = bwen_rd_u64(cfg_buf, 16ULL);
  u64 K = bwen_rd_u64(cfg_buf, 24ULL);
  u64 pool_M = (flags >> 8ULL) & 255ULL;
  bool has_warm = ((flags & L0_CARD_FLAG_WARM_POOL) != 0ULL);
  bool exact_card = ((flags & L0_CARD_FLAG_EXACT) != 0ULL);

  if (!iv_is_finite(tol) || !(tol >= 0.0) ||
      (flags & L0_CARD_FLAG_PATH_MODE) != 0ULL ||
      pool_M == 0ULL || pool_M > L0_CARD_MAX_M || K > p) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  if (max_nodes == 0ULL) { max_nodes = L0_CARD_DEF_NODES; }

  u64 need_wlen = bwen_l0_card_work_bytes(n, p, pool_M, 0ULL);
  if (need_wlen == 0ULL || wlen < need_wlen) { return 0ULL; }

  u64 warm_cnt = 0ULL;
  if (!has_warm) {
    if (clen != L0_CARD_CFG_HDR + p * 8ULL) {
      bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
      return 0ULL;
    }
  } else {
    if (clen < L0_CARD_CFG_HDR + p * 8ULL + 8ULL) {
      bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
      return 0ULL;
    }
    warm_cnt = bwen_rd_u64(cfg_buf, L0_CARD_CFG_HDR + p * 8ULL);
    if (warm_cnt > pool_M ||
        clen != L0_CARD_CFG_HDR + p * 8ULL + 8ULL + warm_cnt * p * 8ULL) {
      bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
      return 0ULL;
    }
  }

  const f64 *lam0 = (const f64 *)(cfg_buf + L0_CARD_CFG_HDR);
  u64 stride = bwen_align8(p);

  f64 *pool_pHi = (f64 *)(work + off);
  off = off + pool_M * 8ULL;
  f64 *pool_beta = (f64 *)(work + off);
  off = off + pool_M * p * 8ULL;
  BwenProb *prob = (BwenProb *)(work + off);
  off = off + prob_sz;
  BwenL0CardState *st = (BwenL0CardState *)(work + off);
  off = off + st_sz;
  f64 *work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  f64 *beta_cand = (f64 *)(work + off);
  off = off + p * 8ULL;
  f64 *theta_cand = (f64 *)(work + off);
  off = off + n * 8ULL;
  f64 *r_cand = (f64 *)(work + off);
  off = off + n * 8ULL;
  f64 *cj_buf = (f64 *)(work + off);
  off = off + p * 8ULL;
  f64 *g_buf = (f64 *)(work + off);
  off = off + p * 8ULL;
  u8 *cur_assign = work + off;
  off = off + stride;
  u8 *stack_buf = work + off;

  if (!bwen_l0_card_parse_prob_arena(prob_buf, plen, prob) ||
      !bwen_l0_card_validate_prob(prob, lam0)) {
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
  st->pool_pHi = pool_pHi;
  st->pool_beta = pool_beta;
  st->beta_cand = beta_cand;
  st->theta_cand = theta_cand;
  st->r_cand = r_cand;
  st->work_2n = work_2n;
  st->cj_buf = cj_buf;
  st->g_buf = g_buf;
  st->cur_assign = cur_assign;
  st->stack_buf = stack_buf;
  st->card_K = K;
  st->pool_M = pool_M;
  st->pool_len = 0ULL;
  st->min_D_lo = iv_pinf();
  st->nodes_explored = 0ULL;

  if (has_warm) {
    const f64 *warm_base = (const f64 *)(cfg_buf + L0_CARD_CFG_HDR + p * 8ULL + 8ULL);
    u64 wi = 0ULL;
    while (wi < warm_cnt) {
      const f64 *wb = warm_base + wi * p;
      if (bwen_l0_card_primal_upper(prob, lam0, wb, st->work_2n, &st->cert)) {
        u64 supp = 0ULL;
        u64 j = 0ULL;
        while (j < p) {
          if (wb[j] != 0.0) { supp = supp + 1ULL; }
          j = j + 1ULL;
        }
        bool card_ok = exact_card ? (supp == K) : (supp <= K);
        if (card_ok) {
          (void)bwen_l0_card_pool_insert(st, wb, st->cert.P_hi, p, pool_M);
        }
      }
      wi = wi + 1ULL;
    }
  }

  bool ok = bwen_l0_card_dfs_core(prob, lam0, st, tol, max_nodes, flags);

  u64 plen_out = st->pool_len;
  f64 best_p = (plen_out > 0ULL) ? st->pool_pHi[0ULL] : iv_pinf();
  f64 worst_p = (plen_out > 0ULL) ? st->pool_pHi[plen_out - 1ULL] : iv_pinf();
  bwen_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, st->min_D_lo);
  bwen_wr_f64(work, 16ULL, best_p);
  bwen_wr_f64(work, 24ULL, worst_p);
  bwen_wr_u64(work, 32ULL, st->cert.err_code);
  bwen_wr_u64(work, 40ULL, st->nodes_explored);
  bwen_wr_u64(work, 48ULL, plen_out);
  bwen_wr_u64(work, 56ULL, pool_M);
  return ok ? 1ULL : 0ULL;
}

/*
 * 14. Canonical 6-arg buf2Out entry for Extension 1 (M = 1) & Extension 3 (Top-M)
 *     (C/ABI wrapper preserving NULL and 8-byte alignment checks before
 *     delegating to bwen_l0_card_solve_arena).
 */
BWEN_FN u64 bwen_l0_card_solve_bytes(const u8 *prob_buf, u64 plen,
                                     const u8 *cfg_buf, u64 clen,
                                     u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (prob_buf == NULL || cfg_buf == NULL || clen < L0_CARD_CFG_HDR ||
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
  return bwen_l0_card_solve_arena(prob_buf, plen, cfg_buf, clen, work, wlen);
}

/*
 * 15. Arena 6-arg buf2Out entry for Extension 2 (cardinality-capped path
 *     ||beta||_0 <= q, q = 1..Q; zero pointer NULL / alignment bit-checks).
 */
BWEN_FN u64 bwen_l0_card_path_arena(const u8 *prob_buf, u64 plen,
                                    const u8 *cfg_buf, u64 clen,
                                    u8 *work, u64 wlen) {
  if (wlen < BWEN_OUT_HDR_BYTES || (wlen & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 0ULL);
  bwen_wr_u64(work, 8ULL, 0ULL);
  bwen_wr_f64(work, 16ULL, iv_pinf());
  bwen_wr_f64(work, 24ULL, iv_pinf());
  bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_BUF);
  bwen_wr_u64(work, 40ULL, 0ULL);
  bwen_wr_u64(work, 48ULL, 0ULL);
  bwen_wr_u64(work, 56ULL, 0ULL);

  if (clen < L0_CARD_CFG_HDR || (clen & 7ULL) != 0ULL) {
    return 0ULL;
  }

  u64 off = BWEN_OUT_HDR_BYTES;
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 st_sz = bwen_align8((u64)sizeof(BwenL0CardState));
  if (wlen < off + prob_sz) { return 0ULL; }

  BwenProb *tmp_prob = (BwenProb *)(work + off);
  if (!bwen_l0_card_parse_prob_arena(prob_buf, plen, tmp_prob)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = tmp_prob->n;
  u64 p = tmp_prob->p;
  bwen_wr_u64(work, 48ULL, n);
  bwen_wr_u64(work, 56ULL, p);

  f64 tol = bwen_rd_f64(cfg_buf, 0ULL);
  u64 max_nodes = bwen_rd_u64(cfg_buf, 8ULL);
  u64 flags = bwen_rd_u64(cfg_buf, 16ULL);
  u64 Q = bwen_rd_u64(cfg_buf, 24ULL);
  u64 pool_M = (flags >> 8ULL) & 255ULL;

  if (!iv_is_finite(tol) || !(tol >= 0.0) ||
      (flags & (L0_CARD_FLAG_EXACT | L0_CARD_FLAG_WARM_POOL |
                L0_CARD_FLAG_PATH_MODE)) != L0_CARD_FLAG_PATH_MODE ||
      pool_M != 1ULL || Q == 0ULL || Q > p ||
      clen != L0_CARD_CFG_HDR + p * 8ULL) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  if (max_nodes == 0ULL) { max_nodes = L0_CARD_DEF_NODES; }

  u64 need_wlen = bwen_l0_card_work_bytes(n, p, Q, L0_CARD_FLAG_PATH_MODE);
  if (need_wlen == 0ULL || wlen < need_wlen) { return 0ULL; }

  const f64 *lam0 = (const f64 *)(cfg_buf + L0_CARD_CFG_HDR);
  u64 stride = bwen_align8(p);

  f64 *path_pHi = (f64 *)(work + off);
  off = off + Q * 8ULL;
  f64 *path_beta = (f64 *)(work + off);
  off = off + Q * p * 8ULL;
  BwenProb *prob = (BwenProb *)(work + off);
  off = off + prob_sz;
  BwenL0CardState *st = (BwenL0CardState *)(work + off);
  off = off + st_sz;
  f64 *work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  f64 *beta_cand = (f64 *)(work + off);
  off = off + p * 8ULL;
  f64 *theta_cand = (f64 *)(work + off);
  off = off + n * 8ULL;
  f64 *r_cand = (f64 *)(work + off);
  off = off + n * 8ULL;
  f64 *cj_buf = (f64 *)(work + off);
  off = off + p * 8ULL;
  f64 *g_buf = (f64 *)(work + off);
  off = off + p * 8ULL;
  u8 *cur_assign = work + off;
  off = off + stride;
  u8 *stack_buf = work + off;

  if (!bwen_l0_card_parse_prob_arena(prob_buf, plen, prob) ||
      !bwen_l0_card_validate_prob(prob, lam0)) {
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
  st->beta_cand = beta_cand;
  st->theta_cand = theta_cand;
  st->r_cand = r_cand;
  st->work_2n = work_2n;
  st->cj_buf = cj_buf;
  st->g_buf = g_buf;
  st->cur_assign = cur_assign;
  st->stack_buf = stack_buf;

  u64 step_flags = flags & (~L0_CARD_FLAG_PATH_MODE);
  u64 total_nodes = 0ULL;
  u64 q = 1ULL;
  while (q <= Q) {
    u64 idx = q - 1ULL;
    st->pool_pHi = path_pHi + idx;
    st->pool_beta = path_beta + idx * p;
    st->card_K = q;
    st->pool_M = 1ULL;
    if (q == 1ULL) {
      st->pool_len = 0ULL;
    } else {
      path_pHi[idx] = path_pHi[idx - 1ULL];
      const f64 *prev_b = path_beta + (idx - 1ULL) * p;
      f64 *cur_b = path_beta + idx * p;
      u64 j = 0ULL;
      while (j < p) {
        cur_b[j] = prev_b[j];
        j = j + 1ULL;
      }
      st->pool_len = 1ULL;
    }
    bool step_ok = bwen_l0_card_dfs_core(prob, lam0, st, tol, max_nodes, step_flags);
    total_nodes = total_nodes + st->nodes_explored;
    if (!step_ok || st->pool_len != 1ULL) {
      bwen_wr_u64(work, 0ULL, 0ULL);
      bwen_wr_u64(work, 8ULL, idx);
      bwen_wr_u64(work, 32ULL, st->cert.err_code);
      bwen_wr_u64(work, 40ULL, total_nodes);
      return 0ULL;
    }
    q = q + 1ULL;
  }

  bwen_wr_u64(work, 0ULL, 1ULL);
  bwen_wr_u64(work, 8ULL, Q);
  bwen_wr_f64(work, 16ULL, path_pHi[0ULL]);
  bwen_wr_f64(work, 24ULL, path_pHi[Q - 1ULL]);
  bwen_wr_u64(work, 32ULL, BWEN_OK);
  bwen_wr_u64(work, 40ULL, total_nodes);
  return 1ULL;
}

/*
 * 16. Canonical 6-arg buf2Out entry for Extension 2 (C/ABI wrapper preserving
 *     NULL and 8-byte alignment checks before delegating to bwen_l0_card_path_arena).
 */
BWEN_FN u64 bwen_l0_card_path_bytes(const u8 *prob_buf, u64 plen,
                                    const u8 *cfg_buf, u64 clen,
                                    u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (prob_buf == NULL || cfg_buf == NULL || clen < L0_CARD_CFG_HDR ||
      (((u64)prob_buf | plen) & 7ULL) != 0ULL ||
      (((u64)cfg_buf | clen) & 7ULL) != 0ULL) {
    bwen_wr_u64(work, 0ULL, 0ULL);
    bwen_wr_u64(work, 8ULL, 0ULL);
    bwen_wr_f64(work, 16ULL, iv_pinf());
    bwen_wr_f64(work, 24ULL, iv_pinf());
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_BUF);
    bwen_wr_u64(work, 40ULL, 0ULL);
    bwen_wr_u64(work, 48ULL, 0ULL);
    bwen_wr_u64(work, 56ULL, 0ULL);
    return 0ULL;
  }
  return bwen_l0_card_path_arena(prob_buf, plen, cfg_buf, clen, work, wlen);
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_SOLVER_H */
