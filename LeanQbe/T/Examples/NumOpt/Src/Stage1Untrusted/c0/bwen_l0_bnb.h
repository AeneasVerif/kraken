#ifndef LEANQBE_NUMOPT_BWEN_L0_BNB_H
#define LEANQBE_NUMOPT_BWEN_L0_BNB_H

/*
 * bwen_l0_bnb.h - High-performance exact L0-L1-L2 + Box Branch-and-Bound
 * solver with eager/lazy column-wise Gram cache, contiguous sub-Gram WS-CD with
 * Anderson acceleration (m = 5), L0Learn continuation + Cholesky + 1-swap
 * root incumbent, strong branching, best-first search, safe node screening,
 * early dual cutoff, and L0B1 proof-tree emission (checked by bwen_l0_checker.h).
 *
 * Solves:
 *   min_{beta in [lo, hi]} 0.5 * ||y - X*beta||_2^2
 *     + sum_j (lam0[j]*1_{beta_j != 0} + lam_pos[j]*beta_j^+
 *              + lam_neg[j]*beta_j^- + 0.5*rho[j]*beta_j^2)
 * where 0 in [lo[j], hi[j]] and n_groups == 0.
 */

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <queue>
#include <utility>
#include <vector>

#include "bwen_checker.h"

#define L0B1_WIRE_MAGIC      0x3142304CULL /* "L0B1" little-endian */
#define L0B1_WIRE_VERSION    1ULL
#define L0B1_WIRE_HDR_BYTES  64ULL
#define L0B1_NODE_BYTES      32ULL
#define L0B1_MAX_NODES       1048576ULL

#define L0B1_KIND_LEAF       0u
#define L0B1_KIND_BRANCH     1u

#define L0B_STAT_FREE        0u
#define L0B_STAT_ZERO        1u
#define L0B_STAT_ONE         2u

namespace l0bnb {

static inline u32 rd_u32(const u8 *p, u64 off) {
  u32 v = 0u;
  std::memcpy(&v, p + off, sizeof(v));
  return v;
}

static inline void wr_u32(u8 *p, u64 off, u32 v) {
  std::memcpy(p + off, &v, sizeof(v));
}

static inline f64 fast_dot(const f64 *a, const f64 *b, u64 n) {
  f64 s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
  u64 i = 0ULL;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    s0 += a[i] * b[i];
    s1 += a[i + 1ULL] * b[i + 1ULL];
    s2 += a[i + 2ULL] * b[i + 2ULL];
    s3 += a[i + 3ULL] * b[i + 3ULL];
    i += 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (i < n) {
    s += a[i] * b[i];
    i += 1ULL;
  }
  return s;
}

static inline void fast_dot4(const f64 *x0, const f64 *x1, const f64 *x2,
                             const f64 *x3, const f64 *y, u64 n,
                             f64 *d0, f64 *d1, f64 *d2, f64 *d3) {
  f64 s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
  for (u64 i = 0ULL; i < n; ++i) {
    f64 yi = y[i];
    s0 += x0[i] * yi;
    s1 += x1[i] * yi;
    s2 += x2[i] * yi;
    s3 += x3[i] * yi;
  }
  *d0 = s0;
  *d1 = s1;
  *d2 = s2;
  *d3 = s3;
}

static inline u64 l0b1_total_bytes(u64 n, u64 p, u64 n_nodes, u64 n_leaves) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return 0ULL;
  }
  if (n_nodes == 0ULL || n_nodes > L0B1_MAX_NODES) { return 0ULL; }
  if (n_leaves == 0ULL || n_leaves > n_nodes) { return 0ULL; }
  u64 ln = n_leaves * n;
  if (ln / n != n_leaves) { return 0ULL; }
  u64 total = L0B1_WIRE_HDR_BYTES;
  total += p * 8ULL;               /* lam0 */
  total += p * 8ULL;               /* beta_best */
  total += n_nodes * L0B1_NODE_BYTES;
  total += ln * 8ULL;              /* leaf_thetas */
  return total;
}

/* Certified outward-rounded L0 primal upper bound P_l0_hi >= P_l0(beta). */
static inline bool l0_primal_upper(const BwenProb *prob, const f64 *lam0,
                                   const f64 *beta, f64 *work_2n,
                                   f64 *P_hi_out) {
  BwenCertOut out;
  std::memset(&out, 0, sizeof(out));
  if (!bwen_primal_upper(prob, beta, work_2n, &out)) {
    *P_hi_out = iv_pinf();
    return false;
  }
  f64 p_hi = out.P_hi;
  u64 p = prob->p;
  for (u64 j = 0ULL; j < p; ++j) {
    if (beta[j] != 0.0 && lam0[j] > 0.0) {
      p_hi = f64_add_hi(p_hi, lam0[j]);
    }
  }
  if (!iv_is_finite(p_hi)) {
    *P_hi_out = iv_pinf();
    return false;
  }
  *P_hi_out = p_hi;
  return true;
}

/*
 * Certified outward-rounded node dual lower bound:
 *   D_lo <= <y, theta> - 0.5*||theta||_2^2
 *           - sum_{j in S_1} (psi_j(X_j^T theta) - lam0[j])
 *           - sum_{j in S_free} max(0, psi_j(X_j^T theta) - lam0[j]).
 */
static inline bool l0_node_dual_lower(const BwenProb *prob, const f64 *lam0,
                                      const u8 *status, const f64 *theta,
                                      f64 *D_lo_out) {
  u64 n = prob->n;
  u64 p = prob->p;
  for (u64 i = 0ULL; i < n; ++i) {
    if (!iv_is_finite(theta[i])) {
      *D_lo_out = iv_ninf();
      return false;
    }
  }
  f64 yt_lo = 0.0, yt_hi = 0.0;
  if (!iv_dot_f64(prob->y, theta, n, &yt_lo, &yt_hi)) {
    *D_lo_out = iv_ninf();
    return false;
  }
  f64 tt_lo = 0.0, tt_hi = 0.0;
  if (!iv_norm2_sq_f64(theta, n, &tt_lo, &tt_hi)) {
    *D_lo_out = iv_ninf();
    return false;
  }
  f64 tau_hi = f64_sqrt_hi(tt_hi);
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(tau_hi)) {
    *D_lo_out = iv_ninf();
    return false;
  }

  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  f64 inv_1mc_hi = 0.0, ct_hi = 0.0, eta_n = 0.0;
  bool prep_ok = false;
  if (iv_is_finite(denom_lo) && denom_lo > 0.0) {
    f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
    eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
    f64 one_m_c_lo = f64_sub_lo(1.0, coeff_hi);
    if (iv_is_finite(one_m_c_lo) && one_m_c_lo > 0.0) {
      inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
      ct_hi = f64_mul_hi(coeff_hi, tau_hi);
      prep_ok = iv_is_finite(inv_1mc_hi) && iv_is_finite(eta_n) && iv_is_finite(ct_hi);
    }
  }

  f64 conj_hi = 0.0;
  for (u64 j = 0ULL; j < p; ++j) {
    u8 st = status[j];
    if (st == L0B_STAT_ZERO) { continue; }
    const f64 *xj = prob->X + j * n;
    f64 v_lo = 0.0, v_hi = 0.0;
    f64 psi_hi = iv_pinf();
    if (prep_ok && iv_dot_and_norm_f64(xj, theta, n, &v_lo, &v_hi) &&
        iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &v_lo, &v_hi)) {
      psi_hi = bwen_coord_conj_hi_p(prob, j, v_lo, v_hi);
    }
    f64 diff_hi = iv_is_finite(psi_hi) ? f64_sub_hi(psi_hi, lam0[j]) : iv_pinf();
    bool need_tight = !iv_is_finite(diff_hi) || (st == L0B_STAT_ONE) || (diff_hi > 0.0);
    if (need_tight) {
      if (!iv_dot_f64(xj, theta, n, &v_lo, &v_hi)) {
        *D_lo_out = iv_ninf();
        return false;
      }
      psi_hi = bwen_coord_conj_hi_p(prob, j, v_lo, v_hi);
      if (!iv_is_finite(psi_hi)) {
        *D_lo_out = iv_ninf();
        return false;
      }
      diff_hi = f64_sub_hi(psi_hi, lam0[j]);
    }
    if (!iv_is_finite(diff_hi)) {
      *D_lo_out = iv_ninf();
      return false;
    }
    if (st == L0B_STAT_ONE) {
      conj_hi = f64_add_hi(conj_hi, diff_hi);
    } else if (diff_hi > 0.0) {
      conj_hi = f64_add_hi(conj_hi, diff_hi);
    }
    if (!iv_is_finite(conj_hi)) {
      *D_lo_out = iv_ninf();
      return false;
    }
  }

  f64 D_lo = f64_sub_lo(dual_fit_lo, conj_hi);
  if (!iv_is_finite(D_lo)) {
    *D_lo_out = iv_ninf();
    return false;
  }
  *D_lo_out = D_lo;
  return true;
}

struct L0B1VerifyOut {
  bool ok = false;
  f64 P_hi = iv_pinf();
  f64 min_leaf_D_lo = iv_ninf();
  f64 max_gap_hi = iv_pinf();
  u64 n_nodes = 0ULL;
  u64 n_leaves = 0ULL;
  u32 err_code = 0u;
};

static inline bool l0b1_verify_bytes(const u8 *prob_buf, u64 plen,
                                     const u8 *tree_buf, u64 tlen,
                                     L0B1VerifyOut *vout) {
  L0B1VerifyOut res;
  if (prob_buf == NULL || tree_buf == NULL || tlen < L0B1_WIRE_HDR_BYTES ||
      (((u64)tree_buf | tlen) & 7ULL) != 0ULL) {
    res.err_code = 1u;
    if (vout) { *vout = res; }
    return false;
  }
  BwenProb prob;
  if (!bwen_parse_prob_bytes(prob_buf, plen, &prob) || !bwen_validate_prob(&prob) ||
      prob.n_groups != 0ULL) {
    res.err_code = 2u;
    if (vout) { *vout = res; }
    return false;
  }
  u64 n = prob.n, p = prob.p;
  for (u64 j = 0ULL; j < p; ++j) {
    if (!(prob.lo[j] <= 0.0 && 0.0 <= prob.hi[j])) {
      res.err_code = 3u;
      if (vout) { *vout = res; }
      return false;
    }
  }

  u64 magic = bwen_rd_u64(tree_buf, 0ULL);
  u64 ver = bwen_rd_u64(tree_buf, 8ULL);
  u64 tn = bwen_rd_u64(tree_buf, 16ULL);
  u64 tp = bwen_rd_u64(tree_buf, 24ULL);
  u64 n_nodes = bwen_rd_u64(tree_buf, 32ULL);
  u64 n_leaves = bwen_rd_u64(tree_buf, 40ULL);
  f64 tol = bwen_rd_f64(tree_buf, 48ULL);
  u64 total_bytes = bwen_rd_u64(tree_buf, 56ULL);
  if (magic != L0B1_WIRE_MAGIC || ver != L0B1_WIRE_VERSION || tn != n || tp != p ||
      !iv_is_finite(tol) || !(tol >= 0.0)) {
    res.err_code = 4u;
    if (vout) { *vout = res; }
    return false;
  }
  u64 exp_bytes = l0b1_total_bytes(n, p, n_nodes, n_leaves);
  if (exp_bytes == 0ULL || total_bytes != exp_bytes || tlen != exp_bytes) {
    res.err_code = 5u;
    if (vout) { *vout = res; }
    return false;
  }
  res.n_nodes = n_nodes;
  res.n_leaves = n_leaves;

  u64 off = L0B1_WIRE_HDR_BYTES;
  const f64 *lam0 = (const f64 *)(tree_buf + off);
  off += p * 8ULL;
  const f64 *beta_best = (const f64 *)(tree_buf + off);
  off += p * 8ULL;
  const u8 *nodes_raw = tree_buf + off;
  off += n_nodes * L0B1_NODE_BYTES;
  const f64 *leaf_thetas = (const f64 *)(tree_buf + off);

  for (u64 j = 0ULL; j < p; ++j) {
    if (!iv_is_finite(lam0[j]) || !(lam0[j] >= 0.0)) {
      res.err_code = 6u;
      if (vout) { *vout = res; }
      return false;
    }
  }

  std::vector<f64> work_2n(2ULL * n, 0.0);
  f64 P_hi = iv_pinf();
  if (!l0_primal_upper(&prob, lam0, beta_best, work_2n.data(), &P_hi)) {
    res.err_code = 7u;
    if (vout) { *vout = res; }
    return false;
  }
  res.P_hi = P_hi;

  struct Frame { u64 idx; u64 var_branched; u8 stage; };
  std::vector<u8> visited(n_nodes, 0u);
  std::vector<u8> leaf_used(n_leaves, 0u);
  std::vector<u8> status(p, L0B_STAT_FREE);
  std::vector<Frame> stack;
  stack.reserve(256);
  stack.push_back({0ULL, 0ULL, 0u});

  f64 min_D_lo = iv_pinf(), max_gap_hi = 0.0;
  u64 visited_cnt = 0ULL, leaf_cnt = 0ULL;

  while (!stack.empty()) {
    Frame &fr = stack.back();
    u64 idx = fr.idx;
    if (fr.stage == 0u) {
      if (idx >= n_nodes || visited[idx] != 0u) {
        res.err_code = 8u;
        if (vout) { *vout = res; }
        return false;
      }
      visited[idx] = 1u;
      visited_cnt += 1ULL;

      u64 noff = idx * L0B1_NODE_BYTES;
      u32 kind = rd_u32(nodes_raw, noff + 0ULL);
      u32 vol = rd_u32(nodes_raw, noff + 4ULL);
      u32 lidx = rd_u32(nodes_raw, noff + 8ULL);
      u32 ridx = rd_u32(nodes_raw, noff + 12ULL);
      u64 pad0 = bwen_rd_u64(nodes_raw, noff + 16ULL);
      u64 pad1 = bwen_rd_u64(nodes_raw, noff + 24ULL);
      if (pad0 != 0ULL || pad1 != 0ULL) {
        res.err_code = 9u;
        if (vout) { *vout = res; }
        return false;
      }

      if (kind == L0B1_KIND_LEAF) {
        if (lidx != 0u || ridx != 0u || (u64)vol >= n_leaves || leaf_used[vol] != 0u) {
          res.err_code = 10u;
          if (vout) { *vout = res; }
          return false;
        }
        leaf_used[vol] = 1u;
        leaf_cnt += 1ULL;
        const f64 *theta = leaf_thetas + (u64)vol * n;
        f64 D_lo = iv_ninf();
        if (!l0_node_dual_lower(&prob, lam0, status.data(), theta, &D_lo)) {
          res.err_code = 11u;
          if (vout) { *vout = res; }
          return false;
        }
        f64 gap_hi = f64_sub_hi(P_hi, D_lo);
        if (!iv_is_finite(gap_hi) || !(gap_hi <= tol)) {
          res.err_code = 12u;
          res.min_leaf_D_lo = D_lo;
          res.max_gap_hi = gap_hi;
          if (vout) { *vout = res; }
          return false;
        }
        if (D_lo < min_D_lo) { min_D_lo = D_lo; }
        if (gap_hi > max_gap_hi) { max_gap_hi = gap_hi; }
        stack.pop_back();
      } else if (kind == L0B1_KIND_BRANCH) {
        if ((u64)vol >= p || status[vol] != L0B_STAT_FREE) {
          res.err_code = 13u;
          if (vout) { *vout = res; }
          return false;
        }
        if ((u64)lidx <= idx || (u64)ridx <= idx || lidx == ridx ||
            (u64)lidx >= n_nodes || (u64)ridx >= n_nodes) {
          res.err_code = 14u;
          if (vout) { *vout = res; }
          return false;
        }
        fr.var_branched = (u64)vol;
        fr.stage = 1u;
        status[vol] = L0B_STAT_ZERO;
        stack.push_back({(u64)lidx, 0ULL, 0u});
      } else {
        res.err_code = 15u;
        if (vout) { *vout = res; }
        return false;
      }
    } else if (fr.stage == 1u) {
      u64 noff = idx * L0B1_NODE_BYTES;
      u32 ridx = rd_u32(nodes_raw, noff + 12ULL);
      fr.stage = 2u;
      status[fr.var_branched] = L0B_STAT_ONE;
      stack.push_back({(u64)ridx, 0ULL, 0u});
    } else {
      status[fr.var_branched] = L0B_STAT_FREE;
      stack.pop_back();
    }
  }

  if (visited_cnt != n_nodes || leaf_cnt != n_leaves) {
    res.err_code = 16u;
    if (vout) { *vout = res; }
    return false;
  }
  res.ok = true;
  res.min_leaf_D_lo = min_D_lo;
  res.max_gap_hi = max_gap_hi;
  res.err_code = 0u;
  if (vout) { *vout = res; }
  return true;
}

/* ========================================================================= */
/*  High-Performance Exact L0-L1-L2 + Box Branch-and-Bound Solver            */
/* ========================================================================= */

struct L0BnbConfig {
  f64 tol = 1e-6;
  u64 max_nodes = 200000ULL;
  u32 max_cd_sweeps = 400u;
  u32 anderson_m = 5u;
  u32 gram_cap = 512u;
  bool enable_gram = true;
  bool enable_anderson = true;
  bool enable_early_cutoff = true;
  bool enable_node_screen = true;
  bool enable_strong_branch = false;
  bool enable_best_first = true;
  bool enable_1swap = true;
  bool emit_l0b1 = true;
};

struct L0BnbResult {
  bool certified = false;
  bool hit_node_limit = false;
  f64 P_hi = iv_pinf();
  f64 D_lo = iv_ninf();
  u64 nodes_explored = 0ULL;
  u64 leaves_pruned = 0ULL;
  u64 early_cutoffs = 0ULL;
  u64 screened_fixes = 0ULL;
  u64 gram_hits = 0ULL;
  u64 gram_misses = 0ULL;
  u64 cd_sweeps_total = 0ULL;
  std::vector<f64> beta_best;
  std::vector<u8> l0b1_bytes;
};

class L0BnbSolver {
 public:
  L0BnbResult solve(const BwenProb &prob, const f64 *lam0, const L0BnbConfig &cfg) {
    L0BnbResult res;
    if (!bwen_validate_prob(&prob) || prob.n_groups != 0ULL || lam0 == NULL ||
        !iv_is_finite(cfg.tol) || !(cfg.tol >= 0.0)) {
      return res;
    }
    n_ = prob.n;
    p_ = prob.p;
    prob_ = prob;
    cfg_ = cfg;
    lam0_.assign(lam0, lam0 + p_);
    for (u64 j = 0ULL; j < p_; ++j) {
      if (!iv_is_finite(lam0_[j]) || !(lam0_[j] >= 0.0) ||
          !(prob_.lo[j] <= 0.0 && 0.0 <= prob_.hi[j])) {
        return res;
      }
    }

    init_precompute();
    init_incumbent();

    tree_nodes_.clear();
    leaf_thetas_.clear();
    hit_limit_ = false;
    nodes_explored_ = 0ULL;
    leaves_pruned_ = 0ULL;
    early_cutoffs_ = 0ULL;
    screened_fixes_ = 0ULL;
    cd_sweeps_total_ = 0ULL;

    f64 root_D_lo = iv_ninf();
    int root_idx = 0;

    if (cfg_.enable_best_first && cfg_.enable_gram) {
      root_idx = solve_best_first(&root_D_lo);
    } else {
      std::vector<u8> status(p_, L0B_STAT_FREE);
      std::vector<std::pair<u32, f64>> root_warm;
      for (u64 j = 0ULL; j < p_; ++j) {
        if (beta_best_[j] != 0.0) { root_warm.push_back({(u32)j, beta_best_[j]}); }
      }
      root_idx = solve_dfs_node(status, root_warm, &root_D_lo);
    }

    res.certified = (!hit_limit_ && root_idx >= 0);
    res.hit_node_limit = hit_limit_;
    res.P_hi = best_P_hi_;
    res.D_lo = res.certified ? root_D_lo : std::min(root_D_lo, best_P_hi_);
    res.nodes_explored = nodes_explored_;
    res.leaves_pruned = leaves_pruned_;
    res.early_cutoffs = early_cutoffs_;
    res.screened_fixes = screened_fixes_;
    res.gram_hits = gram_hits_;
    res.gram_misses = gram_misses_;
    res.cd_sweeps_total = cd_sweeps_total_;
    res.beta_best = beta_best_;

    if (res.certified && cfg_.emit_l0b1) {
      if (!emit_l0b1(root_idx, res.l0b1_bytes)) {
        res.l0b1_bytes.clear();
      }
    }
    return res;
  }

 private:
  struct TreeNode {
    u32 kind;
    u32 var_or_leaf;
    int left;
    int right;
  };

  struct NodeEval {
    bool pruned = false;
    f64 D_fast = iv_ninf();
    f64 D_lo = iv_ninf();
    f64 alpha_theta = 1.0;
    int branch_var = -1;
    std::vector<std::pair<u32, f64>> warm;
    std::vector<std::pair<u32, f64>> theta_warm;
    std::vector<f64> theta;
  };

  u64 n_ = 0ULL;
  u64 p_ = 0ULL;
  BwenProb prob_{};
  L0BnbConfig cfg_{};
  std::vector<f64> lam0_;

  /* Precomputed per-coordinate quantities. */
  f64 y_norm2_ = 0.0;
  std::vector<f64> col_norm2_;
  std::vector<f64> col_norm_hi_;
  std::vector<f64> col_norm_iv_hi_;
  std::vector<f64> xty_;
  std::vector<f64> tau_pos_;
  std::vector<f64> slope_pos_;
  std::vector<f64> tau_neg_;
  std::vector<f64> slope_neg_;
  bool has_unbounded_l1_ = false;
  bool is_pure_l0l2_ = false;

  /* Column-wise Gram cache: gram_cols_[k] stores X^T X_k (length p_). */
  u32 gram_cap_ = 0u;
  u32 gram_used_ = 0u;
  std::vector<std::vector<f64>> gram_cols_;
  u64 gram_hits_ = 0ULL;
  u64 gram_misses_ = 0ULL;

  /* Incumbent state. */
  f64 best_P_hi_ = iv_pinf();
  std::vector<f64> beta_best_;

  /* Reusable scratch buffers (zero per-node heap churn). */
  std::vector<f64> work_2n_;
  std::vector<f64> ev_beta_;
  std::vector<f64> ev_r_;
  std::vector<f64> ev_xtr_;
  std::vector<f64> ev_best_beta_;
  std::vector<u8> ev_in_ws_;
  std::vector<u8> ev_sphere_;
  std::vector<f64> g_ws_buf_;
  std::vector<f64> ws_bw_, ws_grad_, ws_hist_g_, ws_hist_f_, ws_cand_bw_, ws_prev_bw_;
  std::vector<f64> sb_g_buf_, sb_bw_base_, sb_grad_base_, sb_bw_, sb_grad_;
  std::vector<u32> ev_ws_, ev_nz_, ev_best_ws_;
  std::vector<const f64 *> ev_nz_cols_;
  std::vector<std::pair<f64, u32>> ev_viols_;

  /* Proof tree storage. */
  std::vector<TreeNode> tree_nodes_;
  std::vector<f64> leaf_thetas_;
  bool hit_limit_ = false;
  u64 nodes_explored_ = 0ULL;
  u64 leaves_pruned_ = 0ULL;
  u64 early_cutoffs_ = 0ULL;
  u64 screened_fixes_ = 0ULL;
  u64 cd_sweeps_total_ = 0ULL;

  void init_precompute() {
    y_norm2_ = fast_dot(prob_.y, prob_.y, n_);
    col_norm2_.resize(p_);
    col_norm_hi_.resize(p_);
    xty_.resize(p_);
    tau_pos_.resize(p_);
    slope_pos_.resize(p_);
    tau_neg_.resize(p_);
    slope_neg_.resize(p_);
    has_unbounded_l1_ = false;
    is_pure_l0l2_ = true;

    for (u64 j = 0ULL; j < p_; ++j) {
      const f64 *xj = prob_.X + j * n_;
      f64 c2 = fast_dot(xj, xj, n_);
      col_norm2_[j] = c2;
      col_norm_hi_[j] = std::sqrt(c2) * (1.0 + 1e-12);
      xty_[j] = fast_dot(xj, prob_.y, n_);

      f64 l0 = lam0_[j];
      f64 lp = prob_.lam_pos[j];
      f64 ln = prob_.lam_neg[j];
      f64 rj = prob_.rho[j];
      f64 lj = prob_.lo[j];
      f64 hj = prob_.hi[j];

      if (lp != 0.0 || ln != 0.0 || iv_is_finite(lj) || iv_is_finite(hj)) {
        is_pure_l0l2_ = false;
      }
      if (rj == 0.0 && (!iv_is_finite(hj) || !iv_is_finite(lj))) {
        has_unbounded_l1_ = true;
      }

      if (l0 == 0.0) {
        tau_pos_[j] = 0.0;
        slope_pos_[j] = lp;
      } else if (hj <= 0.0) {
        tau_pos_[j] = 0.0;
        slope_pos_[j] = iv_pinf();
      } else if (rj > 0.0) {
        f64 t_unc = std::sqrt(2.0 * l0 / rj);
        if (t_unc <= hj) {
          tau_pos_[j] = t_unc;
          slope_pos_[j] = lp + std::sqrt(2.0 * l0 * rj);
        } else {
          tau_pos_[j] = hj;
          slope_pos_[j] = lp + l0 / hj + 0.5 * rj * hj;
        }
      } else {
        if (iv_is_finite(hj)) {
          tau_pos_[j] = hj;
          slope_pos_[j] = lp + l0 / hj;
        } else {
          tau_pos_[j] = iv_pinf();
          slope_pos_[j] = lp;
        }
      }

      f64 neg_b = -lj;
      if (l0 == 0.0) {
        tau_neg_[j] = 0.0;
        slope_neg_[j] = ln;
      } else if (neg_b <= 0.0) {
        tau_neg_[j] = 0.0;
        slope_neg_[j] = iv_pinf();
      } else if (rj > 0.0) {
        f64 t_unc = std::sqrt(2.0 * l0 / rj);
        if (t_unc <= neg_b) {
          tau_neg_[j] = t_unc;
          slope_neg_[j] = ln + std::sqrt(2.0 * l0 * rj);
        } else {
          tau_neg_[j] = neg_b;
          slope_neg_[j] = ln + l0 / neg_b + 0.5 * rj * neg_b;
        }
      } else {
        if (iv_is_finite(neg_b)) {
          tau_neg_[j] = neg_b;
          slope_neg_[j] = ln + l0 / neg_b;
        } else {
          tau_neg_[j] = iv_pinf();
          slope_neg_[j] = ln;
        }
      }
    }

    col_norm_iv_hi_.resize(p_);
    for (u64 j = 0ULL; j < p_; ++j) {
      f64 lo_tmp = 0.0, hi_tmp = 0.0;
      if (iv_norm2_sq_f64(prob_.X + j * n_, n_, &lo_tmp, &hi_tmp)) {
        col_norm_iv_hi_[j] = f64_sqrt_hi(hi_tmp);
      } else {
        col_norm_iv_hi_[j] = iv_pinf();
      }
    }

    gram_hits_ = 0ULL;
    gram_misses_ = 0ULL;
    gram_used_ = 0u;
    gram_cols_.clear();
    if (cfg_.enable_gram && cfg_.gram_cap > 0u) {
      u64 max_mem_cols = (p_ > 2048ULL) ? 2048ULL : std::max<u64>((u64)cfg_.gram_cap, p_);
      gram_cap_ = (u32)std::min<u64>(p_, max_mem_cols);
      gram_cols_.resize(p_);
      /* Eager symmetric fill when O(n * p^2) is modest (e.g. p <= 512, n <= 400). */
      if (p_ <= 512ULL && n_ * p_ * p_ <= 80000000ULL) {
        for (u64 j = 0ULL; j < p_; ++j) { gram_cols_[j].resize(p_); }
        gram_used_ = (u32)p_;
        for (u64 k = 0ULL; k < p_; ++k) {
          const f64 *xk = prob_.X + k * n_;
          gram_cols_[k][k] = col_norm2_[k];
          u64 j = k + 1ULL;
          while (j + 4ULL <= p_) {
            f64 d0, d1, d2, d3;
            fast_dot4(prob_.X + j * n_, prob_.X + (j + 1ULL) * n_,
                      prob_.X + (j + 2ULL) * n_, prob_.X + (j + 3ULL) * n_, xk, n_,
                      &d0, &d1, &d2, &d3);
            gram_cols_[k][j] = d0; gram_cols_[j][k] = d0;
            gram_cols_[k][j + 1ULL] = d1; gram_cols_[j + 1ULL][k] = d1;
            gram_cols_[k][j + 2ULL] = d2; gram_cols_[j + 2ULL][k] = d2;
            gram_cols_[k][j + 3ULL] = d3; gram_cols_[j + 3ULL][k] = d3;
            j += 4ULL;
          }
          while (j < p_) {
            f64 d = fast_dot(prob_.X + j * n_, xk, n_);
            gram_cols_[k][j] = d;
            gram_cols_[j][k] = d;
            j += 1ULL;
          }
        }
      }
    } else {
      gram_cap_ = 0u;
    }

    work_2n_.assign(2ULL * n_, 0.0);
    ev_beta_.assign(p_, 0.0);
    ev_r_.assign(n_, 0.0);
    ev_xtr_.assign(p_, 0.0);
    ev_best_beta_.assign(p_, 0.0);
    ev_in_ws_.assign(p_, 0u);
    ev_sphere_.assign(p_, 0u);
  }

  inline const f64 *ensure_gram_col(u32 k) {
    if (gram_cap_ == 0u) { return NULL; }
    if (!gram_cols_[k].empty()) {
      gram_hits_ += 1ULL;
      return gram_cols_[k].data();
    }
    if (gram_used_ >= gram_cap_) { return NULL; }
    gram_misses_ += 1ULL;
    gram_used_ += 1u;
    std::vector<f64> &col = gram_cols_[k];
    col.resize(p_);
    const f64 *xk = prob_.X + (u64)k * n_;
    u64 j = 0ULL;
    while (j + 4ULL <= p_) {
      if (gram_cols_[j].empty() && gram_cols_[j + 1ULL].empty() &&
          gram_cols_[j + 2ULL].empty() && gram_cols_[j + 3ULL].empty() &&
          !(j <= (u64)k && (u64)k < j + 4ULL)) {
        fast_dot4(prob_.X + j * n_, prob_.X + (j + 1ULL) * n_,
                  prob_.X + (j + 2ULL) * n_, prob_.X + (j + 3ULL) * n_, xk, n_,
                  &col[j], &col[j + 1ULL], &col[j + 2ULL], &col[j + 3ULL]);
        j += 4ULL;
        continue;
      }
      for (u64 t = 0ULL; t < 4ULL; ++t, ++j) {
        if (j == (u64)k) {
          col[j] = col_norm2_[k];
        } else if (!gram_cols_[j].empty()) {
          col[j] = gram_cols_[j][k];
        } else {
          col[j] = fast_dot(prob_.X + j * n_, xk, n_);
        }
      }
    }
    while (j < p_) {
      if (j == (u64)k) {
        col[j] = col_norm2_[k];
      } else if (!gram_cols_[j].empty()) {
        col[j] = gram_cols_[j][k];
      } else {
        col[j] = fast_dot(prob_.X + j * n_, xk, n_);
      }
      j += 1ULL;
    }
    return col.data();
  }

  inline bool ensure_ws_gram(const std::vector<u32> &ws, f64 *G_ws) {
    size_t m = ws.size();
    if (gram_cap_ == 0u || m > (size_t)gram_cap_) { return false; }
    for (size_t a = 0; a < m; ++a) {
      const f64 *ca = ensure_gram_col(ws[a]);
      if (ca == NULL) { return false; }
      f64 *row = G_ws + a * m;
      for (size_t b = 0; b < m; ++b) { row[b] = ca[ws[b]]; }
    }
    return true;
  }

  inline f64 fast_psi(u64 j, f64 s) const {
    f64 lp = prob_.lam_pos[j], ln = prob_.lam_neg[j];
    f64 rj = prob_.rho[j], lj = prob_.lo[j], hj = prob_.hi[j];
    f64 best = 0.0;
    if (hj > 0.0 && s > lp) {
      f64 c = s - lp;
      if (rj == 0.0) {
        best = iv_is_finite(hj) ? (c * hj) : iv_pinf();
      } else if (iv_is_finite(hj) && c >= rj * hj) {
        best = c * hj - 0.5 * rj * hj * hj;
      } else {
        best = (c * c) / (2.0 * rj);
      }
    }
    f64 neg_b = -lj;
    if (neg_b > 0.0 && -s > ln) {
      f64 c = -s - ln;
      f64 v = 0.0;
      if (rj == 0.0) {
        v = iv_is_finite(neg_b) ? (c * neg_b) : iv_pinf();
      } else if (iv_is_finite(neg_b) && c >= rj * neg_b) {
        v = c * neg_b - 0.5 * rj * neg_b * neg_b;
      } else {
        v = (c * c) / (2.0 * rj);
      }
      if (v > best) { best = v; }
    }
    return best;
  }

  inline f64 prox_1d(u64 j, u8 st, f64 g) const {
    if (st == L0B_STAT_ZERO) { return 0.0; }
    f64 cj = col_norm2_[j], rj = prob_.rho[j];
    f64 lp = prob_.lam_pos[j], ln = prob_.lam_neg[j];
    f64 lj = prob_.lo[j], hj = prob_.hi[j];

    if (st == L0B_STAT_ONE || lam0_[j] == 0.0) {
      f64 denom = cj + rj;
      if (!(denom > 0.0)) { return iv_clamp(0.0, lj, hj); }
      if (g > lp && hj > 0.0) {
        f64 x = (g - lp) / denom;
        return (x > hj) ? hj : x;
      }
      if (g < -ln && lj < 0.0) {
        f64 x = (g + ln) / denom;
        return (x < lj) ? lj : x;
      }
      return iv_clamp(0.0, lj, hj);
    }

    if (!(cj + rj > 0.0)) { return iv_clamp(0.0, lj, hj); }
    f64 sp = slope_pos_[j], sn = slope_neg_[j];
    if (g > sp && hj > 0.0) {
      f64 tp = tau_pos_[j];
      if (cj > 0.0 && (g - sp) <= cj * tp) {
        f64 x = (g - sp) / cj;
        return (x > hj) ? hj : x;
      }
      if (tp < hj && (cj + rj) > 0.0) {
        f64 x = (g - lp) / (cj + rj);
        if (x < tp) { x = tp; }
        return (x > hj) ? hj : x;
      }
      return iv_is_finite(hj) ? hj : 0.0;
    }
    if (g < -sn && lj < 0.0) {
      f64 gt = -g, tn = tau_neg_[j], neg_b = -lj;
      if (cj > 0.0 && (gt - sn) <= cj * tn) {
        f64 u = (gt - sn) / cj;
        return -((u > neg_b) ? neg_b : u);
      }
      if (tn < neg_b && (cj + rj) > 0.0) {
        f64 u = (gt - ln) / (cj + rj);
        if (u < tn) { u = tn; }
        return -((u > neg_b) ? neg_b : u);
      }
      return iv_is_finite(lj) ? lj : 0.0;
    }
    return 0.0;
  }

  inline f64 rel_pen_1d(u64 j, u8 st, f64 x) const {
    if (st == L0B_STAT_ZERO) { return 0.0; }
    f64 l0 = lam0_[j], lp = prob_.lam_pos[j], ln = prob_.lam_neg[j], rj = prob_.rho[j];
    if (st == L0B_STAT_ONE || l0 == 0.0) {
      f64 lin = (x >= 0.0) ? (lp * x) : (ln * (-x));
      return l0 + lin + 0.5 * rj * x * x;
    }
    if (x == 0.0) { return 0.0; }
    if (x > 0.0) {
      if (x <= tau_pos_[j]) { return slope_pos_[j] * x; }
      return l0 + lp * x + 0.5 * rj * x * x;
    }
    f64 u = -x;
    if (u <= tau_neg_[j]) { return slope_neg_[j] * u; }
    return l0 + ln * u + 0.5 * rj * u * u;
  }

  inline f64 integrality_gap_1d(u64 j, f64 x) const {
    if (x == 0.0 || lam0_[j] == 0.0) { return 0.0; }
    f64 exact = lam0_[j] + ((x > 0.0) ? (prob_.lam_pos[j] * x) : (prob_.lam_neg[j] * (-x))) +
                0.5 * prob_.rho[j] * x * x;
    f64 g = exact - rel_pen_1d(j, L0B_STAT_FREE, x);
    return (g > 0.0) ? g : 0.0;
  }

  inline f64 l0_hard_1d_scaled(u64 j, f64 g, f64 l0_scale) const {
    f64 x1 = prox_1d(j, L0B_STAT_ONE, g);
    if (x1 == 0.0) { return 0.0; }
    f64 cj = col_norm2_[j], rj = prob_.rho[j];
    f64 lin = (x1 > 0.0) ? (prob_.lam_pos[j] * x1) : (prob_.lam_neg[j] * (-x1));
    f64 delta = l0_scale * lam0_[j] + 0.5 * (cj + rj) * x1 * x1 - g * x1 + lin;
    return (delta < 0.0) ? x1 : 0.0;
  }

  inline f64 l0_coord_pen(u64 j, f64 x) const {
    if (x == 0.0) { return 0.0; }
    f64 lin = (x > 0.0) ? (prob_.lam_pos[j] * x) : (prob_.lam_neg[j] * (-x));
    return lam0_[j] + lin + 0.5 * prob_.rho[j] * x * x;
  }

  void try_update_incumbent(const f64 *beta) {
    f64 p_hi = iv_pinf();
    if (l0_primal_upper(&prob_, lam0_.data(), beta, work_2n_.data(), &p_hi)) {
      if (p_hi < best_P_hi_) {
        best_P_hi_ = p_hi;
        beta_best_.assign(beta, beta + p_);
      }
    }
  }

  static bool solve_small_sys(int m, f64 *A, f64 *b, f64 *x) {
    for (int i = 0; i < m; ++i) {
      int piv = i;
      f64 best = std::fabs(A[i * m + i]);
      for (int r = i + 1; r < m; ++r) {
        f64 v = std::fabs(A[r * m + i]);
        if (v > best) { best = v; piv = r; }
      }
      if (best < 1e-18) { return false; }
      if (piv != i) {
        for (int c = i; c < m; ++c) { std::swap(A[i * m + c], A[piv * m + c]); }
        std::swap(b[i], b[piv]);
      }
      f64 inv = 1.0 / A[i * m + i];
      for (int r = i + 1; r < m; ++r) {
        f64 f = A[r * m + i] * inv;
        for (int c = i + 1; c < m; ++c) { A[r * m + c] -= f * A[i * m + c]; }
        b[r] -= f * b[i];
      }
    }
    for (int i = m - 1; i >= 0; --i) {
      f64 s = b[i];
      for (int c = i + 1; c < m; ++c) { s -= A[i * m + c] * x[c]; }
      x[i] = s / A[i * m + i];
      if (!iv_is_finite(x[i])) { return false; }
    }
    return true;
  }

  bool cholesky_solve_support(const std::vector<u32> &supp, const f64 *G_ss,
                              std::vector<f64> &beta_cand) const {
    int m = (int)supp.size();
    if (m == 0 || m > 64) { return false; }
    std::vector<f64> L((size_t)m * (size_t)m, 0.0);
    for (int i = 0; i < m; ++i) {
      for (int j = 0; j <= i; ++j) {
        f64 sum = G_ss[(size_t)i * (size_t)m + (size_t)j];
        if (i == j) { sum += prob_.rho[supp[(size_t)i]]; }
        for (int k = 0; k < j; ++k) {
          sum -= L[(size_t)i * (size_t)m + (size_t)k] * L[(size_t)j * (size_t)m + (size_t)k];
        }
        if (i == j) {
          if (!(sum > 1e-14)) { return false; }
          L[(size_t)i * (size_t)m + (size_t)i] = std::sqrt(sum);
        } else {
          L[(size_t)i * (size_t)m + (size_t)j] = sum / L[(size_t)j * (size_t)m + (size_t)j];
        }
      }
    }
    std::vector<f64> y(m, 0.0);
    for (int i = 0; i < m; ++i) {
      f64 s = xty_[supp[(size_t)i]];
      for (int k = 0; k < i; ++k) { s -= L[(size_t)i * (size_t)m + (size_t)k] * y[(size_t)k]; }
      y[(size_t)i] = s / L[(size_t)i * (size_t)m + (size_t)i];
    }
    std::vector<f64> x(m, 0.0);
    for (int i = m - 1; i >= 0; --i) {
      f64 s = y[(size_t)i];
      for (int k = i + 1; k < m; ++k) { s -= L[(size_t)k * (size_t)m + (size_t)i] * x[(size_t)k]; }
      x[(size_t)i] = s / L[(size_t)i * (size_t)m + (size_t)i];
      if (!iv_is_finite(x[(size_t)i])) { return false; }
    }
    for (int i = 0; i < m; ++i) { beta_cand[supp[(size_t)i]] = x[(size_t)i]; }
    return true;
  }

  void polish_support(const std::vector<u32> &supp, std::vector<f64> &beta_cand) {
    if (supp.empty()) { return; }
    size_t m = supp.size();
    std::vector<f64> G_ss;
    bool have_g = false;
    if (gram_cap_ > 0u && m <= (size_t)gram_cap_) {
      G_ss.resize(m * m);
      have_g = ensure_ws_gram(supp, G_ss.data());
    }
    if (have_g && is_pure_l0l2_ && m <= 64) {
      if (cholesky_solve_support(supp, G_ss.data(), beta_cand)) {
        try_update_incumbent(beta_cand.data());
        return;
      }
    }
    if (have_g) {
      std::vector<f64> grad(m, 0.0);
      for (size_t k = 0; k < m; ++k) {
        f64 g = xty_[supp[k]];
        const f64 *grow = G_ss.data() + k * m;
        for (size_t l = 0; l < m; ++l) {
          f64 bl = beta_cand[supp[l]];
          if (bl != 0.0) { g -= grow[l] * bl; }
        }
        grad[k] = g;
      }
      for (int it = 0; it < 50; ++it) {
        f64 max_diff = 0.0;
        for (size_t k = 0; k < m; ++k) {
          u32 j = supp[k];
          f64 old_b = beta_cand[j];
          f64 g = grad[k] + col_norm2_[j] * old_b;
          f64 new_b = prox_1d(j, L0B_STAT_ONE, g);
          f64 diff = new_b - old_b;
          if (diff != 0.0) {
            beta_cand[j] = new_b;
            const f64 *grow = G_ss.data() + k * m;
            for (size_t l = 0; l < m; ++l) { grad[l] -= diff * grow[l]; }
            f64 ad = std::fabs(diff);
            if (ad > max_diff) { max_diff = ad; }
          }
        }
        if (max_diff < 1e-12) { break; }
      }
    } else {
      std::vector<f64> r(prob_.y, prob_.y + n_);
      for (u32 j : supp) {
        f64 bj = beta_cand[j];
        if (bj != 0.0) {
          const f64 *xj = prob_.X + (u64)j * n_;
          for (u64 i = 0ULL; i < n_; ++i) { r[i] -= xj[i] * bj; }
        }
      }
      for (int it = 0; it < 30; ++it) {
        f64 max_diff = 0.0;
        for (u32 j : supp) {
          const f64 *xj = prob_.X + (u64)j * n_;
          f64 old_b = beta_cand[j];
          f64 g = fast_dot(xj, r.data(), n_) + col_norm2_[j] * old_b;
          f64 new_b = prox_1d(j, L0B_STAT_ONE, g);
          f64 diff = new_b - old_b;
          if (diff != 0.0) {
            beta_cand[j] = new_b;
            for (u64 i = 0ULL; i < n_; ++i) { r[i] -= diff * xj[i]; }
            f64 ad = std::fabs(diff);
            if (ad > max_diff) { max_diff = ad; }
          }
        }
        if (max_diff < 1e-11) { break; }
      }
    }
    try_update_incumbent(beta_cand.data());
  }

  void l0_cd_polish(std::vector<f64> &beta_cand, const std::vector<u32> &order,
                    int sweeps, f64 l0_scale) {
    std::vector<f64> r(prob_.y, prob_.y + n_);
    for (u64 j = 0ULL; j < p_; ++j) {
      f64 bj = beta_cand[j];
      if (bj != 0.0) {
        const f64 *xj = prob_.X + j * n_;
        for (u64 i = 0ULL; i < n_; ++i) { r[i] -= xj[i] * bj; }
      }
    }
    for (int sw = 0; sw < sweeps; ++sw) {
      f64 max_diff = 0.0;
      for (u32 j : order) {
        const f64 *xj = prob_.X + (u64)j * n_;
        f64 old_b = beta_cand[j];
        f64 g = fast_dot(xj, r.data(), n_) + col_norm2_[j] * old_b;
        f64 new_b = l0_hard_1d_scaled(j, g, l0_scale);
        f64 diff = new_b - old_b;
        if (diff != 0.0) {
          beta_cand[j] = new_b;
          for (u64 i = 0ULL; i < n_; ++i) { r[i] -= diff * xj[i]; }
          f64 ad = std::fabs(diff);
          if (ad > max_diff) { max_diff = ad; }
        }
      }
      if (max_diff < 1e-11) { break; }
    }
  }

  void run_1swap_polish(std::vector<f64> &beta_cand) {
    if (!cfg_.enable_gram || gram_cap_ == 0u || p_ > 2048ULL) { return; }
    std::vector<f64> xtr(p_, 0.0);
    for (int round = 0; round < 10; ++round) {
      std::vector<u32> act;
      act.reserve(32);
      for (u64 j = 0ULL; j < p_; ++j) {
        if (beta_cand[j] != 0.0) { act.push_back((u32)j); }
      }
      if (act.empty() || act.size() > 64 || act.size() > (size_t)gram_cap_) { break; }

      polish_support(act, beta_cand);
      std::memcpy(xtr.data(), xty_.data(), p_ * sizeof(f64));
      bool gram_ok = true;
      for (u32 k : act) {
        const f64 *gk = ensure_gram_col(k);
        if (!gk) { gram_ok = false; break; }
        f64 bk = beta_cand[k];
        if (bk != 0.0) {
          for (u64 j = 0ULL; j < p_; ++j) { xtr[j] -= bk * gk[j]; }
        }
      }
      if (!gram_ok) { break; }

      bool improved = false;
      for (size_t ai = 0; ai < act.size(); ++ai) {
        u32 i = act[ai];
        f64 bi = beta_cand[i];
        if (bi == 0.0) { continue; }
        const f64 *gi = gram_cols_[i].data();
        f64 delta_drop = bi * xtr[i] + 0.5 * col_norm2_[i] * bi * bi - l0_coord_pen(i, bi);

        int best_k = -1;
        f64 best_bk = 0.0;
        f64 best_delta = -1e-10;
        for (u64 k = 0ULL; k < p_; ++k) {
          if (beta_cand[k] != 0.0 || k == (u64)i) { continue; }
          f64 ck = xtr[k] + bi * gi[k];
          f64 bk = l0_hard_1d_scaled(k, ck, 1.0);
          if (bk == 0.0) { continue; }
          f64 delta_add = -ck * bk + 0.5 * col_norm2_[k] * bk * bk + l0_coord_pen(k, bk);
          f64 total_delta = delta_drop + delta_add;
          if (total_delta < best_delta) {
            best_delta = total_delta;
            best_k = (int)k;
            best_bk = bk;
          }
        }
        if (best_k >= 0) {
          beta_cand[i] = 0.0;
          beta_cand[(u64)best_k] = best_bk;
          std::vector<u32> new_act;
          new_act.reserve(act.size());
          for (u64 j = 0ULL; j < p_; ++j) {
            if (beta_cand[j] != 0.0) { new_act.push_back((u32)j); }
          }
          polish_support(new_act, beta_cand);
          improved = true;
          break;
        }
      }
      if (!improved) { break; }
    }
    try_update_incumbent(beta_cand.data());
  }

  void init_incumbent() {
    best_P_hi_ = iv_pinf();
    beta_best_.assign(p_, 0.0);
    try_update_incumbent(beta_best_.data());

    std::vector<std::pair<f64, u32>> ranked;
    ranked.reserve(p_);
    for (u64 j = 0ULL; j < p_; ++j) {
      f64 sc = fast_psi(j, xty_[j]) - lam0_[j];
      ranked.push_back({sc, (u32)j});
    }
    std::sort(ranked.begin(), ranked.end(),
              [](const std::pair<f64, u32> &a, const std::pair<f64, u32> &b) {
                return a.first > b.first;
              });
    u64 top_k = std::min<u64>(p_, 128ULL);
    std::vector<u32> top_order;
    top_order.reserve(top_k);
    for (u64 k = 0ULL; k < top_k; ++k) { top_order.push_back(ranked[k].second); }

    if (cfg_.enable_1swap && cfg_.enable_gram && p_ <= 2048ULL) {
      std::vector<f64> cand(p_, 0.0);
      std::vector<f64> xtr = xty_;
      const f64 scales[4] = {2.5, 1.7, 1.25, 1.0};
      for (int si = 0; si < 4; ++si) {
        f64 sc = scales[si];
        for (int outer = 0; outer < 6; ++outer) {
          bool changed = false;
          for (u64 j = 0ULL; j < p_; ++j) {
            f64 g = xtr[j] + col_norm2_[j] * cand[j];
            f64 nb = l0_hard_1d_scaled(j, g, sc);
            if (nb != cand[j]) {
              f64 diff = nb - cand[j];
              cand[j] = nb;
              const f64 *gj = ensure_gram_col((u32)j);
              if (gj) {
                for (u64 k = 0ULL; k < p_; ++k) { xtr[k] -= diff * gj[k]; }
              } else {
                break;
              }
              changed = true;
            }
          }
          std::vector<u32> act;
          for (u64 j = 0ULL; j < p_; ++j) {
            if (cand[j] != 0.0) { act.push_back((u32)j); }
          }
          for (int sw = 0; sw < 15 && !act.empty(); ++sw) {
            f64 md = 0.0;
            for (u32 j : act) {
              f64 ob = cand[j];
              f64 g = xtr[j] + col_norm2_[j] * ob;
              f64 nb = l0_hard_1d_scaled(j, g, sc);
              f64 diff = nb - ob;
              if (diff != 0.0) {
                cand[j] = nb;
                const f64 *gj = ensure_gram_col(j);
                if (gj) {
                  for (u64 k = 0ULL; k < p_; ++k) { xtr[k] -= diff * gj[k]; }
                }
                f64 ad = std::fabs(diff);
                if (ad > md) { md = ad; }
              }
            }
            if (md < 1e-11) { break; }
          }
          if (!changed) { break; }
        }
        std::memcpy(xtr.data(), xty_.data(), p_ * sizeof(f64));
        for (u64 j = 0ULL; j < p_; ++j) {
          if (cand[j] != 0.0) {
            const f64 *gj = ensure_gram_col((u32)j);
            if (gj) {
              f64 bj = cand[j];
              for (u64 k = 0ULL; k < p_; ++k) { xtr[k] -= bj * gj[k]; }
            }
          }
        }
      }
      try_update_incumbent(cand.data());
      run_1swap_polish(cand);

      std::vector<f64> cand2(p_, 0.0);
      l0_cd_polish(cand2, top_order, 15, 1.0);
      try_update_incumbent(cand2.data());
      run_1swap_polish(cand2);
    } else {
      std::vector<f64> cand(p_, 0.0);
      l0_cd_polish(cand, top_order, 15, 1.0);
      try_update_incumbent(cand.data());
      if (p_ <= 256ULL) {
        std::vector<u32> rev_order(top_order.rbegin(), top_order.rend());
        std::vector<f64> cand2(p_, 0.0);
        l0_cd_polish(cand2, rev_order, 15, 1.0);
        try_update_incumbent(cand2.data());
      }
    }
  }

  f64 compute_dual_scale(const std::vector<u8> &status, const f64 *xtr) const {
    if (!has_unbounded_l1_) { return 1.0; }
    f64 alpha = 1.0;
    for (u64 j = 0ULL; j < p_; ++j) {
      if (status[j] == L0B_STAT_ZERO || prob_.rho[j] > 0.0) { continue; }
      f64 s = xtr[j];
      if (!iv_is_finite(prob_.hi[j]) && s > prob_.lam_pos[j]) {
        f64 a = prob_.lam_pos[j] / s;
        if (a < alpha) { alpha = a; }
      }
      if (!iv_is_finite(prob_.lo[j]) && -s > prob_.lam_neg[j]) {
        f64 a = prob_.lam_neg[j] / (-s);
        if (a < alpha) { alpha = a; }
      }
    }
    if (alpha < 1.0) { alpha *= (1.0 - 1e-12); }
    if (alpha < 0.0) { alpha = 0.0; }
    return alpha;
  }

  f64 fast_node_dual(const std::vector<u8> &status, f64 ytr, f64 r2,
                     const f64 *xtr, f64 *alpha_out) const {
    f64 alpha = compute_dual_scale(status, xtr);
    if (alpha_out) { *alpha_out = alpha; }
    f64 D = alpha * ytr - 0.5 * alpha * alpha * r2;
    for (u64 j = 0ULL; j < p_; ++j) {
      u8 st = status[j];
      if (st == L0B_STAT_ZERO) { continue; }
      f64 psi = fast_psi(j, alpha * xtr[j]);
      if (!iv_is_finite(psi)) { return iv_ninf(); }
      f64 diff = psi - lam0_[j];
      if (st == L0B_STAT_ONE) {
        D -= diff;
      } else if (diff > 0.0) {
        D -= diff;
      }
    }
    return D;
  }

  f64 gram_ws_primal(const std::vector<u8> &status, const std::vector<u32> &ws,
                     const f64 *G_ws, const f64 *bw) const {
    size_t m = ws.size();
    f64 quad = 0.0, lin = 0.0, pen = 0.0;
    for (size_t k = 0; k < m; ++k) {
      f64 bk = bw[k];
      u32 j = ws[k];
      pen += rel_pen_1d(j, status[j], bk);
      if (bk != 0.0) {
        lin += bk * xty_[j];
        const f64 *gk = G_ws + k * m;
        f64 gb = 0.0;
        for (size_t l = 0; l < m; ++l) { gb += gk[l] * bw[l]; }
        quad += bk * gb;
      }
    }
    return 0.5 * y_norm2_ - lin + 0.5 * quad + pen;
  }

  struct WsParam {
    f64 cj, rj, lp, ln, lj, hj, sp, sn, tp, tn;
    u8 st;
  };
  std::vector<WsParam> ws_params_;
  std::vector<u8> ws_skip_;

  static inline f64 prox_1d_param(const WsParam &wp, f64 g) {
    if (wp.st == L0B_STAT_ZERO) { return 0.0; }
    if (wp.st == L0B_STAT_ONE) {
      f64 denom = wp.cj + wp.rj;
      if (!(denom > 0.0)) { return iv_clamp(0.0, wp.lj, wp.hj); }
      if (g > wp.lp && wp.hj > 0.0) {
        f64 x = (g - wp.lp) / denom;
        return (x > wp.hj) ? wp.hj : x;
      }
      if (g < -wp.ln && wp.lj < 0.0) {
        f64 x = (g + wp.ln) / denom;
        return (x < wp.lj) ? wp.lj : x;
      }
      return iv_clamp(0.0, wp.lj, wp.hj);
    }
    if (!(wp.cj + wp.rj > 0.0)) { return iv_clamp(0.0, wp.lj, wp.hj); }
    if (wp.rj == 0.0 && wp.lp == 0.0 && wp.ln == 0.0) {
      /* Fast symmetric Big-M / L1 envelope path. */
      if (!(wp.cj > 0.0)) { return iv_clamp(0.0, wp.lj, wp.hj); }
      if (g > wp.sp) {
        f64 x = (g - wp.sp) / wp.cj;
        return (x > wp.hj) ? wp.hj : x;
      }
      if (g < -wp.sn) {
        f64 x = (g + wp.sn) / wp.cj;
        return (x < wp.lj) ? wp.lj : x;
      }
      return 0.0;
    }
    if (g > wp.sp && wp.hj > 0.0) {
      if (wp.cj > 0.0 && (g - wp.sp) <= wp.cj * wp.tp) {
        f64 x = (g - wp.sp) / wp.cj;
        return (x > wp.hj) ? wp.hj : x;
      }
      if (wp.tp < wp.hj && (wp.cj + wp.rj) > 0.0) {
        f64 x = (g - wp.lp) / (wp.cj + wp.rj);
        if (x < wp.tp) { x = wp.tp; }
        return (x > wp.hj) ? wp.hj : x;
      }
      return iv_is_finite(wp.hj) ? wp.hj : 0.0;
    }
    if (g < -wp.sn && wp.lj < 0.0) {
      f64 gt = -g, neg_b = -wp.lj;
      if (wp.cj > 0.0 && (gt - wp.sn) <= wp.cj * wp.tn) {
        f64 u = (gt - wp.sn) / wp.cj;
        return -((u > neg_b) ? neg_b : u);
      }
      if (wp.tn < neg_b && (wp.cj + wp.rj) > 0.0) {
        f64 u = (gt - wp.ln) / (wp.cj + wp.rj);
        if (u < wp.tn) { u = wp.tn; }
        return -((u > neg_b) ? neg_b : u);
      }
      return iv_is_finite(wp.lj) ? wp.lj : 0.0;
    }
    return 0.0;
  }

  void solve_ws_gram(const std::vector<u8> &status, const std::vector<u32> &ws,
                     const f64 * __restrict__ G_ws, std::vector<f64> &beta,
                     f64 ws_tol, u32 max_sweeps, bool allow_aa) {
    size_t m = ws.size();
    if (m == 0) { return; }

    ws_bw_.resize(m);
    ws_grad_.resize(m);
    ws_params_.resize(m);
    ws_skip_.assign(m, 0u);
    for (size_t k = 0; k < m; ++k) {
      u32 j = ws[k];
      ws_bw_[k] = beta[j];
      u8 st = (lam0_[j] == 0.0 && status[j] == L0B_STAT_FREE) ? L0B_STAT_ONE : status[j];
      ws_params_[k] = {col_norm2_[j], prob_.rho[j], prob_.lam_pos[j], prob_.lam_neg[j],
                       prob_.lo[j], prob_.hi[j], slope_pos_[j], slope_neg_[j],
                       tau_pos_[j], tau_neg_[j], st};
    }
    f64 * __restrict__ bw = ws_bw_.data();
    f64 * __restrict__ grad = ws_grad_.data();
    const WsParam * __restrict__ wp = ws_params_.data();
    for (size_t k = 0; k < m; ++k) {
      f64 g = xty_[ws[k]];
      const f64 * __restrict__ gk = G_ws + k * m;
      for (size_t l = 0; l < m; ++l) {
        g -= gk[l] * bw[l];
      }
      grad[k] = g;
    }

    u32 aa_m = (allow_aa && cfg_.enable_anderson && m >= 48 && max_sweeps >= 40u)
                   ? std::min<u32>(cfg_.anderson_m, 5u) : 0u;
    if (aa_m > 0u) {
      ws_hist_g_.resize((size_t)aa_m * m);
      ws_hist_f_.resize((size_t)aa_m * m);
      ws_cand_bw_.resize(m);
      ws_prev_bw_.resize(m);
    }
    u32 hist_len = 0u, hist_pos = 0u;
    u32 shrunk_sweeps = 0u;

    for (u32 sw = 0u; sw < max_sweeps; ++sw) {
      cd_sweeps_total_ += 1ULL;
      if (aa_m > 0u) { std::memcpy(ws_prev_bw_.data(), bw, m * sizeof(f64)); }
      f64 max_diff = 0.0;
      bool full_check = (sw < 1u || shrunk_sweeps >= 8u);
      if (full_check) { shrunk_sweeps = 0u; } else { shrunk_sweeps += 1u; }

      for (size_t k = 0; k < m; ++k) {
        if (!full_check && ws_skip_[k] >= 1u) { continue; }
        f64 old_b = bw[k];
        f64 g = grad[k] + wp[k].cj * old_b;
        f64 new_b = prox_1d_param(wp[k], g);
        f64 diff = new_b - old_b;
        if (diff != 0.0) {
          ws_skip_[k] = 0u;
          bw[k] = new_b;
          const f64 * __restrict__ gk = G_ws + k * m;
          for (size_t l = 0; l < m; ++l) { grad[l] -= diff * gk[l]; }
          f64 ad = std::fabs(diff);
          if (ad > max_diff) { max_diff = ad; }
        } else if (old_b == 0.0) {
          ws_skip_[k] = 1u;
        }
      }
      if (max_diff <= ws_tol) {
        if (full_check) { break; }
        f64 full_md = 0.0;
        for (size_t k = 0; k < m; ++k) {
          if (ws_skip_[k] < 1u) { continue; }
          f64 old_b = bw[k];
          f64 g = grad[k] + wp[k].cj * old_b;
          f64 new_b = prox_1d_param(wp[k], g);
          f64 diff = new_b - old_b;
          if (diff != 0.0) {
            ws_skip_[k] = 0u;
            bw[k] = new_b;
            const f64 * __restrict__ gk = G_ws + k * m;
            for (size_t l = 0; l < m; ++l) { grad[l] -= diff * gk[l]; }
            f64 ad = std::fabs(diff);
            if (ad > full_md) { full_md = ad; }
          }
        }
        if (full_md <= ws_tol) { break; }
        shrunk_sweeps = 0u;
      }

      if (aa_m > 0u) {
        f64 *hg = ws_hist_g_.data() + (size_t)hist_pos * m;
        f64 *hf = ws_hist_f_.data() + (size_t)hist_pos * m;
        for (size_t k = 0; k < m; ++k) {
          hg[k] = bw[k];
          hf[k] = bw[k] - ws_prev_bw_[k];
        }
        hist_pos = (hist_pos + 1u) % aa_m;
        if (hist_len < aa_m) { hist_len += 1u; }

        if (hist_len >= 2u && ((sw + 1u) % aa_m == 0u)) {
          int hm = (int)hist_len;
          f64 A[36], rhs[6], sol[6], tr = 0.0;
          for (int i = 0; i < hm; ++i) {
            const f64 *fi = ws_hist_f_.data() + (size_t)i * m;
            for (int j = i; j < hm; ++j) {
              const f64 *fj = ws_hist_f_.data() + (size_t)j * m;
              f64 d = fast_dot(fi, fj, (u64)m);
              A[i * (hm + 1) + j] = d;
              A[j * (hm + 1) + i] = d;
            }
            tr += A[i * (hm + 1) + i];
          }
          f64 reg = 1e-10 * tr + 1e-14;
          for (int i = 0; i < hm; ++i) {
            A[i * (hm + 1) + i] += reg;
            A[i * (hm + 1) + hm] = 1.0;
            A[hm * (hm + 1) + i] = 1.0;
            rhs[i] = 0.0;
          }
          A[hm * (hm + 1) + hm] = 0.0;
          rhs[hm] = 1.0;

          if (solve_small_sys(hm + 1, A, rhs, sol)) {
            for (size_t k = 0; k < m; ++k) {
              f64 v = 0.0;
              for (int i = 0; i < hm; ++i) { v += sol[i] * ws_hist_g_[(size_t)i * m + k]; }
              u32 j = ws[k];
              if (v < prob_.lo[j]) { v = prob_.lo[j]; }
              if (v > prob_.hi[j]) { v = prob_.hi[j]; }
              ws_cand_bw_[k] = v;
            }
            f64 p_cur = gram_ws_primal(status, ws, G_ws, bw);
            f64 p_aa = gram_ws_primal(status, ws, G_ws, ws_cand_bw_.data());
            if (iv_is_finite(p_aa) && p_aa < p_cur) {
              for (size_t k = 0; k < m; ++k) { bw[k] = ws_cand_bw_[k]; ws_skip_[k] = 0u; }
              for (size_t k = 0; k < m; ++k) {
                f64 g = xty_[ws[k]];
                const f64 * __restrict__ gk = G_ws + k * m;
                for (size_t l = 0; l < m; ++l) { g -= gk[l] * bw[l]; }
                grad[k] = g;
              }
            }
          }
        }
      }
    }
    for (size_t k = 0; k < m; ++k) { beta[ws[k]] = bw[k]; }
  }

  void solve_ws_residual(const std::vector<u8> &status, const std::vector<u32> &ws,
                         std::vector<f64> &beta, std::vector<f64> &r,
                         f64 ws_tol, u32 max_sweeps) {
    for (u32 sw = 0u; sw < max_sweeps; ++sw) {
      cd_sweeps_total_ += 1ULL;
      f64 max_diff = 0.0;
      for (u32 j : ws) {
        const f64 *xj = prob_.X + (u64)j * n_;
        f64 old_b = beta[j];
        f64 g = fast_dot(xj, r.data(), n_) + col_norm2_[j] * old_b;
        f64 new_b = prox_1d(j, status[j], g);
        f64 diff = new_b - old_b;
        if (diff != 0.0) {
          beta[j] = new_b;
          for (u64 i = 0ULL; i < n_; ++i) { r[i] -= diff * xj[i]; }
          f64 ad = std::fabs(diff);
          if (ad > max_diff) { max_diff = ad; }
        }
      }
      if (max_diff <= ws_tol) { break; }
    }
  }

  void build_residual(const std::vector<u32> &ws, const std::vector<f64> &beta,
                      std::vector<f64> &r) const {
    std::memcpy(r.data(), prob_.y, n_ * sizeof(f64));
    for (u32 j : ws) {
      f64 bj = beta[j];
      if (bj != 0.0) {
        const f64 *xj = prob_.X + (u64)j * n_;
        for (u64 i = 0ULL; i < n_; ++i) { r[i] -= bj * xj[i]; }
      }
    }
  }

  void build_residual_pairs(const std::vector<std::pair<u32, f64>> &warm,
                            std::vector<f64> &r) const {
    std::memcpy(r.data(), prob_.y, n_ * sizeof(f64));
    for (const auto &kv : warm) {
      f64 bj = kv.second;
      if (bj != 0.0) {
        const f64 *xj = prob_.X + (u64)kv.first * n_;
        for (u64 i = 0ULL; i < n_; ++i) { r[i] -= bj * xj[i]; }
      }
    }
  }

  bool compute_xtr_gram(const std::vector<u8> &status, const std::vector<u8> &sphere_zero,
                        const std::vector<u32> &ws, const std::vector<f64> &beta,
                        f64 * __restrict__ xtr, f64 *ytr_out, f64 *r2_out) {
    if (gram_cap_ == 0u) { return false; }
    ev_nz_.clear();
    ev_nz_cols_.clear();
    for (u32 j : ws) {
      if (beta[j] != 0.0) {
        const f64 *gj = ensure_gram_col(j);
        if (!gj) { return false; }
        ev_nz_.push_back(j);
        ev_nz_cols_.push_back(gj);
      }
    }
    std::memcpy(xtr, xty_.data(), p_ * sizeof(f64));
    size_t idx = 0, nnz = ev_nz_.size();
    while (idx + 4 <= nnz) {
      f64 b0 = beta[ev_nz_[idx]], b1 = beta[ev_nz_[idx + 1]];
      f64 b2 = beta[ev_nz_[idx + 2]], b3 = beta[ev_nz_[idx + 3]];
      const f64 * __restrict__ g0 = ev_nz_cols_[idx];
      const f64 * __restrict__ g1 = ev_nz_cols_[idx + 1];
      const f64 * __restrict__ g2 = ev_nz_cols_[idx + 2];
      const f64 * __restrict__ g3 = ev_nz_cols_[idx + 3];
      for (u64 j = 0ULL; j < p_; ++j) {
        xtr[j] -= b0 * g0[j] + b1 * g1[j] + b2 * g2[j] + b3 * g3[j];
      }
      idx += 4;
    }
    while (idx < nnz) {
      f64 bk = beta[ev_nz_[idx]];
      const f64 * __restrict__ gk = ev_nz_cols_[idx];
      for (u64 j = 0ULL; j < p_; ++j) { xtr[j] -= bk * gk[j]; }
      idx += 1;
    }
    f64 b_xty = 0.0, b_Gb = 0.0;
    for (u32 j : ev_nz_) {
      b_xty += beta[j] * xty_[j];
      b_Gb += beta[j] * (xty_[j] - xtr[j]);
    }
    for (u64 j = 0ULL; j < p_; ++j) {
      if (status[j] == L0B_STAT_ZERO || sphere_zero[j] != 0u) { xtr[j] = 0.0; }
    }
    *ytr_out = y_norm2_ - b_xty;
    f64 r2 = y_norm2_ - 2.0 * b_xty + b_Gb;
    *r2_out = (r2 > 0.0) ? r2 : 0.0;
    return true;
  }

  /* Fast certified outward-rounded dual lower bound using precomputed ||X_j||_2. */
  bool fast_cert_dual_lower(const std::vector<u8> &status, const f64 *theta,
                            f64 *D_lo_out) const {
    for (u64 i = 0ULL; i < n_; ++i) {
      if (!iv_is_finite(theta[i])) { *D_lo_out = iv_ninf(); return false; }
    }
    f64 yt_lo = 0.0, yt_hi = 0.0, tt_lo = 0.0, tt_hi = 0.0;
    if (!iv_dot_f64(prob_.y, theta, n_, &yt_lo, &yt_hi) ||
        !iv_norm2_sq_f64(theta, n_, &tt_lo, &tt_hi)) {
      *D_lo_out = iv_ninf();
      return false;
    }
    f64 tau_hi = f64_sqrt_hi(tt_hi);
    f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
    if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(tau_hi)) {
      *D_lo_out = iv_ninf();
      return false;
    }
    f64 nf = (f64)n_;
    f64 nu_hi = f64_mul_hi(nf, iv_u());
    f64 denom_lo = f64_sub_lo(1.0, nu_hi);
    if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
      return l0_node_dual_lower(&prob_, lam0_.data(), status.data(), theta, D_lo_out);
    }
    f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
    f64 eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
    f64 coeff_tau_hi = f64_mul_hi(coeff_hi, tau_hi);
    if (!iv_is_finite(coeff_tau_hi) || !iv_is_finite(eta_n)) {
      return l0_node_dual_lower(&prob_, lam0_.data(), status.data(), theta, D_lo_out);
    }

    f64 conj_hi = 0.0;
    for (u64 j = 0ULL; j < p_; ++j) {
      u8 st = status[j];
      if (st == L0B_STAT_ZERO) { continue; }
      const f64 *xj = prob_.X + j * n_;
      f64 v_lo = 0.0, v_hi = 0.0;
      f64 psi_hi = iv_pinf();
      f64 err_hi = f64_add_hi(f64_mul_hi(col_norm_iv_hi_[j], coeff_tau_hi), eta_n);
      if (iv_is_finite(err_hi) &&
          iv_dot_norm_f64(xj, theta, n_, err_hi, &v_lo, &v_hi)) {
        if (st == L0B_STAT_FREE && v_hi <= prob_.lam_pos[j] && -v_lo <= prob_.lam_neg[j]) {
          continue;
        }
        psi_hi = bwen_coord_conj_hi_p(&prob_, j, v_lo, v_hi);
      }
      f64 diff_hi = iv_is_finite(psi_hi) ? f64_sub_hi(psi_hi, lam0_[j]) : iv_pinf();
      if (!iv_is_finite(diff_hi) || (st == L0B_STAT_ONE) || (diff_hi > 0.0)) {
        if (!iv_dot_f64(xj, theta, n_, &v_lo, &v_hi)) {
          *D_lo_out = iv_ninf();
          return false;
        }
        psi_hi = bwen_coord_conj_hi_p(&prob_, j, v_lo, v_hi);
        if (!iv_is_finite(psi_hi)) { *D_lo_out = iv_ninf(); return false; }
        diff_hi = f64_sub_hi(psi_hi, lam0_[j]);
      }
      if (!iv_is_finite(diff_hi)) { *D_lo_out = iv_ninf(); return false; }
      if (st == L0B_STAT_ONE) {
        conj_hi = f64_add_hi(conj_hi, diff_hi);
      } else if (diff_hi > 0.0) {
        conj_hi = f64_add_hi(conj_hi, diff_hi);
      }
      if (!iv_is_finite(conj_hi)) { *D_lo_out = iv_ninf(); return false; }
    }
    f64 D_lo = f64_sub_lo(dual_fit_lo, conj_hi);
    if (!iv_is_finite(D_lo)) { *D_lo_out = iv_ninf(); return false; }
    *D_lo_out = D_lo;
    return true;
  }

  /* Branching variable selection: El0ps score + balanced strong branching. */
  int pick_branch_var(std::vector<u8> &status, const std::vector<u32> &ws,
                      const std::vector<f64> &beta, const f64 *xtr,
                      const std::vector<u8> &sphere_zero) {
    struct Cand { f64 score; u32 j; };
    std::vector<Cand> cands;
    cands.reserve(ws.size());
    for (u32 j : ws) {
      if (status[j] != L0B_STAT_FREE || lam0_[j] == 0.0 || beta[j] == 0.0) { continue; }
      f64 ab = std::fabs(beta[j]);
      f64 tau = (beta[j] >= 0.0) ? tau_pos_[j] : tau_neg_[j];
      f64 zj = (iv_is_finite(tau) && tau > 0.0) ? std::min(1.0, ab / tau) : 1.0;
      f64 sc = ab * (1.0 + 2.0 * zj * (1.0 - zj));
      if (integrality_gap_1d(j, beta[j]) <= 1e-15) { sc *= 1e-6; }
      cands.push_back({sc, j});
    }
    if (cands.empty()) { return -1; }
    std::sort(cands.begin(), cands.end(),
              [](const Cand &a, const Cand &b) { return a.score > b.score; });

    if (!cfg_.enable_strong_branch || !cfg_.enable_gram || gram_cap_ == 0u ||
        cands.size() == 1 || ws.size() > 48) {
      return (int)cands[0].j;
    }

    std::vector<u32> ws_sb = ws;
    if (ws_sb.size() < 40) {
      std::vector<std::pair<f64, u32>> near_v;
      std::vector<u8> in_sb(p_, 0u);
      for (u32 j : ws_sb) { in_sb[j] = 1u; }
      for (u64 j = 0ULL; j < p_; ++j) {
        if (status[j] != L0B_STAT_FREE || in_sb[j] != 0u || sphere_zero[j] != 0u) { continue; }
        f64 s = std::fabs(xtr[j]);
        f64 sp = (xtr[j] >= 0.0) ? slope_pos_[j] : slope_neg_[j];
        if (iv_is_finite(sp) && sp > 0.0) { near_v.push_back({s / sp, (u32)j}); }
      }
      size_t add_n = std::min<size_t>(near_v.size(), std::min<size_t>(6, 40 - ws_sb.size()));
      if (add_n > 0) {
        std::partial_sort(near_v.begin(), near_v.begin() + (ptrdiff_t)add_n, near_v.end(),
                          [](const std::pair<f64, u32> &a, const std::pair<f64, u32> &b) {
                            return a.first > b.first;
                          });
        for (size_t k = 0; k < add_n; ++k) { ws_sb.push_back(near_v[k].second); }
      }
    }

    size_t m_sb = ws_sb.size();
    sb_g_buf_.resize(m_sb * m_sb);
    if (!ensure_ws_gram(ws_sb, sb_g_buf_.data())) { return (int)cands[0].j; }

    sb_bw_base_.resize(m_sb);
    sb_grad_base_.resize(m_sb);
    sb_bw_.resize(m_sb);
    sb_grad_.resize(m_sb);
    for (size_t k = 0; k < m_sb; ++k) { sb_bw_base_[k] = beta[ws_sb[k]]; }
    f64 P_base = gram_ws_primal(status, ws_sb, sb_g_buf_.data(), sb_bw_base_.data());

    for (size_t k = 0; k < m_sb; ++k) {
      f64 g = xty_[ws_sb[k]];
      const f64 *gk = sb_g_buf_.data() + k * m_sb;
      for (size_t l = 0; l < m_sb; ++l) {
        if (sb_bw_base_[l] != 0.0) { g -= gk[l] * sb_bw_base_[l]; }
      }
      sb_grad_base_[k] = g;
    }

    size_t n_sb = std::min<size_t>(cands.size(), (nodes_explored_ < 400ULL) ? 6 : 4);
    int best_j = (int)cands[0].j;
    f64 best_score = -1.0;

    for (size_t ci = 0; ci < n_sb; ++ci) {
      u32 j = cands[ci].j;
      size_t j_pos = 0;
      for (size_t k = 0; k < m_sb; ++k) {
        if (ws_sb[k] == j) { j_pos = k; break; }
      }

      f64 p_child[2] = {P_base, P_base};
      for (int side = 0; side < 2; ++side) {
        status[j] = (side == 0) ? L0B_STAT_ZERO : L0B_STAT_ONE;
        std::memcpy(sb_bw_.data(), sb_bw_base_.data(), m_sb * sizeof(f64));
        std::memcpy(sb_grad_.data(), sb_grad_base_.data(), m_sb * sizeof(f64));
        if (side == 0) {
          f64 diff = -sb_bw_[j_pos];
          sb_bw_[j_pos] = 0.0;
          const f64 *gj = sb_g_buf_.data() + j_pos * m_sb;
          for (size_t l = 0; l < m_sb; ++l) { sb_grad_[l] -= diff * gj[l]; }
        }
        for (int sw = 0; sw < 8; ++sw) {
          f64 md = 0.0;
          for (size_t k = 0; k < m_sb; ++k) {
            u32 ck = ws_sb[k];
            if (status[ck] == L0B_STAT_ZERO) { continue; }
            f64 ob = sb_bw_[k];
            f64 g = sb_grad_[k] + col_norm2_[ck] * ob;
            f64 nb = prox_1d(ck, status[ck], g);
            f64 diff = nb - ob;
            if (diff != 0.0) {
              sb_bw_[k] = nb;
              const f64 *gk = sb_g_buf_.data() + k * m_sb;
              for (size_t l = 0; l < m_sb; ++l) { sb_grad_[l] -= diff * gk[l]; }
              f64 ad = std::fabs(diff);
              if (ad > md) { md = ad; }
            }
          }
          if (md < 1e-8) { break; }
        }
        p_child[side] = gram_ws_primal(status, ws_sb, sb_g_buf_.data(), sb_bw_.data());
        status[j] = L0B_STAT_FREE;
      }

      f64 d0 = std::max(0.0, p_child[0] - P_base);
      f64 d1 = std::max(0.0, p_child[1] - P_base);
      /* Product + balance rule (Achterberg): favors large balanced dual gains. */
      f64 sc = std::sqrt(std::max(d0, 1e-12) * std::max(d1, 1e-12)) +
               0.15 * std::max(d0, d1);
      if (sc > best_score) {
        best_score = sc;
        best_j = (int)j;
      }
    }
    return best_j;
  }

  void eval_node(std::vector<u8> &status,
                 const std::vector<std::pair<u32, f64>> &warm,
                 NodeEval &ev) {
    nodes_explored_ += 1ULL;
    ev.pruned = false;
    ev.D_fast = iv_ninf();
    ev.D_lo = iv_ninf();
    ev.alpha_theta = 1.0;
    ev.branch_var = -1;
    ev.theta.clear();
    ev.theta_warm.clear();

    std::fill(ev_beta_.begin(), ev_beta_.end(), 0.0);
    std::fill(ev_in_ws_.begin(), ev_in_ws_.end(), 0u);
    std::fill(ev_sphere_.begin(), ev_sphere_.end(), 0u);
    ev_ws_.clear();
    std::vector<u32> &ws = ev_ws_;

    for (const auto &kv : warm) {
      u32 j = kv.first;
      if (status[j] != L0B_STAT_ZERO) {
        ev_beta_[j] = kv.second;
        if (ev_in_ws_[j] == 0u) {
          ev_in_ws_[j] = 1u;
          ws.push_back(j);
        }
      }
    }
    for (u64 j = 0ULL; j < p_; ++j) {
      if (status[j] == L0B_STAT_ONE && ev_in_ws_[j] == 0u) {
        ev_in_ws_[j] = 1u;
        ws.push_back((u32)j);
      }
    }
    if (ws.empty()) {
      f64 best_v = 0.0;
      u32 best_j = 0u;
      bool found = false;
      for (u64 j = 0ULL; j < p_; ++j) {
        if (status[j] == L0B_STAT_ZERO) { continue; }
        f64 v = fast_psi(j, xty_[j]) - lam0_[j];
        if (v > best_v) { best_v = v; best_j = (u32)j; found = true; }
      }
      if (found) { ev_in_ws_[best_j] = 1u; ws.push_back(best_j); }
    }

    ev_best_ws_.clear();
    std::vector<u32> &best_ws_theta = ev_best_ws_;
    bool have_best_theta = false;
    f64 last_r2 = 0.0;

    const u32 max_outer = 16u;
    for (u32 outer = 0u; outer < max_outer; ++outer) {
      bool use_gram = (cfg_.enable_gram && gram_cap_ > 0u && ws.size() <= (u64)gram_cap_);
      if (use_gram) {
        g_ws_buf_.resize(ws.size() * ws.size());
        use_gram = ensure_ws_gram(ws, g_ws_buf_.data());
      }

      u32 sweeps = cfg_.enable_early_cutoff
                       ? ((outer == 0u) ? 8u : ((outer == 1u) ? 15u : 40u))
                       : ((outer == 0u) ? 25u : 60u);
      f64 ws_tol = (outer == 0u) ? 1e-5 : ((outer == 1u) ? 1e-7 : 1e-10);
      if (outer >= 4u) { sweeps = std::min<u32>(cfg_.max_cd_sweeps, 120u); ws_tol = 1e-12; }

      if (use_gram) {
        solve_ws_gram(status, ws, g_ws_buf_.data(), ev_beta_, ws_tol, sweeps, true);
      } else {
        build_residual(ws, ev_beta_, ev_r_);
        solve_ws_residual(status, ws, ev_beta_, ev_r_, ws_tol, sweeps);
      }

      f64 ytr = 0.0, r2 = 0.0;
      bool r_built = false;
      if (!compute_xtr_gram(status, ev_sphere_, ws, ev_beta_, ev_xtr_.data(), &ytr, &r2)) {
        build_residual(ws, ev_beta_, ev_r_);
        r_built = true;
        ytr = fast_dot(prob_.y, ev_r_.data(), n_);
        r2 = fast_dot(ev_r_.data(), ev_r_.data(), n_);
        const f64 * __restrict__ rptr = ev_r_.data();
        u64 j = 0ULL;
        while (j + 4ULL <= p_) {
          if (status[j] != L0B_STAT_ZERO && ev_sphere_[j] == 0u &&
              status[j + 1ULL] != L0B_STAT_ZERO && ev_sphere_[j + 1ULL] == 0u &&
              status[j + 2ULL] != L0B_STAT_ZERO && ev_sphere_[j + 2ULL] == 0u &&
              status[j + 3ULL] != L0B_STAT_ZERO && ev_sphere_[j + 3ULL] == 0u) {
            fast_dot4(prob_.X + j * n_, prob_.X + (j + 1ULL) * n_,
                      prob_.X + (j + 2ULL) * n_, prob_.X + (j + 3ULL) * n_, rptr, n_,
                      &ev_xtr_[j], &ev_xtr_[j + 1ULL], &ev_xtr_[j + 2ULL], &ev_xtr_[j + 3ULL]);
            j += 4ULL;
            continue;
          }
          for (u64 t = 0ULL; t < 4ULL; ++t, ++j) {
            ev_xtr_[j] = (status[j] == L0B_STAT_ZERO || ev_sphere_[j] != 0u)
                             ? 0.0 : fast_dot(prob_.X + j * n_, rptr, n_);
          }
        }
        while (j < p_) {
          ev_xtr_[j] = (status[j] == L0B_STAT_ZERO || ev_sphere_[j] != 0u)
                           ? 0.0 : fast_dot(prob_.X + j * n_, rptr, n_);
          j += 1ULL;
        }
      }
      last_r2 = r2;

      f64 alpha = compute_dual_scale(status, ev_xtr_.data());
      f64 D_fast = alpha * ytr - 0.5 * alpha * alpha * r2;
      f64 P_rel = 0.5 * r2;
      for (u32 j : ws) {
        if (status[j] == L0B_STAT_ONE || ev_beta_[j] != 0.0) {
          P_rel += rel_pen_1d(j, status[j], ev_beta_[j]);
        }
      }
      /* Fused dual + violator scan over 0..p-1. */
      ev_viols_.clear();
      std::vector<std::pair<f64, u32>> &viols = ev_viols_;
      for (u64 j = 0ULL; j < p_; ++j) {
        u8 st = status[j];
        if (st == L0B_STAT_ZERO) { continue; }
        f64 s = ev_xtr_[j];
        if (ev_sphere_[j] == 0u) {
          f64 psi = fast_psi(j, alpha * s);
          if (!iv_is_finite(psi)) { D_fast = iv_ninf(); break; }
          f64 diff = psi - lam0_[j];
          if (st == L0B_STAT_ONE) {
            D_fast -= diff;
          } else if (diff > 0.0) {
            D_fast -= diff;
          }
        }
        if (st == L0B_STAT_FREE && ev_in_ws_[j] == 0u && ev_sphere_[j] == 0u) {
          f64 v = 0.0;
          if (s > slope_pos_[j]) { v = s - slope_pos_[j]; }
          else if (-s > slope_neg_[j]) { v = -s - slope_neg_[j]; }
          if (v > 1e-9) { viols.push_back({v, (u32)j}); }
        }
      }

      f64 cutoff_thresh = best_P_hi_ - cfg_.tol;
      if (D_fast >= cutoff_thresh - 1e-11 * (1.0 + std::fabs(best_P_hi_))) {
        if (!r_built) { build_residual(ws, ev_beta_, ev_r_); r_built = true; }
        ev.theta.resize(n_);
        for (u64 i = 0ULL; i < n_; ++i) { ev.theta[i] = alpha * ev_r_[i]; }
        f64 D_lo = iv_ninf();
        if (fast_cert_dual_lower(status, ev.theta.data(), &D_lo)) {
          if (D_lo > ev.D_lo) { ev.D_lo = D_lo; }
          f64 gap_hi = f64_sub_hi(best_P_hi_, D_lo);
          if (iv_is_finite(gap_hi) && gap_hi <= cfg_.tol) {
            if (outer == 0u && cfg_.enable_early_cutoff) { early_cutoffs_ += 1ULL; }
            ev.D_fast = D_fast;
            ev.pruned = true;
            return;
          }
        }
      }

      if (D_fast > ev.D_fast) {
        ev.D_fast = D_fast;
        ev.alpha_theta = alpha;
        best_ws_theta = ws;
        for (u32 j : ws) { ev_best_beta_[j] = ev_beta_[j]; }
        have_best_theta = true;
      }

      f64 rel_gap = P_rel - D_fast;
      if (rel_gap > 0.0 && alpha == 1.0 && p_ <= 2048ULL) {
        f64 R_rel = std::sqrt(2.0 * rel_gap);
        for (u64 j = 0ULL; j < p_; ++j) {
          if (status[j] != L0B_STAT_FREE || ev_in_ws_[j] != 0u || ev_sphere_[j] != 0u) {
            continue;
          }
          f64 rad_j = col_norm_hi_[j] * R_rel;
          f64 p_max = std::max(fast_psi(j, ev_xtr_[j] + rad_j),
                               fast_psi(j, ev_xtr_[j] - rad_j));
          if (p_max < lam0_[j] * (1.0 - 1e-12)) { ev_sphere_[j] = 1u; }
        }
      }

      /* Prune clearly-inactive zero coordinates from ws to keep G_ws small. */
      if (outer >= 1u && ws.size() > 16) {
        size_t wkeep = 0;
        for (size_t k = 0; k < ws.size(); ++k) {
          u32 j = ws[k];
          if (ev_beta_[j] == 0.0 && status[j] == L0B_STAT_FREE) {
            f64 s = ev_xtr_[j];
            if (s < 0.85 * slope_pos_[j] && -s < 0.85 * slope_neg_[j]) {
              ev_in_ws_[j] = 0u;
              continue;
            }
          }
          ws[wkeep++] = j;
        }
        ws.resize(wkeep);
      }

      if (!viols.empty()) {
        size_t add_k = std::min<size_t>(viols.size(), 12);
        std::partial_sort(viols.begin(), viols.begin() + (ptrdiff_t)add_k, viols.end(),
                          [](const std::pair<f64, u32> &a, const std::pair<f64, u32> &b) {
                            return a.first > b.first;
                          });
        for (size_t k = 0; k < add_k; ++k) {
          u32 j = viols[k].second;
          ev_in_ws_[j] = 1u;
          ws.push_back(j);
        }
        continue;
      }

      f64 gap_to_ub = best_P_hi_ - P_rel;
      f64 base_tol = std::max(0.2 * cfg_.tol, 1e-11 * (1.0 + std::fabs(P_rel)));
      f64 target_rel_gap = (gap_to_ub > std::max(10.0 * cfg_.tol, 2e-3))
                               ? std::max(base_tol, std::min(0.01, 0.15 * gap_to_ub))
                               : base_tol;
      if (rel_gap <= target_rel_gap) { break; }
    }

    /* Fast RN-even L0 objective check before paying polish_support / interval check. */
    {
      f64 fast_l0 = 0.5 * last_r2;
      for (u32 j : ws) { fast_l0 += l0_coord_pen(j, ev_beta_[j]); }
      if (fast_l0 < best_P_hi_ + 0.05 || nodes_explored_ <= 4ULL) {
        std::vector<u32> supp;
        supp.reserve(ws.size());
        std::vector<f64> cand(p_, 0.0);
        for (u32 j : ws) {
          if (ev_beta_[j] != 0.0) { supp.push_back(j); cand[j] = ev_beta_[j]; }
        }
        try_update_incumbent(cand.data());
        if (!supp.empty()) { polish_support(supp, cand); }
      }
    }

    if (have_best_theta) {
      ev.theta_warm.reserve(best_ws_theta.size());
      for (u32 j : best_ws_theta) {
        if (ev_best_beta_[j] != 0.0) { ev.theta_warm.push_back({j, ev_best_beta_[j]}); }
      }
      if (ev.D_fast >= best_P_hi_ - cfg_.tol - 1e-9 * (1.0 + std::fabs(best_P_hi_))) {
        build_residual_pairs(ev.theta_warm, ev_r_);
        ev.theta.resize(n_);
        for (u64 i = 0ULL; i < n_; ++i) { ev.theta[i] = ev.alpha_theta * ev_r_[i]; }
        f64 D_lo = iv_ninf();
        if (fast_cert_dual_lower(status, ev.theta.data(), &D_lo)) {
          ev.D_lo = std::max(ev.D_lo, D_lo);
          f64 gap_hi = f64_sub_hi(best_P_hi_, D_lo);
          if (iv_is_finite(gap_hi) && gap_hi <= cfg_.tol) {
            ev.pruned = true;
            return;
          }
        }
      }
    }

    ev.branch_var = pick_branch_var(status, ws, ev_beta_, ev_xtr_.data(), ev_sphere_);
    if (ev.branch_var < 0) {
      bool use_gram = (cfg_.enable_gram && gram_cap_ > 0u && ws.size() <= (u64)gram_cap_);
      if (use_gram) {
        g_ws_buf_.resize(ws.size() * ws.size());
        use_gram = ensure_ws_gram(ws, g_ws_buf_.data());
      }
      if (use_gram) {
        solve_ws_gram(status, ws, g_ws_buf_.data(), ev_beta_, 1e-14, cfg_.max_cd_sweeps, true);
      } else {
        build_residual(ws, ev_beta_, ev_r_);
        solve_ws_residual(status, ws, ev_beta_, ev_r_, 1e-14, cfg_.max_cd_sweeps);
      }
      try_update_incumbent(ev_beta_.data());
      build_residual(ws, ev_beta_, ev_r_);
      for (u64 j = 0ULL; j < p_; ++j) {
        ev_xtr_[j] = (status[j] == L0B_STAT_ZERO)
                         ? 0.0 : fast_dot(prob_.X + j * n_, ev_r_.data(), n_);
      }
      f64 alpha = compute_dual_scale(status, ev_xtr_.data());
      ev.theta.resize(n_);
      for (u64 i = 0ULL; i < n_; ++i) { ev.theta[i] = alpha * ev_r_[i]; }
      f64 D_lo = iv_ninf();
      if (l0_node_dual_lower(&prob_, lam0_.data(), status.data(), ev.theta.data(), &D_lo)) {
        ev.D_lo = std::max(ev.D_lo, D_lo);
        f64 gap_hi = f64_sub_hi(best_P_hi_, D_lo);
        if (iv_is_finite(gap_hi) && gap_hi <= cfg_.tol) {
          ev.pruned = true;
          return;
        }
      }
      f64 best_sc = -1.0;
      for (u64 j = 0ULL; j < p_; ++j) {
        if (status[j] == L0B_STAT_FREE && lam0_[j] > 0.0) {
          f64 sc = std::fabs(ev_xtr_[j]);
          if (sc > best_sc) { best_sc = sc; ev.branch_var = (int)j; }
        }
      }
    }

    ev.warm.clear();
    ev.warm.reserve(ws.size());
    for (u32 j : ws) {
      if (ev_beta_[j] != 0.0) { ev.warm.push_back({j, ev_beta_[j]}); }
    }
  }

  int make_leaf(const f64 *theta) {
    if (tree_nodes_.size() >= L0B1_MAX_NODES) {
      hit_limit_ = true;
      return -1;
    }
    u32 leaf_id = (u32)(leaf_thetas_.size() / n_);
    leaf_thetas_.insert(leaf_thetas_.end(), theta, theta + n_);
    int idx = (int)tree_nodes_.size();
    tree_nodes_.push_back({L0B1_KIND_LEAF, leaf_id, -1, -1});
    leaves_pruned_ += 1ULL;
    return idx;
  }

  void set_leaf_at(int tree_idx, const f64 *theta) {
    u32 leaf_id = (u32)(leaf_thetas_.size() / n_);
    leaf_thetas_.insert(leaf_thetas_.end(), theta, theta + n_);
    tree_nodes_[(size_t)tree_idx] = {L0B1_KIND_LEAF, leaf_id, -1, -1};
    leaves_pruned_ += 1ULL;
  }

  int solve_best_first(f64 *root_D_lo_out) {
    struct OpenNode {
      f64 lb = iv_ninf();
      f64 alpha_theta = 1.0;
      int tree_idx = -1;
      int branch_var = -1;
      std::vector<std::pair<u32, u8>> fixed;
      std::vector<std::pair<u32, f64>> warm;
      std::vector<std::pair<u32, f64>> theta_warm;
    };
    struct HeapItem {
      f64 lb;
      int pool_idx;
      bool operator>(const HeapItem &o) const { return lb > o.lb; }
    };

    std::vector<u8> status(p_, L0B_STAT_FREE);
    std::vector<std::pair<u32, f64>> root_warm;
    for (u64 j = 0ULL; j < p_; ++j) {
      if (beta_best_[j] != 0.0) { root_warm.push_back({(u32)j, beta_best_[j]}); }
    }

    tree_nodes_.push_back({L0B1_KIND_LEAF, 0u, -1, -1});
    NodeEval root_ev;
    eval_node(status, root_warm, root_ev);
    if (root_ev.pruned) {
      set_leaf_at(0, root_ev.theta.data());
      if (root_D_lo_out) { *root_D_lo_out = root_ev.D_lo; }
      return 0;
    }
    if (root_ev.branch_var < 0) {
      hit_limit_ = true;
      return -1;
    }

    std::vector<OpenNode> pool;
    std::vector<int> free_pool;
    std::priority_queue<HeapItem, std::vector<HeapItem>, std::greater<HeapItem>> pq;

    auto push_open = [&](f64 lb, f64 alpha_th, int tree_idx, int bvar,
                         std::vector<std::pair<u32, u8>> fixed,
                         std::vector<std::pair<u32, f64>> warm,
                         std::vector<std::pair<u32, f64>> th_warm) {
      int pid = -1;
      if (!free_pool.empty()) {
        pid = free_pool.back();
        free_pool.pop_back();
      } else {
        pid = (int)pool.size();
        pool.emplace_back();
      }
      OpenNode &on = pool[(size_t)pid];
      on.lb = lb;
      on.alpha_theta = alpha_th;
      on.tree_idx = tree_idx;
      on.branch_var = bvar;
      on.fixed = std::move(fixed);
      on.warm = std::move(warm);
      on.theta_warm = std::move(th_warm);
      pq.push({lb, pid});
    };

    push_open(root_ev.D_fast, root_ev.alpha_theta, 0, root_ev.branch_var, {},
              std::move(root_ev.warm), std::move(root_ev.theta_warm));

    f64 global_lb = root_ev.D_fast;
    while (!pq.empty()) {
      HeapItem top = pq.top();
      pq.pop();
      int pid = top.pool_idx;
      OpenNode cur = std::move(pool[(size_t)pid]);
      free_pool.push_back(pid);

      if (cur.lb > global_lb) { global_lb = cur.lb; }

      std::fill(status.begin(), status.end(), L0B_STAT_FREE);
      for (const auto &fv : cur.fixed) { status[fv.first] = fv.second; }

      if (cur.lb >= best_P_hi_ - cfg_.tol - 1e-11 * (1.0 + std::fabs(best_P_hi_))) {
        build_residual_pairs(cur.theta_warm, ev_r_);
        for (u64 i = 0ULL; i < n_; ++i) { ev_r_[i] *= cur.alpha_theta; }
        f64 D_lo = iv_ninf();
        if (fast_cert_dual_lower(status, ev_r_.data(), &D_lo) &&
            iv_is_finite(f64_sub_hi(best_P_hi_, D_lo)) &&
            f64_sub_hi(best_P_hi_, D_lo) <= cfg_.tol) {
          set_leaf_at(cur.tree_idx, ev_r_.data());
          continue;
        }
      }

      if (nodes_explored_ >= cfg_.max_nodes ||
          tree_nodes_.size() + 2ULL > L0B1_MAX_NODES) {
        hit_limit_ = true;
        break;
      }

      /* Safe simultaneous node screening: check if S_0 or S_1 child is pruned by cur.theta_warm */
      u32 jv = (u32)cur.branch_var;
      if (cfg_.enable_node_screen && !cur.theta_warm.empty()) {
        f64 b_jv = 0.0;
        for (const auto &kv : cur.warm) { if (kv.first == jv) { b_jv = kv.second; break; } }
        f64 tau_jv = (b_jv >= 0.0) ? tau_pos_[jv] : tau_neg_[jv];
        if (iv_is_finite(tau_jv) && std::fabs(b_jv) > tau_jv) {
          build_residual_pairs(cur.theta_warm, ev_r_);
          for (u64 i = 0ULL; i < n_; ++i) { ev_r_[i] *= cur.alpha_theta; }
          status[jv] = L0B_STAT_ZERO;
          f64 child0_D = iv_ninf();
          bool p0_ok = fast_cert_dual_lower(status, ev_r_.data(), &child0_D) &&
                       iv_is_finite(f64_sub_hi(best_P_hi_, child0_D)) &&
                       f64_sub_hi(best_P_hi_, child0_D) <= cfg_.tol;
          status[jv] = L0B_STAT_FREE;
          if (p0_ok) {
            screened_fixes_ += 1ULL;
            int left_idx = (int)tree_nodes_.size();
            tree_nodes_.push_back({L0B1_KIND_LEAF, 0u, -1, -1});
            set_leaf_at(left_idx, ev_r_.data());
            int right_idx = (int)tree_nodes_.size();
            tree_nodes_.push_back({L0B1_KIND_LEAF, 0u, -1, -1});
            tree_nodes_[(size_t)cur.tree_idx] = {L0B1_KIND_BRANCH, jv, left_idx, right_idx};
            status[jv] = L0B_STAT_ONE;
            NodeEval cev;
            eval_node(status, cur.warm, cev);
            if (cev.pruned) {
              set_leaf_at(right_idx, cev.theta.data());
            } else if (cev.branch_var < 0) {
              hit_limit_ = true;
              status[jv] = L0B_STAT_FREE;
              if (root_D_lo_out) { *root_D_lo_out = global_lb; }
              return -1;
            } else {
              std::vector<std::pair<u32, u8>> cfixed = cur.fixed;
              cfixed.push_back({jv, L0B_STAT_ONE});
              push_open(std::max(cur.lb, cev.D_fast), cev.alpha_theta, right_idx,
                        cev.branch_var, std::move(cfixed), std::move(cev.warm),
                        std::move(cev.theta_warm));
            }
            status[jv] = L0B_STAT_FREE;
            continue;
          }
        }
      }

      int left_idx = (int)tree_nodes_.size();
      tree_nodes_.push_back({L0B1_KIND_LEAF, 0u, -1, -1});
      int right_idx = (int)tree_nodes_.size();
      tree_nodes_.push_back({L0B1_KIND_LEAF, 0u, -1, -1});
      tree_nodes_[(size_t)cur.tree_idx] = {L0B1_KIND_BRANCH, jv, left_idx, right_idx};

      for (int side = 0; side < 2; ++side) {
        u8 st_side = (side == 0) ? L0B_STAT_ZERO : L0B_STAT_ONE;
        int child_tidx = (side == 0) ? left_idx : right_idx;
        status[jv] = st_side;

        std::vector<std::pair<u32, f64>> cwarm;
        cwarm.reserve(cur.warm.size());
        for (const auto &kv : cur.warm) {
          if (side == 0 && kv.first == jv) { continue; }
          cwarm.push_back(kv);
        }

        NodeEval cev;
        eval_node(status, cwarm, cev);
        if (cev.pruned) {
          set_leaf_at(child_tidx, cev.theta.data());
        } else if (cev.branch_var < 0) {
          hit_limit_ = true;
          status[jv] = L0B_STAT_FREE;
          if (root_D_lo_out) { *root_D_lo_out = global_lb; }
          return -1;
        } else {
          std::vector<std::pair<u32, u8>> cfixed = cur.fixed;
          cfixed.push_back({jv, st_side});
          push_open(std::max(cur.lb, cev.D_fast), cev.alpha_theta, child_tidx,
                    cev.branch_var, std::move(cfixed), std::move(cev.warm),
                    std::move(cev.theta_warm));
        }
        status[jv] = L0B_STAT_FREE;
      }
    }

    if (hit_limit_) {
      if (root_D_lo_out) { *root_D_lo_out = global_lb; }
      return -1;
    }
    if (root_D_lo_out) {
      *root_D_lo_out = iv_is_finite(root_ev.D_lo) ? root_ev.D_lo : global_lb;
    }
    return 0;
  }

  int solve_dfs_node(std::vector<u8> &status,
                     const std::vector<std::pair<u32, f64>> &root_warm,
                     f64 *node_D_lo_out) {
    struct DfsFrame {
      u32 jv = 0u;
      bool explore_one_first = false;
      u8 stage = 0u;
      int left_child = -1;
      int right_child = -1;
      f64 left_D = iv_ninf();
      f64 right_D = iv_ninf();
      std::vector<std::pair<u32, f64>> warm0;
      std::vector<std::pair<u32, f64>> warm1;
    };

    std::vector<DfsFrame> stk;
    stk.reserve(64);
    {
      DfsFrame root;
      root.warm0 = root_warm;
      stk.push_back(std::move(root));
    }

    int ret_idx = -1;
    f64 ret_D = iv_ninf();

    while (!stk.empty()) {
      DfsFrame &f = stk.back();
      if (f.stage == 0u) {
        if (hit_limit_ || nodes_explored_ >= cfg_.max_nodes ||
            tree_nodes_.size() >= L0B1_MAX_NODES) {
          hit_limit_ = true;
          return -1;
        }
        NodeEval ev;
        eval_node(status, f.warm0, ev);
        f.warm0.clear();
        if (ev.pruned) {
          int leaf_idx = make_leaf(ev.theta.data());
          if (leaf_idx < 0) { return -1; }
          ret_idx = leaf_idx;
          ret_D = ev.D_lo;
          stk.pop_back();
          continue;
        }
        if (ev.branch_var < 0) {
          hit_limit_ = true;
          return -1;
        }

        u32 jv = (u32)ev.branch_var;
        f.jv = jv;
        f.warm0.reserve(ev.warm.size());
        f.warm1.reserve(ev.warm.size());
        for (const auto &kv : ev.warm) {
          f.warm1.push_back(kv);
          if (kv.first != jv) { f.warm0.push_back(kv); }
        }
        f64 bj = 0.0;
        for (const auto &kv : ev.warm) {
          if (kv.first == jv) { bj = kv.second; break; }
        }
        f64 tau_j = (bj >= 0.0) ? tau_pos_[jv] : tau_neg_[jv];
        f.explore_one_first = (iv_is_finite(tau_j) && std::fabs(bj) >= 0.5 * tau_j);
        f.stage = 1u;

        DfsFrame child;
        if (f.explore_one_first) {
          status[jv] = L0B_STAT_ONE;
          child.warm0 = std::move(f.warm1);
        } else {
          status[jv] = L0B_STAT_ZERO;
          child.warm0 = std::move(f.warm0);
        }
        stk.push_back(std::move(child));
      } else if (f.stage == 1u) {
        status[f.jv] = L0B_STAT_FREE;
        if (f.explore_one_first) {
          f.right_child = ret_idx;
          f.right_D = ret_D;
        } else {
          f.left_child = ret_idx;
          f.left_D = ret_D;
        }
        f.stage = 2u;

        DfsFrame child;
        if (f.explore_one_first) {
          status[f.jv] = L0B_STAT_ZERO;
          child.warm0 = std::move(f.warm0);
        } else {
          status[f.jv] = L0B_STAT_ONE;
          child.warm0 = std::move(f.warm1);
        }
        stk.push_back(std::move(child));
      } else {
        status[f.jv] = L0B_STAT_FREE;
        if (f.explore_one_first) {
          f.left_child = ret_idx;
          f.left_D = ret_D;
        } else {
          f.right_child = ret_idx;
          f.right_D = ret_D;
        }
        if (tree_nodes_.size() >= L0B1_MAX_NODES) {
          hit_limit_ = true;
          return -1;
        }
        int bidx = (int)tree_nodes_.size();
        tree_nodes_.push_back({L0B1_KIND_BRANCH, f.jv, f.left_child, f.right_child});
        ret_idx = bidx;
        ret_D = std::min(f.left_D, f.right_D);
        stk.pop_back();
      }
    }

    if (node_D_lo_out) { *node_D_lo_out = ret_D; }
    return ret_idx;
  }

  bool emit_l0b1(int root_idx, std::vector<u8> &out_buf) const {
    if (root_idx < 0 || (size_t)root_idx >= tree_nodes_.size()) {
      out_buf.clear();
      return false;
    }
    struct PreNode { u32 kind; u32 var_or_leaf; u32 left_idx; u32 right_idx; };
    std::vector<PreNode> pre_nodes;
    std::vector<f64> pre_thetas;
    pre_nodes.reserve(tree_nodes_.size());
    pre_thetas.reserve(leaf_thetas_.size());

    struct EmitFrame { int old_idx; u32 new_idx; u8 stage; };
    std::vector<EmitFrame> stk;
    stk.reserve(256);

    auto alloc_node = [&](int old_i) -> u32 {
      u32 nid = (u32)pre_nodes.size();
      const TreeNode &tn = tree_nodes_[(size_t)old_i];
      if (tn.kind == L0B1_KIND_LEAF) {
        u32 new_leaf_id = (u32)(pre_thetas.size() / n_);
        const f64 *th = leaf_thetas_.data() + (u64)tn.var_or_leaf * n_;
        pre_thetas.insert(pre_thetas.end(), th, th + n_);
        pre_nodes.push_back({L0B1_KIND_LEAF, new_leaf_id, 0u, 0u});
      } else {
        pre_nodes.push_back({L0B1_KIND_BRANCH, tn.var_or_leaf, 0u, 0u});
      }
      return nid;
    };

    u32 root_new = alloc_node(root_idx);
    if (tree_nodes_[(size_t)root_idx].kind == L0B1_KIND_BRANCH) {
      stk.push_back({root_idx, root_new, 0u});
    }
    while (!stk.empty()) {
      EmitFrame &f = stk.back();
      const TreeNode &tn = tree_nodes_[(size_t)f.old_idx];
      if (f.stage == 0u) {
        f.stage = 1u;
        u32 lnew = alloc_node(tn.left);
        pre_nodes[f.new_idx].left_idx = lnew;
        if (tree_nodes_[(size_t)tn.left].kind == L0B1_KIND_BRANCH) {
          stk.push_back({tn.left, lnew, 0u});
        }
      } else {
        int rold = tn.right;
        u32 pnew = f.new_idx;
        stk.pop_back();
        u32 rnew = alloc_node(rold);
        pre_nodes[pnew].right_idx = rnew;
        if (tree_nodes_[(size_t)rold].kind == L0B1_KIND_BRANCH) {
          stk.push_back({rold, rnew, 0u});
        }
      }
    }

    u64 n_nodes = (u64)pre_nodes.size();
    u64 n_leaves = (u64)(pre_thetas.size() / n_);
    u64 total = l0b1_total_bytes(n_, p_, n_nodes, n_leaves);
    if (total == 0ULL) {
      out_buf.clear();
      return false;
    }
    out_buf.assign(total, 0u);
    if (out_buf.empty() || out_buf.size() < (size_t)total) {
      out_buf.clear();
      return false;
    }

    bwen_wr_u64(out_buf.data(), 0ULL, L0B1_WIRE_MAGIC);
    bwen_wr_u64(out_buf.data(), 8ULL, L0B1_WIRE_VERSION);
    bwen_wr_u64(out_buf.data(), 16ULL, n_);
    bwen_wr_u64(out_buf.data(), 24ULL, p_);
    bwen_wr_u64(out_buf.data(), 32ULL, n_nodes);
    bwen_wr_u64(out_buf.data(), 40ULL, n_leaves);
    bwen_wr_f64(out_buf.data(), 48ULL, cfg_.tol);
    bwen_wr_u64(out_buf.data(), 56ULL, total);

    u64 off = L0B1_WIRE_HDR_BYTES;
    std::memcpy(out_buf.data() + off, lam0_.data(), p_ * sizeof(f64));
    off += p_ * sizeof(f64);
    std::memcpy(out_buf.data() + off, beta_best_.data(), p_ * sizeof(f64));
    off += p_ * sizeof(f64);
    for (u64 i = 0ULL; i < n_nodes; ++i) {
      wr_u32(out_buf.data(), off + 0ULL, pre_nodes[i].kind);
      wr_u32(out_buf.data(), off + 4ULL, pre_nodes[i].var_or_leaf);
      wr_u32(out_buf.data(), off + 8ULL, pre_nodes[i].left_idx);
      wr_u32(out_buf.data(), off + 12ULL, pre_nodes[i].right_idx);
      bwen_wr_u64(out_buf.data(), off + 16ULL, 0ULL);
      bwen_wr_u64(out_buf.data(), off + 24ULL, 0ULL);
      off += L0B1_NODE_BYTES;
    }
    if (!pre_thetas.empty()) {
      std::memcpy(out_buf.data() + off, pre_thetas.data(),
                  pre_thetas.size() * sizeof(f64));
    }
    return true;
  }
};

} /* namespace l0bnb */

#endif /* LEANQBE_NUMOPT_BWEN_L0_BNB_H */
