#ifndef LEANQBE_NUMOPT_BWEN_L0_CHECKER_H
#define LEANQBE_NUMOPT_BWEN_L0_CHECKER_H

/*
 * bwen_l0_checker.h - Pure C0/C++17 a posteriori L0B1 Branch-and-Bound
 * proof-tree checker for l0-regularized BWEN (elaborated into C0 IR by
 * LeanQbe/T/Examples/NumOpt/Src/L0Checker.lean).
 *
 * NOTE: The mathematical L0B1 proof-tree soundness theorem is proved in
 * LeanQbe/T/Examples/NumOpt/Spec/L0BnbDuality.lean, while bwen_l0_checker.h
 * itself does not yet have Lean WP / ModuleOk code proofs. For the directly
 * ModuleOk-verified x86-64 solver, see bwen_l0_verified_solver.h,
 * LeanQbe/T/Examples/NumOpt/L0Proc.lean, and NativeNumOptL0Solver.lean.
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, no f64 in multi-return tuples, <= 100 cols.
 */

#include "bwen_checker.h"

#define L0_WIRE_MAGIC      0x3142304CULL /* "L0B1" little-endian */
#define L0_WIRE_VERSION    1ULL
#define L0_WIRE_HDR_BYTES  64ULL
#define L0_NODE_BYTES      32ULL

#define L0_NODE_LEAF       0u
#define L0_NODE_BRANCH     1u

#define L0_STATE_UNDEC     0u
#define L0_STATE_FIXED0    1u
#define L0_STATE_FIXED1    2u

static inline u32 bwen_rd_u32(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u32 *q = (const u32 *)(p + off);
  return q[0ULL];
#else
  u32 v = 0u;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

/* Exact L0B1 wire payload byte length (0 on invalid/overflowing dims) */
BWEN_FN u64 bwen_l0_tree_bytes_size(u64 n, u64 p, u64 n_nodes, u64 n_leaves) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return 0ULL;
  }
  if (n_nodes == 0ULL || n_nodes > BWEN_MAX_DIM ||
      n_leaves == 0ULL || n_leaves > n_nodes) {
    return 0ULL;
  }
  u64 ln = n_leaves * n;
  if (ln / n != n_leaves) { return 0ULL; }
  u64 total = L0_WIRE_HDR_BYTES;
  total = total + p * 16ULL; /* lam0[p] + beta_best[p] */
  total = total + n_nodes * L0_NODE_BYTES;
  total = total + ln * 8ULL; /* leaf_thetas[n_leaves * n] */
  return total;
}

/* Minimum work bytes needed by bwen_l0_check_bytes for (n, p, n_nodes) */
BWEN_FN u64 bwen_l0_check_work_bytes(u64 n, u64 p, u64 n_nodes) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM ||
      n_nodes == 0ULL || n_nodes > BWEN_MAX_DIM) {
    return 0ULL;
  }
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + bwen_align8((u64)sizeof(BwenProb));
  sz = sz + bwen_align8((u64)sizeof(BwenCertOut));
  sz = sz + 2ULL * n * 8ULL; /* work_2n (r_hat + abs_hat) */
  sz = sz + bwen_align8((2ULL * p + 2ULL) * 4ULL); /* stack_node */
  sz = sz + bwen_align8((2ULL * p + 2ULL) * 4ULL); /* stack_phase */
  sz = sz + bwen_align8(p); /* assign[p] */
  sz = sz + bwen_align8(n_nodes); /* visited[n_nodes] */
  return sz;
}

/*
 * Verify primal box feasibility and compute certified upper bound
 * P_hi >= P_l0(beta) = 0.5*||y - X*beta||_2^2 + sum_{beta_j != 0} lam0[j] + h_j(beta_j).
 */
BWEN_FN bool bwen_l0_primal_upper(const BwenProb *prob, const f64 *lam0,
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
 * Compute certified outward-rounded node dual lower bound:
 *   D_lo(assign, theta) <= <y, theta> - 0.5*||theta||_2^2
 *     + sum_{j in S_1} lam0[j] - sum_{j in S_1} h_j^*(X_j^T theta)
 *     - sum_{j in S_bullet} max(0, h_j^*(X_j^T theta) - lam0[j]).
 */
BWEN_FN bool bwen_l0_node_dual_lower(const BwenProb *prob, const f64 *lam0,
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
  f64 tau_hi = f64_sqrt_hi(tt_hi);
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(tau_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
  f64 eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
  f64 one_m_c_lo = f64_sub_lo(1.0, coeff_hi);
  if (!iv_is_finite(one_m_c_lo) || !(one_m_c_lo > 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 inv_1mc_hi = f64_div_hi(1.0, one_m_c_lo);
  f64 ct_hi = f64_mul_hi(coeff_hi, tau_hi);
  if (!iv_is_finite(inv_1mc_hi) || !iv_is_finite(eta_n) || !iv_is_finite(ct_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 fixed_lam0_lo = 0.0;
  f64 conj_hi = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    u8 st = assign[j];
    if (st != L0_STATE_FIXED0) {
      f64 cj = iv_pinf();
      if (iv_dot_and_norm_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi) &&
          iv_norm_enclose_pair(inv_1mc_hi, ct_hi, eta_n, &out->tmp_lo, &out->tmp_hi)) {
        cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
      }
      if (!iv_is_finite(cj) || cj != 0.0) {
        if (!iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)) {
          out->err_code = BWEN_ERR_DUAL_INFEAS;
          out->D_lo = iv_ninf();
          return false;
        }
        cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
        if (!iv_is_finite(cj)) {
          out->err_code = BWEN_ERR_DUAL_INFEAS;
          out->D_lo = iv_ninf();
          return false;
        }
      }
      if (st == L0_STATE_FIXED1) {
        fixed_lam0_lo = f64_add_lo(fixed_lam0_lo, lam0[j]);
        conj_hi = f64_add_hi(conj_hi, cj);
      } else {
        f64 diff_hi = f64_sub_hi(cj, lam0[j]);
        if (!iv_is_finite(diff_hi)) {
          out->err_code = BWEN_ERR_DUAL_NONFIN;
          out->D_lo = iv_ninf();
          return false;
        }
        f64 term_hi = iv_max(0.0, diff_hi);
        conj_hi = f64_add_hi(conj_hi, term_hi);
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

/* Validate problem for L0-BWEN: standard BWN1 with n_groups == 0 and 0 in [lo[j], hi[j]] */
BWEN_FN bool bwen_l0_validate_prob(const BwenProb *prob, const f64 *lam0) {
  if (!bwen_validate_prob(prob) || prob->n_groups != 0ULL || lam0 == NULL) {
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

/*
 * Canonical 6-arg canon3BufAbi iterative DFS L0B1 proof-tree verifier.
 * Writes 64-byte BwenOutHdr into work[0..64):
 *   [0] status (1 = certified), [8] min_D_lo, [16] P_hi, [24] max_gap_hi,
 *   [32] err_code, [40] leaves_checked, [48] n, [56] p
 * Returns 1ULL iff globally certified, else 0ULL.
 */
BWEN_FN u64 bwen_l0_check_bytes(const u8 *prob_buf, u64 plen,
                                const u8 *tree_buf, u64 tlen,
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

  if (prob_buf == NULL || tree_buf == NULL || tlen < L0_WIRE_HDR_BYTES ||
      (((u64)tree_buf | tlen) & 7ULL) != 0ULL) {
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

  u64 magic = bwen_rd_u64(tree_buf, 0ULL);
  u64 ver = bwen_rd_u64(tree_buf, 8ULL);
  u64 tn = bwen_rd_u64(tree_buf, 16ULL);
  u64 tp = bwen_rd_u64(tree_buf, 24ULL);
  u64 n_nodes = bwen_rd_u64(tree_buf, 32ULL);
  u64 n_leaves = bwen_rd_u64(tree_buf, 40ULL);
  f64 tol = bwen_rd_f64(tree_buf, 48ULL);
  u64 total_bytes = bwen_rd_u64(tree_buf, 56ULL);

  if (magic != L0_WIRE_MAGIC || ver != L0_WIRE_VERSION || tn != n || tp != p ||
      !iv_is_finite(tol) || !(tol >= 0.0)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 expected = bwen_l0_tree_bytes_size(n, p, n_nodes, n_leaves);
  if (expected == 0ULL || total_bytes != expected || tlen != expected) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_BUF);
    return 0ULL;
  }

  u64 need_wlen = bwen_l0_check_work_bytes(n, p, n_nodes);
  if (wlen < need_wlen) { return 0ULL; }

  f64 *work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  u64 stack_cap = 2ULL * p + 2ULL;
  u32 *stack_node = (u32 *)(work + off);
  off = off + bwen_align8(stack_cap * 4ULL);
  u32 *stack_phase = (u32 *)(work + off);
  off = off + bwen_align8(stack_cap * 4ULL);
  u8 *assign = work + off;
  off = off + bwen_align8(p);
  u8 *visited = work + off;

  u64 toff = L0_WIRE_HDR_BYTES;
  const f64 *lam0 = (const f64 *)(tree_buf + toff);
  toff = toff + p * 8ULL;
  const f64 *beta_best = (const f64 *)(tree_buf + toff);
  toff = toff + p * 8ULL;
  u64 nodes_off = toff;
  toff = toff + n_nodes * L0_NODE_BYTES;
  const f64 *leaf_thetas = (const f64 *)(tree_buf + toff);

  if (!bwen_l0_validate_prob(prob, lam0)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }

  out->D_lo = iv_ninf();
  out->P_hi = iv_pinf();
  out->gap_hi = iv_pinf();
  out->rad_hi = iv_pinf();
  out->certified = 0ULL;
  out->screened_count = 0ULL;
  out->err_code = BWEN_OK;

  if (!bwen_l0_primal_upper(prob, lam0, beta_best, work_2n, out)) {
    bwen_wr_f64(work, 16ULL, out->P_hi);
    bwen_wr_u64(work, 32ULL, out->err_code);
    return 0ULL;
  }
  f64 p_hi = out->P_hi;

  u64 j = 0ULL;
  while (j < p) {
    assign[j] = L0_STATE_UNDEC;
    j = j + 1ULL;
  }
  u64 vk = 0ULL;
  while (vk < n_nodes) {
    visited[vk] = 0u;
    vk = vk + 1ULL;
  }

  stack_node[0ULL] = 0u;
  stack_phase[0ULL] = 0u;
  u64 sp = 1ULL;
  f64 min_D_lo = iv_pinf();
  f64 max_gap_hi = 0.0;
  u64 leaves_checked = 0ULL;
  u64 visited_cnt = 0ULL;
  bool ok = true;

  while (sp > 0ULL && ok) {
    u64 top = sp - 1ULL;
    u32 idx = stack_node[top];
    u32 phase = stack_phase[top];
    if (phase == 0u &&
        ((u64)idx >= n_nodes || ((u32)visited[idx] & 1u) != 0u ||
         visited_cnt >= n_nodes)) {
      out->err_code = BWEN_ERR_BAD_BUF;
      ok = false;
      break;
    }
    u64 noff = nodes_off + (u64)idx * L0_NODE_BYTES;
    u32 kind = bwen_rd_u32(tree_buf, noff);
    u32 var_or_leaf = bwen_rd_u32(tree_buf, noff + 4ULL);
    u32 left_idx = bwen_rd_u32(tree_buf, noff + 8ULL);
    u32 right_idx = bwen_rd_u32(tree_buf, noff + 12ULL);
    u64 pad0 = bwen_rd_u64(tree_buf, noff + 16ULL);
    u64 pad1 = bwen_rd_u64(tree_buf, noff + 24ULL);

    if (pad0 != 0ULL || pad1 != 0ULL) {
      out->err_code = BWEN_ERR_BAD_BUF;
      ok = false;
    } else if (kind == L0_NODE_LEAF) {
      visited[idx] = (u8)((u32)visited[idx] | 1u);
      visited_cnt = visited_cnt + 1ULL;
      if ((u64)left_idx != 0ULL || (u64)right_idx != 0ULL ||
          (u64)var_or_leaf >= n_leaves ||
          ((u32)visited[var_or_leaf] & 2u) != 0u) {
        out->err_code = BWEN_ERR_BAD_BUF;
        ok = false;
      } else {
        visited[var_or_leaf] = (u8)((u32)visited[var_or_leaf] | 2u);
        const f64 *theta = leaf_thetas + (u64)var_or_leaf * n;
        if (!bwen_l0_node_dual_lower(prob, lam0, assign, theta, out)) {
          ok = false;
        } else {
          f64 gap_hi = f64_sub_hi(p_hi, out->D_lo);
          if (!iv_is_finite(gap_hi)) {
            out->err_code = BWEN_ERR_DUAL_NONFIN;
            ok = false;
          } else if (!(gap_hi <= tol)) {
            out->err_code = BWEN_ERR_GAP_ABOVE_TOL;
            out->gap_hi = gap_hi;
            ok = false;
          } else {
            if (out->D_lo < min_D_lo) { min_D_lo = out->D_lo; }
            if (gap_hi > max_gap_hi) { max_gap_hi = gap_hi; }
            leaves_checked = leaves_checked + 1ULL;
            sp = sp - 1ULL;
          }
        }
      }
    } else if (kind == L0_NODE_BRANCH) {
      if ((u64)var_or_leaf >= p || left_idx == right_idx ||
          !((u64)idx < (u64)left_idx && (u64)left_idx < n_nodes) ||
          !((u64)idx < (u64)right_idx && (u64)right_idx < n_nodes)) {
        out->err_code = BWEN_ERR_BAD_BUF;
        ok = false;
      } else if (phase == 0u) {
        if (assign[var_or_leaf] != L0_STATE_UNDEC || sp >= stack_cap) {
          out->err_code = BWEN_ERR_BAD_BUF;
          ok = false;
        } else {
          visited[idx] = (u8)((u32)visited[idx] | 1u);
          visited_cnt = visited_cnt + 1ULL;
          assign[var_or_leaf] = L0_STATE_FIXED0;
          stack_phase[top] = 1u;
          stack_node[sp] = left_idx;
          stack_phase[sp] = 0u;
          sp = sp + 1ULL;
        }
      } else if (phase == 1u) {
        if (sp >= stack_cap) {
          out->err_code = BWEN_ERR_BAD_BUF;
          ok = false;
        } else {
          assign[var_or_leaf] = L0_STATE_FIXED1;
          stack_phase[top] = 2u;
          stack_node[sp] = right_idx;
          stack_phase[sp] = 0u;
          sp = sp + 1ULL;
        }
      } else {
        assign[var_or_leaf] = L0_STATE_UNDEC;
        sp = sp - 1ULL;
      }
    } else {
      out->err_code = BWEN_ERR_BAD_BUF;
      ok = false;
    }
  }

  if (ok && visited_cnt == n_nodes && leaves_checked == n_leaves &&
      leaves_checked > 0ULL && iv_is_finite(min_D_lo)) {
    bwen_wr_u64(work, 0ULL, 1ULL);
    bwen_wr_f64(work, 8ULL, min_D_lo);
    bwen_wr_f64(work, 16ULL, p_hi);
    bwen_wr_f64(work, 24ULL, max_gap_hi);
    bwen_wr_u64(work, 32ULL, BWEN_OK);
    bwen_wr_u64(work, 40ULL, leaves_checked);
    return 1ULL;
  }

  bwen_wr_f64(work, 8ULL, out->D_lo);
  bwen_wr_f64(work, 16ULL, p_hi);
  bwen_wr_f64(work, 24ULL, out->gap_hi);
  bwen_wr_u64(work, 32ULL, (out->err_code == BWEN_OK) ? BWEN_ERR_BAD_BUF : out->err_code);
  bwen_wr_u64(work, 40ULL, leaves_checked);
  return 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CHECKER_H */
