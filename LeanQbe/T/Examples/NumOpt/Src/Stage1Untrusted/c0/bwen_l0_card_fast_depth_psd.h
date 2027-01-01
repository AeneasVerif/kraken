#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_DEPTH_PSD_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_DEPTH_PSD_H

/*
 * bwen_l0_card_fast_depth_psd.h - Stage-1 Upgrade 1B: Depth-Triggered Subspace SDD AM-GM PSD
 * Lifting (OP_NODE_PSD + OP_PSD_PRUNE/MC_PRUNE/SCREEN, R1 P1-5 via bwen_half_conj_hi).
 *
 * Strictly opt-in via L0_CARD_FAST_FLAG_DEPTH_PSD (262144ULL): 0 work & 0 extra arena when unset.
 * Strict LeanQbe C0: <= 6 args/fn, 0 local arrays, 0 &local, 0 for loops, 0 malloc, <= 100 cols.
 */

#include "bwen_l0_card_fast_kkt_obbt.h"

static inline const u32 *l0c_psd_cols(const L0CardFastPsd *psd, u64 ctx_id) {
  return psd->cols_arena + psd->ctxs[ctx_id].col_off;
}

static inline const f64 *l0c_psd_L(const L0CardFastPsd *psd, u64 ctx_id) {
  return psd->mat_arena + psd->ctxs[ctx_id].mat_off;
}

static inline const f64 *l0c_psd_M(const L0CardFastPsd *psd, u64 ctx_id) {
  u64 m = (u64)psd->ctxs[ctx_id].m;
  return psd->mat_arena + psd->ctxs[ctx_id].mat_off + m * m;
}

static inline const f64 *l0c_psd_rho(const L0CardFastPsd *psd, u64 ctx_id) {
  u64 m = (u64)psd->ctxs[ctx_id].m;
  return psd->mat_arena + psd->ctxs[ctx_id].mat_off + 2ULL * m * m;
}

static inline const f64 *l0c_psd_B(const L0CardFastPsd *psd, u64 ctx_id) {
  u64 m = (u64)psd->ctxs[ctx_id].m;
  return psd->mat_arena + psd->ctxs[ctx_id].mat_off + 2ULL * m * m + m;
}

static inline const f64 *l0c_psd_Lnorm(const L0CardFastPsd *psd, u64 ctx_id) {
  u64 m = (u64)psd->ctxs[ctx_id].m;
  return psd->mat_arena + psd->ctxs[ctx_id].mat_off + 2ULL * m * m + 2ULL * m;
}

/* 1. Reset per-solve PSD counters and emit cursor */
BWEN_FN void l0c_psd_reset_solve(L0CardState *st) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL) { return; }
  psd->col_len = 0ULL; psd->mat_len = 0ULL; psd->ctx_cnt = 0ULL;
  psd->big_interior_tries = 0ULL; psd->emit_eta_len = 0ULL;
  psd->root_ctx = L0_PSD_NO_CTX; psd->ev_use_ctx = L0_PSD_NO_CTX;
  psd->ev_is_mc = 0u; psd->ev_eta_off = 0xFFFFFFFFu;
  psd->ev_mc_T = 0u; psd->ev_mc_w_off = 0xFFFFFFFFu; psd->ev_mu = 0.0;
  psd->root_scr_head = 0xFFFFFFFFu; psd->root_scr_tail = 0xFFFFFFFFu;
  psd->ev_scr_head = 0xFFFFFFFFu; psd->ev_scr_tail = 0xFFFFFFFFu;
  psd->last_tried_m = 0u;
  psd->cur_child_ctx = L0_PSD_NO_CTX; psd->cur_child_owner = L0_PSD_NO_CTX;
  psd->cur_child_tried = 0u; psd->sv_scr_head = 0xFFFFFFFFu; psd->sv_scr_tail = 0xFFFFFFFFu;
  psd->th_save_len = 0ULL; psd->build_max_rho = 0.0;
  psd->eligible_nodes = 0ULL; psd->attempts = 0ULL; psd->inits = 0ULL;
  psd->root_init = 0ULL; psd->depth_inits = 0ULL; psd->evals = 0ULL;
  psd->prunes = 0ULL; psd->screens = 0ULL;
  psd->first_depth = -1; psd->first_m = 0ULL; psd->min_m = 0ULL; psd->setup_ms = 0.0;
}

/* 2. Carve L0CardFastPsd and its backing scratch arrays from opt-in workspace tail */
BWEN_FN void l0c_psd_init_arena(L0CardState *st, u8 *tail, u64 n, u64 p) {
  L0CardFastPsd *psd = (L0CardFastPsd *)tail;
  st->psd = psd;
  u64 off = bwen_align8((u64)sizeof(L0CardFastPsd));
  psd->ctxs = (L0CardPsdCtx *)(tail + off);
  off = off + bwen_align8(L0_PSD_MAX_CTXS * (u64)sizeof(L0CardPsdCtx));
  psd->node_tried_m = (u16 *)(tail + off);
  off = off + bwen_align8(L0_CARD_FAST_MAX_TREE * 2ULL);
  psd->node_ctx_id = tail + off;
  off = off + bwen_align8(L0_CARD_FAST_MAX_TREE);
  psd->cols_arena = NULL; psd->mat_arena = NULL; psd->U_scratch = NULL;
  psd->mc_etas = NULL; psd->mc_c_hi = NULL; psd->mc_fit_lo = NULL;
  psd->eta_tmp = NULL; psd->a_lo = NULL; psd->a_hi = NULL;
  psd->tmp_beta = NULL; psd->tmp_grad = NULL; psd->tmp_tau_p = NULL;
  psd->tmp_tau_n = NULL; psd->tmp_slp_p = NULL; psd->tmp_slp_n = NULL;
  psd->tmp_best_eta = NULL; psd->tmp_cur_eta = NULL; psd->tmp_best_cb = NULL;
  psd->tmp_mu_grid = NULL;
  psd->emit_meta = NULL; psd->emit_etas = NULL;
  psd->emit_eta_cap = 0ULL; psd->emit_eta_len = 0ULL;
  psd->m_cap = 0ULL; psd->col_cap = 0ULL; psd->mat_cap = 0ULL;
  psd->cert_mu_out = 0.0; psd->cert_d_lo_out = iv_ninf(); psd->cert_fit_lo_out = iv_ninf();
  psd->best_d = iv_ninf(); psd->best_mu = 0.0; psd->best_fit = iv_ninf();
  psd->best_T = 1ULL; psd->best_is_mc = 0ULL;
  psd->pad0 = 0u; psd->pad1 = 0u;
  u64 mc = (n < L0_PSD_MAX_M) ? n : L0_PSD_MAX_M;
  if (p < mc) { mc = p; }
  if (mc >= 2ULL) {
    u64 col_cap = L0_PSD_MAX_CTXS * mc;
    u64 mat_cap = L0_PSD_MAX_CTXS * (2ULL * mc * mc + 4ULL * mc);
    if (mat_cap > 1048576ULL) { mat_cap = 1048576ULL; }
    u64 min_mat = 2ULL * mc * mc + 6ULL * mc;
    if (mat_cap < min_mat) { mat_cap = min_mat; }
    psd->m_cap = mc; psd->col_cap = col_cap; psd->mat_cap = mat_cap;
    psd->cols_arena = (u32 *)(tail + off); off = off + bwen_align8(col_cap * 4ULL);
    psd->mat_arena = (f64 *)(tail + off); off = off + mat_cap * 8ULL;
    psd->U_scratch = (f64 *)(tail + off); off = off + mc * mc * 8ULL;
    psd->mc_etas = (f64 *)(tail + off); off = off + L0_CARD_FAST_MAX_CUTS * mc * 8ULL;
    psd->mc_c_hi = (f64 *)(tail + off); off = off + L0_CARD_FAST_MAX_CUTS * mc * 8ULL;
    psd->mc_fit_lo = (f64 *)(tail + off); off = off + L0_CARD_FAST_MAX_CUTS * 8ULL;
    psd->eta_tmp = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->a_lo = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->a_hi = (f64 *)(tail + off); off = off + 2ULL * mc * 8ULL;
    psd->tmp_beta = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_grad = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_tau_p = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_tau_n = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_slp_p = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_slp_n = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_best_eta = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_cur_eta = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_best_cb = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->tmp_mu_grid = (f64 *)(tail + off);
  }
  l0c_psd_reset_solve(st);
}

/* 3. Outward-rounded 1D conjugate with lifted ridge rho_eff (R1 P1-5 via bwen_half_conj_hi) */
BWEN_FN f64 l0c_psd_coord_conj_hi_rho(const BwenProb *prob, u64 j, f64 rho_eff,
                                      f64 v_lo, f64 v_hi) {
  if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi) ||
      !iv_is_finite(rho_eff) || !(rho_eff >= 0.0)) {
    return iv_pinf();
  }
  f64 lp = prob->lam_pos[j]; f64 ln = prob->lam_neg[j];
  f64 lj = prob->lo[j]; f64 hj = prob->hi[j];
  bool has_pos = (hj >= 0.0);
  bool has_neg = (lj <= 0.0);
  f64 psi_pos = iv_ninf();
  f64 psi_neg = iv_ninf();
  if (has_pos) {
    f64 a_pos = (lj > 0.0) ? lj : 0.0;
    psi_pos = bwen_half_conj_hi(f64_sub_hi(v_hi, lp), rho_eff, a_pos, hj);
    if (!iv_is_finite(psi_pos)) { return iv_pinf(); }
  }
  if (has_neg) {
    f64 a_neg = (hj < 0.0) ? -hj : 0.0;
    psi_neg = bwen_half_conj_hi(f64_sub_hi(-v_lo, ln), rho_eff, a_neg, -lj);
    if (!iv_is_finite(psi_neg)) { return iv_pinf(); }
  }
  if (has_pos && has_neg) { return iv_max(psi_pos, psi_neg); }
  return has_pos ? psi_pos : psi_neg;
}

/* 4. Rank-deficient-safe Cholesky factorization A = L L^T (m x m, lower-triangular L) */
BWEN_FN bool l0c_psd_dense_chol(const f64 *A, u64 m, f64 *L) {
  u64 i = 0ULL;
  while (i < m) {
    f64 *li = L + i * m;
    const f64 *ai = A + i * m;
    u64 j = 0ULL;
    while (j <= i) {
      f64 sum = ai[j];
      const f64 *lj = L + j * m;
      u64 k = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
      if (j >= 8ULL) {
        v4f64 vs = c0_v4f64_zero();
        u64 j4 = j & ~3ULL;
        while (k < j4) {
          vs = c0_v4f64_fma(c0_v4f64_loadu(li + k), c0_v4f64_loadu(lj + k), vs);
          k = k + 4ULL;
        }
        sum = sum - c0_v4f64_hsum(vs);
      }
      while (k < j) { sum = c0_f64_fma(-li[k], lj[k], sum); k = k + 1ULL; }
#else
      while (k < j) { sum = sum - li[k] * lj[k]; k = k + 1ULL; }
#endif
      if (i == j) {
        if (!iv_is_finite(sum) || sum < -1e-7) { return false; }
        li[j] = (sum > 1e-14) ? c0_f64_sqrt(sum) : 0.0;
      } else {
        li[j] = (lj[j] > 1e-14) ? (sum / lj[j]) : 0.0;
      }
      j = j + 1ULL;
    }
    j = i + 1ULL;
    while (j < m) { li[j] = 0.0; j = j + 1ULL; }
    i = i + 1ULL;
  }
  return true;
}

/* 5. Save T eta vectors (each of length m) into psd->emit_etas arena */
BWEN_FN u32 l0c_psd_emit_save_eta(L0CardState *st, u64 T, u64 m, const f64 *etas) {
  L0CardFastPsd *psd = st->psd;
  if (st->emit_enabled == 0ULL || psd == NULL || psd->emit_etas == NULL ||
      T == 0ULL || m == 0ULL || psd->emit_eta_len + T * m > psd->emit_eta_cap) {
    return 0xFFFFFFFFu;
  }
  u32 off = (u32)psd->emit_eta_len;
  psd->emit_eta_len = psd->emit_eta_len + T * m;
  f64 *dst = psd->emit_etas + off;
  u64 tot = T * m;
  u64 i = 0ULL;
  while (i < tot) { dst[i] = etas[i]; i = i + 1ULL; }
  return off;
}

/* 6. Certify outward-rounded subspace PSD dual for eta in R^m; writes psd->cert_*_out & mc_bar_c */
BWEN_FN bool l0c_psd_certify_eta(L0CardState *st, u64 ctx_id, const u8 *assign,
                                 u64 r_rem, const f64 *eta) {
  const BwenProb *prob = st->prob;
  L0CardFastPsd *psd = st->psd;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  const f64 *L = l0c_psd_L(psd, ctx_id);
  const f64 *rho_eff = l0c_psd_rho(psd, ctx_id);
  const f64 *L_norm = l0c_psd_Lnorm(psd, ctx_id);
  if (!l0c_iv_norm2_sq_f64(eta, m, &st->cert.tmp_lo, &st->cert.tmp_hi)) { return false; }
  f64 e2_hi = st->cert.tmp_hi;
  f64 fit_lo = f64_sub_lo(f64_mul_lo(0.5, st->y2_lo), f64_mul_hi(0.5, e2_hi));
  if (!iv_is_finite(fit_lo)) { return false; }
  psd->cert_fit_lo_out = fit_lo;
  f64 mf = (f64)m;
  f64 m_nu = f64_mul_hi(mf, iv_u());
  f64 m_den = f64_sub_lo(1.0, m_nu);
  if (!(m_den > 0.0)) { return false; }
  f64 m_coeff = f64_div_hi(m_nu, m_den);
  f64 m_eta = f64_div_hi(f64_mul_hi(mf, iv_eta()), m_den);
  f64 ct_hi = f64_mul_hi(m_coeff, f64_sqrt_hi(e2_hi));
  if (!iv_is_finite(ct_hi)) { return false; }

  u64 si = 0ULL;
  while (si < st->p_surv) { st->mc_bar_c[st->surv[si]] = 0.0; si = si + 1ULL; }
  u64 a = 0ULL;
  while (a < m) {
    u64 ca = (u64)cols[a];
    if (assign[ca] != L0_CARD_FAST_FIXED0) {
      f64 err = f64_add_hi(f64_mul_hi(L_norm[a], ct_hi), m_eta);
      if (!iv_dot_norm_f64(L + a * m, eta, a + 1ULL, err, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        return false;
      }
      f64 a_lo = f64_sub_lo(st->xty_lo[ca], st->cert.tmp_hi);
      f64 a_hi = f64_sub_hi(st->xty_hi[ca], st->cert.tmp_lo);
      if (!iv_is_finite(a_lo) || !iv_is_finite(a_hi)) { return false; }
      f64 cj = l0c_psd_coord_conj_hi_rho(prob, ca, rho_eff[a], a_lo, a_hi);
      if (!iv_is_finite(cj)) { return false; }
      st->mc_bar_c[ca] = cj;
    }
    a = a + 1ULL;
  }
  psd->cert_mu_out = 0.0;
  if (!l0c_eval_cbar_dual_lower(st, assign, fit_lo, r_rem, true, &psd->cert_mu_out)) {
    return false;
  }
  psd->cert_d_lo_out = st->cert.tmp_lo;
  return true;
}

/* 7a. Initialize lifted subspace perspective parameters (tau_p/n, slp_p/n, beta=0, grad=xty) */
BWEN_FN void l0c_psd_solve_init(L0CardState *st, u64 ctx_id, f64 mu_in) {
  const BwenProb *prob = st->prob;
  L0CardFastPsd *psd = st->psd;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  const f64 *rho_eff = l0c_psd_rho(psd, ctx_id);
  u64 a = 0ULL;
  while (a < m) {
    u64 ca = (u64)cols[a];
    psd->tmp_beta[a] = 0.0;
    psd->tmp_grad[a] = st->xty[ca];
    f64 rj = rho_eff[a];
    f64 pen = st->lam0[ca] + mu_in;
    if (rj > 0.0 && pen > 0.0) {
      f64 t = c0_f64_sqrt(2.0 * pen / rj);
      f64 hj = prob->hi[ca];
      if (iv_is_finite(hj) && hj > 0.0 && t > hj) {
        psd->tmp_tau_p[a] = hj;
        psd->tmp_slp_p[a] = prob->lam_pos[ca] + pen / hj + 0.5 * rj * hj;
      } else {
        psd->tmp_tau_p[a] = t;
        psd->tmp_slp_p[a] = prob->lam_pos[ca] + rj * t;
      }
      f64 nl = -prob->lo[ca];
      if (iv_is_finite(nl) && nl > 0.0 && t > nl) {
        psd->tmp_tau_n[a] = nl;
        psd->tmp_slp_n[a] = prob->lam_neg[ca] + pen / nl + 0.5 * rj * nl;
      } else {
        psd->tmp_tau_n[a] = t;
        psd->tmp_slp_n[a] = prob->lam_neg[ca] + rj * t;
      }
    } else if (rj == 0.0 && pen > 0.0) {
      psd->tmp_tau_p[a] = prob->hi[ca];
      psd->tmp_slp_p[a] = (iv_is_finite(prob->hi[ca]) && prob->hi[ca] > 0.0)
                        ? (prob->lam_pos[ca] + pen / prob->hi[ca]) : prob->lam_pos[ca];
      psd->tmp_tau_n[a] = -prob->lo[ca];
      psd->tmp_slp_n[a] = (iv_is_finite(prob->lo[ca]) && prob->lo[ca] < 0.0)
                        ? (prob->lam_neg[ca] + pen / (-prob->lo[ca])) : prob->lam_neg[ca];
    } else {
      psd->tmp_tau_p[a] = 0.0; psd->tmp_tau_n[a] = 0.0;
      psd->tmp_slp_p[a] = prob->lam_pos[ca]; psd->tmp_slp_n[a] = prob->lam_neg[ca];
    }
    a = a + 1ULL;
  }
}

/* 7b. Solve lifted subspace perspective relaxation on M = L L^T + rho_eff -> eta = L^T beta_S */
BWEN_FN bool l0c_psd_solve_eta(L0CardState *st, u64 ctx_id, const u8 *assign,
                               f64 mu_in, f64 *eta_out) {
  const BwenProb *prob = st->prob;
  L0CardFastPsd *psd = st->psd;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  const f64 *L = l0c_psd_L(psd, ctx_id);
  const f64 *M = l0c_psd_M(psd, ctx_id);
  const f64 *rho_eff = l0c_psd_rho(psd, ctx_id);
  f64 *beta = psd->tmp_beta;
  f64 *grad = psd->tmp_grad;
  l0c_psd_solve_init(st, ctx_id, mu_in);
  u64 max_sw = (m <= 128ULL) ? 64ULL : 32ULL;
  u64 sw = 0ULL;
  while (sw < max_sw) {
    f64 md = 0.0;
    u64 a = 0ULL;
    while (a < m) {
      u64 ca = (u64)cols[a];
      u8 ast = assign[ca];
      if (ast != L0_CARD_FAST_FIXED0) {
        f64 ob = beta[a];
        f64 maa = M[a * m + a];
        f64 rj = rho_eff[a];
        f64 g = grad[a] + maa * ob;
        f64 nb = 0.0;
        if (ast == L0_CARD_FAST_FIXED1) {
          f64 den = maa + rj;
          if (den > 1e-18) {
            if (g > prob->lam_pos[ca] && prob->hi[ca] > 0.0) {
              nb = iv_clamp((g - prob->lam_pos[ca]) / den, 0.0, prob->hi[ca]);
            } else if (g < -prob->lam_neg[ca] && prob->lo[ca] < 0.0) {
              nb = iv_clamp((g + prob->lam_neg[ca]) / den, prob->lo[ca], 0.0);
            }
          }
        } else if (g > psd->tmp_slp_p[a] && prob->hi[ca] > 0.0) {
          f64 tp = psd->tmp_tau_p[a];
          f64 b_l = (maa > 1e-18) ? ((g - psd->tmp_slp_p[a]) / maa) : tp;
          f64 b_q = (maa + rj > 1e-18) ? ((g - prob->lam_pos[ca]) / (maa + rj)) : 0.0;
          nb = (b_l <= tp) ? b_l : ((b_q >= tp) ? b_q : tp);
          if (nb > prob->hi[ca]) { nb = prob->hi[ca]; }
        } else if (-g > psd->tmp_slp_n[a] && prob->lo[ca] < 0.0) {
          f64 ag = -g;
          f64 tn = psd->tmp_tau_n[a];
          f64 b_l = (maa > 1e-18) ? ((ag - psd->tmp_slp_n[a]) / maa) : tn;
          f64 b_q = (maa + rj > 1e-18) ? ((ag - prob->lam_neg[ca]) / (maa + rj)) : 0.0;
          f64 ab = (b_l <= tn) ? b_l : ((b_q >= tn) ? b_q : tn);
          nb = -ab;
          if (nb < prob->lo[ca]) { nb = prob->lo[ca]; }
        }
        f64 d = nb - ob;
        if (d != 0.0) {
          beta[a] = nb;
          const f64 *ma = M + a * m;
          u64 l = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
          if (m >= 16ULL) {
            v4f64 vd = c0_v4f64_splat(-d);
            u64 m4 = m & ~3ULL;
            while (l < m4) {
              c0_v4f64_storeu(grad + l,
                c0_v4f64_fma(vd, c0_v4f64_loadu(ma + l), c0_v4f64_loadu(grad + l)));
              l = l + 4ULL;
            }
          }
          while (l < m) { grad[l] = c0_f64_fma(-d, ma[l], grad[l]); l = l + 1ULL; }
#else
          while (l < m) { grad[l] = grad[l] - d * ma[l]; l = l + 1ULL; }
#endif
          if (iv_abs(d) > md) { md = iv_abs(d); }
        }
      }
      a = a + 1ULL;
    }
    if (md < 1e-8) { break; }
    sw = sw + 1ULL;
  }
  u64 k = 0ULL;
  while (k < m) { eta_out[k] = 0.0; k = k + 1ULL; }
  u64 a = 0ULL;
  while (a < m) {
    f64 ba = beta[a];
    if (ba != 0.0) {
      const f64 *la = L + a * m;
      k = 0ULL;
      while (k <= a) { eta_out[k] = eta_out[k] + la[k] * ba; k = k + 1ULL; }
    }
    a = a + 1ULL;
  }
  return true;
}

/* 8a. Run up to 4 lifted Kelley OA rounds on subspace PSD; returns final cut count */
BWEN_FN u64 l0c_psd_mc_oa_loop(L0CardState *st, u64 ctx_id, const u8 *assign,
                               u64 r_rem, u64 T_mc) {
  L0CardFastPsd *psd = st->psd;
  u64 p = st->prob->p;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  const f64 *L = l0c_psd_L(psd, ctx_id);
  f64 *cur_eta = psd->tmp_cur_eta;
  u64 t = 0ULL;
  while (t < T_mc) {
    st->mc_fit_lo[t] = psd->mc_fit_lo[t];
    u64 si = 0ULL;
    while (si < st->p_surv) { st->mc_c_hi[t * p + st->surv[si]] = 0.0; si = si + 1ULL; }
    u64 a = 0ULL;
    while (a < m) { st->mc_c_hi[t * p + cols[a]] = psd->mc_c_hi[t * m + a]; a = a + 1ULL; }
    t = t + 1ULL;
  }
  st->mc_vlen = 0ULL;
  (void)l0c_mc_optimize_w(st, assign, r_rem, T_mc, st->cand_supp, &st->mc_vlen);
  u64 extra = 0ULL;
  while (extra < 4ULL && T_mc < L0_CARD_FAST_MAX_CUTS && st->mc_vlen > 0ULL &&
         l0c_time_exceeded(st) == 0ULL) {
    u64 vl = st->mc_vlen;
    (void)l0c_solve_active_qp(st, st->cand_supp, vl, st->cand_vals2);
    u64 k = 0ULL;
    while (k < m) { cur_eta[k] = 0.0; k = k + 1ULL; }
    u64 r = 0ULL;
    while (r < vl) {
      u32 cj = st->cand_supp[r];
      f64 bj = st->cand_vals2[r];
      if (bj != 0.0) {
        u64 lo = 0ULL; u64 hi = m;
        while (lo < hi) {
          u64 mid = (lo + hi) >> 1ULL;
          if (cols[mid] < cj) { lo = mid + 1ULL; } else { hi = mid; }
        }
        if (lo < m && cols[lo] == cj) {
          const f64 *la = L + lo * m;
          k = 0ULL;
          while (k <= lo) { cur_eta[k] = cur_eta[k] + la[k] * bj; k = k + 1ULL; }
        }
      }
      r = r + 1ULL;
    }
    if (!l0c_psd_certify_eta(st, ctx_id, assign, r_rem, cur_eta)) { break; }
    st->mc_fit_lo[T_mc] = psd->cert_fit_lo_out;
    psd->mc_fit_lo[T_mc] = psd->cert_fit_lo_out;
    u64 si = 0ULL;
    while (si < st->p_surv) { st->mc_c_hi[T_mc * p + st->surv[si]] = 0.0; si = si + 1ULL; }
    u64 a = 0ULL;
    while (a < m) {
      psd->mc_etas[T_mc * m + a] = cur_eta[a];
      psd->mc_c_hi[T_mc * m + a] = st->mc_bar_c[cols[a]];
      st->mc_c_hi[T_mc * p + cols[a]] = st->mc_bar_c[cols[a]];
      a = a + 1ULL;
    }
    T_mc = T_mc + 1ULL;
    st->mc_vlen = 0ULL;
    (void)l0c_mc_optimize_w(st, assign, r_rem, T_mc, st->cand_supp, &st->mc_vlen);
    extra = extra + 1ULL;
  }
  return T_mc;
}

/* 8b. Certify convex combination of lifted PSD cuts with exact 2^48 dyadic weights */
BWEN_FN void l0c_psd_eval_mc(L0CardState *st, u64 ctx_id, const u8 *assign,
                             u64 r_rem, u64 T_mc) {
  L0CardFastPsd *psd = st->psd;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  T_mc = l0c_psd_mc_oa_loop(st, ctx_id, assign, r_rem, T_mc);
  u64 T_keep = 0ULL; f64 wsum = 0.0;
  u64 t = 0ULL;
  while (t < T_mc) {
    if (st->mc_best_w[t] >= 1e-5) {
      if (T_keep != t) {
        st->mc_best_w[T_keep] = st->mc_best_w[t];
        st->mc_fit_lo[T_keep] = st->mc_fit_lo[t];
        u64 a = 0ULL;
        while (a < m) {
          psd->mc_etas[T_keep * m + a] = psd->mc_etas[t * m + a];
          psd->mc_c_hi[T_keep * m + a] = psd->mc_c_hi[t * m + a];
          a = a + 1ULL;
        }
      }
      wsum = wsum + st->mc_best_w[T_keep];
      T_keep = T_keep + 1ULL;
    }
    t = t + 1ULL;
  }
  if (T_keep < 2ULL || !(wsum > 0.0)) { return; }
  u64 m_sum = 0ULL; u64 max_t = 0ULL; u64 max_m = 0ULL;
  t = 0ULL;
  while (t < T_keep) {
    u64 mt = (u64)((st->mc_best_w[t] / wsum) * (f64)L0C1_WEIGHT_ONE);
    if (mt < 1ULL) { mt = 1ULL; }
    if (mt > L0C1_WEIGHT_ONE - T_keep) { mt = L0C1_WEIGHT_ONE - T_keep; }
    st->mc_w_int[t] = mt; m_sum = m_sum + mt;
    if (mt > max_m) { max_m = mt; max_t = t; }
    t = t + 1ULL;
  }
  if (m_sum < L0C1_WEIGHT_ONE) {
    st->mc_w_int[max_t] = st->mc_w_int[max_t] + (L0C1_WEIGHT_ONE - m_sum);
  } else if (m_sum > L0C1_WEIGHT_ONE && st->mc_w_int[max_t] > (m_sum - L0C1_WEIGHT_ONE) + 1ULL) {
    st->mc_w_int[max_t] = st->mc_w_int[max_t] - (m_sum - L0C1_WEIGHT_ONE);
  } else if (m_sum != L0C1_WEIGHT_ONE) {
    return;
  }
  f64 w_scale = c0_bits_to_f64(L0C1_WEIGHT_SCALE_BITS);
  f64 bar_fit = 0.0;
  t = 0ULL;
  while (t < T_keep) {
    f64 wt = (f64)st->mc_w_int[t] * w_scale;
    st->mc_w[t] = wt;
    bar_fit = f64_add_lo(bar_fit, f64_mul_lo(wt, st->mc_fit_lo[t]));
    t = t + 1ULL;
  }
  u64 si = 0ULL;
  while (si < st->p_surv) { st->mc_bar_c[st->surv[si]] = 0.0; si = si + 1ULL; }
  bool bc_ok = iv_is_finite(bar_fit);
  u64 a = 0ULL;
  while (a < m && bc_ok) {
    u64 ca = (u64)cols[a];
    if (assign[ca] != L0_CARD_FAST_FIXED0) {
      f64 bc = 0.0;
      t = 0ULL;
      while (t < T_keep) {
        bc = f64_add_hi(bc, f64_mul_hi(st->mc_w[t], psd->mc_c_hi[t * m + a]));
        t = t + 1ULL;
      }
      if (!iv_is_finite(bc)) { bc_ok = false; break; }
      st->mc_bar_c[ca] = bc;
    }
    a = a + 1ULL;
  }
  psd->cert_mu_out = 0.0;
  if (bc_ok && l0c_eval_cbar_dual_lower(st, assign, bar_fit, r_rem, true, &psd->cert_mu_out) &&
      iv_is_finite(st->cert.tmp_lo) && st->cert.tmp_lo > psd->best_d) {
    psd->best_d = st->cert.tmp_lo;
    psd->best_mu = psd->cert_mu_out;
    psd->best_fit = bar_fit;
    psd->best_is_mc = 1ULL;
    psd->best_T = T_keep;
    a = 0ULL;
    while (a < m) { psd->tmp_best_cb[a] = st->mc_bar_c[cols[a]]; a = a + 1ULL; }
  }
}

/* 9a. Populate scale-aware mu_grid into psd->tmp_mu_grid; returns grid size */
BWEN_FN u64 l0c_psd_fill_grid(L0CardState *st, u64 ctx_id, const u8 *assign, bool is_rich) {
  L0CardFastPsd *psd = st->psd;
  u64 k_cap = st->k_cap;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  const f64 *rho_eff = l0c_psd_rho(psd, ctx_id);
  f64 mu_hint = psd->ctxs[ctx_id].mu_hint;
  f64 k_den = (f64)((k_cap > 0ULL) ? k_cap : 1ULL);
  f64 p_scale = (iv_is_finite(st->best_P_hi) && st->best_P_hi > 1e-9 && k_cap > 0ULL)
              ? (st->best_P_hi / (f64)k_cap) : (0.1 * (1.0 + st->y2) / k_den);
  f64 lifted_sc = mu_hint;
  if (is_rich || !(lifted_sc > 1e-10)) {
    f64 sum_c = 0.0; u64 cnt_c = 0ULL;
    u64 a = 0ULL;
    while (a < m) {
      u64 ca = (u64)cols[a];
      if (assign[ca] == L0_CARD_FAST_UNDEC &&
          rho_eff[a] > 2.0 * st->prob->rho[ca] && rho_eff[a] > 1e-9) {
        f64 c0 = (st->xty[ca] * st->xty[ca]) / (2.0 * rho_eff[a]);
        if (iv_is_finite(c0) && c0 > 0.0) { sum_c = sum_c + c0; cnt_c = cnt_c + 1ULL; }
      }
      a = a + 1ULL;
    }
    if (cnt_c > 0ULL) { lifted_sc = (sum_c / (f64)cnt_c) * 1.5; }
    if (!(lifted_sc > 1e-8)) { lifted_sc = p_scale; }
  }
  f64 *g = psd->tmp_mu_grid;
  if (is_rich) {
    g[0] = lifted_sc; g[1] = lifted_sc * 0.2; g[2] = lifted_sc * 5.0;
    g[3] = p_scale * 0.5; g[4] = p_scale * 0.15; g[5] = p_scale * 0.05;
    g[6] = p_scale * 0.015;
    g[7] = (st->ev_mu_used > 1e-8) ? st->ev_mu_used : (p_scale * 0.005);
    g[8] = p_scale * 0.003;
    return 9ULL;
  }
  g[0] = (mu_hint > 1e-10) ? mu_hint : (p_scale * 0.15);
  g[1] = (st->ev_mu_used > 1e-10) ? st->ev_mu_used : (p_scale * 0.05);
  g[2] = p_scale * 0.05;
  return 3ULL;
}

/* 9b. Record a certified cur_eta cut into psd->best_* and optional multicut pool */
BWEN_FN u64 l0c_psd_record_cut(L0CardState *st, u64 ctx_id, u64 T_mc, bool use_mc) {
  L0CardFastPsd *psd = st->psd;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  const f64 *cur_eta = psd->tmp_cur_eta;
  if (psd->cert_d_lo_out > psd->best_d) {
    psd->best_d = psd->cert_d_lo_out;
    psd->best_mu = psd->cert_mu_out;
    psd->best_fit = psd->cert_fit_lo_out;
    u64 a = 0ULL;
    while (a < m) {
      psd->tmp_best_eta[a] = cur_eta[a];
      psd->tmp_best_cb[a] = st->mc_bar_c[cols[a]];
      a = a + 1ULL;
    }
  }
  if (use_mc && T_mc < L0_CARD_FAST_MAX_CUTS) {
    u64 a = 0ULL;
    while (a < m) {
      psd->mc_etas[T_mc * m + a] = cur_eta[a];
      psd->mc_c_hi[T_mc * m + a] = st->mc_bar_c[cols[a]];
      a = a + 1ULL;
    }
    psd->mc_fit_lo[T_mc] = psd->cert_fit_lo_out;
    return T_mc + 1ULL;
  }
  return T_mc;
}

/* 9c. Commit best PSD dual (save emit etas/weights, prune or run OP_PSD_SCREEN) */
BWEN_FN bool l0c_psd_commit_eval(L0CardState *st, u64 ctx_id, u8 *assign, bool allow_screen) {
  L0CardFastPsd *psd = st->psd;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  f64 best_d = psd->best_d;
  f64 best_mu = psd->best_mu;
  f64 best_fit = psd->best_fit;
  bool best_is_mc = (psd->best_is_mc != 0ULL);
  u64 best_T = psd->best_T;
  bool improved = (!iv_is_finite(st->ev_D_lo) || best_d > st->ev_D_lo);
  f64 cutoff = st->cutoff_P_hi;
  f64 tol_eff = l0c_tol_eff(st, cutoff);
  bool can_prune = (st->pool_len == st->pool_m && iv_is_finite(cutoff));
  f64 gap_psd = can_prune ? f64_sub_hi(cutoff, best_d) : iv_pinf();
  bool pruned = can_prune && iv_is_finite(gap_psd) && (gap_psd <= tol_eff);
  if (!improved && !pruned) { return false; }

  u32 saved_eta_off = 0xFFFFFFFFu;
  u32 saved_w_off = 0xFFFFFFFFu;
  if (st->emit_enabled != 0ULL) {
    if (best_is_mc) {
      if (st->emit_mc_w_len + best_T <= st->emit_mc_w_cap) {
        saved_eta_off = l0c_psd_emit_save_eta(st, best_T, m, psd->mc_etas);
        if (saved_eta_off != 0xFFFFFFFFu) {
          saved_w_off = (u32)st->emit_mc_w_len;
          u64 t = 0ULL;
          while (t < best_T) {
            st->emit_mc_weights[(u64)saved_w_off + t] = st->mc_w_int[t];
            t = t + 1ULL;
          }
          st->emit_mc_w_len = st->emit_mc_w_len + best_T;
        }
      }
    } else {
      saved_eta_off = l0c_psd_emit_save_eta(st, 1ULL, m, psd->tmp_best_eta);
    }
    if (saved_eta_off == 0xFFFFFFFFu) { return false; }
  }
  st->ev_D_lo = best_d;
  if (best_d > st->ev_D_fast) { st->ev_D_fast = best_d; }
  psd->ev_use_ctx = (u8)ctx_id;
  psd->ev_is_mc = best_is_mc ? 1u : 0u;
  psd->ev_eta_off = saved_eta_off;
  psd->ev_mc_T = (u32)best_T;
  psd->ev_mc_w_off = saved_w_off;
  psd->ev_mu = best_mu;
  if (pruned) {
    if (best_d < st->min_leaf_D_lo) { st->min_leaf_D_lo = best_d; }
    if (best_d < st->min_prune_D_lo) { st->min_prune_D_lo = best_d; }
    st->ev_pruned = best_is_mc ? 5ULL : 4ULL;
    psd->prunes = psd->prunes + 1ULL;
    return true;
  }
  if (allow_screen && (st->flags & L0_CARD_FAST_FLAG_SCREEN) != 0ULL &&
      can_prune && iv_is_finite(gap_psd) && gap_psd >= 0.0) {
    u64 si = 0ULL;
    while (si < st->p_surv) { st->mc_bar_c[st->surv[si]] = 0.0; si = si + 1ULL; }
    u64 a = 0ULL;
    while (a < m) { st->mc_bar_c[cols[a]] = psd->tmp_best_cb[a]; a = a + 1ULL; }
    u32 scr_w_off = saved_w_off;
    bool scr_w_ok = true;
    if (st->emit_enabled != 0ULL && !best_is_mc) {
      if (st->emit_mc_w_len + 1ULL <= st->emit_mc_w_cap) {
        scr_w_off = (u32)st->emit_mc_w_len;
        st->emit_mc_weights[scr_w_off] = L0C1_WEIGHT_ONE;
        st->emit_mc_w_len = st->emit_mc_w_len + 1ULL;
      } else { scr_w_ok = false; }
    }
    if (scr_w_ok) {
      u32 old_sh = st->ev_scr_head; u32 old_st = st->ev_scr_tail;
      st->ev_scr_head = psd->ev_scr_head; st->ev_scr_tail = psd->ev_scr_tail;
      st->scr_th_slot = 0xFFFFFFFFu; st->scr_mc_T = (u32)best_T; st->scr_mc_w_off = scr_w_off;
      u64 nf = l0c_screen_from_cbar(st, assign, best_fit, gap_psd, best_mu, (u64)L0_EMIT_SCR_PSD);
      psd->ev_scr_head = st->ev_scr_head; psd->ev_scr_tail = st->ev_scr_tail;
      st->ev_scr_head = old_sh; st->ev_scr_tail = old_st;
      if (nf > 0ULL) { psd->screens = psd->screens + nf; }
    }
  }
  return true;
}

/* 9d. Evaluate subspace PSD dual using ctx_id; returns true if ev_D_lo improved or pruned */
BWEN_FN bool l0c_psd_eval_ctx(L0CardState *st, u64 ctx_id, u8 *assign, u64 k1,
                              bool is_rich, bool allow_screen) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL || ctx_id >= psd->ctx_cnt || k1 > st->k_cap) { return false; }
  u64 r_rem = st->k_cap - k1;
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  const f64 *L = l0c_psd_L(psd, ctx_id);
  psd->evals = psd->evals + 1ULL;
  u64 n_try = l0c_psd_fill_grid(st, ctx_id, assign, is_rich);
  psd->best_d = iv_ninf(); psd->best_mu = 0.0; psd->best_fit = iv_ninf();
  psd->best_is_mc = 0ULL; psd->best_T = 1ULL;
  u64 T_mc = 0ULL;
  bool use_mc = is_rich && ((st->flags & L0_CARD_FAST_FLAG_EL0PS4) != 0ULL);
  u64 ti = 0ULL;
  while (ti < n_try) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    if (l0c_psd_solve_eta(st, ctx_id, assign, psd->tmp_mu_grid[ti], psd->tmp_cur_eta) &&
        l0c_psd_certify_eta(st, ctx_id, assign, r_rem, psd->tmp_cur_eta)) {
      T_mc = l0c_psd_record_cut(st, ctx_id, T_mc, use_mc);
    }
    ti = ti + 1ULL;
  }
  if (is_rich && st->pool_len > 0ULL && l0c_time_exceeded(st) == 0ULL) {
    u64 k = 0ULL;
    while (k < m) { psd->tmp_cur_eta[k] = 0.0; k = k + 1ULL; }
    u64 a = 0ULL;
    while (a < m) {
      f64 ba = st->beta_best[cols[a]];
      if (ba != 0.0 && assign[cols[a]] != L0_CARD_FAST_FIXED0) {
        const f64 *la = L + a * m;
        k = 0ULL;
        while (k <= a) { psd->tmp_cur_eta[k] = psd->tmp_cur_eta[k] + la[k] * ba; k = k + 1ULL; }
      }
      a = a + 1ULL;
    }
    if (l0c_psd_certify_eta(st, ctx_id, assign, r_rem, psd->tmp_cur_eta)) {
      T_mc = l0c_psd_record_cut(st, ctx_id, T_mc, use_mc);
    }
  }
  if (use_mc && T_mc >= 2ULL && l0c_time_exceeded(st) == 0ULL) {
    l0c_psd_eval_mc(st, ctx_id, assign, r_rem, T_mc);
  }
  if (!iv_is_finite(psd->best_d)) { return false; }
  if (is_rich && psd->best_mu > 1e-10) { psd->ctxs[ctx_id].mu_hint = psd->best_mu; }
  return l0c_psd_commit_eval(st, ctx_id, assign, allow_screen);
}

/* 10a. Build subspace Gram G_S = X_S^T X_S; returns eps_reg and writes psd->build_max_rho */
BWEN_FN f64 l0c_psd_build_gram(L0CardState *st, u64 m, u64 col_off, u64 mat_off) {
  const BwenProb *prob = st->prob;
  L0CardFastPsd *psd = st->psd;
  u64 n = prob->n; u64 p = prob->p;
  const u32 *cols = psd->cols_arena + col_off;
  f64 *G = psd->mat_arena + mat_off + m * m;
  f64 max_rho = 0.0; f64 tr_avg = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    u64 ca = (u64)cols[a];
    if (prob->rho[ca] > max_rho) { max_rho = prob->rho[ca]; }
    G[a * m + a] = st->col_norm2[ca];
    tr_avg = tr_avg + st->col_norm2[ca];
    if (st->full_gram != 0ULL) {
      const f64 *ga = st->G_mat + ca * p;
      u64 b = a + 1ULL;
      while (b < m) { f64 d = ga[cols[b]]; G[a * m + b] = d; G[b * m + a] = d; b = b + 1ULL; }
    } else {
      const f64 *xa = prob->X + ca * n;
      u64 b = a + 1ULL;
      while (b + 4ULL <= m) {
        st->tmp4_idx[0] = cols[b]; st->tmp4_idx[1] = cols[b + 1ULL];
        st->tmp4_idx[2] = cols[b + 2ULL]; st->tmp4_idx[3] = cols[b + 3ULL];
        l0c_dot4_indexed(prob->X, st->tmp4_idx, xa, n, st->tmp4);
        u64 tt = 0ULL;
        while (tt < 4ULL) {
          G[a * m + (b + tt)] = st->tmp4[tt];
          G[(b + tt) * m + a] = st->tmp4[tt];
          tt = tt + 1ULL;
        }
        b = b + 4ULL;
      }
      while (b < m) {
        f64 d = l0c_dot(xa, prob->X + (u64)cols[b] * n, n);
        G[a * m + b] = d; G[b * m + a] = d;
        b = b + 1ULL;
      }
    }
    a = a + 1ULL;
  }
  psd->build_max_rho = max_rho;
  tr_avg = tr_avg / (f64)m;
  return 1e-8 * ((tr_avg > 1e-12) ? tr_avg : 1.0);
}

/* 10b. Regularized Cholesky, inverse, diagonal target B_diag & power-iter scale (0.0 on fail) */
BWEN_FN f64 l0c_psd_diag_target(L0CardState *st, u64 m, u64 mat_off, f64 eps_reg) {
  L0CardFastPsd *psd = st->psd;
  f64 *L = psd->mat_arena + mat_off;
  f64 *G = L + m * m;
  f64 *b0_d = L + 2ULL * m * m + m;
  f64 *U = psd->U_scratch;
  u64 a = 0ULL;
  while (a < m) { G[a * m + a] = G[a * m + a] + eps_reg; a = a + 1ULL; }
  bool reg_ok = l0c_psd_dense_chol(G, m, L);
  a = 0ULL;
  while (a < m) { G[a * m + a] = G[a * m + a] - eps_reg; a = a + 1ULL; }
  if (!reg_ok) { return 0.0; }
  u64 idx = 0ULL;
  while (idx < m * m) { U[idx] = 0.0; idx = idx + 1ULL; }
  u64 b = 0ULL;
  while (b < m) {
    U[b * m + b] = (L[b * m + b] > 1e-18) ? (1.0 / L[b * m + b]) : 0.0;
    a = b + 1ULL;
    while (a < m) {
      f64 sum = 0.0; const f64 *la = L + a * m; u64 k = b;
      while (k < a) { sum = sum + la[k] * U[k * m + b]; k = k + 1ULL; }
      U[a * m + b] = (la[a] > 1e-18) ? (-sum / la[a]) : 0.0;
      a = a + 1ULL;
    }
    b = b + 1ULL;
  }
  a = 0ULL;
  while (a < m) {
    b = 0ULL;
    while (b < m) { L[b * m + a] = U[a * m + b]; b = b + 1ULL; }
    a = a + 1ULL;
  }
  f64 *b0_h = psd->a_lo;
  f64 ok_thr = 1e4 * eps_reg;
  u64 n_ok = 0ULL; f64 max_b0 = 0.0;
  a = 0ULL;
  while (a < m) {
    f64 md = l0c_dot(L + a * m + a, L + a * m + a, m - a);
    if (md > 1e-30 && (1.0 / md) > ok_thr) {
      b0_d[a] = 1.0 / md; b0_h[a] = c0_f64_sqrt(b0_d[a]);
      if (b0_d[a] > max_b0) { max_b0 = b0_d[a]; }
      n_ok = n_ok + 1ULL;
    } else { b0_d[a] = 0.0; b0_h[a] = 0.0; }
    a = a + 1ULL;
  }
  if (n_ok == 0ULL) { return 0.0; }
  f64 *v = psd->eta_tmp; f64 *w = psd->a_hi; f64 *z_tmp = psd->tmp_beta;
  f64 vn = 0.0;
  a = 0ULL;
  while (a < m) {
    v[a] = (b0_h[a] > 0.0) ? (1.0 + 0.01 * (f64)(a % 7ULL)) : 0.0;
    vn = vn + v[a] * v[a]; a = a + 1ULL;
  }
  vn = c0_f64_sqrt(vn);
  a = 0ULL;
  while (a < m) { v[a] = v[a] / vn; a = a + 1ULL; }
  f64 lmax = 1.0; u64 pit = 0ULL;
  while (pit < 18ULL) {
    a = 0ULL;
    while (a < m) { w[a] = b0_h[a] * v[a]; z_tmp[a] = 0.0; a = a + 1ULL; }
    a = 0ULL;
    while (a < m) {
      f64 wa = w[a];
      if (wa != 0.0) {
        const f64 *la = L + a * m; u64 r = a;
        while (r < m) { z_tmp[r] = z_tmp[r] + la[r] * wa; r = r + 1ULL; }
      }
      a = a + 1ULL;
    }
    f64 nrm2 = 0.0; a = 0ULL;
    while (a < m) {
      f64 nv = (b0_h[a] > 0.0) ? (b0_h[a] * l0c_dot(L + a * m + a, z_tmp + a, m - a)) : 0.0;
      v[a] = nv; nrm2 = nrm2 + nv * nv; a = a + 1ULL;
    }
    lmax = c0_f64_sqrt(nrm2);
    if (!(lmax > 1e-18)) { return 0.0; }
    a = 0ULL;
    while (a < m) { v[a] = v[a] / lmax; a = a + 1ULL; }
    pit = pit + 1ULL;
  }
  f64 scale = 0.88 / lmax;
  if (scale * max_b0 < 2.0 * psd->build_max_rho && scale * max_b0 < 1e-4) { return 0.0; }
  return scale;
}

/* 10c. Factor (G_S - scale * diag(b0_d)) = L L^T and certify 1-pass SDD AM-GM split */
BWEN_FN bool l0c_psd_cert_sdd(L0CardState *st, u64 m, u64 col_off, u64 mat_off, f64 scale) {
  const BwenProb *prob = st->prob;
  L0CardFastPsd *psd = st->psd;
  const u32 *cols = psd->cols_arena + col_off;
  f64 *L = psd->mat_arena + mat_off;
  f64 *G = L + m * m;
  f64 *rho_eff = L + 2ULL * m * m;
  f64 *B_diag = rho_eff + m;
  f64 *L_norm = B_diag + m;
  f64 *U = psd->U_scratch;
  bool chol_ok = false; u64 bt = 0ULL;
  while (bt < 8ULL) {
    u64 idx = 0ULL;
    while (idx < m * m) { U[idx] = G[idx]; idx = idx + 1ULL; }
    u64 a = 0ULL;
    while (a < m) { U[a * m + a] = U[a * m + a] - scale * B_diag[a]; a = a + 1ULL; }
    if (l0c_psd_dense_chol(U, m, L)) { chol_ok = true; break; }
    scale = scale * 0.65; bt = bt + 1ULL;
  }
  if (!chol_ok) { return false; }
  f64 *row_err = psd->a_lo;
  u64 a = 0ULL;
  while (a < m) {
    row_err[a] = 0.0;
    B_diag[a] = scale * B_diag[a];
    if (!iv_norm2_sq_f64(L + a * m, a + 1ULL, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      return false;
    }
    L_norm[a] = f64_sqrt_hi(st->cert.tmp_hi);
    a = a + 1ULL;
  }
  f64 mf = (f64)m; f64 m_nu = f64_mul_hi(mf, iv_u()); f64 m_den = f64_sub_lo(1.0, m_nu);
  if (!(m_den > 0.0)) { return false; }
  f64 m_coeff = f64_div_hi(m_nu, m_den);
  f64 m_eta = f64_div_hi(f64_mul_hi(mf, iv_eta()), m_den);
  u64 n = prob->n;
  a = 0ULL;
  while (a < m) {
    u64 ca = (u64)cols[a];
    const f64 *xa = prob->X + ca * n;
    const f64 *la = L + a * m;
    f64 nc_ga = f64_mul_hi(st->n_coeff_hi, st->col_norm_iv_hi[ca]);
    f64 mc_la = f64_mul_hi(m_coeff, L_norm[a]);
    u64 b = a;
    while (b < m) {
      u64 cb = (u64)cols[b];
      f64 g_err = f64_add_hi(f64_mul_hi(nc_ga, st->col_norm_iv_hi[cb]), st->eta_n);
      f64 g_lo = 0.0;
      f64 g_hi = 0.0;
      if (st->emit_enabled != 0ULL) {
        if (!iv_dot_norm_f64(xa, prob->X + cb * n, n, g_err,
                             &st->cert.tmp_lo, &st->cert.tmp_hi)) {
          return false;
        }
        g_lo = st->cert.tmp_lo;
        g_hi = st->cert.tmp_hi;
      } else {
        g_lo = f64_sub_lo(G[a * m + b], g_err);
        g_hi = f64_add_hi(G[a * m + b], g_err);
      }
      f64 m_val = l0c_dot(la, L + b * m, a + 1ULL);
      U[a * m + b] = m_val; U[b * m + a] = m_val;
      f64 m_err = f64_add_hi(f64_mul_hi(mc_la, L_norm[b]), m_eta);
      if (!iv_dot_norm_f64(la, L + b * m, a + 1ULL, m_err, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        return false;
      }
      f64 b_ab = (a == b) ? B_diag[a] : 0.0;
      f64 d_lo = f64_sub_lo(f64_sub_lo(g_lo, b_ab), st->cert.tmp_hi);
      f64 d_hi = f64_sub_hi(f64_sub_hi(g_hi, b_ab), st->cert.tmp_lo);
      f64 e_ab = iv_max(iv_abs(d_lo), iv_abs(d_hi));
      if (!iv_is_finite(e_ab)) { return false; }
      row_err[a] = f64_add_hi(row_err[a], e_ab);
      if (b > a) { row_err[b] = f64_add_hi(row_err[b], e_ab); }
      b = b + 1ULL;
    }
    a = a + 1ULL;
  }
  u64 idx = 0ULL;
  while (idx < m * m) { G[idx] = U[idx]; idx = idx + 1ULL; }
  f64 max_lift = 0.0;
  a = 0ULL;
  while (a < m) {
    u64 ca = (u64)cols[a];
    f64 r_eff = f64_sub_lo(f64_add_lo(prob->rho[ca], B_diag[a]), row_err[a]);
    if (!iv_is_finite(r_eff) || !(r_eff >= 0.0)) { return false; }
    rho_eff[a] = r_eff;
    f64 gain = r_eff - prob->rho[ca];
    if (gain > max_lift) { max_lift = gain; }
    a = a + 1ULL;
  }
  return max_lift > 1e-5;
}

/* 11. Run OP_PSD_SCREEN on committed PSD context (post self-gating) */
BWEN_FN void l0c_psd_post_screen(L0CardState *st, u64 ctx_id, u8 *assign, u64 k1) {
  L0CardFastPsd *psd = st->psd;
  if (st->ev_pruned != 0ULL || (st->flags & L0_CARD_FAST_FLAG_SCREEN) == 0ULL ||
      st->pool_len != st->pool_m || !iv_is_finite(st->cutoff_P_hi) ||
      !iv_is_finite(st->ev_D_lo)) {
    return;
  }
  f64 gap_p = f64_sub_hi(st->cutoff_P_hi, st->ev_D_lo);
  if (!iv_is_finite(gap_p) || !(gap_p >= 0.0)) { return; }
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const u32 *cols = l0c_psd_cols(psd, ctx_id);
  u64 T_s = (psd->ev_is_mc != 0u) ? (u64)psd->ev_mc_T : 1ULL;
  u32 scr_w_off = psd->ev_mc_w_off;
  if (st->emit_enabled != 0ULL && psd->ev_is_mc == 0u) {
    if (st->emit_mc_w_len + 1ULL <= st->emit_mc_w_cap) {
      scr_w_off = (u32)st->emit_mc_w_len;
      st->emit_mc_weights[scr_w_off] = L0C1_WEIGHT_ONE;
      st->emit_mc_w_len = st->emit_mc_w_len + 1ULL;
    } else { return; }
  }
  f64 scr_fit = psd->best_fit; f64 scr_gap = gap_p; f64 scr_mu = psd->ev_mu;
  bool ready = false;
  if (psd->ev_is_mc == 0u) {
    const f64 *eta_ptr = (st->emit_enabled != 0ULL && psd->ev_eta_off != 0xFFFFFFFFu)
      ? (psd->emit_etas + psd->ev_eta_off) : psd->tmp_best_eta;
    if (l0c_psd_certify_eta(st, ctx_id, assign, st->k_cap - k1, eta_ptr)) {
      scr_fit = psd->cert_fit_lo_out;
      scr_gap = f64_sub_hi(st->cutoff_P_hi, psd->cert_d_lo_out);
      scr_mu = psd->cert_mu_out;
      ready = iv_is_finite(scr_gap) && (scr_gap >= 0.0);
    }
  } else if (T_s >= 2ULL && st->emit_enabled == 0ULL) {
    u64 si2 = 0ULL;
    while (si2 < st->p_surv) { st->mc_bar_c[st->surv[si2]] = 0.0; si2 = si2 + 1ULL; }
    u64 aa = 0ULL;
    while (aa < m) { st->mc_bar_c[cols[aa]] = psd->tmp_best_cb[aa]; aa = aa + 1ULL; }
    ready = true;
  } else if (T_s >= 2ULL && psd->ev_eta_off != 0xFFFFFFFFu && scr_w_off != 0xFFFFFFFFu) {
    f64 w_scale = c0_bits_to_f64(L0C1_WEIGHT_SCALE_BITS);
    f64 bar_fit = 0.0;
    f64 *acc_c = psd->tmp_beta;
    u64 aa = 0ULL;
    while (aa < m) { acc_c[aa] = 0.0; aa = aa + 1ULL; }
    bool mc_ok = true; u64 tt = 0ULL;
    while (tt < T_s && mc_ok) {
      f64 wt = (f64)st->emit_mc_weights[(u64)scr_w_off + tt] * w_scale;
      if (!l0c_psd_certify_eta(st, ctx_id, assign, st->k_cap - k1,
                               psd->emit_etas + psd->ev_eta_off + tt * m)) {
        mc_ok = false; break;
      }
      bar_fit = f64_add_lo(bar_fit, f64_mul_lo(wt, psd->cert_fit_lo_out));
      aa = 0ULL;
      while (aa < m) {
        acc_c[aa] = f64_add_hi(acc_c[aa], f64_mul_hi(wt, st->mc_bar_c[cols[aa]]));
        aa = aa + 1ULL;
      }
      tt = tt + 1ULL;
    }
    if (mc_ok && iv_is_finite(bar_fit)) {
      u64 si2 = 0ULL;
      while (si2 < st->p_surv) { st->mc_bar_c[st->surv[si2]] = 0.0; si2 = si2 + 1ULL; }
      aa = 0ULL;
      while (aa < m) { st->mc_bar_c[cols[aa]] = acc_c[aa]; aa = aa + 1ULL; }
      psd->cert_mu_out = psd->ev_mu;
      if (l0c_eval_cbar_dual_lower(st, assign, bar_fit, st->k_cap - k1, false,
                                   &psd->cert_mu_out)) {
        scr_fit = bar_fit;
        scr_gap = f64_sub_hi(st->cutoff_P_hi, st->cert.tmp_lo);
        scr_mu = psd->cert_mu_out;
        ready = iv_is_finite(scr_gap) && (scr_gap >= 0.0);
      }
    }
  }
  if (ready) {
    u32 old_sh = st->ev_scr_head; u32 old_st = st->ev_scr_tail;
    st->ev_scr_head = psd->ev_scr_head; st->ev_scr_tail = psd->ev_scr_tail;
    st->scr_th_slot = 0xFFFFFFFFu; st->scr_mc_T = (u32)T_s; st->scr_mc_w_off = scr_w_off;
    u64 nf = l0c_screen_from_cbar(st, assign, scr_fit, scr_gap, scr_mu, (u64)L0_EMIT_SCR_PSD);
    psd->ev_scr_head = st->ev_scr_head; psd->ev_scr_tail = st->ev_scr_tail;
    st->ev_scr_head = old_sh; st->ev_scr_tail = old_st;
    if (nf > 0ULL) { psd->screens = psd->screens + nf; }
  }
}

/* 12. Try creating & self-gating a new Subspace SDD AM-GM PSD context; sets psd->last_tried_m */
BWEN_FN u8 l0c_psd_try_create(L0CardState *st, u8 *assign, u64 k1, u64 depth,
                              u16 parent_tried_m, bool allow_screen) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL) { return L0_PSD_NO_CTX; }
  psd->last_tried_m = parent_tried_m;
  if ((st->flags & L0_CARD_FAST_FLAG_DEPTH_PSD) == 0ULL || st->ev_pruned != 0ULL ||
      psd->m_cap < 2ULL || psd->ctx_cnt >= L0_PSD_MAX_CTXS ||
      l0c_time_exceeded(st) != 0ULL) {
    return L0_PSD_NO_CTX;
  }
  u64 n = st->prob->n; u64 p = st->prob->p;
  u64 m = 0ULL; u64 j = 0ULL;
  while (j < p) {
    if (assign[j] != L0_CARD_FAST_FIXED0) {
      if (m >= psd->m_cap) { return L0_PSD_NO_CTX; }
      st->mc_cands[m] = (u32)j; m = m + 1ULL;
    }
    j = j + 1ULL;
  }
  if (m < 2ULL || m > n || m > L0_PSD_MAX_M) { return L0_PSD_NO_CTX; }
  psd->eligible_nodes = psd->eligible_nodes + 1ULL;
  if (parent_tried_m > 0u && m > ((u64)parent_tried_m * 3ULL) / 4ULL) {
    return L0_PSD_NO_CTX;
  }
  bool is_root = (depth == 0ULL);
  if (!is_root) {
    if (psd->depth_inits >= 6ULL) { return L0_PSD_NO_CTX; }
    f64 budget_ms = (st->max_time_us > 0ULL) ? (0.08 * ((f64)st->max_time_us / 1000.0)) : 120.0;
    if (budget_ms < 25.0) { budget_ms = 25.0; }
    if (psd->setup_ms >= budget_ms) { return L0_PSD_NO_CTX; }
    if (m > 384ULL || (m > 256ULL && (depth > 2ULL || psd->big_interior_tries >= 2ULL))) {
      return L0_PSD_NO_CTX;
    }
  }
  u64 mat_need = 2ULL * m * m + 4ULL * m;
  if (psd->col_len + m > psd->col_cap || psd->mat_len + mat_need > psd->mat_cap) {
    return L0_PSD_NO_CTX;
  }
  if (!is_root && m > 256ULL) { psd->big_interior_tries = psd->big_interior_tries + 1ULL; }
  psd->attempts = psd->attempts + 1ULL;
  u64 t0 = l0c_now_us();
  u64 ctx_id = psd->ctx_cnt; u64 col_off = psd->col_len; u64 mat_off = psd->mat_len;
  u32 *cols = psd->cols_arena + col_off;
  u64 a = 0ULL;
  while (a < m) { cols[a] = st->mc_cands[a]; a = a + 1ULL; }

  f64 eps_reg = l0c_psd_build_gram(st, m, col_off, mat_off);
  f64 scale = l0c_psd_diag_target(st, m, mat_off, eps_reg);
  bool ok = (scale > 0.0) && l0c_psd_cert_sdd(st, m, col_off, mat_off, scale);
  psd->setup_ms = psd->setup_ms + (f64)(l0c_now_us() - t0) / 1000.0;
  if (!ok) { psd->last_tried_m = (u16)m; return L0_PSD_NO_CTX; }

  L0CardPsdCtx *cx = &psd->ctxs[ctx_id];
  cx->owner_nid = 0xFFFFFFFFu; cx->m = (u32)m;
  cx->col_off = (u32)col_off; cx->mat_off = (u32)mat_off;
  cx->mu_hint = 0.0; cx->needed = 0u; cx->pad0 = 0u; cx->pad1 = 0u; cx->pad2 = 0u;
  psd->ctx_cnt = ctx_id + 1ULL; psd->col_len = col_off + m; psd->mat_len = mat_off + mat_need;

  f64 prev_d = st->ev_D_lo; f64 prev_df = st->ev_D_fast;
  u64 save_fix_len = st->fix_len;
  u32 save_ps_h = psd->ev_scr_head; u32 save_ps_t = psd->ev_scr_tail;
  u64 save_eta_len = psd->emit_eta_len;
  u64 save_mcw_len = st->emit_mc_w_len; u64 save_scr_len = st->emit_scr_len;
  bool lifted = l0c_psd_eval_ctx(st, ctx_id, assign, k1, is_root, false);
  f64 min_lift = is_root ? 1e-5 : 5e-4;
  bool good_lift = lifted && (st->ev_pruned != 0ULL || !iv_is_finite(prev_d) ||
                              st->ev_D_lo > prev_d + min_lift * (1.0 + iv_abs(prev_d)));
  if (!good_lift) {
    psd->ctx_cnt = ctx_id; psd->col_len = col_off; psd->mat_len = mat_off;
    st->fix_len = save_fix_len; psd->ev_scr_head = save_ps_h; psd->ev_scr_tail = save_ps_t;
    psd->emit_eta_len = save_eta_len; st->emit_mc_w_len = save_mcw_len;
    st->emit_scr_len = save_scr_len; st->ev_D_lo = prev_d; st->ev_D_fast = prev_df;
    psd->ev_use_ctx = L0_PSD_NO_CTX; psd->last_tried_m = (u16)m;
    return L0_PSD_NO_CTX;
  }
  if (allow_screen) { l0c_psd_post_screen(st, ctx_id, assign, k1); }
  if (psd->inits == 0ULL) {
    psd->first_depth = (i64)depth; psd->first_m = m; psd->min_m = m;
  } else {
    if ((i64)depth < psd->first_depth) { psd->first_depth = (i64)depth; }
    if (m < psd->min_m) { psd->min_m = m; }
  }
  psd->inits = psd->inits + 1ULL;
  if (is_root) { psd->root_init = 1ULL; }
  else { psd->depth_inits = psd->depth_inits + 1ULL; }
  return (u8)ctx_id;
}

/* 13. Emit OP_NODE_PSD (tag 18) for ctx_id */
BWEN_FN bool l0c_psd_emit_node(const L0CardState *st, u64 ctx_id, u64 *w,
                               u64 cap_w, u64 *pos_io, u64 *nev_io) {
  const L0CardFastPsd *psd = st->psd;
  if (psd == NULL || ctx_id >= psd->ctx_cnt) { return false; }
  u64 m = (u64)psd->ctxs[ctx_id].m;
  const f64 *L = l0c_psd_L(psd, ctx_id);
  const f64 *B_diag = l0c_psd_B(psd, ctx_id);
  u64 tri = (m * (m + 1ULL)) / 2ULL;
  u64 pos = *pos_io;
  if (pos + 1ULL + m + tri > cap_w) { return false; }
  w[pos] = L0C1_OP_NODE_PSD; pos = pos + 1ULL;
  u64 a = 0ULL;
  while (a < m) { w[pos] = c0_f64_to_bits(B_diag[a]); pos = pos + 1ULL; a = a + 1ULL; }
  a = 0ULL;
  while (a < m) {
    const f64 *la = L + a * m;
    u64 b = 0ULL;
    while (b <= a) { w[pos] = c0_f64_to_bits(la[b]); pos = pos + 1ULL; b = b + 1ULL; }
    a = a + 1ULL;
  }
  *pos_io = pos; *nev_io = *nev_io + 1ULL;
  return true;
}

/* 14. Emit OP_PSD_PRUNE (tag 19) or OP_PSD_MC_PRUNE (tag 20) for tree node nid */
BWEN_FN bool l0c_psd_emit_prune(const L0CardState *st, u32 nid, u64 *w,
                                u64 cap_w, u64 *pos_io, u64 *nev_io) {
  const L0CardFastPsd *psd = st->psd;
  if (psd == NULL || psd->emit_meta == NULL) { return false; }
  const L0CardEmitMeta *em = &st->emit_meta[nid];
  const L0CardEmitPsdMeta *pm = &psd->emit_meta[nid];
  if (pm->use_ctx == L0_PSD_NO_CTX || (u64)pm->use_ctx >= psd->ctx_cnt ||
      pm->eta_off == 0xFFFFFFFFu) {
    return false;
  }
  u64 m = (u64)psd->ctxs[(u64)pm->use_ctx].m;
  bool is_mc = (pm->is_mc != 0u);
  u64 T = is_mc ? (u64)em->mc_T : 1ULL;
  u64 pos = *pos_io;
  if (T == 0ULL || T > L0_CARD_FAST_MAX_CUTS) { return false; }
  if (is_mc) {
    if (em->mc_w_off == 0xFFFFFFFFu || pos + 3ULL + T + T * m > cap_w) { return false; }
    w[pos] = L0C1_OP_PSD_MC_PRUNE; pos = pos + 1ULL;
    w[pos] = c0_f64_to_bits(em->mc_mu); pos = pos + 1ULL;
    w[pos] = T; pos = pos + 1ULL;
    u64 t = 0ULL;
    while (t < T) {
      w[pos] = st->emit_mc_weights[(u64)em->mc_w_off + t]; pos = pos + 1ULL; t = t + 1ULL;
    }
  } else {
    if (pos + 2ULL + m > cap_w) { return false; }
    w[pos] = L0C1_OP_PSD_PRUNE; pos = pos + 1ULL;
    w[pos] = c0_f64_to_bits(em->mc_mu); pos = pos + 1ULL;
  }
  const f64 *et = psd->emit_etas + pm->eta_off;
  u64 tot = T * m; u64 i = 0ULL;
  while (i < tot) { w[pos] = c0_f64_to_bits(et[i]); pos = pos + 1ULL; i = i + 1ULL; }
  *pos_io = pos; *nev_io = *nev_io + 1ULL;
  return true;
}

/* 15. Compact BnB child/root hooks (keeps l0c_bnb_solve minimal for fast C0 elaboration) */
BWEN_FN void l0c_psd_reset_child_ev(L0CardState *st) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL) { return; }
  psd->ev_scr_head = 0xFFFFFFFFu; psd->ev_scr_tail = 0xFFFFFFFFu;
  psd->ev_use_ctx = L0_PSD_NO_CTX; psd->ev_is_mc = 0u;
  psd->ev_eta_off = 0xFFFFFFFFu; psd->ev_mc_T = 0u;
  psd->ev_mc_w_off = 0xFFFFFFFFu; psd->ev_mu = 0.0;
  psd->cur_child_ctx = L0_PSD_NO_CTX; psd->cur_child_owner = L0_PSD_NO_CTX;
  psd->cur_child_tried = 0u; psd->sv_scr_head = 0xFFFFFFFFu; psd->sv_scr_tail = 0xFFFFFFFFu;
  psd->th_save_len = st->emit_theta_len;
}

BWEN_FN bool l0c_psd_step_child(L0CardState *st, u32 par_nid, u64 eff_ck1, u64 par_depth) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL || (st->flags & L0_CARD_FAST_FLAG_DEPTH_PSD) == 0ULL) { return false; }
  u8 ctx = psd->node_ctx_id[par_nid];
  u16 tried = psd->node_tried_m[par_nid];
  u8 owner = L0_PSD_NO_CTX;
  if (ctx != L0_PSD_NO_CTX) {
    (void)l0c_psd_eval_ctx(st, (u64)ctx, st->cur_assign, eff_ck1, false, true);
  } else {
    u8 nc = l0c_psd_try_create(st, st->cur_assign, eff_ck1, par_depth + 1ULL, tried, true);
    tried = psd->last_tried_m;
    if (nc != L0_PSD_NO_CTX) { ctx = nc; owner = nc; }
  }
  psd->cur_child_ctx = ctx; psd->cur_child_owner = owner; psd->cur_child_tried = tried;
  psd->sv_scr_head = psd->ev_scr_head; psd->sv_scr_tail = psd->ev_scr_tail;
  return (psd->ev_scr_head != 0xFFFFFFFFu && st->ev_pruned == 0ULL);
}

BWEN_FN void l0c_psd_attach_leaf(L0CardState *st, u32 rec_cid) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL || psd->emit_meta == NULL || rec_cid == 0xFFFFFFFFu) { return; }
  psd->emit_meta[rec_cid].scr_head = psd->sv_scr_head;
  psd->emit_meta[rec_cid].scr_tail = psd->sv_scr_tail;
  psd->emit_meta[rec_cid].owner_ctx = psd->cur_child_owner;
  if (psd->cur_child_owner != L0_PSD_NO_CTX) {
    psd->ctxs[(u64)psd->cur_child_owner].owner_nid = rec_cid;
  }
}

BWEN_FN void l0c_psd_attach_pushed(L0CardState *st, u32 cid, u32 par_nid, bool inherited_par) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL) { return; }
  psd->node_tried_m[cid] = psd->cur_child_tried;
  psd->node_ctx_id[cid] = psd->cur_child_ctx;
  if (st->emit_enabled == 0ULL || psd->emit_meta == NULL) { return; }
  psd->emit_meta[cid].owner_ctx = psd->cur_child_owner;
  if (psd->cur_child_owner != L0_PSD_NO_CTX) {
    psd->ctxs[(u64)psd->cur_child_owner].owner_nid = cid;
  }
  if (inherited_par) {
    psd->emit_meta[cid].use_ctx = psd->emit_meta[par_nid].use_ctx;
    psd->emit_meta[cid].is_mc = psd->emit_meta[par_nid].is_mc;
    psd->emit_meta[cid].eta_off = psd->emit_meta[par_nid].eta_off;
  } else if (psd->ev_use_ctx != L0_PSD_NO_CTX && psd->ev_eta_off != 0xFFFFFFFFu) {
    if (st->ev_scr_head == 0xFFFFFFFFu && st->emit_theta_len > psd->th_save_len) {
      st->emit_theta_len = psd->th_save_len;
    }
    psd->emit_meta[cid].use_ctx = psd->ev_use_ctx;
    psd->emit_meta[cid].is_mc = psd->ev_is_mc;
    psd->emit_meta[cid].eta_off = psd->ev_eta_off;
    st->emit_meta[cid].mc_T = (u8)psd->ev_mc_T;
    st->emit_meta[cid].mc_w_off = psd->ev_mc_w_off;
    st->emit_meta[cid].mc_mu = psd->ev_mu;
  }
  psd->emit_meta[cid].scr_head = psd->ev_scr_head;
  psd->emit_meta[cid].scr_tail = psd->ev_scr_tail;
}

BWEN_FN void l0c_psd_attach_root(L0CardState *st, u32 rlid, bool is_leaf) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL) { return; }
  if (!is_leaf) {
    psd->node_tried_m[0] = 0u;
    psd->node_ctx_id[0] = psd->root_ctx;
  }
  if (st->emit_enabled == 0ULL || psd->emit_meta == NULL || rlid == 0xFFFFFFFFu) { return; }
  psd->emit_meta[rlid].owner_ctx = psd->root_ctx;
  if (!is_leaf && psd->ev_use_ctx != L0_PSD_NO_CTX && psd->ev_eta_off != 0xFFFFFFFFu) {
    psd->emit_meta[rlid].use_ctx = psd->ev_use_ctx;
    psd->emit_meta[rlid].is_mc = psd->ev_is_mc;
    psd->emit_meta[rlid].eta_off = psd->ev_eta_off;
    st->emit_meta[rlid].mc_T = (u8)psd->ev_mc_T;
    st->emit_meta[rlid].mc_w_off = psd->ev_mc_w_off;
    st->emit_meta[rlid].mc_mu = psd->ev_mu;
  }
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_DEPTH_PSD_H */
