#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_KELLEY_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_KELLEY_H

/*
 * bwen_l0_card_fast_kelley.h - Part 5 of 7 for Stage-1 fast exact L0-Card / Path / Top-M:
 *   EL0PS-4 general 1D ray scaling (signed & non-negative) + Kelley Outer-Approximation
 *   multi-cut dual bound & multi-cut reduced-cost screening with exact 2^48 dyadic simplex.
 */

#include "bwen_l0_card_fast_heur.h"

/* Evaluate fast dual at arbitrary ray scalar alpha > 0 from cached st->xtr;
 * writes conj_tot into st->cert.tmp_hi.
 */
BWEN_FN f64 l0c_eval_ray_alpha(L0CardState *st, const u8 *assign, u64 r_rem,
                               f64 ytr, f64 r2, f64 alpha) {
  const BwenProb *prob = st->prob;
  u64 ps = st->p_surv;
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) { st->cl_g[c] = -1.0; c = c + 1ULL; }
  }
  u64 g = 0ULL;
  while (g < 64ULL) { st->mp_cnt[g] = 0u; st->mp_max[g] = iv_ninf(); g = g + 1ULL; }
  f64 fixed_conj = 0.0; f64 fixed_lam0 = 0.0;
  u64 si = 0ULL;
  while (si < ps) {
    u64 j = (u64)st->surv[si];
    u8 ast = assign[j];
    st->g_scores[j] = 0.0;
    if (ast != L0_CARD_FAST_FIXED0) {
      f64 psi = l0c_fast_psi(prob, j, alpha * st->xtr[j]);
      if (!iv_is_finite(psi)) { st->cert.tmp_hi = iv_pinf(); return iv_ninf(); }
      if (ast == L0_CARD_FAST_FIXED1) {
        fixed_lam0 = fixed_lam0 + st->lam0[j];
        fixed_conj = fixed_conj + psi;
      } else {
        f64 gv = psi - st->lam0[j];
        f64 gp = (gv > 0.0) ? gv : 0.0;
        st->g_scores[j] = gp;
        if (ast >= L0_CARD_FAST_MP_BASE) {
          u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
          if (mg < 64ULL) {
            if (st->mp_cnt[mg] == 0u || gv > st->mp_max[mg]) { st->mp_max[mg] = gv; }
            st->mp_cnt[mg] = st->mp_cnt[mg] + 1u;
          }
        } else if (comp_d) {
          u32 cid = st->comp_id[j];
          if (gp > st->cl_g[cid]) { st->cl_g[cid] = gp; }
        }
      }
    }
    si = si + 1ULL;
  }
  f64 mu_opt = l0c_select_mu_topr(st, assign, r_rem);
  f64 sum_exc = 0.0;
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      if (st->cl_g[c] > mu_opt) { sum_exc = sum_exc + (st->cl_g[c] - mu_opt); }
      c = c + 1ULL;
    }
  } else {
    si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      if ((assign[j] == L0_CARD_FAST_UNDEC || assign[j] >= L0_CARD_FAST_MP_BASE) &&
          st->g_scores[j] > mu_opt) {
        sum_exc = sum_exc + (st->g_scores[j] - mu_opt);
      }
      si = si + 1ULL;
    }
  }
  f64 mp_bonus = 0.0;
  g = 0ULL;
  while (g < 64ULL) {
    if (st->mp_cnt[g] > 0u) {
      if (st->mp_max[g] < mu_opt) { mp_bonus = mp_bonus + (mu_opt - st->mp_max[g]); }
      else if (comp_d && st->mp_max[g] > mu_opt) {
        sum_exc = sum_exc + (st->mp_max[g] - mu_opt);
      }
    }
    g = g + 1ULL;
  }
  f64 conj_tot = fixed_conj + (f64)r_rem * mu_opt + sum_exc - mp_bonus;
  st->cert.tmp_hi = conj_tot;
  return alpha * ytr - 0.5 * alpha * alpha * r2 + fixed_lam0 - conj_tot;
}

/* General 1D ray-optimal dual scaling alpha* > 0 (valid for signed & non-negative BWEN) */
BWEN_FN f64 l0c_opt_ray_alpha(L0CardState *st, const u8 *assign, u64 r_rem,
                              f64 ytr, f64 r2) {
  const BwenProb *prob = st->prob;
  u64 ps = st->p_surv;
  f64 a_max = 1.25;
  if (st->has_unbounded_l1 != 0ULL) {
    a_max = 1e30;
    u64 si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      if (assign[j] != L0_CARD_FAST_FIXED0 && prob->rho[j] == 0.0) {
        f64 s = st->xtr[j];
        if (!iv_is_finite(prob->hi[j]) && s > 1e-30) {
          f64 a = prob->lam_pos[j] / s;
          if (a < a_max) { a_max = a; }
        }
        if (!iv_is_finite(prob->lo[j]) && -s > 1e-30) {
          f64 a = prob->lam_neg[j] / (-s);
          if (a < a_max) { a_max = a; }
        }
      }
      si = si + 1ULL;
    }
    if (a_max > 1.25) { a_max = 1.25; }
    a_max = a_max * (1.0 - 1e-11);
    if (a_max <= 0.0) { return 0.0; }
  }
  if (!(ytr > 0.0)) { return (1.0 < a_max) ? 1.0 : a_max; }
  f64 a_best = (1.0 < a_max) ? 1.0 : a_max;
  f64 d_best = l0c_eval_ray_alpha(st, assign, r_rem, ytr, r2, a_best);
  f64 c_tot = st->cert.tmp_hi;
  f64 a_cur = a_best;
  u64 it = 0ULL;
  while (it < 3ULL) {
    if (iv_is_finite(c_tot) && c_tot >= 0.0 && a_cur > 1e-18) {
      f64 c_unit = c_tot / (a_cur * a_cur);
      f64 denom = r2 + 2.0 * c_unit;
      if (denom > 1e-30) {
        f64 a_try = ytr / denom;
        if (a_try > a_max) { a_try = a_max; }
        if (a_try > 1e-12) {
          f64 d_try = l0c_eval_ray_alpha(st, assign, r_rem, ytr, r2, a_try);
          f64 c_try = st->cert.tmp_hi;
          if (d_try > d_best) { d_best = d_try; a_best = a_try; }
          a_cur = a_try;
          c_tot = c_try;
        }
      }
    }
    it = it + 1ULL;
  }
  f64 lo = a_best * 0.35;
  f64 hi = (a_best * 1.65 < a_max) ? (a_best * 1.65) : a_max;
  u64 gs = 0ULL;
  while (gs < 6ULL && hi > lo * 1.02) {
    f64 m1 = lo + 0.3819660112501051 * (hi - lo);
    f64 m2 = lo + 0.6180339887498949 * (hi - lo);
    f64 d1 = l0c_eval_ray_alpha(st, assign, r_rem, ytr, r2, m1);
    f64 d2 = l0c_eval_ray_alpha(st, assign, r_rem, ytr, r2, m2);
    if (d1 > d_best) { d_best = d1; a_best = m1; }
    if (d2 > d_best) { d_best = d2; a_best = m2; }
    if (d1 < d2) { lo = m1; } else { hi = m2; }
    gs = gs + 1ULL;
  }
  return a_best;
}

BWEN_FN void l0c_proj_simplex(f64 *w, f64 *u_tmp, u64 T) {
  if (T == 0ULL) { return; }
  if (T == 1ULL) { w[0] = 1.0; return; }
  u64 t = 0ULL;
  while (t < T) { u_tmp[t] = w[t]; t = t + 1ULL; }
  u64 i = 1ULL;
  while (i < T) {
    f64 kv = u_tmp[i];
    u64 pos = i;
    while (pos > 0ULL && u_tmp[pos - 1ULL] < kv) {
      u_tmp[pos] = u_tmp[pos - 1ULL];
      pos = pos - 1ULL;
    }
    u_tmp[pos] = kv;
    i = i + 1ULL;
  }
  f64 cssv = 0.0;
  u64 rho = 0ULL;
  t = 0ULL;
  while (t < T) {
    cssv = cssv + u_tmp[t];
    f64 cond = u_tmp[t] + (1.0 - cssv) / (f64)(t + 1ULL);
    if (cond > 0.0) { rho = t; }
    t = t + 1ULL;
  }
  cssv = 0.0;
  t = 0ULL;
  while (t <= rho) { cssv = cssv + u_tmp[t]; t = t + 1ULL; }
  f64 shift = (1.0 - cssv) / (f64)(rho + 1ULL);
  f64 wsum = 0.0;
  t = 0ULL;
  while (t < T) {
    f64 v = w[t] + shift;
    w[t] = (v > 0.0) ? v : 0.0;
    wsum = wsum + w[t];
    t = t + 1ULL;
  }
  if (wsum > 0.0) {
    t = 0ULL;
    while (t < T) { w[t] = w[t] / wsum; t = t + 1ULL; }
  } else {
    f64 unif = 1.0 / (f64)T;
    t = 0ULL;
    while (t < T) { w[t] = unif; t = t + 1ULL; }
  }
}

/* Add one outward-rounded cut theta into slot cut_t of (mc_thetas, mc_fit_lo, mc_c_hi) */
BWEN_FN bool l0c_mc_add_cut(L0CardState *st, const u8 *assign, const f64 *theta,
                            u64 cut_t, bool from_dot_cache) {
  if (cut_t >= L0_CARD_FAST_MAX_CUTS) { return false; }
  const BwenProb *prob = st->prob;
  BwenCertOut *out = &st->cert;
  u64 n = prob->n;
  u64 p = prob->p;
  f64 *dst_th = st->mc_thetas + cut_t * n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) { return false; }
    dst_th[i] = theta[i];
    i = i + 1ULL;
  }
  f64 *dst_c = st->mc_c_hi + cut_t * p;
  if (from_dot_cache && st->dot_cache_valid != 0ULL &&
      l0c_hash_vec(theta, n) == st->dot_cache_hash && iv_is_finite(st->cert_fit_lo)) {
    st->mc_fit_lo[cut_t] = st->cert_fit_lo;
    u64 si = 0ULL;
    while (si < st->p_surv) {
      u64 j = (u64)st->surv[si];
      if (assign[j] == L0_CARD_FAST_FIXED0) {
        dst_c[j] = 0.0;
      } else {
        f64 cj = bwen_coord_conj_hi_p(prob, j, st->dot_lo[j], st->dot_hi[j]);
        if (!iv_is_finite(cj)) { return false; }
        dst_c[j] = cj;
      }
      si = si + 1ULL;
    }
    return true;
  }
  if (!l0c_iv_dot_f64(prob->y, dst_th, n, &out->tmp_lo, &out->tmp_hi)) { return false; }
  f64 yt_lo = out->tmp_lo;
  if (!l0c_iv_norm2_sq_f64(dst_th, n, &out->tmp_lo, &out->tmp_hi)) { return false; }
  f64 tt_hi = out->tmp_hi;
  f64 fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  f64 ct_hi = f64_mul_hi(st->n_coeff_hi, f64_sqrt_hi(tt_hi));
  if (!iv_is_finite(fit_lo) || !iv_is_finite(ct_hi)) { return false; }
  st->mc_fit_lo[cut_t] = fit_lo;
  u64 b_cnt = 0ULL;
  u64 si = 0ULL;
  while (si < st->p_surv) {
    u64 j = (u64)st->surv[si];
    if (assign[j] == L0_CARD_FAST_FIXED0) {
      dst_c[j] = 0.0;
    } else {
      st->tmp4_idx[b_cnt] = (u32)j;
      b_cnt = b_cnt + 1ULL;
      if (b_cnt == 4ULL) {
        l0c_dot4_indexed(prob->X, st->tmp4_idx, dst_th, n, st->tmp4);
        u64 t = 0ULL;
        while (t < 4ULL) {
          u64 cj_idx = (u64)st->tmp4_idx[t];
          f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_iv_hi[cj_idx], ct_hi), st->eta_n);
          f64 vlo = f64_sub_lo(st->tmp4[t], err_hi);
          f64 vhi = f64_add_hi(st->tmp4[t], err_hi);
          f64 cj = bwen_coord_conj_hi_p(prob, cj_idx, vlo, vhi);
          if (!iv_is_finite(cj)) { return false; }
          dst_c[cj_idx] = cj;
          t = t + 1ULL;
        }
        b_cnt = 0ULL;
      }
    }
    si = si + 1ULL;
  }
  u64 t = 0ULL;
  while (t < b_cnt) {
    u64 cj_idx = (u64)st->tmp4_idx[t];
    f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_iv_hi[cj_idx], ct_hi), st->eta_n);
    f64 vlo = 0.0; f64 vhi = 0.0;
    if (!l0c_iv_dot_norm_f64(prob->X + cj_idx * n, dst_th, n, err_hi, &vlo, &vhi)) {
      return false;
    }
    f64 cj = bwen_coord_conj_hi_p(prob, cj_idx, vlo, vhi);
    if (!iv_is_finite(cj)) { return false; }
    dst_c[cj_idx] = cj;
    t = t + 1ULL;
  }
  return true;
}

/* Evaluate F(w), supergradient st->mc_grad_w, and most-violating support st->cand_supp2
 * (length in st->mc_vlen) using weights st->mc_w_ptr and forbidden column st->mc_forbid_col.
 */
BWEN_FN f64 l0c_mc_eval_w_sub(L0CardState *st, const u8 *assign, const u32 *cands,
                              u64 n_cands, u64 r_rem, u64 T) {
  u64 p = st->prob->p;
  const f64 *lam0 = st->lam0;
  const f64 *w = st->mc_w_ptr;
  u32 forbid_col = st->mc_forbid_col;
  u32 *viol_supp = st->cand_supp2;
  f64 *grad_w = st->mc_grad_w;
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  u64 t = 0ULL;
  while (t < T) { grad_w[t] = st->mc_fit_lo[t]; t = t + 1ULL; }
  f64 f_val = 0.0;
  t = 0ULL;
  while (t < T) { f_val = f_val + w[t] * st->mc_fit_lo[t]; t = t + 1ULL; }
  u64 vlen = 0ULL;
  u64 g = 0ULL;
  while (g < 64ULL) { st->mp_cnt[g] = 0u; st->mp_max[g] = iv_ninf(); g = g + 1ULL; }
  u32 *mp_best_j = st->qp_in;
  u32 *cl_best_j = st->mc_cl_best;
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      st->cl_g[c] = iv_ninf();
      cl_best_j[c] = 0xFFFFFFFFu;
      c = c + 1ULL;
    }
  }
  u64 ci = 0ULL;
  while (ci < n_cands) {
    u32 j = cands[ci];
    u8 ast = assign[j];
    if (ast != L0_CARD_FAST_FIXED0 && j != forbid_col) {
      f64 bc = 0.0;
      t = 0ULL;
      while (t < T) { bc = bc + w[t] * st->mc_c_hi[t * p + j]; t = t + 1ULL; }
      st->mc_bar_c[j] = bc;
      if (ast == L0_CARD_FAST_FIXED1) {
        f_val = f_val + (lam0[j] - bc);
        t = 0ULL;
        while (t < T) {
          grad_w[t] = grad_w[t] + (lam0[j] - st->mc_c_hi[t * p + j]);
          t = t + 1ULL;
        }
        if (vlen < st->k_cap + 2ULL) { viol_supp[vlen] = j; vlen = vlen + 1ULL; }
      } else if (ast >= L0_CARD_FAST_MP_BASE) {
        u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
        f64 gv = bc - lam0[j];
        if (mg < 64ULL) {
          if (st->mp_cnt[mg] == 0u || gv > st->mp_max[mg]) {
            st->mp_max[mg] = gv;
            mp_best_j[mg] = j;
          }
          st->mp_cnt[mg] = st->mp_cnt[mg] + 1u;
        }
      } else {
        f64 gv = bc - lam0[j];
        st->g_scores[j] = gv;
        if (comp_d) {
          u32 cid = st->comp_id[j];
          if (gv > st->cl_g[cid]) { st->cl_g[cid] = gv; cl_best_j[cid] = j; }
        }
      }
    }
    ci = ci + 1ULL;
  }
  u64 mp_act = 0ULL;
  if (st->cur_must_mask != 0ULL) {
    g = 0ULL;
    while (g < 64ULL) {
      if (((st->cur_must_mask >> g) & 1ULL) != 0ULL && st->mp_cnt[g] > 0u) {
        u32 bj = mp_best_j[g];
        mp_act = mp_act + 1ULL;
        f_val = f_val - st->mp_max[g];
        t = 0ULL;
        while (t < T) {
          grad_w[t] = grad_w[t] + (lam0[bj] - st->mc_c_hi[t * p + bj]);
          t = t + 1ULL;
        }
        if (vlen < st->k_cap + 2ULL) { viol_supp[vlen] = bj; vlen = vlen + 1ULL; }
      }
      g = g + 1ULL;
    }
  }
  u64 r_out = (r_rem > mp_act) ? (r_rem - mp_act) : 0ULL;
  if (r_out > 0ULL) {
    u64 found = 0ULL;
    if (comp_d) {
      u64 c = 0ULL;
      while (c < st->n_comps) {
        if (cl_best_j[c] != 0xFFFFFFFFu && (exact_k || st->cl_g[c] > 0.0)) {
          l0c_topk_push(st, &found, r_out, cl_best_j[c], st->cl_g[c]);
        }
        c = c + 1ULL;
      }
    } else {
      ci = 0ULL;
      while (ci < n_cands) {
        u32 j = cands[ci];
        if (assign[j] == L0_CARD_FAST_UNDEC && j != forbid_col &&
            (exact_k || st->g_scores[j] > 0.0)) {
          l0c_topk_push(st, &found, r_out, j, st->g_scores[j]);
        }
        ci = ci + 1ULL;
      }
    }
    u64 k = 0ULL;
    while (k < found) {
      u32 bj = st->sb_cands[k];
      f_val = f_val - st->sb_scores[k];
      t = 0ULL;
      while (t < T) {
        grad_w[t] = grad_w[t] + (lam0[bj] - st->mc_c_hi[t * p + bj]);
        t = t + 1ULL;
      }
      if (vlen < st->k_cap + 2ULL) { viol_supp[vlen] = bj; vlen = vlen + 1ULL; }
      k = k + 1ULL;
    }
  }
  u64 a = 1ULL;
  while (a < vlen) {
    u32 kv = viol_supp[a];
    u64 pos = a;
    while (pos > 0ULL && viol_supp[pos - 1ULL] > kv) {
      viol_supp[pos] = viol_supp[pos - 1ULL];
      pos = pos - 1ULL;
    }
    viol_supp[pos] = kv;
    a = a + 1ULL;
  }
  st->mc_vlen = vlen;
  return f_val;
}

/* Optimize w in Delta_T via Polyak projected supergradient ascent (< 0.05 ms) */
BWEN_FN f64 l0c_mc_optimize_w(L0CardState *st, const u8 *assign, u64 r_rem, u64 T,
                              u32 *viol_supp, u64 *viol_len_out) {
  u64 p = st->prob->p;
  u64 ps = st->p_surv;
  st->mc_forbid_col = 0xFFFFFFFFu;
  if (T == 1ULL) {
    st->mc_best_w[0] = 1.0;
    st->mc_w_ptr = st->mc_best_w;
    f64 f1 = l0c_mc_eval_w_sub(st, assign, st->surv, ps, r_rem, 1ULL);
    u64 vi = 0ULL;
    while (vi < st->mc_vlen) { viol_supp[vi] = st->cand_supp2[vi]; vi = vi + 1ULL; }
    *viol_len_out = st->mc_vlen;
    return f1;
  }
  u64 n_sub = 0ULL;
  if (ps <= 512ULL) {
    u64 si = 0ULL;
    while (si < ps) { st->mc_cands[si] = st->surv[si]; si = si + 1ULL; }
    n_sub = ps;
  } else {
    u64 si = 0ULL;
    while (si < ps) { st->in_act[st->surv[si]] = 0u; si = si + 1ULL; }
    si = 0ULL;
    while (si < ps) {
      u32 j = st->surv[si];
      if (assign[j] == L0_CARD_FAST_FIXED1 || assign[j] >= L0_CARD_FAST_MP_BASE) {
        st->in_act[j] = 1u;
        st->mc_cands[n_sub] = j;
        n_sub = n_sub + 1ULL;
      }
      si = si + 1ULL;
    }
    u64 cap_per_cut = 48ULL;
    u64 t = 0ULL;
    while (t < T) {
      u64 fn = 0ULL;
      const f64 *ct = st->mc_c_hi + t * p;
      si = 0ULL;
      while (si < ps) {
        u32 j = st->surv[si];
        if (assign[j] == L0_CARD_FAST_UNDEC) {
          f64 gv = ct[j] - st->lam0[j];
          if (gv > 0.0) { l0c_topk_push(st, &fn, cap_per_cut, j, gv); }
        }
        si = si + 1ULL;
      }
      u64 k = 0ULL;
      while (k < fn) {
        u32 cj = st->sb_cands[k];
        if (st->in_act[cj] == 0u && n_sub < p) {
          st->in_act[cj] = 1u;
          st->mc_cands[n_sub] = cj;
          n_sub = n_sub + 1ULL;
        }
        k = k + 1ULL;
      }
      t = t + 1ULL;
    }
  }
  u64 best_t0 = 0ULL;
  f64 best_f = iv_ninf();
  st->mc_w_ptr = st->mc_w;
  u64 t = 0ULL;
  while (t < T) {
    u64 z = 0ULL;
    while (z < T) { st->mc_w[z] = (z == t) ? 1.0 : 0.0; z = z + 1ULL; }
    f64 ft = l0c_mc_eval_w_sub(st, assign, st->mc_cands, n_sub, r_rem, T);
    if (ft > best_f) {
      best_f = ft;
      best_t0 = t;
      u64 vi = 0ULL;
      while (vi < st->mc_vlen) { viol_supp[vi] = st->cand_supp2[vi]; vi = vi + 1ULL; }
      *viol_len_out = st->mc_vlen;
    }
    t = t + 1ULL;
  }
  t = 0ULL;
  while (t < T) {
    st->mc_best_w[t] = (t == best_t0) ? 1.0 : 0.0;
    st->mc_w[t] = (t == best_t0) ? 0.55 : (0.45 / (f64)(T - 1ULL));
    t = t + 1ULL;
  }
  f64 ub_target = iv_is_finite(st->cutoff_P_hi) ? st->cutoff_P_hi
                : (iv_is_finite(st->best_P_hi) ? st->best_P_hi : (best_f + 1.0));
  u64 it = 0ULL;
  while (it < 56ULL) {
    bool full_chk = (ps > n_sub) && (it == 24ULL || it == 55ULL);
    const u32 *use_c = full_chk ? st->surv : st->mc_cands;
    u64 use_n = full_chk ? ps : n_sub;
    st->mc_w_ptr = st->mc_w;
    f64 fw = l0c_mc_eval_w_sub(st, assign, use_c, use_n, r_rem, T);
    u64 vl = st->mc_vlen;
    if (full_chk) {
      u64 vi = 0ULL;
      while (vi < vl) {
        u32 cj = st->cand_supp2[vi];
        if (st->in_act[cj] == 0u && n_sub < p) {
          st->in_act[cj] = 1u;
          st->mc_cands[n_sub] = cj;
          n_sub = n_sub + 1ULL;
        }
        vi = vi + 1ULL;
      }
    }
    if (fw > best_f) {
      best_f = fw;
      t = 0ULL;
      while (t < T) { st->mc_best_w[t] = st->mc_w[t]; t = t + 1ULL; }
      u64 vi = 0ULL;
      while (vi < vl) { viol_supp[vi] = st->cand_supp2[vi]; vi = vi + 1ULL; }
      *viol_len_out = vl;
    }
    f64 g_mean = 0.0;
    t = 0ULL;
    while (t < T) { g_mean = g_mean + st->mc_grad_w[t]; t = t + 1ULL; }
    g_mean = g_mean / (f64)T;
    f64 g_norm2 = 0.0;
    t = 0ULL;
    while (t < T) {
      f64 gt = st->mc_grad_w[t] - g_mean;
      g_norm2 = g_norm2 + gt * gt;
      t = t + 1ULL;
    }
    if (g_norm2 < 1e-24) { break; }
    f64 tgt = best_f + 0.5 * ((ub_target > best_f) ? (ub_target - best_f)
                                                   : (0.02 * (1.0 + iv_abs(best_f))));
    f64 decay = 1.0 / (1.0 + 0.08 * (f64)it);
    f64 num = (tgt - fw > 1e-9) ? (tgt - fw) : (1e-3 * (1.0 + iv_abs(best_f)));
    f64 step = (decay * num) / g_norm2;
    t = 0ULL;
    while (t < T) {
      st->mc_w[t] = st->mc_w[t] + step * (st->mc_grad_w[t] - g_mean);
      t = t + 1ULL;
    }
    l0c_proj_simplex(st->mc_w, st->top_heap, T);
    it = it + 1ULL;
  }
  st->mc_w_ptr = st->mc_best_w;
  best_f = l0c_mc_eval_w_sub(st, assign, st->surv, ps, r_rem, T);
  u64 vi = 0ULL;
  while (vi < st->mc_vlen) { viol_supp[vi] = st->cand_supp2[vi]; vi = vi + 1ULL; }
  *viol_len_out = st->mc_vlen;
  return best_f;
}

/* Generate one Kelley Perspective OA dual cut from candidate support supp[0..m-1] */
BWEN_FN bool l0c_mc_gen_supp_cut(L0CardState *st, const u8 *assign, const u32 *supp,
                                 u64 m, f64 mu_cut, u64 cut_t) {
  u64 n = st->prob->n;
  u64 ps = st->p_surv;
  u64 r_rem = st->mc_r_rem;
  (void)l0c_eval_and_offer_supp(st, supp, m);
  (void)l0c_solve_active_qp(st, supp, m, st->cand_vals2);
  u64 si = 0ULL;
  while (si < ps) {
    u32 j = st->surv[si];
    st->beta_tmp[j] = st->beta_cand[j];
    st->beta_cand[j] = 0.0;
    st->vis_flag[j] = assign[j];
    st->in_ws[j] = 0u;
    si = si + 1ULL;
  }
  u64 ws_k = 0ULL;
  u64 k = 0ULL;
  while (k < m && ws_k < L0_CARD_FAST_MAX_WS) {
    u32 cj = supp[k];
    st->vis_flag[cj] = L0_CARD_FAST_FIXED1;
    st->beta_cand[cj] = st->cand_vals2[k];
    if (st->in_ws[cj] == 0u) {
      st->in_ws[cj] = 1u;
      st->ws_idx[ws_k] = cj;
      ws_k = ws_k + 1ULL;
    }
    k = k + 1ULL;
  }
  si = 0ULL;
  while (si < ps && ws_k < L0_CARD_FAST_MAX_WS) {
    u32 cj = st->surv[si];
    if (assign[cj] == L0_CARD_FAST_FIXED1 && st->in_ws[cj] == 0u) {
      st->in_ws[cj] = 1u;
      st->ws_idx[ws_k] = cj;
      ws_k = ws_k + 1ULL;
    }
    si = si + 1ULL;
  }
  if (mu_cut > 0.0) {
    u64 fn = 0ULL;
    si = 0ULL;
    while (si < ps) {
      u32 cj = st->surv[si];
      if (st->in_ws[cj] == 0u && assign[cj] != L0_CARD_FAST_FIXED0) {
        f64 gv = st->mc_bar_c[cj] - st->lam0[cj];
        if (gv > 0.0) { l0c_topk_push(st, &fn, 16ULL, cj, gv); }
      }
      si = si + 1ULL;
    }
    u64 t = 0ULL;
    while (t < fn && ws_k < 32ULL && ws_k < L0_CARD_FAST_MAX_WS) {
      u32 cj = st->sb_cands[t];
      st->in_ws[cj] = 1u;
      st->ws_idx[ws_k] = cj;
      ws_k = ws_k + 1ULL;
      t = t + 1ULL;
    }
    l0c_update_persp_params(st, mu_cut);
    l0c_solve_ws_persp(st, st->vis_flag, ws_k, mu_cut);
  }
  l0c_build_residual(st, ws_k);
  si = 0ULL;
  while (si < ps) {
    u32 j = st->surv[si];
    st->beta_cand[j] = st->beta_tmp[j];
    st->in_ws[j] = 0u;
    si = si + 1ULL;
  }
  f64 ytr = l0c_dot(st->prob->y, st->r_buf, n);
  f64 r2 = l0c_dot(st->r_buf, st->r_buf, n);
  if (r2 < 0.0) { r2 = 0.0; }
  l0c_xtr_from_res(st, assign);
  f64 alpha = l0c_opt_ray_alpha(st, assign, r_rem, ytr, r2);
  if (!iv_is_finite(alpha) || !(alpha > 0.0)) { return false; }
  f64 *th_tmp = st->work_2n;
  u64 i = 0ULL;
  while (i < n) { th_tmp[i] = alpha * st->r_buf[i]; i = i + 1ULL; }
  return l0c_mc_add_cut(st, assign, th_tmp, cut_t, false);
}

BWEN_FN bool l0c_mc_supp_seen(const L0CardState *st, u64 n_oa, const u32 *supp, u64 m) {
  u64 stride = L0_CARD_FAST_MAX_K + 2ULL;
  u64 s = 0ULL;
  while (s < n_oa) {
    if ((u64)st->mc_oa_len[s] == m) {
      const u32 *old = st->mc_oa_supp + s * stride;
      bool same = true;
      u64 k = 0ULL;
      while (k < m) {
        if (old[k] != supp[k]) { same = false; break; }
        k = k + 1ULL;
      }
      if (same) { return true; }
    }
    s = s + 1ULL;
  }
  return false;
}

BWEN_FN void l0c_mc_record_supp(L0CardState *st, u64 *n_oa_io, const u32 *supp, u64 m) {
  u64 n_oa = *n_oa_io;
  if (n_oa >= L0_CARD_FAST_MAX_CUTS || m > L0_CARD_FAST_MAX_K + 2ULL) { return; }
  u64 stride = L0_CARD_FAST_MAX_K + 2ULL;
  u32 *dst = st->mc_oa_supp + n_oa * stride;
  u64 k = 0ULL;
  while (k < m) { dst[k] = supp[k]; k = k + 1ULL; }
  st->mc_oa_len[n_oa] = (u32)m;
  *n_oa_io = n_oa + 1ULL;
}

/* Run Kelley OA Multi-Cut at root or shallow BnB node */
BWEN_FN u64 l0c_run_kelley_multicut(L0CardState *st, u8 *assign, u64 k1,
                                    u64 max_cuts, bool do_screen) {
  if ((st->flags & L0_CARD_FAST_FLAG_EL0PS4) == 0ULL || st->ev_pruned != 0ULL ||
      k1 >= st->k_cap || max_cuts < 2ULL || l0c_time_exceeded(st) != 0ULL) {
    return 0ULL;
  }
  if (max_cuts > L0_CARD_FAST_MAX_CUTS) { max_cuts = L0_CARD_FAST_MAX_CUTS; }
  u64 n = st->prob->n;
  u64 p = st->prob->p;
  u64 k_cap = st->k_cap;
  u64 r_rem = k_cap - k1;
  st->mc_r_rem = r_rem;
  f64 mu_cut = (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > 0.0 && st->cert_mu > 1e-12)
             ? st->cert_mu
             : (iv_is_finite(st->best_P_hi) && st->best_P_hi > 0.0
                ? (0.15 * st->best_P_hi / (f64)k_cap) : 1e-3);
  u64 T = 0ULL;
  u64 n_oa = 0ULL;
  u64 n_seeds = st->mc_seed_len;
  st->mc_seed_len = 0ULL;
  if (!iv_is_finite(st->ev_D_lo) || st->ev_D_lo <= 0.0) {
    u64 i = 0ULL;
    while (i < n) { st->r_buf[i] = st->theta_buf[i]; i = i + 1ULL; }
    f64 ytr0 = l0c_dot(st->prob->y, st->r_buf, n);
    f64 r2_0 = l0c_dot(st->r_buf, st->r_buf, n);
    if (r2_0 > 0.0 && ytr0 > 0.0) {
      l0c_xtr_from_res(st, assign);
      f64 al0 = l0c_opt_ray_alpha(st, assign, r_rem, ytr0, r2_0);
      if (iv_is_finite(al0) && al0 > 0.0) {
        i = 0ULL;
        while (i < n) { st->work_2n[i] = al0 * st->r_buf[i]; i = i + 1ULL; }
        if (l0c_mc_add_cut(st, assign, st->work_2n, 0ULL, false)) { T = 1ULL; }
      }
    }
  }
  if (T == 0ULL && l0c_mc_add_cut(st, assign, st->theta_buf, 0ULL, true)) {
    T = 1ULL;
  }
  if (T == 1ULL) {
    u64 si = 0ULL;
    while (si < st->p_surv) {
      u32 j = st->surv[si];
      st->mc_bar_c[j] = st->mc_c_hi[j];
      si = si + 1ULL;
    }
  }
  u64 sd = 0ULL;
  while (sd < n_seeds && T < max_cuts) {
    const f64 *seed_th = st->mc_thetas + (1ULL + sd) * n;
    u64 i = 0ULL;
    while (i < n) { st->work_2n[i] = seed_th[i]; i = i + 1ULL; }
    if (l0c_mc_add_cut(st, assign, st->work_2n, T, false)) { T = T + 1ULL; }
    sd = sd + 1ULL;
  }
  u64 pm = 0ULL;
  while (pm < st->pool_len && pm < 2ULL && T < max_cuts) {
    u64 p_nnz = st->pool_nnz[pm];
    const u32 *psupp = st->pool_supp + pm * k_cap;
    bool compat = true;
    u64 hit_f1 = 0ULL;
    u64 hit_mm = 0ULL;
    u64 r = 0ULL;
    while (r < p_nnz) {
      u32 cj = psupp[r];
      u8 ast = assign[cj];
      if (ast == L0_CARD_FAST_FIXED0) { compat = false; break; }
      if (ast == L0_CARD_FAST_FIXED1) { hit_f1 = hit_f1 + 1ULL; }
      else if (ast >= L0_CARD_FAST_MP_BASE) {
        u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
        if (mg < 64ULL) { hit_mm = hit_mm | (1ULL << mg); }
      }
      r = r + 1ULL;
    }
    if (compat && hit_f1 == k1 && (hit_mm & st->cur_must_mask) == st->cur_must_mask) {
      if (!l0c_mc_supp_seen(st, n_oa, psupp, p_nnz)) {
        l0c_mc_record_supp(st, &n_oa, psupp, p_nnz);
        if (l0c_mc_gen_supp_cut(st, assign, psupp, p_nnz, mu_cut, T)) { T = T + 1ULL; }
      }
    }
    pm = pm + 1ULL;
  }
  f64 prev_f = iv_ninf();
  u64 stall = 0ULL;
  while (T > 0ULL && T <= max_cuts) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    u64 vlen = 0ULL;
    f64 cur_f = l0c_mc_optimize_w(st, assign, r_rem, T, st->cand_supp, &vlen);
    f64 cutoff = st->cutoff_P_hi;
    f64 tol_eff = l0c_tol_eff(st, cutoff);
    if (T >= 2ULL && st->pool_len == st->pool_m && iv_is_finite(cutoff) &&
        cur_f >= cutoff - 0.5 * tol_eff) {
      break;
    }
    if (T >= max_cuts) { break; }
    if (T >= 3ULL && iv_is_finite(prev_f) &&
        cur_f - prev_f < 1e-5 * (1.0 + iv_abs(prev_f))) {
      stall = stall + 1ULL;
      if (stall >= 2ULL) { break; }
    } else {
      stall = 0ULL;
    }
    prev_f = cur_f;
    if (vlen == 0ULL) { break; }
    if (l0c_mc_supp_seen(st, n_oa, st->cand_supp, vlen)) {
      u32 drop_j = 0xFFFFFFFFu;
      f64 best_g = iv_ninf();
      u64 vi = 0ULL;
      while (vi < vlen) {
        u32 cj = st->cand_supp[vi];
        if (assign[cj] != L0_CARD_FAST_FIXED1) {
          f64 gv = st->mc_bar_c[cj] - st->lam0[cj];
          if (drop_j == 0xFFFFFFFFu || gv > best_g) { best_g = gv; drop_j = cj; }
        }
        vi = vi + 1ULL;
      }
      if (drop_j == 0xFFFFFFFFu) { break; }
      st->mc_w_ptr = st->mc_best_w;
      st->mc_forbid_col = drop_j;
      (void)l0c_mc_eval_w_sub(st, assign, st->surv, st->p_surv, r_rem, T);
      st->mc_forbid_col = 0xFFFFFFFFu;
      vlen = st->mc_vlen;
      vi = 0ULL;
      while (vi < vlen) { st->cand_supp[vi] = st->cand_supp2[vi]; vi = vi + 1ULL; }
      if (vlen == 0ULL || l0c_mc_supp_seen(st, n_oa, st->cand_supp, vlen)) { break; }
    }
    l0c_mc_record_supp(st, &n_oa, st->cand_supp, vlen);
    if (!l0c_mc_gen_supp_cut(st, assign, st->cand_supp, vlen, mu_cut, T)) { break; }
    T = T + 1ULL;
  }
  if (T == 0ULL) { return 0ULL; }
  if (T == 1ULL) { st->mc_best_w[0] = 1.0; }
  u64 T_keep = 0ULL;
  f64 w_sum = 0.0;
  u64 t = 0ULL;
  while (t < T) {
    if (st->mc_best_w[t] >= 1e-5) {
      if (T_keep != t) {
        st->mc_best_w[T_keep] = st->mc_best_w[t];
        st->mc_fit_lo[T_keep] = st->mc_fit_lo[t];
        f64 *dth = st->mc_thetas + T_keep * n;
        const f64 *sth = st->mc_thetas + t * n;
        u64 i = 0ULL;
        while (i < n) { dth[i] = sth[i]; i = i + 1ULL; }
        f64 *dc = st->mc_c_hi + T_keep * p;
        const f64 *sc = st->mc_c_hi + t * p;
        u64 si = 0ULL;
        while (si < st->p_surv) {
          u32 j = st->surv[si];
          dc[j] = sc[j];
          si = si + 1ULL;
        }
      }
      w_sum = w_sum + st->mc_best_w[T_keep];
      T_keep = T_keep + 1ULL;
    }
    t = t + 1ULL;
  }
  if (T_keep == 0ULL || !(w_sum > 0.0)) { return 0ULL; }
  u64 m_sum = 0ULL;
  u64 max_t = 0ULL;
  u64 max_m = 0ULL;
  t = 0ULL;
  while (t < T_keep) {
    f64 wn = st->mc_best_w[t] / w_sum;
    u64 mt = (u64)(wn * (f64)L0C1_WEIGHT_ONE);
    if (mt < 1ULL) { mt = 1ULL; }
    if (mt > L0C1_WEIGHT_ONE - T_keep) { mt = L0C1_WEIGHT_ONE - T_keep; }
    st->mc_w_int[t] = mt;
    m_sum = m_sum + mt;
    if (mt > max_m) { max_m = mt; max_t = t; }
    t = t + 1ULL;
  }
  if (m_sum < L0C1_WEIGHT_ONE) {
    st->mc_w_int[max_t] = st->mc_w_int[max_t] + (L0C1_WEIGHT_ONE - m_sum);
  } else if (m_sum > L0C1_WEIGHT_ONE) {
    u64 exc = m_sum - L0C1_WEIGHT_ONE;
    if (st->mc_w_int[max_t] > exc + 1ULL) {
      st->mc_w_int[max_t] = st->mc_w_int[max_t] - exc;
    } else { return 0ULL; }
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
  if (!iv_is_finite(bar_fit)) { return 0ULL; }
  u64 si = 0ULL;
  while (si < st->p_surv) {
    u64 j = (u64)st->surv[si];
    if (assign[j] == L0_CARD_FAST_FIXED0) {
      st->mc_bar_c[j] = 0.0;
    } else {
      f64 bc = 0.0;
      t = 0ULL;
      while (t < T_keep) {
        bc = f64_add_hi(bc, f64_mul_hi(st->mc_w[t], st->mc_c_hi[t * p + j]));
        t = t + 1ULL;
      }
      if (!iv_is_finite(bc)) { return 0ULL; }
      st->mc_bar_c[j] = bc;
    }
    si = si + 1ULL;
  }
  f64 mc_mu = 0.0;
  if (!l0c_eval_cbar_dual_lower(st, assign, bar_fit, r_rem, true, &mc_mu)) { return 0ULL; }
  f64 d_mc_lo = st->cert.tmp_lo;
  if (!iv_is_finite(d_mc_lo)) { return 0ULL; }
  st->ev_mc_T = 0ULL;
  st->ev_mc_th_slot = 0xFFFFFFFFu;
  st->ev_mc_w_off = 0xFFFFFFFFu;
  st->ev_mc_mu = 0.0;
  bool improved = (!iv_is_finite(st->ev_D_lo) || d_mc_lo > st->ev_D_lo);
  u32 saved_th_s = 0xFFFFFFFFu;
  u32 saved_w_o = 0xFFFFFFFFu;
  bool have_saved_mc = false;
  if (improved && st->emit_enabled != 0ULL) {
    have_saved_mc = l0c_emit_save_mc(st, T_keep, st->mc_w_int, st->mc_thetas,
                                     &saved_th_s, &saved_w_o);
    if (!have_saved_mc) { improved = false; }
  }
  if (improved) {
    st->ev_D_lo = d_mc_lo;
    if (d_mc_lo > st->ev_D_fast) { st->ev_D_fast = d_mc_lo; }
    st->ev_mc_th_slot = saved_th_s;
    st->ev_mc_w_off = saved_w_o;
    st->ev_mc_T = T_keep;
    st->ev_mc_mu = mc_mu;
  }
  f64 cutoff = st->cutoff_P_hi;
  f64 tol_eff = l0c_tol_eff(st, cutoff);
  if (st->pool_len == st->pool_m && iv_is_finite(cutoff)) {
    f64 gap_mc = f64_sub_hi(cutoff, d_mc_lo);
    if (iv_is_finite(gap_mc) && gap_mc <= tol_eff) {
      bool emit_ok = true;
      if (st->emit_enabled != 0ULL && !have_saved_mc) {
        emit_ok = l0c_emit_save_mc(st, T_keep, st->mc_w_int, st->mc_thetas,
                                   &saved_th_s, &saved_w_o);
        have_saved_mc = emit_ok;
      }
      if (emit_ok) {
        st->ev_mc_th_slot = saved_th_s;
        st->ev_mc_w_off = saved_w_o;
        st->ev_mc_T = T_keep;
        st->ev_mc_mu = mc_mu;
        if (d_mc_lo < st->min_leaf_D_lo) { st->min_leaf_D_lo = d_mc_lo; }
        if (d_mc_lo < st->min_prune_D_lo) { st->min_prune_D_lo = d_mc_lo; }
        st->ev_pruned = 3ULL;
        return 0ULL;
      }
    }
    if (do_screen && improved && (st->flags & L0_CARD_FAST_FLAG_SCREEN) != 0ULL &&
        iv_is_finite(gap_mc) && gap_mc >= 0.0) {
      if (st->emit_enabled == 0ULL || have_saved_mc) {
        st->scr_th_slot = saved_th_s;
        st->scr_mc_T = (u32)T_keep;
        st->scr_mc_w_off = saved_w_o;
        return l0c_screen_from_cbar(st, assign, bar_fit, gap_mc, mc_mu,
                                    (u64)L0_EMIT_SCR_MULTICUT);
      }
    }
  }
  return 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_KELLEY_H */
