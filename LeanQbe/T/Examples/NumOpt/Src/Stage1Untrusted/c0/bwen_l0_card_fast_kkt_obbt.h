#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_KKT_OBBT_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_KKT_OBBT_H

/*
 * bwen_l0_card_fast_kkt_obbt.h - Study D Upgrade 1A:
 *   Single-cut signed-y_hat KKT witness OBBT (tag 15, mode 2 = L0C1_OBBT_DUAL_KKT)
 *   + 3-round cached-dot Dual <-> KKT-OBBT root fixed-point contraction loop
 *   (enabled by default when OBBT is active; opt-out via L0_CARD_FAST_FLAG_NO_KKT_OBBT).
 *
 * Strict LeanQbe C0 rules: <= 6 args/fn, 0 recursion, 0 malloc, 0 for loops,
 * 0 &local, 0 local arrays, 0 struct copies, braced if/while, <= 100 cols.
 */

#include "bwen_l0_card_fast_obbt_rins.h"

/* Fast RN-even evaluation of Phi_j(u(tau)), u_i = max(0, X_ij - tau * signed y_hat_hi_i) */
BWEN_FN f64 l0c_kkt_obbt_eval_tau_fast(const f64 *xj, const f64 *yh_hi,
                                       u64 n, f64 r_hi, f64 tau) {
  f64 ux = 0.0;
  f64 u2 = 0.0;
  f64 uy = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    f64 yhi = yh_hi[i];
    f64 xi = xj[i];
    f64 v = xi - tau * yhi;
    if (v > 0.0) {
      ux = ux + v * xi;
      u2 = u2 + v * v;
      uy = uy + v * yhi;
    }
    i = i + 1ULL;
  }
  if (!(ux > 1e-18) || !iv_is_finite(ux) || !iv_is_finite(u2) || !iv_is_finite(uy)) {
    return iv_pinf();
  }
  f64 val = (uy + r_hi * c0_f64_sqrt(u2)) / ux;
  return iv_is_finite(val) ? val : iv_pinf();
}

/* Bit-exact Stage-2-matching certified KKT bound for u_i = max(0, X_ij - tau * yh_hi[i]) */
BWEN_FN f64 l0c_kkt_obbt_cert_tau(const f64 *xj, const f64 *yh_hi, u64 n,
                                  f64 r_hi, f64 tau, L0CardState *st) {
  if (!iv_is_finite(tau) || !(tau >= 0.0)) {
    return iv_pinf();
  }
  f64 *u_buf = st->work_2n + n;
  u64 i = 0ULL;
  while (i < n) {
    f64 v = xj[i] - tau * yh_hi[i];
    if (!iv_is_finite(v)) {
      return iv_pinf();
    }
    u_buf[i] = (v > 0.0) ? v : 0.0;
    i = i + 1ULL;
  }
  if (!iv_dot_f64(u_buf, xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    return iv_pinf();
  }
  f64 ux_lo = st->cert.tmp_lo;
  if (!(ux_lo > 1e-18)) {
    return iv_pinf();
  }
  if (!iv_norm2_sq_f64(u_buf, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    return iv_pinf();
  }
  f64 u2_hi = st->cert.tmp_hi;
  if (!iv_dot_f64(u_buf, yh_hi, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    return iv_pinf();
  }
  f64 uy_hi = st->cert.tmp_hi;
  f64 unorm_hi = f64_sqrt_hi(u2_hi);
  f64 num_hi = f64_add_hi(uy_hi, f64_mul_hi(unorm_hi, r_hi));
  f64 hi_n = f64_div_hi(num_hi, ux_lo);
  if (!iv_is_finite(hi_n)) {
    return iv_pinf();
  }
  return (hi_n > 0.0) ? hi_n : 0.0;
}

/* Continuous 1D 2-Newton-seed + bracket + 10-step golden-section minimization over tau >= 0 */
BWEN_FN f64 l0c_kkt_obbt_opt_tau_golden(const f64 *xj, const f64 *yh_hi, u64 n,
                                        f64 r_hi, f64 m0, f64 *best_tau_out) {
  *best_tau_out = 0.0;
  if (!iv_is_finite(m0) || !(m0 > 1e-12)) {
    return m0;
  }
  f64 best_tau = 0.0;
  f64 best_m = m0;
  f64 cur_m = m0;
  u64 ns = 0ULL;
  while (ns < 2ULL) {
    if (!(cur_m > 1e-12)) {
      break;
    }
    f64 tn = 1.0 / cur_m;
    if (!iv_is_finite(tn) || !(tn > 0.0) || tn > 1e12) {
      break;
    }
    f64 mn = l0c_kkt_obbt_eval_tau_fast(xj, yh_hi, n, r_hi, tn);
    if (mn < best_m) {
      best_m = mn;
      best_tau = tn;
    }
    if (mn <= 0.0) {
      *best_tau_out = tn;
      return 0.0;
    }
    if (!(mn < cur_m * 0.999)) {
      break;
    }
    cur_m = mn;
    ns = ns + 1ULL;
  }
  f64 lo = (best_tau > 0.0) ? (0.45 * best_tau) : 0.0;
  f64 hi = (best_tau > 0.0) ? (2.25 * best_tau) : (2.0 / m0);
  if (!iv_is_finite(hi) || hi > 1e12) {
    hi = 1e12;
  }
  u64 ex = 0ULL;
  while (ex < 3ULL && hi < 1e12) {
    f64 fh = l0c_kkt_obbt_eval_tau_fast(xj, yh_hi, n, r_hi, hi);
    if (fh < best_m) {
      best_m = fh;
      best_tau = hi;
      if (fh <= 0.0) {
        *best_tau_out = hi;
        return 0.0;
      }
      lo = 0.5 * hi;
      hi = hi * 2.5;
      if (hi > 1e12) {
        hi = 1e12;
      }
    } else {
      break;
    }
    ex = ex + 1ULL;
  }
  f64 gr = 0.6180339887498949;
  f64 grc = 0.3819660112501051;
  f64 x1 = lo + grc * (hi - lo);
  f64 x2 = lo + gr * (hi - lo);
  f64 f1 = l0c_kkt_obbt_eval_tau_fast(xj, yh_hi, n, r_hi, x1);
  f64 f2 = l0c_kkt_obbt_eval_tau_fast(xj, yh_hi, n, r_hi, x2);
  if (f1 < best_m) {
    best_m = f1;
    best_tau = x1;
  }
  if (f2 < best_m) {
    best_m = f2;
    best_tau = x2;
  }
  u64 gs = 0ULL;
  while (gs < 10ULL && hi > lo + 1e-12 * (1.0 + lo)) {
    if (best_m <= 0.0) {
      *best_tau_out = best_tau;
      return 0.0;
    }
    if (f1 < f2) {
      hi = x2;
      x2 = x1;
      f2 = f1;
      x1 = lo + grc * (hi - lo);
      f1 = l0c_kkt_obbt_eval_tau_fast(xj, yh_hi, n, r_hi, x1);
      if (f1 < best_m) {
        best_m = f1;
        best_tau = x1;
      }
    } else {
      lo = x1;
      x1 = x2;
      f1 = f2;
      x2 = lo + gr * (hi - lo);
      f2 = l0c_kkt_obbt_eval_tau_fast(xj, yh_hi, n, r_hi, x2);
      if (f2 < best_m) {
        best_m = f2;
        best_tau = x2;
      }
    }
    gs = gs + 1ULL;
  }
  *best_tau_out = best_tau;
  return best_m;
}

/* Select up to budget root columns prioritized by dual activity into st->mc_cands */
BWEN_FN u64 l0c_kkt_obbt_select_cols(L0CardState *st, u64 budget) {
  u64 ps = st->p_surv;
  u64 n_el = 0ULL;
  u64 si = 0ULL;
  while (si < ps) {
    u32 j = st->surv[si];
    if (st->root_assign[j] != L0_CARD_FAST_FIXED0 &&
        st->col_norm2_lo[j] > 1e-18 && st->obbt_hi[j] > 1e-12) {
      f64 sc = 0.0;
      if (st->mc_bar_c[j] > 1e-12) {
        sc = 1e15 + (st->mc_bar_c[j] - st->lam0[j]);
      } else {
        sc = st->xty[j] / c0_f64_sqrt(st->col_norm2[j] + 1e-30);
      }
      st->g_scores[j] = sc;
      st->mc_cands[n_el] = j;
      n_el = n_el + 1ULL;
    }
    si = si + 1ULL;
  }
  if (n_el > budget) {
    u64 gap = n_el >> 1ULL;
    while (gap > 0ULL) {
      u64 i = gap;
      while (i < n_el) {
        u32 tmp = st->mc_cands[i];
        f64 kv = st->g_scores[tmp];
        u64 k = i;
        while (k >= gap && st->g_scores[st->mc_cands[k - gap]] < kv) {
          st->mc_cands[k] = st->mc_cands[k - gap];
          k = k - gap;
        }
        st->mc_cands[k] = tmp;
        i = i + 1ULL;
      }
      gap = gap >> 1ULL;
    }
    n_el = budget;
  }
  return n_el;
}

/* Zero-scan cached-dot conjugate refresh + mu re-optimization; updates dm_io[0..1] = (d_lo, mu) */
BWEN_FN bool l0c_kkt_obbt_refresh_dual(L0CardState *st, f64 fit_lo, f64 *dm_io) {
  const BwenProb *prob = st->prob;
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    f64 vlo = st->dot_lo[j];
    f64 vhi = st->dot_hi[j];
    if (!iv_is_finite(vlo) || !iv_is_finite(vhi)) {
      return false;
    }
    f64 cj = bwen_coord_conj_hi_p(prob, j, vlo, vhi);
    if (!iv_is_finite(cj)) {
      return false;
    }
    st->mc_bar_c[j] = cj;
    j = j + 1ULL;
  }
  dm_io[2] = dm_io[1];
  if (!l0c_eval_cbar_dual_lower(st, st->root_assign, fit_lo, st->k_cap, true, dm_io + 2ULL)) {
    return false;
  }
  f64 new_d = st->cert.tmp_lo;
  if (!iv_is_finite(new_d)) {
    return false;
  }
  if (new_d > dm_io[0]) {
    dm_io[0] = new_d;
    dm_io[1] = dm_io[2];
  }
  return true;
}

/* Single signed-y_hat KKT witness tightening pass (emits tag 15 mode 2 when emit_enabled != 0) */
BWEN_FN u64 l0c_kkt_obbt_pass_kkt(L0CardState *st, const f64 *theta,
                                  f64 mu, f64 r_hi, u32 *th_sl_io) {
  const BwenProb *prob = st->prob;
  u64 n = prob->n;
  u64 p = prob->p;
  if (st->emit_enabled != 0ULL) {
    if (st->obbt_emit_cnt + 2ULL > L0_CARD_FAST_MAX_OBBT ||
        st->obbt_emit_kkt_off == NULL || st->obbt_emit_kkt_len == NULL ||
        st->emit_kkt_col == NULL || st->emit_kkt_tau == NULL ||
        st->emit_kkt_len >= st->emit_kkt_cap ||
        (*th_sl_io == 0xFFFFFFFFu && st->emit_theta_len >= st->emit_theta_cap)) {
      return 0ULL;
    }
  }
  u64 budget = 800000ULL / n;
  if (budget < 64ULL) {
    budget = 64ULL;
  }
  if (budget > 1024ULL) {
    budget = 1024ULL;
  }
  if (budget > p) {
    budget = p;
  }
  if (st->emit_enabled != 0ULL) {
    u64 rem_k = st->emit_kkt_cap - st->emit_kkt_len;
    if (budget > rem_k) {
      budget = rem_k;
    }
  }
  if (budget == 0ULL) {
    return 0ULL;
  }
  u64 n_sel = l0c_kkt_obbt_select_cols(st, budget);
  const f64 *yh_hi = st->work_2n;
  u32 kkt_off = (u32)st->emit_kkt_len;
  u64 n_kkt_emit = 0ULL;
  u64 tight_kkt = 0ULL;
  u64 ci = 0ULL;
  while (ci < n_sel) {
    if ((ci & 31ULL) == 0ULL && l0c_time_exceeded(st) != 0ULL) {
      break;
    }
    u32 j = st->mc_cands[ci];
    const f64 *xj = prob->X + (u64)j * n;
    f64 cur_hj = st->obbt_hi[j];
    f64 m0 = iv_is_finite(cur_hj)
      ? cur_hj
      : l0c_kkt_obbt_eval_tau_fast(xj, yh_hi, n, r_hi, 0.0);
    f64 best_fast = l0c_kkt_obbt_opt_tau_golden(xj, yh_hi, n, r_hi, m0, st->tmp4 + 3ULL);
    f64 best_tau = st->tmp4[3];
    if (best_tau > 0.0 && iv_is_finite(best_fast) && best_fast < cur_hj * 0.995) {
      f64 hi_cert = l0c_kkt_obbt_cert_tau(xj, yh_hi, n, r_hi, best_tau, st);
      if (iv_is_finite(hi_cert) && hi_cert < cur_hj) {
        st->obbt_hi[j] = hi_cert;
        tight_kkt = tight_kkt + 1ULL;
        if (st->emit_enabled != 0ULL) {
          u64 idx_k = st->emit_kkt_len;
          st->emit_kkt_col[idx_k] = j;
          st->emit_kkt_tau[idx_k] = best_tau;
          st->emit_kkt_len = idx_k + 1ULL;
          n_kkt_emit = n_kkt_emit + 1ULL;
        }
      }
    }
    ci = ci + 1ULL;
  }
  if (tight_kkt > 0ULL) {
    if (st->obbt_emit_cnt == 0ULL) {
      l0c_obbt_snapshot_pool(st);
    }
    st->obbt_tightened_cnt = st->obbt_tightened_cnt + tight_kkt;
    l0c_obbt_refresh_unbounded(st);
    if (st->emit_enabled != 0ULL && n_kkt_emit > 0ULL) {
      if (*th_sl_io == 0xFFFFFFFFu) {
        *th_sl_io = l0c_emit_save_theta(st, mu, theta);
      }
      if (*th_sl_io != 0xFFFFFFFFu) {
        u64 k = st->obbt_emit_cnt;
        st->obbt_emit_cnt = k + 1ULL;
        st->obbt_emit_mode[k] = L0C1_OBBT_DUAL_KKT;
        st->obbt_emit_mu[k] = mu;
        st->obbt_emit_th_slot[k] = *th_sl_io;
        st->obbt_emit_kkt_off[k] = kkt_off;
        st->obbt_emit_kkt_len[k] = (u32)n_kkt_emit;
      }
    }
  }
  return tight_kkt;
}

/* Fixed-point Dual <-> KKT-OBBT root contraction loop (up to 3 cached-dot rounds) */
BWEN_FN u64 l0c_kkt_obbt_fixed_point(L0CardState *st, const f64 *theta,
                                     f64 d_lo, f64 mu) {
  if (st->obbt_nonneg_ok == 0ULL || st->pool_len != st->pool_m ||
      !iv_is_finite(st->cutoff_P_hi) || !(st->cutoff_P_hi >= 0.0) ||
      theta == NULL || !iv_is_finite(d_lo) || !iv_is_finite(mu) || !(mu >= 0.0)) {
    return 0ULL;
  }
  const BwenProb *prob = st->prob;
  u64 n = prob->n;
  f64 init_d = d_lo;
  if (st->dot_cache_valid == 0ULL || l0c_hash_vec(theta, n) != st->dot_cache_hash ||
      !iv_is_finite(st->cert_fit_lo)) {
    if (!bwen_l0_card_fast_node_dual_lower(st, st->root_assign, theta, st->k_cap, mu)) {
      return 0ULL;
    }
    if (iv_is_finite(st->cert.D_lo) && st->cert.D_lo > init_d) {
      init_d = st->cert.D_lo;
    }
  }
  f64 fit_lo = st->cert_fit_lo;
  if (!iv_is_finite(fit_lo)) {
    return 0ULL;
  }
  f64 *yh_hi = st->work_2n;
  u64 i = 0ULL;
  while (i < n) {
    f64 yhi = f64_sub_hi(prob->y[i], theta[i]);
    if (!iv_is_finite(yhi)) {
      return 0ULL;
    }
    yh_hi[i] = yhi;
    i = i + 1ULL;
  }
  st->tmp4[0] = init_d;
  st->tmp4[1] = mu;
  st->tmp4_idx[0] = 0xFFFFFFFFu;
  if (!l0c_kkt_obbt_refresh_dual(st, fit_lo, st->tmp4)) {
    return 0ULL;
  }
  u64 total_tight = 0ULL;
  f64 P_cut = st->cutoff_P_hi;
  f64 eps_d = (st->emit_enabled != 0ULL)
    ? f64_mul_hi(1e-13, f64_add_hi(1.0, iv_abs(P_cut)))
    : 0.0;
  u64 rd = 0ULL;
  while (rd < 3ULL && l0c_time_exceeded(st) == 0ULL) {
    f64 cur_d = st->tmp4[0];
    f64 cur_mu = st->tmp4[1];
    f64 cur_d_safe = (eps_d > 0.0 && iv_is_finite(eps_d)) ? f64_sub_lo(cur_d, eps_d) : cur_d;
    f64 g_ref = f64_sub_hi(P_cut, cur_d_safe);
    if (!iv_is_finite(g_ref)) {
      break;
    }
    f64 delta_hi = (g_ref > 0.0) ? g_ref : 0.0;
    f64 r_hi = f64_sqrt_hi(f64_mul_hi(2.0, delta_hi));
    if (!iv_is_finite(r_hi)) {
      break;
    }
    u64 tight_xj = l0c_obbt_round(st, true, theta, cur_d_safe, cur_mu);
    if (st->emit_enabled != 0ULL && tight_xj > 0ULL &&
        st->tmp4_idx[0] == 0xFFFFFFFFu && st->obbt_emit_cnt > 0ULL) {
      st->tmp4_idx[0] = st->obbt_emit_th_slot[st->obbt_emit_cnt - 1ULL];
    }
    f64 kkt_mu = cur_mu;
    f64 kkt_r_hi = r_hi;
    if (tight_xj > 0ULL) {
      if (!l0c_kkt_obbt_refresh_dual(st, fit_lo, st->tmp4)) {
        total_tight = total_tight + tight_xj;
        break;
      }
      f64 kkt_d = st->tmp4[0];
      kkt_mu = st->tmp4[1];
      f64 kkt_d_safe = (eps_d > 0.0 && iv_is_finite(eps_d)) ? f64_sub_lo(kkt_d, eps_d) : kkt_d;
      f64 kkt_g = f64_sub_hi(P_cut, kkt_d_safe);
      if (!iv_is_finite(kkt_g)) {
        total_tight = total_tight + tight_xj;
        break;
      }
      f64 kkt_delta = (kkt_g > 0.0) ? kkt_g : 0.0;
      kkt_r_hi = f64_sqrt_hi(f64_mul_hi(2.0, kkt_delta));
      if (!iv_is_finite(kkt_r_hi)) {
        total_tight = total_tight + tight_xj;
        break;
      }
    }
    u64 tight_kkt = l0c_kkt_obbt_pass_kkt(st, theta, kkt_mu, kkt_r_hi, st->tmp4_idx);
    u64 rd_tight = tight_xj + tight_kkt;
    total_tight = total_tight + rd_tight;
    if (rd_tight == 0ULL) {
      break;
    }
    if (rd + 1ULL < 3ULL) {
      if (tight_kkt > 0ULL && !l0c_kkt_obbt_refresh_dual(st, fit_lo, st->tmp4)) {
        break;
      }
      f64 next_d = st->tmp4[0];
      f64 gain = next_d - cur_d;
      if (gain < 1e-6 * (1.0 + iv_abs(next_d)) && rd_tight < 4ULL) {
        break;
      }
    }
    rd = rd + 1ULL;
  }
  return total_tight;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_KKT_OBBT_H */
