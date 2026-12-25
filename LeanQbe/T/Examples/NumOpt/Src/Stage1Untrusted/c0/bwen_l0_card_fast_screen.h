#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_SCREEN_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_SCREEN_H

/*
 * bwen_l0_card_fast_screen.h - Part 3 of 7 for Stage-1 fast exact L0-Card / Path / Top-M:
 *   L0C1 screening/multi-cut emit helpers, cached cbar dual evaluation (EL0PS-2 outward-rounded
 *   mu re-opt), dual certification with Celer secant extrapolation, and unified EL0PS-1/EL0PS-2
 *   node screening & zero-rescan mu-cascade engine.
 */

#include "bwen_l0_card_fast_core.h"

static inline u64 l0c_alloc_mp_group(u64 mask) {
  u64 g = 0ULL;
  while (g < 64ULL) {
    if (((mask >> g) & 1ULL) == 0ULL) { return g; }
    g = g + 1ULL;
  }
  return 64ULL;
}

BWEN_FN u32 l0c_emit_save_theta(L0CardState *st, f64 mu, const f64 *theta) {
  if (st->emit_enabled == 0ULL || st->emit_theta_len >= st->emit_theta_cap) {
    return 0xFFFFFFFFu;
  }
  u64 n = st->prob->n;
  u32 slot = (u32)st->emit_theta_len;
  st->emit_theta_len = st->emit_theta_len + 1ULL;
  f64 *dst = st->emit_thetas + (u64)slot * (n + 1ULL);
  dst[0] = mu;
  u64 i = 0ULL;
  while (i < n) { dst[1ULL + i] = theta[i]; i = i + 1ULL; }
  return slot;
}

BWEN_FN bool l0c_emit_save_mc(L0CardState *st, u64 T, const u64 *w_int,
                              const f64 *thetas, u32 *th_slot_out, u32 *w_off_out) {
  if (st->emit_enabled == 0ULL || T == 0ULL ||
      st->emit_theta_len + T > st->emit_theta_cap ||
      st->emit_mc_w_len + T > st->emit_mc_w_cap) {
    *th_slot_out = 0xFFFFFFFFu;
    *w_off_out = 0xFFFFFFFFu;
    return false;
  }
  u64 n = st->prob->n;
  u32 th0 = (u32)st->emit_theta_len;
  u32 w0 = (u32)st->emit_mc_w_len;
  st->emit_theta_len = st->emit_theta_len + T;
  st->emit_mc_w_len = st->emit_mc_w_len + T;
  u64 t = 0ULL;
  while (t < T) {
    st->emit_mc_weights[(u64)w0 + t] = w_int[t];
    f64 *dst = st->emit_thetas + ((u64)th0 + t) * (n + 1ULL);
    const f64 *src = thetas + t * n;
    dst[0] = 0.0;
    u64 i = 0ULL;
    while (i < n) { dst[1ULL + i] = src[i]; i = i + 1ULL; }
    t = t + 1ULL;
  }
  *th_slot_out = th0;
  *w_off_out = w0;
  return true;
}

BWEN_FN void l0c_emit_append_scr(L0CardState *st, u64 scr_kind, f64 mu,
                                 u32 th_slot, u32 fix_off, u32 fix_len) {
  if (st->emit_enabled == 0ULL || fix_len == 0u || st->emit_scr_len >= st->emit_scr_cap) {
    return;
  }
  if (scr_kind != (u64)L0_EMIT_SCR_RESCREEN && scr_kind != (u64)L0_EMIT_SCR_PSD &&
      th_slot == 0xFFFFFFFFu) { return; }
  u32 sid = (u32)st->emit_scr_len;
  st->emit_scr_len = st->emit_scr_len + 1ULL;
  L0CardEmitScr *sr = &st->emit_scrs[sid];
  sr->mu = mu;
  sr->next = 0xFFFFFFFFu;
  sr->theta_slot = th_slot;
  sr->fix_off = fix_off;
  sr->fix_len = fix_len;
  sr->psd_ctx = L0_PSD_NO_CTX;
  if (scr_kind == (u64)L0_EMIT_SCR_MULTICUT) {
    sr->mc_w_off = st->scr_mc_w_off;
    sr->mc_T = (u8)st->scr_mc_T;
  } else if (scr_kind == (u64)L0_EMIT_SCR_PSD && st->psd != NULL) {
    sr->mc_w_off = st->scr_mc_w_off;
    sr->mc_T = (u8)st->scr_mc_T;
    sr->theta_slot = st->psd->ev_eta_off;
    sr->psd_ctx = st->psd->ev_use_ctx;
  } else {
    sr->mc_w_off = 0xFFFFFFFFu;
    sr->mc_T = 0u;
  }
  sr->scr_kind = (u8)scr_kind;
  sr->pad0 = 0u;
  if (st->ev_scr_head == 0xFFFFFFFFu) {
    st->ev_scr_head = sid;
    st->ev_scr_tail = sid;
  } else {
    st->emit_scrs[st->ev_scr_tail].next = sid;
    st->ev_scr_tail = sid;
  }
}

/* Outward-rounded node dual lower bound from cached st->mc_bar_c[j] + fit_lo (O(p_surv)).
 * Result is written into st->cert.tmp_lo; optionally re-optimizes *mu_io.
 */
BWEN_FN bool l0c_eval_cbar_dual_lower(L0CardState *st, const u8 *assign,
                                      f64 fit_lo, u64 r_rem, bool opt_mu, f64 *mu_io) {
  if (!iv_is_finite(fit_lo)) { return false; }
  const f64 *cbar = st->mc_bar_c;
  const f64 *lam0 = st->lam0;
  u64 ps = st->p_surv;
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  if (opt_mu) {
    if (comp_d) {
      u64 c = 0ULL;
      while (c < st->n_comps) { st->cl_g[c] = -1.0; c = c + 1ULL; }
    }
    u64 si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      u8 ast = assign[j];
      st->g_scores[j] = 0.0;
      if (ast == L0_CARD_FAST_UNDEC) {
        f64 gv = cbar[j] - lam0[j];
        f64 gp = (gv > 0.0) ? gv : 0.0;
        st->g_scores[j] = gp;
        if (comp_d) {
          u32 cid = st->comp_id[j];
          if (gp > st->cl_g[cid]) { st->cl_g[cid] = gp; }
        }
      }
      si = si + 1ULL;
    }
    *mu_io = l0c_select_mu_topr(st, assign, r_rem);
  }
  f64 mu = *mu_io;
  if (!iv_is_finite(mu) || !(mu >= 0.0)) { return false; }
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; }
  }
  u64 g = 0ULL;
  while (g < 64ULL) { st->mp_cnt[g] = 0u; st->mp_max[g] = iv_ninf(); g = g + 1ULL; }
  f64 *acc = st->tmp4 + 8ULL;
  acc[0] = 0.0;
  acc[1] = (r_rem > 0ULL && mu > 0.0) ? f64_mul_hi((f64)r_rem, mu) : 0.0;
  if (!iv_is_finite(acc[1])) { return false; }
  u64 si = 0ULL;
  while (si < ps) {
    u64 j = (u64)st->surv[si];
    u8 ast = assign[j];
    if (ast != L0_CARD_FAST_FIXED0) {
      f64 cj = cbar[j];
      if (!iv_is_finite(cj)) { return false; }
      if (!l0c_dual_accum_col(st, j, ast, cj, mu, acc)) { return false; }
    }
    si = si + 1ULL;
  }
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      if (st->cl_g[c] > 0.0) {
        acc[1] = f64_add_hi(acc[1], st->cl_g[c]);
        if (!iv_is_finite(acc[1])) { return false; }
      }
      c = c + 1ULL;
    }
  }
  f64 bonus_lo = 0.0;
  g = 0ULL;
  while (g < 64ULL) {
    if (st->mp_cnt[g] > 0u) {
      f64 mg = st->mp_max[g];
      if (!iv_is_finite(mg)) { return false; }
      if (mg < mu) {
        f64 b_g = f64_sub_lo(mu, mg);
        if (b_g > 0.0) { bonus_lo = f64_add_lo(bonus_lo, b_g); }
      } else if (comp_d && mg > mu) {
        f64 e_g = f64_sub_hi(mg, mu);
        if (e_g > 0.0) { acc[1] = f64_add_hi(acc[1], e_g); }
      }
      if (!iv_is_finite(bonus_lo) || !iv_is_finite(acc[1])) { return false; }
    }
    g = g + 1ULL;
  }
  f64 d_lo = f64_sub_lo(f64_add_lo(fit_lo, f64_add_lo(acc[0], bonus_lo)), acc[1]);
  if (!iv_is_finite(d_lo)) { return false; }
  st->cert.tmp_lo = d_lo;
  return true;
}

BWEN_FN bool l0c_certify_node_dual(L0CardState *st, const u8 *assign, u64 r_rem,
                                   f64 mu, f64 alpha, u64 ws_len) {
  f64 cutoff = st->cutoff_P_hi;
  f64 tol_eff = l0c_tol_eff(st, cutoff);
  if (st->full_gram != 0ULL && st->emit_enabled == 0ULL &&
      l0c_gram_dual_lower(st, assign, r_rem, mu, alpha)) {
    if (st->cert.D_lo > st->ev_D_lo) { st->ev_D_lo = st->cert.D_lo; }
    f64 gap_hi = f64_sub_hi(cutoff, st->cert.D_lo);
    if (iv_is_finite(gap_hi) && gap_hi <= tol_eff) { return true; }
  }
  l0c_build_residual(st, ws_len);
  u64 n = st->prob->n;
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 16ULL) {
    v4f64 va = c0_v4f64_splat(alpha);
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      c0_v4f64_storeu(st->theta_buf + i, c0_v4f64_mul(va, c0_v4f64_loadu(st->r_buf + i)));
      i = i + 4ULL;
    }
  }
#endif
  while (i < n) { st->theta_buf[i] = alpha * st->r_buf[i]; i = i + 1ULL; }
  if (bwen_l0_card_fast_node_dual_lower(st, assign, st->theta_buf, r_rem, mu)) {
    st->cert_mu = mu;
    if ((st->flags & L0_CARD_FAST_FLAG_EL0PS2) != 0ULL && r_rem > 0ULL &&
        st->dot_cache_valid != 0ULL) {
      f64 mu_iv = mu;
      if (l0c_eval_cbar_dual_lower(st, assign, st->cert_fit_lo, r_rem, true, &mu_iv) &&
          st->cert.tmp_lo > st->cert.D_lo) {
        st->cert.D_lo = st->cert.tmp_lo;
        st->cert_mu = mu_iv;
        mu = mu_iv;
      }
    }
    if (st->cert.D_lo > st->ev_D_lo) { st->ev_D_lo = st->cert.D_lo; }
    f64 gap_hi = f64_sub_hi(cutoff, st->cert.D_lo);
    if (iv_is_finite(gap_hi) && gap_hi <= tol_eff) { return true; }
  }
  /* Celer/Anderson 1-step secant dual extrapolation when primary dual is close to pruning */
  if (st->r_prev_valid != 0ULL && iv_is_finite(st->cert.D_lo) &&
      st->pool_len == st->pool_m && iv_is_finite(cutoff)) {
    f64 gap_cur = cutoff - st->cert.D_lo;
    if (gap_cur > tol_eff && gap_cur < 0.05 * (1.0 + iv_abs(cutoff))) {
      f64 d_save = st->cert.D_lo;
      f64 fit_save = st->cert_fit_lo;
      f64 mu_save = st->cert_mu;
      f64 *th_ex = st->work_2n;
      f64 w = 0.35;
      i = 0ULL;
      while (i < n) {
        th_ex[i] = alpha * ((1.0 + w) * st->r_buf[i] - w * st->r_prev[i]);
        i = i + 1ULL;
      }
      if (bwen_l0_card_fast_node_dual_lower(st, assign, th_ex, r_rem, mu)) {
        f64 mu_ex = mu;
        if ((st->flags & L0_CARD_FAST_FLAG_EL0PS2) != 0ULL && r_rem > 0ULL &&
            st->dot_cache_valid != 0ULL) {
          if (l0c_eval_cbar_dual_lower(st, assign, st->cert_fit_lo, r_rem, true, &mu_ex) &&
              st->cert.tmp_lo > st->cert.D_lo) {
            st->cert.D_lo = st->cert.tmp_lo;
          }
        }
        if (st->cert.D_lo > d_save) {
          i = 0ULL;
          while (i < n) { st->theta_buf[i] = th_ex[i]; i = i + 1ULL; }
          st->cert_mu = mu_ex;
          st->dot_cache_hash = l0c_hash_vec(st->theta_buf, n);
          if (st->cert.D_lo > st->ev_D_lo) { st->ev_D_lo = st->cert.D_lo; }
          f64 gap_ex = f64_sub_hi(cutoff, st->cert.D_lo);
          if (iv_is_finite(gap_ex) && gap_ex <= tol_eff) { return true; }
        } else {
          st->cert.D_lo = d_save;
          st->cert_fit_lo = fit_save;
          st->cert_mu = mu_save;
          st->dot_cache_valid = 0ULL;
        }
      } else {
        st->cert.D_lo = d_save;
        st->cert_fit_lo = fit_save;
        st->cert_mu = mu_save;
        st->dot_cache_valid = 0ULL;
      }
    }
  }
  return false;
}

/* Unified outward-rounded node screening & zero-rescan mu-cascade engine (EL0PS-1 & EL0PS-2).
 * Reads st->mc_bar_c (and st->beta_tmp when scr_mode bit 8 is set) and appends L0C1 records
 * into (st->ev_scr_head, st->ev_scr_tail) when st->emit_enabled != 0 and scr_kind0 != 0.
 */
BWEN_FN u64 l0c_screen_from_cbar(L0CardState *st, u8 *assign, f64 fit_lo,
                                 f64 gap_hi, f64 mu, u64 scr_mode) {
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0) || !iv_is_finite(mu) || !(mu >= 0.0)) {
    return 0ULL;
  }
  const f64 *cbar = st->mc_bar_c;
  const f64 *lam0 = st->lam0;
  u64 scr_kind0 = scr_mode & 255ULL;
  bool use_clo = ((scr_mode >> 8ULL) & 1ULL) != 0ULL;
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  bool el0ps1 = (st->flags & L0_CARD_FAST_FLAG_EL0PS1) != 0ULL;
  bool el0ps2 = (st->flags & L0_CARD_FAST_FLAG_EL0PS2) != 0ULL;
  u64 max_rounds = el0ps2 ? 4ULL : 1ULL;
  u64 ps = st->p_surv;
  u64 total_fixed = 0ULL;
  bool emitted_primary = false;
  f64 cur_gap = gap_hi;
  f64 cur_mu = mu;
  u64 rd = 0ULL;
  while (rd < max_rounds) {
    u64 rd_fix_off = st->fix_len;
    u64 rd_fixed = 0ULL;
    u64 rd_f1_mp = 0ULL;
    f64 margin = (st->emit_enabled != 0ULL || !use_clo)
      ? f64_mul_hi(1e-10, f64_add_hi(1.0, f64_add_hi(iv_abs(st->cutoff_P_hi), cur_gap)))
      : 0.0;
    f64 gap_chk = (margin > 0.0) ? f64_add_hi(cur_gap, margin) : cur_gap;
    if (!iv_is_finite(gap_chk)) { break; }
    /* Phase 1: FIX0 on UNDEC */
    u64 si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      if (assign[j] == L0_CARD_FAST_UNDEC) {
        if (st->fix_len >= st->fix_cap) { break; }
        f64 cj_hi = cbar[j];
        if (iv_is_finite(cj_hi)) {
          f64 sum_hi = f64_add_hi(cj_hi, gap_chk);
          f64 thr_lo = f64_add_lo(lam0[j], cur_mu);
          if (iv_is_finite(sum_hi) && iv_is_finite(thr_lo) && sum_hi < thr_lo) {
            assign[j] = L0_CARD_FAST_FIXED0;
            st->fix_ops[st->fix_len].var = (u32)j;
            st->fix_ops[st->fix_len].val = (u32)L0_CARD_FAST_FIXED0;
            st->fix_len = st->fix_len + 1ULL;
            rd_fixed = rd_fixed + 1ULL;
          }
        }
      }
      si = si + 1ULL;
    }
    /* Phase 2 (EL0PS-1): Dominated-member MP_DOM0 inside pre-existing MUST_PICK clusters */
    if (el0ps1 && comp_d && st->cur_must_mask != 0ULL) {
      u64 g = 0ULL;
      while (g < 64ULL) { st->mp_cnt[g] = 0u; st->mp_max[g] = iv_ninf(); g = g + 1ULL; }
      si = 0ULL;
      while (si < ps) {
        u64 j = (u64)st->surv[si];
        u8 ast = assign[j];
        if (ast >= L0_CARD_FAST_MP_BASE) {
          u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
          if (mg < 64ULL && iv_is_finite(cbar[j])) {
            f64 gj_hi = f64_sub_hi(cbar[j], lam0[j]);
            if (st->mp_cnt[mg] == 0u || gj_hi > st->mp_max[mg]) { st->mp_max[mg] = gj_hi; }
            st->mp_cnt[mg] = st->mp_cnt[mg] + 1u;
          }
        }
        si = si + 1ULL;
      }
      si = 0ULL;
      while (si < ps) {
        u64 j = (u64)st->surv[si];
        u8 ast = assign[j];
        if (ast >= L0_CARD_FAST_MP_BASE) {
          if (st->fix_len >= st->fix_cap) { break; }
          u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
          if (mg < 64ULL && ((st->cur_must_mask >> mg) & 1ULL) != 0ULL &&
              st->mp_cnt[mg] > 0u && iv_is_finite(cbar[j]) && iv_is_finite(st->mp_max[mg])) {
            f64 gj_hi = f64_sub_hi(cbar[j], lam0[j]);
            f64 adv_lo = f64_sub_lo(st->mp_max[mg], gj_hi);
            if (iv_is_finite(adv_lo) && adv_lo > gap_chk) {
              assign[j] = L0_CARD_FAST_FIXED0;
              st->fix_ops[st->fix_len].var = (u32)j;
              st->fix_ops[st->fix_len].val = L0_CARD_OP_MP_DOM0;
              st->fix_len = st->fix_len + 1ULL;
              rd_fixed = rd_fixed + 1ULL;
            }
          }
        }
        si = si + 1ULL;
      }
    }
    /* Phase 3: FIX1 on UNDEC when !comp_d */
    bool allow_fix1_noncd = false;
    if (!comp_d) {
      if (el0ps1) {
        allow_fix1_noncd = true;
      } else if (st->cur_must_mask == 0ULL && (st->emit_enabled == 0ULL || el0ps2)) {
        allow_fix1_noncd = true;
      }
    }
    if (allow_fix1_noncd) {
      si = 0ULL;
      while (si < ps) {
        u64 j = (u64)st->surv[si];
        if (assign[j] == L0_CARD_FAST_UNDEC) {
          if (st->fix_len >= st->fix_cap) { break; }
          f64 exc = iv_ninf();
          if (use_clo && st->emit_enabled == 0ULL) {
            if (st->beta_tmp[j] > 0.0) {
              exc = f64_sub_lo(st->beta_tmp[j], f64_add_hi(lam0[j], cur_mu));
            }
          } else if (iv_is_finite(cbar[j])) {
            exc = f64_sub_hi(cbar[j], f64_add_lo(lam0[j], cur_mu));
          }
          if (iv_is_finite(exc) && exc > gap_chk) {
            assign[j] = L0_CARD_FAST_FIXED1;
            st->fix_ops[st->fix_len].var = (u32)j;
            st->fix_ops[st->fix_len].val = (u32)L0_CARD_FAST_FIXED1;
            st->fix_len = st->fix_len + 1ULL;
            rd_fixed = rd_fixed + 1ULL;
            rd_f1_mp = rd_f1_mp + 1ULL;
          }
        }
        si = si + 1ULL;
      }
    }
    /* Phase 4 (EL0PS-1): COMP_DISTINCT intra-cluster FIX1 & MUST_PICK cluster screening */
    if (el0ps1 && comp_d) {
      u64 nc = st->n_comps;
      u64 cid = 0ULL;
      while (cid < nc) {
        if (st->fix_len >= st->fix_cap) { break; }
        u64 c_lo = (u64)st->sos_off[cid];
        u64 c_hi = (u64)st->sos_off[cid + 1ULL];
        bool free_cl = true;
        u64 u_cnt = 0ULL;
        u32 best_j = 0u;
        f64 best_dh = 0.0;
        f64 sec_dh = 0.0;
        u64 k = c_lo;
        while (k < c_hi) {
          u32 cj = st->sos_cols[k];
          u8 ast = assign[cj];
          if (ast == L0_CARD_FAST_FIXED1 || ast >= L0_CARD_FAST_MP_BASE) {
            free_cl = false; break;
          }
          if (ast == L0_CARD_FAST_UNDEC) {
            u_cnt = u_cnt + 1ULL;
            f64 dj = iv_is_finite(cbar[cj])
              ? f64_sub_hi(cbar[cj], f64_add_lo(lam0[cj], cur_mu)) : 0.0;
            if (!iv_is_finite(dj) || dj < 0.0) { dj = 0.0; }
            if (u_cnt == 1ULL || dj > best_dh) {
              if (u_cnt > 1ULL && best_dh > sec_dh) { sec_dh = best_dh; }
              best_dh = dj;
              best_j = cj;
            } else if (dj > sec_dh) {
              sec_dh = dj;
            }
          }
          k = k + 1ULL;
        }
        if (free_cl && u_cnt > 0ULL && best_dh > gap_chk) {
          f64 adv_lo = f64_sub_lo(best_dh, sec_dh);
          if (iv_is_finite(adv_lo) && adv_lo > gap_chk) {
            assign[best_j] = L0_CARD_FAST_FIXED1;
            k = c_lo;
            while (k < c_hi) {
              u32 cj = st->sos_cols[k];
              if (cj != best_j) { assign[cj] = L0_CARD_FAST_FIXED0; }
              k = k + 1ULL;
            }
            st->fix_ops[st->fix_len].var = best_j;
            st->fix_ops[st->fix_len].val = (u32)L0_CARD_FAST_FIXED1;
            st->fix_len = st->fix_len + 1ULL;
            rd_fixed = rd_fixed + 1ULL;
            rd_f1_mp = rd_f1_mp + 1ULL;
          } else if (u_cnt >= 2ULL) {
            u64 ng = l0c_alloc_mp_group(st->cur_must_mask);
            if (ng < 64ULL) {
              u8 mtag = (u8)(L0_CARD_FAST_MP_BASE + ng);
              k = c_lo;
              while (k < c_hi) {
                u32 cj = st->sos_cols[k];
                if (assign[cj] == L0_CARD_FAST_UNDEC) { assign[cj] = mtag; }
                k = k + 1ULL;
              }
              st->cur_must_mask = st->cur_must_mask | (1ULL << ng);
              st->fix_ops[st->fix_len].var = (u32)cid;
              st->fix_ops[st->fix_len].val = L0_CARD_OP_COMP_MP_BASE + (u32)ng;
              st->fix_len = st->fix_len + 1ULL;
              rd_fixed = rd_fixed + 1ULL;
              rd_f1_mp = rd_f1_mp + 1ULL;
            }
          }
        }
        cid = cid + 1ULL;
      }
    }
    if (rd_fixed > 0ULL && st->emit_enabled != 0ULL && scr_kind0 != 0ULL) {
      u64 ek = emitted_primary ? (u64)L0_EMIT_SCR_RESCREEN : scr_kind0;
      u32 eth = emitted_primary ? 0xFFFFFFFFu : st->scr_th_slot;
      if (!emitted_primary && scr_kind0 == (u64)L0_EMIT_SCR_SINGLE && eth == 0xFFFFFFFFu) {
        eth = l0c_emit_save_theta(st, cur_mu, st->theta_buf);
      }
      l0c_emit_append_scr(st, ek, cur_mu, eth, (u32)rd_fix_off, (u32)rd_fixed);
      emitted_primary = true;
    }
    total_fixed = total_fixed + rd_fixed;
    if (!el0ps2 || rd_f1_mp == 0ULL || !iv_is_finite(fit_lo)) { break; }
    /* EL0PS-2 zero-rescan cascade: recompute k1, r_rem, optimal mu & D_lo on same cbar! */
    u64 k1_now = 0ULL;
    si = 0ULL;
    while (si < ps) {
      if (assign[st->surv[si]] == L0_CARD_FAST_FIXED1) { k1_now = k1_now + 1ULL; }
      si = si + 1ULL;
    }
    if (k1_now > st->k_cap) { break; }
    u64 r_now = st->k_cap - k1_now;
    f64 next_mu = cur_mu;
    if (!l0c_eval_cbar_dual_lower(st, assign, fit_lo, r_now, true, &next_mu)) { break; }
    f64 next_gap = f64_sub_hi(st->cutoff_P_hi, st->cert.tmp_lo);
    if (!iv_is_finite(next_gap)) { break; }
    if (next_gap < 0.0) { next_gap = 0.0; }
    cur_mu = next_mu;
    cur_gap = next_gap;
    rd = rd + 1ULL;
  }
  return total_fixed;
}

/* Zero-rescan cached-dot node screening (0 extra X^T theta scans when hash matches) */
BWEN_FN u64 l0c_screen_node(L0CardState *st, u8 *assign, f64 gap_hi, f64 mu) {
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0) || !iv_is_finite(mu) || !(mu >= 0.0)) {
    return 0ULL;
  }
  const BwenProb *prob = st->prob;
  BwenCertOut *out = &st->cert;
  u64 n = prob->n;
  f64 *theta = st->theta_buf;
  bool use_cache = (st->dot_cache_valid != 0ULL &&
                    l0c_hash_vec(theta, n) == st->dot_cache_hash);
  f64 fit_lo = use_cache ? st->cert_fit_lo : iv_ninf();
  f64 coeff_tau_hi = iv_pinf();
  bool fast_cs = false;
  if (!use_cache) {
    f64 yt_lo = 0.0; f64 yt_hi = 0.0;
    if (!l0c_iv_dot_f64(prob->y, theta, n, &yt_lo, &yt_hi)) { return 0ULL; }
    if (!l0c_iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) { return 0ULL; }
    fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, out->tmp_hi));
    coeff_tau_hi = f64_mul_hi(st->n_coeff_hi, f64_sqrt_hi(out->tmp_hi));
    fast_cs = iv_is_finite(coeff_tau_hi) && iv_is_finite(st->eta_n);
  }
  bool need_clo = (st->emit_enabled == 0ULL);
  f64 *cbar = st->mc_bar_c;
  f64 *clo = st->beta_tmp;
  u64 ps = st->p_surv;
  u64 si = 0ULL;
  while (si < ps) {
    u64 j = (u64)st->surv[si];
    if (assign[j] == L0_CARD_FAST_FIXED0) {
      cbar[j] = 0.0;
      if (need_clo) { clo[j] = 0.0; }
    } else {
      f64 cj_hi = iv_pinf();
      f64 cj_lo = 0.0;
      if (use_cache && iv_is_finite(st->dot_lo[j]) && iv_is_finite(st->dot_hi[j])) {
        f64 vlo = st->dot_lo[j]; f64 vhi = st->dot_hi[j];
        cj_hi = bwen_coord_conj_hi_p(prob, j, vlo, vhi);
        if (need_clo) { cj_lo = l0c_coord_conj_lo_p(prob, j, vlo, vhi); }
      } else {
        const f64 *xj = prob->X + j * n;
        bool did_cs = false;
        if (fast_cs) {
          f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_iv_hi[j], coeff_tau_hi), st->eta_n);
          if (iv_is_finite(err_hi) &&
              l0c_iv_dot_norm_f64(xj, theta, n, err_hi, &out->tmp_lo, &out->tmp_hi)) {
            cj_hi = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
            if (need_clo) { cj_lo = l0c_coord_conj_lo_p(prob, j, out->tmp_lo, out->tmp_hi); }
            did_cs = true;
          }
        }
        if (!did_cs && l0c_iv_dot_f64(xj, theta, n, &out->tmp_lo, &out->tmp_hi)) {
          cj_hi = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
          if (need_clo) { cj_lo = l0c_coord_conj_lo_p(prob, j, out->tmp_lo, out->tmp_hi); }
        }
      }
      cbar[j] = cj_hi;
      if (need_clo) { clo[j] = cj_lo; }
    }
    si = si + 1ULL;
  }
  st->scr_th_slot = 0xFFFFFFFFu;
  st->scr_mc_T = 0u;
  st->scr_mc_w_off = 0xFFFFFFFFu;
  u64 mode = (u64)L0_EMIT_SCR_SINGLE | (need_clo ? 256ULL : 0ULL);
  return l0c_screen_from_cbar(st, assign, fit_lo, gap_hi, mu, mode);
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_SCREEN_H */
