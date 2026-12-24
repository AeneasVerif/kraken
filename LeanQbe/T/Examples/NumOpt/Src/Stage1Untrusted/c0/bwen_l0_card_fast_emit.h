#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_EMIT_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_EMIT_H

/*
 * bwen_l0_card_fast_emit.h - Part 6 of 7 for Stage-1 fast exact L0-Card / Path / Top-M:
 *   Fix-op replay, root-survivor compaction, root initialization (with EL0PS-1/2/4),
 *   best-first heap, assignment reconstruction, and L0C1 binary proof-tree emission.
 */

#include "bwen_l0_card_fast_depth_psd.h"

BWEN_FN void l0c_emit_init_meta(L0CardState *st, u32 nid) {
  if (st->emit_enabled == 0ULL || (u64)nid >= st->tree_cap) { return; }
  L0CardEmitMeta *em = &st->emit_meta[nid];
  em->mc_mu = 0.0;
  em->child0 = 0xFFFFFFFFu;
  em->child1 = 0xFFFFFFFFu;
  em->theta_slot = 0xFFFFFFFFu;
  em->scr_head = 0xFFFFFFFFu;
  em->scr_tail = 0xFFFFFFFFu;
  em->mc_w_off = 0xFFFFFFFFu;
  em->b_aux0 = 0u;
  em->b_aux1 = 0u;
  em->pool_idx = 0u;
  em->kind = L0_NODE_KIND_OPEN;
  em->collapse_op = 0u;
  em->mp_g = 0u;
  em->mc_T = 0u;
  if (st->psd != NULL && st->psd->emit_meta != NULL) {
    L0CardEmitPsdMeta *pm = &st->psd->emit_meta[nid];
    pm->scr_head = 0xFFFFFFFFu;
    pm->scr_tail = 0xFFFFFFFFu;
    pm->eta_off = 0xFFFFFFFFu;
    pm->owner_ctx = L0_PSD_NO_CTX;
    pm->use_ctx = L0_PSD_NO_CTX;
    pm->is_mc = 0u;
    pm->pad0 = 0u;
  }
}

BWEN_FN void l0c_emit_splice_scr(L0CardState *st, u32 *dst_head, u32 *dst_tail,
                                 u32 src_head, u32 src_tail) {
  if (st->emit_enabled == 0ULL || src_head == 0xFFFFFFFFu) { return; }
  if (*dst_head == 0xFFFFFFFFu) {
    *dst_head = src_head;
    *dst_tail = src_tail;
  } else {
    st->emit_scrs[*dst_tail].next = src_head;
    *dst_tail = src_tail;
  }
}

BWEN_FN void l0c_apply_fix_op(const L0CardState *st, const L0CardFixOp *op,
                              u8 *assign, u64 *must_mask_io) {
  u32 val = op->val;
  if (val == (u32)L0_CARD_FAST_FIXED0 || val == L0_CARD_OP_MP_DOM0) {
    assign[op->var] = L0_CARD_FAST_FIXED0;
    return;
  }
  if (val == (u32)L0_CARD_FAST_FIXED1) {
    assign[op->var] = L0_CARD_FAST_FIXED1;
    bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                  (st->comp_id != NULL);
    if (comp_d) {
      u32 cid = st->sos_comp_id[op->var];
      u64 c_lo = (u64)st->sos_off[cid];
      u64 c_hi = (u64)st->sos_off[cid + 1u];
      u64 k = c_lo;
      while (k < c_hi) {
        u32 cj = st->sos_cols[k];
        if (cj != op->var) { assign[cj] = L0_CARD_FAST_FIXED0; }
        k = k + 1ULL;
      }
    }
    return;
  }
  if (val <= (u32)L0_CARD_FAST_FIXED1) {
    assign[op->var] = (u8)val;
    return;
  }
  if (val >= L0_CARD_OP_COMP_MP_BASE && val < L0_CARD_OP_COMP_MP_BASE + 64u) {
    u64 g = (u64)(val - L0_CARD_OP_COMP_MP_BASE);
    u32 cid = op->var;
    if (g < 64ULL && (u64)cid < st->n_sos_comps) {
      *must_mask_io = (*must_mask_io) | (1ULL << g);
      u8 tag = (u8)(L0_CARD_FAST_MP_BASE + g);
      u64 c_lo = (u64)st->sos_off[cid];
      u64 c_hi = (u64)st->sos_off[cid + 1u];
      u64 k = c_lo;
      while (k < c_hi) {
        u32 cj = st->sos_cols[k];
        if (assign[cj] == L0_CARD_FAST_UNDEC || assign[cj] == tag) { assign[cj] = tag; }
        k = k + 1ULL;
      }
    }
    return;
  }
  u64 lo = (u64)(op->var >> 16u);
  u64 len = (u64)(op->var & 0xFFFFu);
  u64 end = lo + len;
  if (end > st->prob->p) { return; }
  if (val == L0_CARD_OP_SLICE_FIX0) {
    u64 k = lo;
    while (k < end) {
      u32 cj = st->sos_cols[k];
      if (assign[cj] != L0_CARD_FAST_FIXED1) { assign[cj] = L0_CARD_FAST_FIXED0; }
      k = k + 1ULL;
    }
  } else if (val == L0_CARD_OP_SLICE_UNDEC) {
    u64 k = lo;
    while (k < end) {
      u32 cj = st->sos_cols[k];
      if (assign[cj] >= L0_CARD_FAST_MP_BASE) { assign[cj] = L0_CARD_FAST_UNDEC; }
      k = k + 1ULL;
    }
  } else if (val >= L0_CARD_OP_SLICE_MP_BASE && val < L0_CARD_OP_SLICE_MP_BASE + 64u) {
    u64 g = (u64)(val - L0_CARD_OP_SLICE_MP_BASE);
    *must_mask_io = (*must_mask_io) | (1ULL << g);
    u8 tag = (u8)(L0_CARD_FAST_MP_BASE + g);
    u64 k = lo;
    while (k < end) {
      u32 cj = st->sos_cols[k];
      if (assign[cj] == L0_CARD_FAST_UNDEC || assign[cj] == tag) { assign[cj] = tag; }
      k = k + 1ULL;
    }
  }
}

BWEN_FN void l0c_compact_root_survivors(L0CardState *st) {
  u64 p = st->prob->p;
  if (p <= 64ULL) { return; }
  u64 new_ps = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (st->root_assign[j] != L0_CARD_FAST_FIXED0) {
      st->surv[new_ps] = (u32)j;
      new_ps = new_ps + 1ULL;
    }
    j = j + 1ULL;
  }
  if (new_ps < st->p_surv) {
    st->p_surv = new_ps;
    st->surv_compacted = 1ULL;
    if (st->full_gram == 0ULL && st->res_mode == 0ULL) {
      st->cache_used = 0ULL;
      j = 0ULL;
      while (j < p) { st->col_to_slot[j] = -1; j = j + 1ULL; }
      j = 0ULL;
      while (j < st->cache_cap) {
        st->slot_col[j] = 0xFFFFFFFFu; st->slot_stamp[j] = 0ULL; j = j + 1ULL;
      }
    }
  }
}

/* Count (k1, n_undec, mp_act, empty_mp) on surviving columns; returns empty_mp */
BWEN_FN bool l0c_count_assign_stats(L0CardState *st, const u8 *assign, u64 mm,
                                    u64 *k1_out, u64 *n_und_out, u64 *mp_act_out) {
  u64 ps = st->p_surv;
  u64 k1 = 0ULL; u64 n_und = 0ULL;
  u64 g = 0ULL;
  while (g < 64ULL) { st->mp_cnt[g] = 0u; g = g + 1ULL; }
  u64 si = 0ULL;
  while (si < ps) {
    u8 ast = assign[st->surv[si]];
    if (ast == L0_CARD_FAST_FIXED1) { k1 = k1 + 1ULL; }
    else if (ast == L0_CARD_FAST_UNDEC) { n_und = n_und + 1ULL; }
    else if (ast >= L0_CARD_FAST_MP_BASE) {
      n_und = n_und + 1ULL;
      u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
      if (mg < 64ULL) { st->mp_cnt[mg] = st->mp_cnt[mg] + 1u; }
    }
    si = si + 1ULL;
  }
  u64 mp_act = 0ULL;
  bool empty_mp = false;
  if (mm != 0ULL) {
    g = 0ULL;
    while (g < 64ULL) {
      if (((mm >> g) & 1ULL) != 0ULL) {
        mp_act = mp_act + 1ULL;
        if (st->mp_cnt[g] == 0u) { empty_mp = true; }
      }
      g = g + 1ULL;
    }
  }
  *k1_out = k1;
  *n_und_out = n_und;
  *mp_act_out = mp_act;
  return empty_mp;
}

BWEN_FN void l0c_psd_init_root_step(L0CardState *st, f64 *best_root_D_lo_io, u64 *rk1_io) {
  L0CardFastPsd *psd = st->psd;
  if (st->ev_pruned != 0ULL || psd == NULL ||
      (st->flags & L0_CARD_FAST_FLAG_DEPTH_PSD) == 0ULL) {
    return;
  }
  psd->ev_scr_head = 0xFFFFFFFFu;
  psd->ev_scr_tail = 0xFFFFFFFFu;
  u8 rctx = l0c_psd_try_create(st, st->root_assign, *rk1_io, 0ULL, 0u, true);
  if (rctx == L0_PSD_NO_CTX) { return; }
  psd->root_ctx = rctx;
  psd->ctxs[(u64)rctx].owner_nid = 0u;
  l0c_emit_splice_scr(st, &psd->root_scr_head, &psd->root_scr_tail,
                      psd->ev_scr_head, psd->ev_scr_tail);
  psd->ev_scr_head = 0xFFFFFFFFu;
  psd->ev_scr_tail = 0xFFFFFFFFu;
  if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > *best_root_D_lo_io) {
    *best_root_D_lo_io = st->ev_D_lo;
    st->min_D_lo = st->ev_D_lo;
  }
  if (st->ev_pruned == 0ULL && psd->root_scr_head != 0xFFFFFFFFu) {
    u64 rk1 = *rk1_io; u64 rund = 0ULL; u64 rmp = 0ULL;
    l0c_compact_root_survivors(st);
    (void)l0c_count_assign_stats(st, st->root_assign, st->cur_must_mask, &rk1, &rund, &rmp);
    *rk1_io = rk1;
    st->ev_k1_out = rk1;
    if ((rk1 == st->k_cap || rund == 0ULL) && st->cur_must_mask == 0ULL) {
      l0c_close_fixed_leaf(st, st->root_assign);
      if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > *best_root_D_lo_io) {
        *best_root_D_lo_io = st->ev_D_lo;
        st->min_D_lo = st->ev_D_lo;
      }
    }
  }
}

BWEN_FN f64 l0c_init_root(L0CardState *st) {
  l0c_obbt_init(st);
  const BwenProb *prob = st->prob;
  u64 p = prob->p;
  u64 k_cap = st->k_cap;
  bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  st->pool_len = 0ULL;
  st->best_P_hi = iv_pinf();
  st->cutoff_P_hi = iv_pinf();
  st->persp_cands_len = 0ULL;
  st->min_leaf_D_lo = iv_pinf();
  st->min_prune_D_lo = iv_pinf();
  st->cur_must_mask = 0ULL;
  st->root_must_mask = 0ULL;
  st->allow_mid_simprune = 0ULL;
  st->ev_depth = 0ULL;
  st->cert_mu = 0.0;
  st->root_scr_head = 0xFFFFFFFFu;
  st->root_scr_tail = 0xFFFFFFFFu;
  st->ev_scr_head = 0xFFFFFFFFu;
  st->ev_scr_tail = 0xFFFFFFFFu;
  if (st->psd != NULL) { l0c_psd_reset_solve(st); }
  st->mc_seed_len = 0ULL;
  st->p_surv = p;
  if (st->full_gram == 0ULL && st->res_mode == 0ULL && st->surv_compacted != 0ULL) {
    st->cache_used = 0ULL;
    u64 jc = 0ULL;
    while (jc < p) { st->col_to_slot[jc] = -1; jc = jc + 1ULL; }
    jc = 0ULL;
    while (jc < st->cache_cap) {
      st->slot_col[jc] = 0xFFFFFFFFu; st->slot_stamp[jc] = 0ULL; jc = jc + 1ULL;
    }
  }
  st->surv_compacted = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    st->beta_best[j] = 0.0;
    st->beta_cand[j] = 0.0;
    st->root_assign[j] = L0_CARD_FAST_UNDEC;
    st->vis_flag[j] = 0u;
    st->in_act[j] = 0u;
    st->surv[j] = (u32)j;
    j = j + 1ULL;
  }
  if (!exact_k) { (void)l0c_pool_try_insert(st, st->cand_supp, st->cand_vals, 0ULL); }
  if (st->prev_supp_len > 0ULL && st->prev_supp_len < k_cap) {
    u64 pm = st->prev_supp_len;
    j = 0ULL;
    while (j < p) { st->in_act[j] = 0u; j = j + 1ULL; }
    (void)l0c_solve_active_qp(st, st->best_supp, pm, st->cand_vals2);
    l0c_grad_from_supp(st, st->best_supp, st->cand_vals2, pm);
    u64 t = 0ULL;
    while (t < pm) {
      st->in_act[st->best_supp[t]] = 1u;
      st->cand_supp[t] = st->best_supp[t];
      t = t + 1ULL;
    }
    u64 best_add = p; f64 best_sc = -1.0;
    j = 0ULL;
    while (j < p) {
      if (st->in_act[j] == 0u) {
        f64 sc = l0c_fast_psi(prob, j, st->xtr[j]) - st->lam0[j];
        if (sc > best_sc) { best_sc = sc; best_add = j; }
      }
      j = j + 1ULL;
    }
    if (best_add < p) {
      st->cand_supp[pm] = (u32)best_add;
      u64 m_w = pm + 1ULL;
      (void)l0c_polish_1swap(st, st->cand_supp, &m_w, 8ULL);
    }
  }
  l0c_run_beam_omp(st, k_cap, 6ULL);
  if (p > 256ULL && k_cap >= 2ULL && l0c_time_exceeded(st) == 0ULL) {
    if (st->pool_len > 0ULL) {
      u64 m0 = st->pool_nnz[0];
      u64 t = 0ULL;
      while (t < m0) { st->cand_supp[t] = st->pool_supp[t]; t = t + 1ULL; }
      (void)l0c_splice_polish(st, st->cand_supp, &m0, 6ULL);
    }
    j = 0ULL;
    while (j < p) { st->in_act[j] = 0u; j = j + 1ULL; }
    u64 m_c = 0ULL;
    while (m_c < k_cap) {
      u32 bc = 0u; f64 bsc = -1.0;
      j = 0ULL;
      while (j < p) {
        if (st->in_act[j] == 0u && !l0c_comp_conflict(st, st->cand_supp, m_c, (u32)j)) {
          f64 sc = l0c_fast_psi(prob, j, st->xty[j]) - st->lam0[j];
          if (sc > bsc) { bsc = sc; bc = (u32)j; }
        }
        j = j + 1ULL;
      }
      if (bsc <= 0.0) { break; }
      st->in_act[bc] = 1u;
      st->cand_supp[m_c] = bc;
      m_c = m_c + 1ULL;
    }
    if (m_c > 0ULL) { (void)l0c_splice_polish(st, st->cand_supp, &m_c, 6ULL); }
  }
  f64 mu_est = 1e-4;
  if (st->pool_len > 0ULL) {
    bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                  (st->comp_id != NULL) && (st->n_comps > 0ULL);
    if (comp_d) {
      u64 c = 0ULL;
      while (c < st->n_comps) { st->cl_g[c] = -1.0; c = c + 1ULL; }
    }
    l0c_grad_from_supp(st, st->pool_supp, st->pool_vals, st->pool_nnz[0]);
    j = 0ULL;
    while (j < p) {
      f64 psi = l0c_fast_psi(prob, j, st->xtr[j]) - st->lam0[j];
      f64 gp = (psi > 0.0) ? psi : 0.0;
      st->g_scores[j] = gp;
      if (comp_d) {
        u32 cid = st->comp_id[j];
        if (gp > st->cl_g[cid]) { st->cl_g[cid] = gp; }
      }
      j = j + 1ULL;
    }
    f64 m_top = l0c_select_mu_topr(st, st->root_assign, k_cap);
    mu_est = (m_top > 1e-12) ? m_top : (1e-6 * (1.0 + st->y2) / (f64)k_cap);
  }
  f64 best_root_D_lo = iv_ninf();
  f64 best_fast_D = iv_ninf();
  f64 best_root_mu = mu_est;
  f64 lo_mu = 0.0; f64 hi_mu = iv_pinf(); f64 cur_mu = mu_est;
  if (!exact_k && st->pool_m == 1ULL) {
    j = 0ULL;
    while (j < p) { st->beta_cand[j] = st->beta_best[j]; j = j + 1ULL; }
    l0c_eval_node(st, st->root_assign, 0ULL, 0.0, 6ULL, false);
    if (iv_is_finite(st->ev_D_fast) && st->ev_D_fast > best_fast_D) {
      best_fast_D = st->ev_D_fast; best_root_mu = st->ev_mu_used;
    }
    if ((st->flags & L0_CARD_FAST_FLAG_EL0PS4) != 0ULL &&
        iv_is_finite(st->ev_D_fast) && st->ev_D_fast > 0.0 && st->mc_seed_len < 3ULL) {
      u64 nz_s = l0c_compact_ws_nz(st, st->ev_ws_len);
      l0c_build_residual(st, nz_s);
      u64 n = prob->n;
      f64 *dst_s = st->mc_thetas + (1ULL + st->mc_seed_len) * n;
      f64 al_s = st->ev_alpha;
      u64 ii = 0ULL;
      while (ii < n) { dst_s[ii] = al_s * st->r_buf[ii]; ii = ii + 1ULL; }
      st->mc_seed_len = st->mc_seed_len + 1ULL;
    }
    if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
      best_root_D_lo = st->ev_D_lo;
    }
    if (st->ev_pruned != 0ULL) {
      st->min_D_lo = best_root_D_lo;
      st->root_D_lo_stat = best_root_D_lo;
      st->root_psurv_stat = st->p_surv;
      st->root_k1_stat = 0ULL;
      return best_root_mu;
    }
  }
  u64 step = 0ULL;
  while (step < 8ULL) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    l0c_eval_node(st, st->root_assign, 0ULL, cur_mu, 6ULL, false);
    if (iv_is_finite(st->ev_D_fast) && st->ev_D_fast > best_fast_D) {
      best_fast_D = st->ev_D_fast; best_root_mu = st->ev_mu_used;
    }
    if ((st->flags & L0_CARD_FAST_FLAG_EL0PS4) != 0ULL &&
        iv_is_finite(st->ev_D_fast) && st->ev_D_fast > 0.0 && st->mc_seed_len < 3ULL) {
      u64 nz_s = l0c_compact_ws_nz(st, st->ev_ws_len);
      l0c_build_residual(st, nz_s);
      u64 n = prob->n;
      f64 *dst_s = st->mc_thetas + (1ULL + st->mc_seed_len) * n;
      f64 al_s = st->ev_alpha;
      u64 ii = 0ULL;
      while (ii < n) { dst_s[ii] = al_s * st->r_buf[ii]; ii = ii + 1ULL; }
      st->mc_seed_len = st->mc_seed_len + 1ULL;
    }
    if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
      best_root_D_lo = st->ev_D_lo;
    }
    u64 k = 0ULL;
    while (k < st->ev_ws_len) {
      u32 cj = st->ws_idx[k];
      if (st->beta_cand[cj] != 0.0 && st->vis_flag[cj] == 0u) {
        st->vis_flag[cj] = 1u;
        if (st->persp_cands_len < p) {
          st->persp_cands[st->persp_cands_len] = cj;
          st->persp_cands_len = st->persp_cands_len + 1ULL;
        }
      }
      k = k + 1ULL;
    }
    if (st->ev_pruned != 0ULL) {
      st->min_D_lo = best_root_D_lo;
      st->root_D_lo_stat = best_root_D_lo;
      st->root_psurv_stat = st->p_surv;
      st->root_k1_stat = 0ULL;
      return best_root_mu;
    }
    if (st->ev_z_sum > (f64)k_cap) {
      lo_mu = cur_mu;
      cur_mu = iv_is_finite(hi_mu) ? c0_f64_sqrt(lo_mu * hi_mu) : (cur_mu * 4.0);
    } else {
      hi_mu = cur_mu;
      cur_mu = (lo_mu > 0.0) ? c0_f64_sqrt(lo_mu * hi_mu) : (cur_mu * 0.25);
    }
    if (lo_mu > 0.0 && iv_is_finite(hi_mu) && hi_mu <= lo_mu * 1.25) { break; }
    step = step + 1ULL;
  }
  if (st->persp_cands_len >= k_cap) {
    u64 nc = st->persp_cands_len;
    u64 m_sel = 0ULL;
    j = 0ULL;
    while (j < nc) { st->in_act[st->persp_cands[j]] = 0u; j = j + 1ULL; }
    while (m_sel < k_cap) {
      if (m_sel > 0ULL) {
        (void)l0c_solve_active_qp(st, st->cand_supp, m_sel, st->cand_vals2);
        l0c_grad_from_supp(st, st->cand_supp, st->cand_vals2, m_sel);
      } else {
        j = 0ULL;
        while (j < p) { st->xtr[j] = st->xty[j]; j = j + 1ULL; }
      }
      u32 best_c = 0u; f64 best_sc = -1.0;
      j = 0ULL;
      while (j < nc) {
        u32 cj = st->persp_cands[j];
        if (st->in_act[cj] == 0u && !l0c_comp_conflict(st, st->cand_supp, m_sel, cj)) {
          f64 sc = l0c_fast_psi(prob, (u64)cj, st->xtr[cj]) - st->lam0[cj];
          if (sc > best_sc) { best_sc = sc; best_c = cj; }
        }
        j = j + 1ULL;
      }
      if (best_sc < 0.0) { break; }
      st->in_act[best_c] = 1u;
      st->cand_supp[m_sel] = best_c;
      m_sel = m_sel + 1ULL;
    }
    if (m_sel > 0ULL) { (void)l0c_polish_1swap(st, st->cand_supp, &m_sel, 10ULL); }
  }
  if (st->pool_m > 1ULL && st->pool_len > 0ULL && st->pool_len < st->pool_m) {
    u64 base_idx = 0ULL;
    while (base_idx < st->pool_len && base_idx < 3ULL && st->pool_len < st->pool_m) {
      u64 m_b = st->pool_nnz[base_idx];
      u64 t = 0ULL;
      while (t < m_b) { st->cand_supp[t] = st->pool_supp[base_idx * k_cap + t]; t = t + 1ULL; }
      (void)l0c_polish_1swap(st, st->cand_supp, &m_b, 2ULL);
      base_idx = base_idx + 1ULL;
    }
  }
  l0c_rins_polish(st);
  (void)l0c_obbt_round(st, false, NULL, iv_ninf(), 0.0);
  j = 0ULL;
  while (j < p) { st->beta_cand[j] = st->beta_best[j]; j = j + 1ULL; }
  u64 root_fix_save = st->fix_len;
  st->ev_scr_head = 0xFFFFFFFFu;
  st->ev_scr_tail = 0xFFFFFFFFu;
  bool defer_obbt = (st->obbt_nonneg_ok != 0ULL) && (st->pool_len == st->pool_m);
  st->allow_mid_simprune =
    (!defer_obbt && ((st->flags & L0_CARD_FAST_FLAG_EL0PS2) != 0ULL) &&
     !(st->pool_m > 1ULL && p > 2048ULL)) ? 1ULL : 0ULL;
  l0c_eval_node(st, st->root_assign, 0ULL, best_root_mu, 8ULL, true);
  st->allow_mid_simprune = 0ULL;
  l0c_emit_splice_scr(st, &st->root_scr_head, &st->root_scr_tail,
                      st->ev_scr_head, st->ev_scr_tail);
  st->ev_scr_head = 0xFFFFFFFFu;
  st->ev_scr_tail = 0xFFFFFFFFu;
  if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
    best_root_D_lo = st->ev_D_lo;
  }
  if (defer_obbt && st->ev_pruned == 0ULL && iv_is_finite(st->cert.D_lo)) {
    if (st->obbt_emit_cnt > 0ULL && st->cutoff_P_hi < st->obbt_P_cut) {
      j = 0ULL;
      while (j < p) { st->obbt_hi[j] = st->orig_hi[j]; j = j + 1ULL; }
      st->obbt_emit_cnt = 0ULL; st->obbt_pool_len = 0ULL; st->emit_kkt_len = 0ULL;
      (void)l0c_obbt_round(st, false, NULL, iv_ninf(), 0.0);
    }
    u64 n_ob2 = ((st->flags & L0_CARD_FAST_FLAG_KKT_OBBT) != 0ULL)
      ? l0c_kkt_obbt_fixed_point(st, st->theta_buf, st->cert.D_lo, st->cert_mu)
      : l0c_obbt_round(st, true, st->theta_buf, st->cert.D_lo, st->cert_mu);
    if (n_ob2 > 0ULL) {
      j = 0ULL;
      while (j < p) { st->beta_cand[j] = st->beta_best[j]; j = j + 1ULL; }
      st->allow_mid_simprune =
        (((st->flags & L0_CARD_FAST_FLAG_EL0PS2) != 0ULL) &&
         !(st->pool_m > 1ULL && p > 2048ULL)) ? 1ULL : 0ULL;
      l0c_eval_node(st, st->root_assign, 0ULL, best_root_mu, 8ULL, true);
      st->allow_mid_simprune = 0ULL;
      l0c_emit_splice_scr(st, &st->root_scr_head, &st->root_scr_tail,
                          st->ev_scr_head, st->ev_scr_tail);
      st->ev_scr_head = 0xFFFFFFFFu;
      st->ev_scr_tail = 0xFFFFFFFFu;
      if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
        best_root_D_lo = st->ev_D_lo;
      }
    }
  }
  st->min_D_lo = best_root_D_lo;
  if (st->ev_pruned == 0ULL && (st->flags & L0_CARD_FAST_FLAG_SCREEN) != 0ULL &&
      st->pool_len == st->pool_m && iv_is_finite(st->cert.D_lo)) {
    f64 gap_hi = f64_sub_hi(st->cutoff_P_hi, st->cert.D_lo);
    if (iv_is_finite(gap_hi) && gap_hi >= 0.0) {
      (void)l0c_screen_node(st, st->root_assign, gap_hi, st->cert_mu);
      l0c_emit_splice_scr(st, &st->root_scr_head, &st->root_scr_tail,
                          st->ev_scr_head, st->ev_scr_tail);
      st->ev_scr_head = 0xFFFFFFFFu;
      st->ev_scr_tail = 0xFFFFFFFFu;
    }
  }
  if (st->ev_pruned == 0ULL) { l0c_compact_root_survivors(st); }
  u64 rk1 = 0ULL; u64 rund = 0ULL; u64 rmp = 0ULL;
  (void)l0c_count_assign_stats(st, st->root_assign, st->cur_must_mask, &rk1, &rund, &rmp);
  st->ev_k1_out = rk1;
  if (st->ev_pruned == 0ULL && (rk1 == k_cap || rund == 0ULL) && st->cur_must_mask == 0ULL) {
    l0c_close_fixed_leaf(st, st->root_assign);
    if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
      best_root_D_lo = st->ev_D_lo;
      st->min_D_lo = best_root_D_lo;
    }
  }
  st->ev_mc_T = 0ULL;
  if (st->ev_pruned == 0ULL && (st->flags & L0_CARD_FAST_FLAG_EL0PS4) != 0ULL) {
    st->ev_scr_head = 0xFFFFFFFFu;
    st->ev_scr_tail = 0xFFFFFFFFu;
    u64 nfix_mc = l0c_run_kelley_multicut(st, st->root_assign, rk1, 12ULL, true);
    l0c_emit_splice_scr(st, &st->root_scr_head, &st->root_scr_tail,
                        st->ev_scr_head, st->ev_scr_tail);
    st->ev_scr_head = 0xFFFFFFFFu;
    st->ev_scr_tail = 0xFFFFFFFFu;
    if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
      best_root_D_lo = st->ev_D_lo;
      st->min_D_lo = best_root_D_lo;
    }
    if (nfix_mc > 0ULL) {
      l0c_compact_root_survivors(st);
      (void)l0c_count_assign_stats(st, st->root_assign, st->cur_must_mask, &rk1, &rund, &rmp);
      st->ev_k1_out = rk1;
      if (st->ev_pruned == 0ULL && (rk1 == k_cap || rund == 0ULL) && st->cur_must_mask == 0ULL) {
        l0c_close_fixed_leaf(st, st->root_assign);
        if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
          best_root_D_lo = st->ev_D_lo;
          st->min_D_lo = best_root_D_lo;
        }
      }
    }
  }
  l0c_psd_init_root_step(st, &best_root_D_lo, &rk1);
  if (st->emit_enabled == 0ULL) { st->fix_len = root_fix_save; }
  st->root_must_mask = st->cur_must_mask;
  st->root_D_lo_stat = st->min_D_lo;
  st->root_psurv_stat = st->p_surv;
  st->root_k1_stat = rk1;
  if (st->ev_pruned == 0ULL) {
    if (st->ev_bvar >= p ||
        (st->root_assign[st->ev_bvar] != L0_CARD_FAST_UNDEC &&
         st->root_assign[st->ev_bvar] < L0_CARD_FAST_MP_BASE)) {
      u64 bv = p;
      u64 si = 0ULL;
      while (si < st->p_surv) {
        u32 cj = st->surv[si];
        if (st->root_assign[cj] >= L0_CARD_FAST_MP_BASE) { bv = (u64)cj; break; }
        if (bv >= p && st->root_assign[cj] == L0_CARD_FAST_UNDEC) { bv = (u64)cj; }
        si = si + 1ULL;
      }
      st->ev_bvar = bv;
    }
  }
  return best_root_mu;
}

BWEN_FN bool l0c_heap_push(L0CardState *st, f64 lb, u32 nid) {
  if (st->heap_len >= st->tree_cap) { return false; }
  u64 idx = st->heap_len;
  st->heap_lb[idx] = lb;
  st->heap_nid[idx] = nid;
  st->heap_len = idx + 1ULL;
  while (idx > 0ULL) {
    u64 par = (idx - 1ULL) >> 1;
    if (st->heap_lb[par] <= st->heap_lb[idx]) { break; }
    f64 tlb = st->heap_lb[par]; u32 tnd = st->heap_nid[par];
    st->heap_lb[par] = st->heap_lb[idx]; st->heap_nid[par] = st->heap_nid[idx];
    st->heap_lb[idx] = tlb; st->heap_nid[idx] = tnd;
    idx = par;
  }
  return true;
}

BWEN_FN u32 l0c_heap_pop(L0CardState *st, f64 *lb_out) {
  *lb_out = st->heap_lb[0];
  u32 ret = st->heap_nid[0];
  u64 n = st->heap_len - 1ULL;
  st->heap_len = n;
  if (n > 0ULL) {
    st->heap_lb[0] = st->heap_lb[n];
    st->heap_nid[0] = st->heap_nid[n];
    u64 idx = 0ULL;
    while (true) {
      u64 l = (idx << 1) + 1ULL; u64 r = l + 1ULL; u64 sm = idx;
      if (l < n && st->heap_lb[l] < st->heap_lb[sm]) { sm = l; }
      if (r < n && st->heap_lb[r] < st->heap_lb[sm]) { sm = r; }
      if (sm == idx) { break; }
      f64 tlb = st->heap_lb[idx]; u32 tnd = st->heap_nid[idx];
      st->heap_lb[idx] = st->heap_lb[sm]; st->heap_nid[idx] = st->heap_nid[sm];
      st->heap_lb[sm] = tlb; st->heap_nid[sm] = tnd;
      idx = sm;
    }
  }
  return ret;
}

/* Top-down root-to-node assignment reconstruction */
BWEN_FN void l0c_reconstruct_assign(L0CardState *st, u32 nid, u64 *k1_out) {
  u64 p = st->prob->p;
  u64 ps = st->p_surv;
  u64 si = 0ULL;
  while (si < ps) {
    u64 j = (u64)st->surv[si];
    st->cur_assign[j] = st->root_assign[j];
    si = si + 1ULL;
  }
  u64 plen = 0ULL;
  u32 cur = nid;
  while (cur != 0u && cur != 0xFFFFFFFFu && plen < 2ULL * p) {
    st->persp_cands[plen] = cur;
    plen = plen + 1ULL;
    cur = st->tree_nodes[cur].parent;
  }
  u64 mm = st->root_must_mask;
  while (plen > 0ULL) {
    plen = plen - 1ULL;
    const L0CardTreeNode *tn = &st->tree_nodes[st->persp_cands[plen]];
    if (tn->bvar < (u32)p) { st->cur_assign[tn->bvar] = tn->bval; }
    u64 fi = 0ULL;
    while (fi < (u64)tn->fix_len) {
      l0c_apply_fix_op(st, &st->fix_ops[(u64)tn->fix_off + fi], st->cur_assign, &mm);
      fi = fi + 1ULL;
    }
    mm = tn->must_mask;
  }
  st->cur_must_mask = mm;
  u64 k1 = 0ULL;
  si = 0ULL;
  while (si < ps) {
    if (st->cur_assign[st->surv[si]] == L0_CARD_FAST_FIXED1) { k1 = k1 + 1ULL; }
    si = si + 1ULL;
  }
  *k1_out = k1;
}

BWEN_FN u32 l0c_emit_record_leaf(L0CardState *st, u32 par_nid, u8 kind,
                                 u8 collapse_op, u32 pool_idx, f64 mu) {
  if (st->emit_enabled == 0ULL || st->tree_len >= st->tree_cap) { return 0xFFFFFFFFu; }
  u32 lid = (u32)st->tree_len;
  st->tree_len = st->tree_len + 1ULL;
  L0CardTreeNode *ln = &st->tree_nodes[lid];
  ln->D_lo = st->ev_D_lo; ln->mu_hint = mu; ln->must_mask = st->cur_must_mask;
  ln->parent = par_nid; ln->bvar = 0xFFFFFFFFu; ln->next_bvar = 0xFFFFFFFFu;
  ln->fix_off = 0u; ln->fix_len = 0u; ln->mp_lo = 0u; ln->mp_len = 0u;
  ln->depth = 0u; ln->bval = 0u; ln->k1 = 0u; ln->bkind = kind; ln->mp_g = 0u; ln->pad0 = 0u;
  l0c_emit_init_meta(st, lid);
  L0CardEmitMeta *em = &st->emit_meta[lid];
  em->kind = kind;
  em->collapse_op = collapse_op;
  em->pool_idx = pool_idx;
  if (kind == L0_NODE_KIND_PRUNED || kind == L0_NODE_KIND_CLOSED_LEAF) {
    em->theta_slot = l0c_emit_save_theta(st, mu, st->theta_buf);
  } else if (kind == L0_NODE_KIND_MC_PRUNED) {
    em->theta_slot = st->ev_mc_th_slot;
    em->mc_w_off = st->ev_mc_w_off;
    em->mc_T = (u8)st->ev_mc_T;
    em->mc_mu = st->ev_mc_mu;
  } else if ((kind == L0_NODE_KIND_PSD_PRUNED || kind == L0_NODE_KIND_PSD_MC_PRUNED) &&
             st->psd != NULL && st->psd->emit_meta != NULL) {
    L0CardFastPsd *psd = st->psd;
    L0CardEmitPsdMeta *pm = &psd->emit_meta[lid];
    pm->use_ctx = psd->ev_use_ctx;
    pm->is_mc = (kind == L0_NODE_KIND_PSD_MC_PRUNED) ? 1u : 0u;
    pm->eta_off = psd->ev_eta_off;
    em->mc_T = (u8)psd->ev_mc_T;
    em->mc_w_off = psd->ev_mc_w_off;
    em->mc_mu = psd->ev_mu;
  }
  return lid;
}

static inline u64 l0c_encode_scr_op_word(const L0CardFixOp *op) {
  u32 val = op->val;
  if (val == (u32)L0_CARD_FAST_FIXED0) {
    return (L0C1_SCR_KIND_FIX0 << 32ULL) | (u64)op->var;
  }
  if (val == (u32)L0_CARD_FAST_FIXED1) {
    return (L0C1_SCR_KIND_FIX1 << 32ULL) | (u64)op->var;
  }
  if (val >= L0_CARD_OP_COMP_MP_BASE && val < L0_CARD_OP_COMP_MP_BASE + 64u) {
    u64 g = (u64)(val - L0_CARD_OP_COMP_MP_BASE);
    return (L0C1_SCR_KIND_MP_COMP << 32ULL) | (g << 16ULL) | ((u64)op->var & 0xFFFFULL);
  }
  if (val == L0_CARD_OP_MP_DOM0) {
    return (L0C1_SCR_KIND_MP_DOM0 << 32ULL) | (u64)op->var;
  }
  return (u64)op->var;
}

BWEN_FN bool l0c_psd_mark_reachable(L0CardState *st) {
  L0CardFastPsd *psd = st->psd;
  if (psd == NULL || psd->emit_meta == NULL || psd->ctx_cnt == 0ULL) { return false; }
  bool any_psd = false;
  u64 ci = 0ULL;
  while (ci < psd->ctx_cnt) { psd->ctxs[ci].needed = 0u; ci = ci + 1ULL; }
  u32 sc = psd->root_scr_head;
  while (sc != 0xFFFFFFFFu && (u64)sc < st->emit_scr_len) {
    u8 pc = st->emit_scrs[sc].psd_ctx;
    if (pc != L0_PSD_NO_CTX && (u64)pc < psd->ctx_cnt) {
      psd->ctxs[(u64)pc].needed = 1u; any_psd = true;
    }
    sc = st->emit_scrs[sc].next;
  }
  u64 msp = 1ULL;
  st->emit_dfs_stack[0] = 0u;
  while (msp > 0ULL) {
    msp = msp - 1ULL;
    u32 mnid = st->emit_dfs_stack[msp];
    if ((u64)mnid >= st->tree_len) { return false; }
    const L0CardEmitMeta *mem = &st->emit_meta[mnid];
    const L0CardEmitPsdMeta *mpm = &psd->emit_meta[mnid];
    sc = mpm->scr_head;
    while (sc != 0xFFFFFFFFu && (u64)sc < st->emit_scr_len) {
      u8 pc = st->emit_scrs[sc].psd_ctx;
      if (pc != L0_PSD_NO_CTX && (u64)pc < psd->ctx_cnt) {
        psd->ctxs[(u64)pc].needed = 1u; any_psd = true;
      }
      sc = st->emit_scrs[sc].next;
    }
    if (mem->kind == L0_NODE_KIND_PSD_PRUNED || mem->kind == L0_NODE_KIND_PSD_MC_PRUNED ||
        (mem->kind == L0_NODE_KIND_OPEN && mpm->use_ctx != L0_PSD_NO_CTX)) {
      if (mpm->use_ctx != L0_PSD_NO_CTX && (u64)mpm->use_ctx < psd->ctx_cnt) {
        psd->ctxs[(u64)mpm->use_ctx].needed = 1u; any_psd = true;
      }
    } else if (mem->kind == L0_NODE_KIND_BRANCH_BIN || mem->kind == L0_NODE_KIND_BRANCH_SOS1 ||
               mem->kind == L0_NODE_KIND_SPLIT_SOS1) {
      if (msp + 2ULL > st->emit_dfs_cap) { return false; }
      st->emit_dfs_stack[msp] = mem->child1; msp = msp + 1ULL;
      st->emit_dfs_stack[msp] = mem->child0; msp = msp + 1ULL;
    } else if (mem->kind == L0_NODE_KIND_SING_SOS1) {
      if (msp + 1ULL > st->emit_dfs_cap) { return false; }
      st->emit_dfs_stack[msp] = mem->child0; msp = msp + 1ULL;
    }
  }
  return any_psd;
}

BWEN_FN bool l0c_psd_emit_scr_rec(const L0CardState *st, const L0CardEmitScr *sr,
                                  u64 *w, u64 cap_w, u64 *pos_io) {
  const L0CardFastPsd *psd = st->psd;
  if (psd == NULL) { return false; }
  u64 T = (u64)sr->mc_T;
  u64 nf = (u64)sr->fix_len;
  if (sr->psd_ctx == L0_PSD_NO_CTX || (u64)sr->psd_ctx >= psd->ctx_cnt) { return false; }
  u64 m = (u64)psd->ctxs[(u64)sr->psd_ctx].m;
  u32 eta_off = sr->theta_slot;
  u64 pos = *pos_io;
  if (T == 0ULL || T > L0_CARD_FAST_MAX_CUTS || eta_off == 0xFFFFFFFFu ||
      sr->mc_w_off == 0xFFFFFFFFu || pos + 4ULL + T + nf + T * m > cap_w) {
    return false;
  }
  w[pos] = L0C1_OP_PSD_SCREEN; pos = pos + 1ULL;
  w[pos] = c0_f64_to_bits(sr->mu); pos = pos + 1ULL;
  w[pos] = T; pos = pos + 1ULL;
  w[pos] = nf; pos = pos + 1ULL;
  u64 t = 0ULL;
  while (t < T) {
    w[pos] = st->emit_mc_weights[(u64)sr->mc_w_off + t]; pos = pos + 1ULL; t = t + 1ULL;
  }
  u64 fi = 0ULL;
  while (fi < nf) {
    w[pos] = l0c_encode_scr_op_word(&st->fix_ops[(u64)sr->fix_off + fi]);
    pos = pos + 1ULL; fi = fi + 1ULL;
  }
  const f64 *et = psd->emit_etas + eta_off;
  u64 tot = T * m; u64 i = 0ULL;
  while (i < tot) { w[pos] = c0_f64_to_bits(et[i]); pos = pos + 1ULL; i = i + 1ULL; }
  *pos_io = pos;
  return true;
}

BWEN_FN bool l0c_emit_scr_chain(const L0CardState *st, u32 scr_head, u64 *w,
                                u64 cap_w, u64 *pos_io, u64 *nev_io) {
  u64 n = st->prob->n;
  u64 pos = *pos_io;
  u64 nev = *nev_io;
  u32 cur = scr_head;
  while (cur != 0xFFFFFFFFu) {
    if ((u64)cur >= st->emit_scr_len) { return false; }
    const L0CardEmitScr *sr = &st->emit_scrs[cur];
    u64 nf = (u64)sr->fix_len;
    if (nf == 0ULL) { cur = sr->next; continue; }
    if (sr->scr_kind == L0_EMIT_SCR_SINGLE) {
      if (sr->theta_slot == 0xFFFFFFFFu || pos + 3ULL + nf + n > cap_w) { return false; }
      const f64 *th = st->emit_thetas + (u64)sr->theta_slot * (n + 1ULL);
      w[pos] = L0C1_OP_SCREEN; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(sr->mu); pos = pos + 1ULL;
      w[pos] = nf; pos = pos + 1ULL;
      u64 fi = 0ULL;
      while (fi < nf) {
        w[pos] = l0c_encode_scr_op_word(&st->fix_ops[(u64)sr->fix_off + fi]);
        pos = pos + 1ULL;
        fi = fi + 1ULL;
      }
      u64 i = 0ULL;
      while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
      nev = nev + 1ULL;
    } else if (sr->scr_kind == L0_EMIT_SCR_RESCREEN) {
      if (pos + 3ULL + nf > cap_w) { return false; }
      w[pos] = L0C1_OP_RESCREEN_MU; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(sr->mu); pos = pos + 1ULL;
      w[pos] = nf; pos = pos + 1ULL;
      u64 fi = 0ULL;
      while (fi < nf) {
        w[pos] = l0c_encode_scr_op_word(&st->fix_ops[(u64)sr->fix_off + fi]);
        pos = pos + 1ULL;
        fi = fi + 1ULL;
      }
      nev = nev + 1ULL;
    } else if (sr->scr_kind == L0_EMIT_SCR_MULTICUT) {
      u64 T = (u64)sr->mc_T;
      if (T == 0ULL || T > L0_CARD_FAST_MAX_CUTS || sr->theta_slot == 0xFFFFFFFFu ||
          sr->mc_w_off == 0xFFFFFFFFu || pos + 4ULL + T + nf + T * n > cap_w) {
        return false;
      }
      w[pos] = L0C1_OP_MULTICUT_SCREEN; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(sr->mu); pos = pos + 1ULL;
      w[pos] = T; pos = pos + 1ULL;
      w[pos] = nf; pos = pos + 1ULL;
      u64 t = 0ULL;
      while (t < T) {
        w[pos] = st->emit_mc_weights[(u64)sr->mc_w_off + t];
        pos = pos + 1ULL;
        t = t + 1ULL;
      }
      u64 fi = 0ULL;
      while (fi < nf) {
        w[pos] = l0c_encode_scr_op_word(&st->fix_ops[(u64)sr->fix_off + fi]);
        pos = pos + 1ULL;
        fi = fi + 1ULL;
      }
      t = 0ULL;
      while (t < T) {
        const f64 *th = st->emit_thetas + ((u64)sr->theta_slot + t) * (n + 1ULL);
        u64 i = 0ULL;
        while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
        t = t + 1ULL;
      }
      nev = nev + 1ULL;
    } else if (sr->scr_kind == L0_EMIT_SCR_PSD) {
      if (!l0c_psd_emit_scr_rec(st, sr, w, cap_w, &pos)) { return false; }
      nev = nev + 1ULL;
    } else {
      return false;
    }
    cur = sr->next;
  }
  *pos_io = pos;
  *nev_io = nev;
  return true;
}

BWEN_FN bool l0c_psd_emit_root_ops(const L0CardState *st, u64 *w, u64 cap_w,
                                   u64 *pos_io, u64 *nev_io) {
  const L0CardFastPsd *psd = st->psd;
  if (psd == NULL) { return true; }
  if (psd->root_ctx != L0_PSD_NO_CTX && (u64)psd->root_ctx < psd->ctx_cnt &&
      psd->ctxs[(u64)psd->root_ctx].needed != 0u) {
    if (!l0c_psd_emit_node(st, (u64)psd->root_ctx, w, cap_w, pos_io, nev_io)) { return false; }
  }
  if (psd->root_scr_head != 0xFFFFFFFFu) {
    if (!l0c_emit_scr_chain(st, psd->root_scr_head, w, cap_w, pos_io, nev_io)) { return false; }
  }
  return true;
}

BWEN_FN bool l0c_psd_emit_node_pre(const L0CardState *st, u32 nid, u64 *w,
                                   u64 cap_w, u64 *pos_io, u64 *nev_io) {
  const L0CardFastPsd *psd = st->psd;
  if (psd == NULL || psd->emit_meta == NULL) { return true; }
  const L0CardEmitPsdMeta *pm = &psd->emit_meta[nid];
  if (nid != 0u && pm->owner_ctx != L0_PSD_NO_CTX && (u64)pm->owner_ctx < psd->ctx_cnt &&
      psd->ctxs[(u64)pm->owner_ctx].needed != 0u) {
    if (!l0c_psd_emit_node(st, (u64)pm->owner_ctx, w, cap_w, pos_io, nev_io)) { return false; }
  }
  if (pm->scr_head != 0xFFFFFFFFu) {
    if (!l0c_emit_scr_chain(st, pm->scr_head, w, cap_w, pos_io, nev_io)) { return false; }
  }
  return true;
}

static inline bool l0c_psd_is_open_use(const L0CardState *st, u32 nid) {
  return (st->psd != NULL && st->psd->emit_meta != NULL &&
          st->psd->emit_meta[nid].use_ctx != L0_PSD_NO_CTX);
}

/* Emit L0C1 binary proof tree into st->l0c1_out_ptr ([u64 l0c1_bytes, L0C1 stream...]) */
BWEN_FN bool l0c_emit_l0c1_cert(L0CardState *st, f64 tol_abs) {
  if (st->emit_enabled == 0ULL || st->l0c1_out_ptr == NULL || st->l0c1_out_cap < 128ULL) {
    return false;
  }
  u64 n = st->prob->n;
  u64 p = st->prob->p;
  u64 cap_w = (st->l0c1_out_cap - 8ULL) / 8ULL;
  u64 *w = (u64 *)(st->l0c1_out_ptr + 8ULL);
  bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  bool min_eff = ((st->flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL) &&
                 (st->delta_min > 0.0);
  u64 pos = 8ULL;
  if (pos + p + (comp_d ? p : 0ULL) > cap_w) { return false; }
  u64 j = 0ULL;
  while (j < p) { w[pos] = c0_f64_to_bits(st->lam0[j]); pos = pos + 1ULL; j = j + 1ULL; }
  if (comp_d) {
    j = 0ULL;
    while (j < p) { w[pos] = (u64)st->comp_id[j]; pos = pos + 1ULL; j = j + 1ULL; }
  }
  u64 n_events = 0ULL;
  bool has_obbt = (st->obbt_emit_cnt > 0ULL);
  if (st->emit_dfs_cap < 2ULL || st->tree_len == 0ULL) { return false; }
  bool any_psd = l0c_psd_mark_reachable(st);
  if (has_obbt) {
    if (!l0c_emit_pool_entries(st, true, w, cap_w, &pos, &n_events)) { return false; }
    if (!l0c_emit_obbt_ops(st, w, cap_w, &pos, &n_events)) { return false; }
  }
  if (!l0c_emit_pool_entries(st, false, w, cap_w, &pos, &n_events)) { return false; }
  if (st->root_scr_head != 0xFFFFFFFFu) {
    if (!l0c_emit_scr_chain(st, st->root_scr_head, w, cap_w, &pos, &n_events)) {
      return false;
    }
  }
  if (any_psd && !l0c_psd_emit_root_ops(st, w, cap_w, &pos, &n_events)) { return false; }
  u64 dsp = 1ULL;
  u64 max_depth = 1ULL;
  st->emit_dfs_stack[0] = 0u;
  while (dsp > 0ULL) {
    if (dsp > max_depth) { max_depth = dsp; }
    dsp = dsp - 1ULL;
    u32 nid = st->emit_dfs_stack[dsp];
    if ((u64)nid >= st->tree_len) { return false; }
    const L0CardEmitMeta *em = &st->emit_meta[nid];
    if (em->scr_head != 0xFFFFFFFFu) {
      if (!l0c_emit_scr_chain(st, em->scr_head, w, cap_w, &pos, &n_events)) {
        return false;
      }
    }
    if (any_psd && !l0c_psd_emit_node_pre(st, nid, w, cap_w, &pos, &n_events)) { return false; }
    if (em->collapse_op == 1u) {
      if (pos + 1ULL > cap_w) { return false; }
      w[pos] = L0C1_OP_COLLAPSE0; pos = pos + 1ULL;
      n_events = n_events + 1ULL;
    } else if (em->collapse_op == 2u) {
      if (pos + 1ULL > cap_w) { return false; }
      w[pos] = L0C1_OP_COLLAPSE1; pos = pos + 1ULL;
      n_events = n_events + 1ULL;
    }
    if (em->kind == L0_NODE_KIND_INFEAS) {
      if (pos + 1ULL > cap_w) { return false; }
      w[pos] = L0C1_OP_INFEAS; pos = pos + 1ULL;
      n_events = n_events + 1ULL;
    } else if (em->kind == L0_NODE_KIND_CLOSED_LEAF) {
      if (em->theta_slot == 0xFFFFFFFFu || pos + 2ULL + n > cap_w) { return false; }
      const f64 *th = st->emit_thetas + (u64)em->theta_slot * (n + 1ULL);
      u64 k1_leaf = 0ULL;
      l0c_reconstruct_assign(st, nid, &k1_leaf);
      u64 hit_m = st->pool_len;
      u64 mi = 0ULL;
      while (mi < st->pool_len) {
        if (st->pool_nnz[mi] == k1_leaf) {
          bool ok_m = true;
          u64 r = 0ULL;
          while (r < k1_leaf) {
            if (st->cur_assign[st->pool_supp[mi * st->k_cap + r]] != L0_CARD_FAST_FIXED1) {
              ok_m = false; break;
            }
            r = r + 1ULL;
          }
          if (ok_m) { hit_m = mi; break; }
        }
        mi = mi + 1ULL;
      }
      if (hit_m < st->pool_len) {
        w[pos] = L0C1_OP_CLOSE_LEAF; pos = pos + 1ULL;
        w[pos] = hit_m; pos = pos + 1ULL;
      } else {
        w[pos] = L0C1_OP_DUAL_PRUNE; pos = pos + 1ULL;
        w[pos] = c0_f64_to_bits(0.0); pos = pos + 1ULL;
      }
      u64 i = 0ULL;
      while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
      n_events = n_events + 1ULL;
    } else if (em->kind == L0_NODE_KIND_PSD_PRUNED || em->kind == L0_NODE_KIND_PSD_MC_PRUNED ||
               (em->kind == L0_NODE_KIND_OPEN && l0c_psd_is_open_use(st, nid))) {
      if (!l0c_psd_emit_prune(st, nid, w, cap_w, &pos, &n_events)) { return false; }
    } else if (em->kind == L0_NODE_KIND_MC_PRUNED ||
               (em->kind == L0_NODE_KIND_OPEN && em->mc_T > 0u)) {
      u64 T = (u64)em->mc_T;
      if (T == 0ULL || T > L0_CARD_FAST_MAX_CUTS || em->theta_slot == 0xFFFFFFFFu ||
          em->mc_w_off == 0xFFFFFFFFu || pos + 3ULL + T + T * n > cap_w) {
        return false;
      }
      w[pos] = L0C1_OP_MULTICUT_PRUNE; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(em->mc_mu); pos = pos + 1ULL;
      w[pos] = T; pos = pos + 1ULL;
      u64 t = 0ULL;
      while (t < T) {
        w[pos] = st->emit_mc_weights[(u64)em->mc_w_off + t];
        pos = pos + 1ULL;
        t = t + 1ULL;
      }
      t = 0ULL;
      while (t < T) {
        const f64 *th = st->emit_thetas + ((u64)em->theta_slot + t) * (n + 1ULL);
        u64 i = 0ULL;
        while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
        t = t + 1ULL;
      }
      n_events = n_events + 1ULL;
    } else if (em->kind == L0_NODE_KIND_OPEN || em->kind == L0_NODE_KIND_PRUNED) {
      if (em->theta_slot == 0xFFFFFFFFu || pos + 2ULL + n > cap_w) { return false; }
      const f64 *th = st->emit_thetas + (u64)em->theta_slot * (n + 1ULL);
      w[pos] = L0C1_OP_DUAL_PRUNE; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(th[0]); pos = pos + 1ULL;
      u64 i = 0ULL;
      while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
      n_events = n_events + 1ULL;
    } else if (em->kind == L0_NODE_KIND_BRANCH_BIN) {
      if (pos + 2ULL > cap_w || dsp + 2ULL > st->emit_dfs_cap) { return false; }
      w[pos] = L0C1_OP_BRANCH; pos = pos + 1ULL;
      w[pos] = (u64)em->b_aux0; pos = pos + 1ULL;
      n_events = n_events + 1ULL;
      st->emit_dfs_stack[dsp] = em->child1; dsp = dsp + 1ULL;
      st->emit_dfs_stack[dsp] = em->child0; dsp = dsp + 1ULL;
      if (dsp > max_depth) { max_depth = dsp; }
    } else if (em->kind == L0_NODE_KIND_BRANCH_SOS1 || em->kind == L0_NODE_KIND_SPLIT_SOS1) {
      u64 k1_tmp = 0ULL;
      l0c_reconstruct_assign(st, nid, &k1_tmp);
      u64 sl_lo = (u64)em->b_aux0;
      u64 sl_hi = sl_lo + (u64)em->b_aux1;
      u8 match_st = (em->kind == L0_NODE_KIND_BRANCH_SOS1)
        ? (u8)L0_CARD_FAST_UNDEC : (u8)(L0_CARD_FAST_MP_BASE + em->mp_g);
      u64 cnt = 0ULL;
      u64 k = sl_lo;
      while (k < sl_hi) {
        if (st->cur_assign[st->sos_cols[k]] == match_st) { cnt = cnt + 1ULL; }
        k = k + 1ULL;
      }
      if (cnt == 0ULL || pos + 3ULL + cnt > cap_w || dsp + 2ULL > st->emit_dfs_cap) {
        return false;
      }
      w[pos] = (em->kind == L0_NODE_KIND_BRANCH_SOS1)
        ? L0C1_OP_SOS1_BRANCH : L0C1_OP_SOS1_SPLIT;
      pos = pos + 1ULL;
      w[pos] = (u64)em->mp_g; pos = pos + 1ULL;
      w[pos] = cnt; pos = pos + 1ULL;
      k = sl_lo;
      while (k < sl_hi) {
        u32 cj = st->sos_cols[k];
        if (st->cur_assign[cj] == match_st) { w[pos] = (u64)cj; pos = pos + 1ULL; }
        k = k + 1ULL;
      }
      n_events = n_events + 1ULL;
      st->emit_dfs_stack[dsp] = em->child1; dsp = dsp + 1ULL;
      st->emit_dfs_stack[dsp] = em->child0; dsp = dsp + 1ULL;
      if (dsp > max_depth) { max_depth = dsp; }
    } else if (em->kind == L0_NODE_KIND_SING_SOS1) {
      if (pos + 3ULL > cap_w || dsp + 1ULL > st->emit_dfs_cap) { return false; }
      w[pos] = L0C1_OP_SOS1_SINGLETON; pos = pos + 1ULL;
      w[pos] = (u64)em->mp_g; pos = pos + 1ULL;
      w[pos] = (u64)em->b_aux0; pos = pos + 1ULL;
      n_events = n_events + 1ULL;
      st->emit_dfs_stack[dsp] = em->child0; dsp = dsp + 1ULL;
    } else {
      return false;
    }
  }
  if (max_depth > p + 2ULL) { max_depth = p + 2ULL; }
  u64 hdr_flags = (exact_k ? L0C1_FLAG_EXACT_K : 0ULL) |
                  (comp_d ? L0C1_FLAG_COMP_DISTINCT : 0ULL) |
                  (min_eff ? L0C1_FLAG_MIN_EFFECT : 0ULL) |
                  (has_obbt ? L0C1_FLAG_OBBT : 0ULL) |
                  (any_psd ? L0C1_FLAG_NODE_PSD : 0ULL) |
                  (st->pool_m << 8ULL) | (max_depth << 16ULL);
  w[0] = L0C1_WIRE_MAGIC;
  w[1] = L0C1_WIRE_VERSION;
  w[2] = c0_f64_to_bits(tol_abs);
  w[3] = hdr_flags;
  w[4] = st->k_cap;
  w[5] = c0_f64_to_bits(min_eff ? st->delta_min : 0.0);
  w[6] = comp_d ? st->n_comps : 0ULL;
  w[7] = n_events;
  st->l0c1_out_bytes = pos * 8ULL;
  bwen_wr_u64(st->l0c1_out_ptr, 0ULL, st->l0c1_out_bytes);
  return true;
}

BWEN_FN void l0c_attach_emit_arena(L0CardState *st, u8 *tail, u64 tail_bytes) {
  bool has_psd = (st->psd != NULL);
  u64 meta_sz = bwen_align8(L0_CARD_FAST_MAX_TREE * (u64)sizeof(L0CardEmitMeta));
  u64 dfs_sz = bwen_align8(L0_CARD_FAST_MAX_TREE * 4ULL);
  u64 scr_cap = 16384ULL;
  u64 scr_sz = bwen_align8(scr_cap * (u64)sizeof(L0CardEmitScr));
  u64 mcw_cap = has_psd ? 16384ULL : 8192ULL;
  u64 mcw_sz = bwen_align8(mcw_cap * 8ULL);
  u64 psd_meta_sz = has_psd
    ? bwen_align8(L0_CARD_FAST_MAX_TREE * (u64)sizeof(L0CardEmitPsdMeta)) : 0ULL;
  u64 base_fixed = meta_sz + dfs_sz + scr_sz + mcw_sz + psd_meta_sz;
  u64 kkt_cap = 0ULL;
  u64 kkt_meta_sz = 0ULL;
  u64 kkt_col_sz = 0ULL;
  u64 kkt_tau_sz = 0ULL;
  if ((st->flags & L0_CARD_FAST_FLAG_KKT_OBBT) != 0ULL &&
      tail != NULL && tail_bytes > base_fixed + 8192ULL) {
    u64 avail = tail_bytes - base_fixed - 8192ULL;
    kkt_meta_sz = bwen_align8(L0_CARD_FAST_MAX_OBBT * 4ULL) * 2ULL;
    if (avail >= kkt_meta_sz + 4096ULL * 12ULL) {
      kkt_cap = 4096ULL;
    } else if (avail >= kkt_meta_sz + 512ULL * 12ULL) {
      kkt_cap = 512ULL;
    } else {
      kkt_meta_sz = 0ULL;
    }
    if (kkt_cap > 0ULL) {
      kkt_col_sz = bwen_align8(kkt_cap * 4ULL);
      kkt_tau_sz = kkt_cap * 8ULL;
    }
  }
  u64 fixed_sz = base_fixed + kkt_meta_sz + kkt_col_sz + kkt_tau_sz;
  u64 min_need = fixed_sz + 4096ULL;
  if (tail == NULL || tail_bytes < min_need) { return; }
  u64 rem = tail_bytes - fixed_sz;
  u64 out_cap = bwen_align8((rem * (has_psd ? 45ULL : 55ULL)) / 100ULL);
  u64 psd_eta_bytes = has_psd ? bwen_align8((rem * 10ULL) / 100ULL) : 0ULL;
  if (out_cap + psd_eta_bytes + 1024ULL > rem) { return; }
  u64 th_bytes = rem - out_cap - psd_eta_bytes;
  u64 th_stride = (st->prob->n + 1ULL) * 8ULL;
  st->l0c1_out_ptr = tail;
  st->l0c1_out_cap = out_cap;
  bwen_wr_u64(tail, 0ULL, 0ULL);
  u64 cur = out_cap;
  st->emit_meta = (L0CardEmitMeta *)(tail + cur); cur = cur + meta_sz;
  st->emit_dfs_stack = (u32 *)(tail + cur); cur = cur + dfs_sz;
  st->emit_dfs_cap = L0_CARD_FAST_MAX_TREE;
  st->emit_scrs = (L0CardEmitScr *)(tail + cur); cur = cur + scr_sz;
  st->emit_scr_cap = scr_cap;
  st->emit_scr_len = 0ULL;
  st->emit_mc_weights = (u64 *)(tail + cur); cur = cur + mcw_sz;
  st->emit_mc_w_cap = mcw_cap;
  st->emit_mc_w_len = 0ULL;
  if (kkt_cap > 0ULL) {
    u64 kmeta_one = bwen_align8(L0_CARD_FAST_MAX_OBBT * 4ULL);
    st->obbt_emit_kkt_off = (u32 *)(tail + cur); cur = cur + kmeta_one;
    st->obbt_emit_kkt_len = (u32 *)(tail + cur); cur = cur + kmeta_one;
    st->emit_kkt_col = (u32 *)(tail + cur); cur = cur + kkt_col_sz;
    st->emit_kkt_tau = (f64 *)(tail + cur); cur = cur + kkt_tau_sz;
    st->emit_kkt_cap = kkt_cap;
    st->emit_kkt_len = 0ULL;
  } else {
    st->obbt_emit_kkt_off = NULL;
    st->obbt_emit_kkt_len = NULL;
    st->emit_kkt_col = NULL;
    st->emit_kkt_tau = NULL;
    st->emit_kkt_cap = 0ULL;
    st->emit_kkt_len = 0ULL;
  }
  if (has_psd) {
    st->psd->emit_meta = (L0CardEmitPsdMeta *)(tail + cur); cur = cur + psd_meta_sz;
    st->psd->emit_etas = (f64 *)(tail + cur); cur = cur + psd_eta_bytes;
    st->psd->emit_eta_cap = psd_eta_bytes / 8ULL;
    st->psd->emit_eta_len = 0ULL;
  }
  st->emit_thetas = (f64 *)(tail + cur);
  st->emit_theta_cap = th_bytes / th_stride;
  st->emit_theta_len = 0ULL;
  st->emit_enabled = (st->emit_theta_cap >= 4ULL) ? 1ULL : 0ULL;
}

BWEN_FN void l0c_solve_unc_root(L0CardState *st) {
  u64 p = st->prob->p;
  st->cutoff_P_hi = iv_pinf();
  st->ev_D_lo = iv_ninf();
  st->cur_must_mask = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    st->beta_cand[j] = 0.0; st->root_assign[j] = L0_CARD_FAST_UNDEC; st->in_ws[j] = 0u;
    j = j + 1ULL;
  }
  l0c_update_persp_params(st, 0.0);
  u64 ws_len = 0ULL; u64 found = 0ULL;
  j = 0ULL;
  while (j < p) {
    f64 sc = l0c_fast_psi(st->prob, j, st->xty[j]) - st->lam0[j];
    if (sc > 0.0) { l0c_topk_push(st, &found, 16ULL, (u32)j, sc); }
    j = j + 1ULL;
  }
  u64 t = 0ULL;
  while (t < found && ws_len < L0_CARD_FAST_MAX_WS) {
    u32 cj = st->sb_cands[t]; st->in_ws[cj] = 1u; st->ws_idx[ws_len] = cj;
    ws_len = ws_len + 1ULL; t = t + 1ULL;
  }
  u64 outer = 0ULL;
  while (outer < 8ULL) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    l0c_solve_ws_persp(st, st->root_assign, ws_len, 0.0);
    f64 ytr = 0.0; f64 r2 = 0.0;
    l0c_compute_xtr(st, st->root_assign, ws_len, &ytr, &r2);
    u64 vn = 0ULL; j = 0ULL;
    while (j < p) {
      if (st->in_ws[j] == 0u) {
        f64 s = st->xtr[j]; f64 v = 0.0;
        if (s > st->slope_pos[j] && st->prob->hi[j] > 0.0) { v = s - st->slope_pos[j]; }
        else if (-s > st->slope_neg[j] && st->prob->lo[j] < 0.0) { v = -s - st->slope_neg[j]; }
        if (v > 1e-9) { l0c_topk_push(st, &vn, 8ULL, (u32)j, v); }
      }
      j = j + 1ULL;
    }
    if (vn == 0ULL) { break; }
    if (ws_len + vn > L0_CARD_FAST_MAX_WS) {
      u64 keep = 0ULL; u64 k = 0ULL;
      while (k < ws_len) {
        u64 ck = (u64)st->ws_idx[k];
        if (st->beta_cand[ck] != 0.0) { st->ws_idx[keep] = (u32)ck; keep = keep + 1ULL; }
        else { st->in_ws[ck] = 0u; }
        k = k + 1ULL;
      }
      ws_len = keep;
    }
    t = 0ULL;
    while (t < vn && ws_len < L0_CARD_FAST_MAX_WS) {
      u32 cj = st->sb_cands[t]; st->in_ws[cj] = 1u; st->ws_idx[ws_len] = cj;
      ws_len = ws_len + 1ULL; t = t + 1ULL;
    }
    outer = outer + 1ULL;
  }
  st->ev_D_lo = iv_ninf();
  u64 nz_u = l0c_compact_ws_nz(st, ws_len);
  (void)l0c_certify_node_dual(st, st->root_assign, 0ULL, 0.0, 1.0, nz_u);
  if (iv_is_finite(st->ev_D_lo)) { st->unc_D_lo = st->ev_D_lo; }
  u64 nnz_u = 0ULL; j = 0ULL;
  while (j < p) {
    st->beta_unc[j] = st->beta_cand[j];
    if (st->beta_unc[j] != 0.0) { nnz_u = nnz_u + 1ULL; }
    j = j + 1ULL;
  }
  st->unc_nnz = nnz_u;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_EMIT_H */
