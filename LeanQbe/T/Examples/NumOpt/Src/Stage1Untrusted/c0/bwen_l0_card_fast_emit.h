#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_EMIT_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_EMIT_H

/*
 * bwen_l0_card_fast_emit.h - Part 4 of 5 for Stage-1 fast exact L0-Card / Path / Top-M:
 *   Root initialization, min-heap ops, top-down SOS1 assignment reconstruction,
 *   and L0C1 proof-tree certificate serializer.
 */

#include "bwen_l0_card_fast_heur.h"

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

BWEN_FN void l0c_emit_init_meta(L0CardState *st, u32 nid) {
  if (st->emit_enabled == 0ULL || (u64)nid >= st->tree_cap) { return; }
  L0CardEmitMeta *em = &st->emit_meta[nid];
  em->child0 = 0xFFFFFFFFu;
  em->child1 = 0xFFFFFFFFu;
  em->theta_slot = 0xFFFFFFFFu;
  em->scr_theta_slot = 0xFFFFFFFFu;
  em->scr_fix_off = 0u;
  em->scr_fix_len = 0u;
  em->b_aux0 = 0u;
  em->b_aux1 = 0u;
  em->pool_idx = 0u;
  em->kind = L0_NODE_KIND_OPEN;
  em->collapse_op = 0u;
  em->mp_g = 0u;
  em->pad0 = 0u;
}

BWEN_FN void l0c_apply_fix_op(const L0CardState *st, const L0CardFixOp *op,
                              u8 *assign, u64 *must_mask_io) {
  u32 val = op->val;
  if (val <= (u32)L0_CARD_FAST_FIXED1) {
    assign[op->var] = (u8)val;
    return;
  }
  u64 lo = (u64)(op->var >> 16u);
  u64 len = (u64)(op->var & 0xFFFFu);
  u64 end = lo + len;
  if (val == L0_CARD_OP_SLICE_FIX0) {
    u64 k = lo;
    while (k < end) {
      u32 cj = st->sos_cols[k];
      if (assign[cj] != L0_CARD_FAST_FIXED1) { assign[cj] = L0_CARD_FAST_FIXED0; }
      k = k + 1ULL;
    }
  } else if (val >= L0_CARD_OP_SLICE_MP_BASE && val < L0_CARD_OP_SLICE_UNDEC) {
    u64 g = (u64)(val - L0_CARD_OP_SLICE_MP_BASE);
    if (g < 64ULL) {
      *must_mask_io = (*must_mask_io) | (1ULL << g);
      u8 tag = (u8)(L0_CARD_FAST_MP_BASE + g);
      u64 k = lo;
      while (k < end) {
        u32 cj = st->sos_cols[k];
        if (assign[cj] == L0_CARD_FAST_UNDEC || assign[cj] == tag) { assign[cj] = tag; }
        k = k + 1ULL;
      }
    }
  } else if (val == L0_CARD_OP_SLICE_UNDEC) {
    u64 k = lo;
    while (k < end) {
      u32 cj = st->sos_cols[k];
      if (assign[cj] >= L0_CARD_FAST_MP_BASE) { assign[cj] = L0_CARD_FAST_UNDEC; }
      k = k + 1ULL;
    }
  }
}

BWEN_FN f64 l0c_init_root(L0CardState *st) {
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
  st->ev_depth = 0ULL;
  st->cert_mu = 0.0;
  st->root_scr_theta = 0xFFFFFFFFu;
  st->root_scr_off = 0u;
  st->root_scr_len = 0u;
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
    if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
      best_root_D_lo = st->ev_D_lo;
    }
    if (st->ev_pruned != 0ULL) { st->min_D_lo = best_root_D_lo; return best_root_mu; }
  }
  u64 step = 0ULL;
  while (step < 8ULL) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    l0c_eval_node(st, st->root_assign, 0ULL, cur_mu, 6ULL, false);
    if (iv_is_finite(st->ev_D_fast) && st->ev_D_fast > best_fast_D) {
      best_fast_D = st->ev_D_fast; best_root_mu = st->ev_mu_used;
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
    if (st->ev_pruned != 0ULL) { st->min_D_lo = best_root_D_lo; return best_root_mu; }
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
  j = 0ULL;
  while (j < p) { st->beta_cand[j] = st->beta_best[j]; j = j + 1ULL; }
  l0c_eval_node(st, st->root_assign, 0ULL, best_root_mu, 8ULL, true);
  if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > best_root_D_lo) {
    best_root_D_lo = st->ev_D_lo;
  }
  st->min_D_lo = best_root_D_lo;
  if (st->ev_pruned == 0ULL && (st->flags & L0_CARD_FAST_FLAG_SCREEN) != 0ULL &&
      st->pool_len == st->pool_m && iv_is_finite(st->cert.D_lo)) {
    f64 gap_hi = f64_sub_hi(st->cutoff_P_hi, st->cert.D_lo);
    if (iv_is_finite(gap_hi) && gap_hi >= 0.0) {
      u64 save_fix = st->fix_len;
      u64 nfix = l0c_screen_node(st, st->root_assign, gap_hi, st->cert_mu);
      if (st->emit_enabled != 0ULL && nfix > 0ULL) {
        st->root_scr_theta = l0c_emit_save_theta(st, st->cert_mu, st->theta_buf);
        st->root_scr_off = (u32)save_fix;
        st->root_scr_len = (u32)nfix;
      } else {
        st->fix_len = save_fix;
      }
      if (nfix > 0ULL && p > 64ULL) {
        u64 new_ps = 0ULL;
        j = 0ULL;
        while (j < p) {
          if (st->root_assign[j] != L0_CARD_FAST_FIXED0) {
            st->surv[new_ps] = (u32)j;
            new_ps = new_ps + 1ULL;
          }
          j = j + 1ULL;
        }
        if (new_ps < p) {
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

/* Top-down root-to-node assignment reconstruction (supports OP_SLICE_FIX0 / OP_SLICE_MP!) */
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
  while (cur != 0xFFFFFFFFu && plen < p) {
    st->persp_cands[plen] = cur;
    plen = plen + 1ULL;
    cur = st->tree_nodes[cur].parent;
  }
  u64 mm = 0ULL;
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

static inline u64 l0c_alloc_mp_group(u64 mask) {
  u64 g = 0ULL;
  while (g < 64ULL) {
    if (((mask >> g) & 1ULL) == 0ULL) { return g; }
    g = g + 1ULL;
  }
  return 64ULL;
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
  }
  return lid;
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
  u64 m = 0ULL;
  while (m < st->pool_len) {
    u64 k = st->pool_nnz[m];
    if (pos + 2ULL + 2ULL * k > cap_w) { return false; }
    w[pos] = L0C1_OP_SPARSE_BETA; pos = pos + 1ULL;
    w[pos] = k; pos = pos + 1ULL;
    u64 r = 0ULL;
    while (r < k) {
      w[pos] = (u64)st->pool_supp[m * st->k_cap + r]; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(st->pool_vals[m * st->k_cap + r]); pos = pos + 1ULL;
      r = r + 1ULL;
    }
    n_events = n_events + 1ULL;
    m = m + 1ULL;
  }
  if (st->root_scr_len > 0u && st->root_scr_theta != 0xFFFFFFFFu) {
    u64 nf = (u64)st->root_scr_len;
    if (pos + 3ULL + nf + n > cap_w) { return false; }
    const f64 *th = st->emit_thetas + (u64)st->root_scr_theta * (n + 1ULL);
    w[pos] = L0C1_OP_SCREEN; pos = pos + 1ULL;
    w[pos] = c0_f64_to_bits(th[0]); pos = pos + 1ULL;
    w[pos] = nf; pos = pos + 1ULL;
    u64 fi = 0ULL;
    while (fi < nf) {
      w[pos] = (u64)st->fix_ops[(u64)st->root_scr_off + fi].var; pos = pos + 1ULL;
      fi = fi + 1ULL;
    }
    u64 i = 0ULL;
    while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
    n_events = n_events + 1ULL;
  }
  if (st->emit_dfs_cap < 2ULL || st->tree_len == 0ULL) { return false; }
  u64 dsp = 1ULL;
  u64 max_depth = 1ULL;
  st->emit_dfs_stack[0] = 0u;
  while (dsp > 0ULL) {
    if (dsp > max_depth) { max_depth = dsp; }
    dsp = dsp - 1ULL;
    u32 nid = st->emit_dfs_stack[dsp];
    if ((u64)nid >= st->tree_len) { return false; }
    const L0CardEmitMeta *em = &st->emit_meta[nid];
    bool is_branch_or_infeas = (em->kind != L0_NODE_KIND_OPEN && em->kind != L0_NODE_KIND_PRUNED);
    if (is_branch_or_infeas && em->scr_fix_len > 0u && em->scr_theta_slot != 0xFFFFFFFFu) {
      u64 nf = (u64)em->scr_fix_len;
      if (pos + 3ULL + nf + n > cap_w) { return false; }
      const f64 *th = st->emit_thetas + (u64)em->scr_theta_slot * (n + 1ULL);
      w[pos] = L0C1_OP_SCREEN; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(th[0]); pos = pos + 1ULL;
      w[pos] = nf; pos = pos + 1ULL;
      u64 fi = 0ULL;
      while (fi < nf) {
        w[pos] = (u64)st->fix_ops[(u64)em->scr_fix_off + fi].var; pos = pos + 1ULL;
        fi = fi + 1ULL;
      }
      u64 i = 0ULL;
      while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
      n_events = n_events + 1ULL;
    }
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
      /* Look up FINAL pool index matching this leaf's FIXED1 support (may have shifted or been
       * evicted by better solutions — if evicted, D_lo >= old_P_hi - tol >= cutoff - tol so
       * L0C1_OP_DUAL_PRUNE closes it!) */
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

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_EMIT_H */
