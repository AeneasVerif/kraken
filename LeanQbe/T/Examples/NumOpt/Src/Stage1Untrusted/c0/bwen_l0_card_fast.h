#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_H

/*
 * bwen_l0_card_fast.h - Part 5 of 5 for Stage-1 fast exact L0-Card / Path / Top-M:
 *   Unified Branch-and-Bound solver with SOS1 whole-cluster branching, pseudocost
 *   updates, L0C1 proof-tree recording, and canonical 6-arg solve/path entrypoints.
 */

#include "bwen_l0_card_fast_emit.h"

BWEN_FN bool l0c_bnb_solve(L0CardState *st) {
  u64 p = st->prob->p; u64 k_cap = st->k_cap;
  u64 hit_limit = 0ULL;
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL);
  bool use_sos1 = ((st->flags & L0_CARD_FAST_FLAG_NO_SOS1) == 0ULL) &&
                  (st->has_sos_multi != 0ULL);
  st->nodes_explored = 1ULL; st->timed_out = 0ULL; st->cert.certified = 0ULL;
  st->tree_len = 0ULL; st->heap_len = 0ULL; st->fix_len = 0ULL; st->max_gap_hi = iv_pinf();
  st->emit_theta_len = 0ULL; st->l0c1_out_bytes = 0ULL;
  f64 root_mu = l0c_init_root(st);
  if (st->ev_pruned != 0ULL) {
    f64 ref_p = (st->pool_len == st->pool_m) ? st->cutoff_P_hi : st->best_P_hi;
    f64 tol_r = l0c_tol_eff(st, ref_p);
    f64 gap_hi = f64_sub_hi(ref_p, st->min_D_lo);
    if (st->timed_out == 0ULL && st->pool_len > 0ULL && iv_is_finite(ref_p) &&
        iv_is_finite(st->best_P_hi) && iv_is_finite(st->min_D_lo) &&
        st->min_D_lo <= st->best_P_hi && st->min_D_lo <= st->cutoff_P_hi &&
        iv_is_finite(gap_hi) && gap_hi <= tol_r) {
      f64 best_gap = f64_sub_hi(st->best_P_hi, st->min_D_lo);
      st->max_gap_hi = (iv_is_finite(best_gap) && best_gap > 0.0) ? best_gap : 0.0;
      st->cert.certified = 1ULL; st->cert.err_code = BWEN_OK;
      if (st->emit_enabled != 0ULL) {
        u8 rk = (st->ev_pruned == 2ULL) ? L0_NODE_KIND_CLOSED_LEAF : L0_NODE_KIND_PRUNED;
        u32 pidx = (st->ev_pool_hit < st->pool_len) ? (u32)st->ev_pool_hit : 0u;
        (void)l0c_emit_record_leaf(st, 0xFFFFFFFFu, rk, 0u, pidx, st->cert_mu);
        (void)l0c_emit_l0c1_cert(st, tol_r);
      }
      return true;
    }
    st->max_gap_hi = iv_is_finite(gap_hi) ? ((gap_hi > 0.0) ? gap_hi : 0.0) : iv_pinf();
    st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL;
    return false;
  }
  if (st->ev_bvar >= p) {
    st->max_gap_hi = iv_pinf(); st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL; return false;
  }
  L0CardTreeNode *rn = &st->tree_nodes[0];
  rn->D_lo = iv_is_finite(st->ev_D_lo) ? st->ev_D_lo : iv_ninf();
  rn->mu_hint = root_mu; rn->must_mask = 0ULL; rn->parent = 0xFFFFFFFFu;
  rn->bvar = 0xFFFFFFFFu; rn->next_bvar = (u32)st->ev_bvar;
  rn->fix_off = 0u; rn->fix_len = 0u; rn->mp_lo = 0u; rn->mp_len = 0u;
  rn->depth = 0u; rn->bval = 0u; rn->k1 = 0u; rn->bkind = 0u; rn->mp_g = 0u; rn->pad0 = 0u;
  st->tree_len = 1ULL;
  l0c_emit_init_meta(st, 0u);
  if (st->emit_enabled != 0ULL) {
    st->emit_meta[0].theta_slot = l0c_emit_save_theta(st, st->cert_mu, st->theta_buf);
  }
  (void)l0c_heap_push(st, rn->D_lo, 0u);
  f64 global_lb = rn->D_lo;
  u64 ps = st->p_surv;
  {
    u64 ji = 0ULL;
    while (ji < p) {
      st->cur_assign[ji] = st->root_assign[ji];
      st->beta_cand[ji] = 0.0;
      ji = ji + 1ULL;
    }
  }
  while (st->heap_len > 0ULL) {
    if (st->nodes_explored >= st->max_nodes || l0c_time_exceeded(st) != 0ULL) {
      st->timed_out = 1ULL; hit_limit = 1ULL; break;
    }
    f64 pop_lb = iv_ninf();
    u32 nid = l0c_heap_pop(st, &pop_lb);
    if (pop_lb > global_lb) { global_lb = pop_lb; }
    if (st->pool_len == st->pool_m) {
      f64 tol_eff = l0c_tol_eff(st, st->cutoff_P_hi);
      f64 rem_gap = f64_sub_hi(st->cutoff_P_hi, global_lb);
      if (iv_is_finite(rem_gap) && rem_gap <= tol_eff) {
        if (iv_is_finite(global_lb) && global_lb < st->min_leaf_D_lo) {
          st->min_leaf_D_lo = global_lb;
        }
        if (iv_is_finite(global_lb) && global_lb < st->min_prune_D_lo) {
          st->min_prune_D_lo = global_lb;
        }
        st->heap_len = 0ULL; break;
      }
      f64 pop_gap = f64_sub_hi(st->cutoff_P_hi, pop_lb);
      if (iv_is_finite(pop_gap) && pop_gap <= tol_eff) {
        if (pop_lb < st->min_leaf_D_lo) { st->min_leaf_D_lo = pop_lb; }
        if (pop_lb < st->min_prune_D_lo) { st->min_prune_D_lo = pop_lb; }
        continue;
      }
    }
    u64 k1 = 0ULL;
    l0c_reconstruct_assign(st, nid, &k1);
    u64 par_mm = st->cur_must_mask;
    f64 par_mu = st->tree_nodes[nid].mu_hint;
    f64 par_lb = st->tree_nodes[nid].D_lo;
    u16 par_depth = st->tree_nodes[nid].depth;
    u64 bvar = (u64)st->tree_nodes[nid].next_bvar;
    if (bvar >= p ||
        (st->cur_assign[bvar] != L0_CARD_FAST_UNDEC &&
         st->cur_assign[bvar] < L0_CARD_FAST_MP_BASE)) {
      bvar = p; u64 si = 0ULL;
      while (si < ps) {
        u64 j = (u64)st->surv[si];
        if (st->cur_assign[j] >= L0_CARD_FAST_MP_BASE) { bvar = j; break; }
        if (bvar >= p && st->cur_assign[j] == L0_CARD_FAST_UNDEC) { bvar = j; }
        si = si + 1ULL;
      }
    }
    if (bvar >= p) {
      if (!iv_is_finite(pop_lb)) {
        st->min_leaf_D_lo = iv_ninf(); hit_limit = 1ULL; st->timed_out = 1ULL; break;
      }
      if (pop_lb < st->min_leaf_D_lo) { st->min_leaf_D_lo = pop_lb; }
      if (pop_lb < st->min_prune_D_lo) { st->min_prune_D_lo = pop_lb; }
      f64 tol_b = l0c_tol_eff(st, st->cutoff_P_hi);
      f64 gap_b = f64_sub_hi(st->cutoff_P_hi, pop_lb);
      if (!iv_is_finite(gap_b) || gap_b > tol_b) {
        hit_limit = 1ULL; st->timed_out = 1ULL; break;
      }
      continue;
    }
    u64 bmode = 0ULL; u64 sos_g = 0ULL;
    u64 sl_lo = 0ULL; u64 sl_mid = 0ULL; u64 sl_hi = 0ULL;
    u32 sing_var = (u32)bvar;
    if (st->cur_assign[bvar] >= L0_CARD_FAST_MP_BASE) {
      sos_g = (u64)(st->cur_assign[bvar] - L0_CARD_FAST_MP_BASE);
      u32 cid = st->sos_comp_id[bvar];
      u64 c_lo = (u64)st->sos_off[cid];
      u64 c_hi = (u64)st->sos_off[cid + 1u];
      u8 tag = (u8)(L0_CARD_FAST_MP_BASE + sos_g);
      u64 mcnt = 0ULL; u64 first_k = c_hi; u64 last_k = c_lo;
      u64 k = c_lo;
      while (k < c_hi) {
        if (st->cur_assign[st->sos_cols[k]] == tag) {
          if (mcnt == 0ULL) { first_k = k; sing_var = st->sos_cols[k]; }
          last_k = k + 1ULL;
          mcnt = mcnt + 1ULL;
        }
        k = k + 1ULL;
      }
      if (mcnt <= 1ULL) {
        bmode = 3ULL;
      } else {
        bmode = 2ULL; sl_lo = first_k; sl_hi = last_k;
        u64 half = mcnt >> 1ULL; u64 seen = 0ULL; sl_mid = first_k + 1ULL;
        k = first_k;
        while (k < last_k) {
          if (st->cur_assign[st->sos_cols[k]] == tag) {
            seen = seen + 1ULL;
            if (seen == half) { sl_mid = k + 1ULL; break; }
          }
          k = k + 1ULL;
        }
      }
    } else if (use_sos1) {
      u32 cid = st->sos_comp_id[bvar];
      u64 c_lo = (u64)st->sos_off[cid];
      u64 c_hi = (u64)st->sos_off[cid + 1u];
      if (c_hi >= c_lo + 2ULL) {
        u64 ucnt = 0ULL; bool has_f1 = false;
        u64 k = c_lo;
        while (k < c_hi) {
          u8 s = st->cur_assign[st->sos_cols[k]];
          if (s == L0_CARD_FAST_UNDEC) { ucnt = ucnt + 1ULL; }
          else if (s == L0_CARD_FAST_FIXED1) { has_f1 = true; }
          k = k + 1ULL;
        }
        u64 ng = l0c_alloc_mp_group(par_mm);
        if (ucnt >= 2ULL && !has_f1 && ng < 64ULL) {
          bmode = 1ULL; sos_g = ng; sl_lo = c_lo; sl_hi = c_hi;
        }
      }
    }
    if (st->emit_enabled != 0ULL) {
      L0CardEmitMeta *pem = &st->emit_meta[nid];
      if (bmode == 0ULL) {
        pem->kind = L0_NODE_KIND_BRANCH_BIN; pem->b_aux0 = (u32)bvar;
      } else if (bmode == 1ULL) {
        pem->kind = L0_NODE_KIND_BRANCH_SOS1; pem->mp_g = (u8)sos_g;
        pem->b_aux0 = (u32)sl_lo; pem->b_aux1 = (u32)(sl_hi - sl_lo);
      } else if (bmode == 2ULL) {
        pem->kind = L0_NODE_KIND_SPLIT_SOS1; pem->mp_g = (u8)sos_g;
        pem->b_aux0 = (u32)sl_lo; pem->b_aux1 = (u32)(sl_mid - sl_lo);
      } else {
        pem->kind = L0_NODE_KIND_SING_SOS1; pem->mp_g = (u8)sos_g;
        pem->b_aux0 = sing_var;
      }
    }
    u64 n_sides = (bmode == 3ULL) ? 1ULL : 2ULL;
    u64 side = 0ULL;
    while (side < n_sides) {
      u64 k1_tmp = 0ULL;
      if (side > 0ULL) { l0c_reconstruct_assign(st, nid, &k1_tmp); }
      u64 pre_fix_start = st->fix_len;
      u64 pre_fix_cnt = 0ULL;
      bool fix_ok = true;
      u64 child_mm = par_mm;
      u64 ck1 = k1;
      u32 child_bvar = 0xFFFFFFFFu;
      u8 child_bval = 0u;
      if (bmode == 0ULL) {
        child_bvar = (u32)bvar;
        child_bval = (side == 0ULL) ? L0_CARD_FAST_FIXED1 : L0_CARD_FAST_FIXED0;
        ck1 = k1 + ((child_bval == L0_CARD_FAST_FIXED1) ? 1ULL : 0ULL);
        st->cur_assign[bvar] = child_bval;
        if (child_bval == L0_CARD_FAST_FIXED1 && comp_d) {
          u32 cid = st->sos_comp_id[bvar];
          u64 c_lo = (u64)st->sos_off[cid];
          u64 c_hi = (u64)st->sos_off[cid + 1u];
          if (c_hi > c_lo + 1ULL) {
            if (st->fix_len >= st->fix_cap) { fix_ok = false; }
            else {
              u32 pk = ((u32)c_lo << 16u) | (u32)(c_hi - c_lo);
              st->fix_ops[st->fix_len].var = pk;
              st->fix_ops[st->fix_len].val = L0_CARD_OP_SLICE_FIX0;
              l0c_apply_fix_op(st, &st->fix_ops[st->fix_len], st->cur_assign, &child_mm);
              st->fix_len = st->fix_len + 1ULL;
              pre_fix_cnt = 1ULL;
            }
          }
        }
      } else if (bmode == 1ULL) {
        u32 pk = ((u32)sl_lo << 16u) | (u32)(sl_hi - sl_lo);
        if (st->fix_len >= st->fix_cap) { fix_ok = false; }
        else {
          st->fix_ops[st->fix_len].var = pk;
          st->fix_ops[st->fix_len].val = (side == 0ULL)
            ? (L0_CARD_OP_SLICE_MP_BASE + (u32)sos_g) : L0_CARD_OP_SLICE_FIX0;
          l0c_apply_fix_op(st, &st->fix_ops[st->fix_len], st->cur_assign, &child_mm);
          st->fix_len = st->fix_len + 1ULL;
          pre_fix_cnt = 1ULL;
        }
      } else if (bmode == 2ULL) {
        if (side == 0ULL) {
          u32 pk = ((u32)sl_mid << 16u) | (u32)(sl_hi - sl_mid);
          if (st->fix_len >= st->fix_cap) { fix_ok = false; }
          else {
            st->fix_ops[st->fix_len].var = pk;
            st->fix_ops[st->fix_len].val = comp_d ? L0_CARD_OP_SLICE_FIX0 : L0_CARD_OP_SLICE_UNDEC;
            l0c_apply_fix_op(st, &st->fix_ops[st->fix_len], st->cur_assign, &child_mm);
            st->fix_len = st->fix_len + 1ULL;
            pre_fix_cnt = 1ULL;
          }
        } else {
          u32 pk = ((u32)sl_lo << 16u) | (u32)(sl_mid - sl_lo);
          if (st->fix_len >= st->fix_cap) { fix_ok = false; }
          else {
            st->fix_ops[st->fix_len].var = pk;
            st->fix_ops[st->fix_len].val = L0_CARD_OP_SLICE_FIX0;
            l0c_apply_fix_op(st, &st->fix_ops[st->fix_len], st->cur_assign, &child_mm);
            st->fix_len = st->fix_len + 1ULL;
            pre_fix_cnt = 1ULL;
          }
        }
      } else {
        child_bvar = sing_var; child_bval = L0_CARD_FAST_FIXED1;
        ck1 = k1 + 1ULL;
        st->cur_assign[sing_var] = L0_CARD_FAST_FIXED1;
        child_mm = par_mm & ~(1ULL << sos_g);
      }
      if (!fix_ok) {
        st->fix_len = pre_fix_start;
        hit_limit = 1ULL; st->timed_out = 1ULL;
        break;
      }
      st->cur_must_mask = child_mm;
      st->ev_depth = (u64)par_depth + 1ULL;
      u32 rec_cid = 0xFFFFFFFFu;
      if (ck1 > k_cap) {
        st->fix_len = pre_fix_start;
        if (st->emit_enabled != 0ULL) {
          rec_cid = l0c_emit_record_leaf(st, nid, L0_NODE_KIND_INFEAS, 0u, 0u, 0.0);
        }
      } else {
        st->nodes_explored = st->nodes_explored + 1ULL;
        u64 si = 0ULL;
        while (si < ps) { st->beta_cand[st->surv[si]] = 0.0; si = si + 1ULL; }
        l0c_eval_node(st, st->cur_assign, ck1, par_mu, 5ULL, true);
        f64 screen_d_lo = st->cert.D_lo;
        f64 screen_mu = st->cert_mu;
        u32 best_th_slot = 0xFFFFFFFFu;
        u32 scr_th_slot = 0xFFFFFFFFu;
        if (st->emit_enabled != 0ULL && st->ev_pruned == 0ULL) {
          best_th_slot = l0c_emit_save_theta(st, st->cert_mu, st->theta_buf);
          scr_th_slot = best_th_slot;
        }
        u64 r_rem = (k_cap > ck1) ? (k_cap - ck1) : 0ULL;
        f64 c_mu = par_mu;
        if (st->timed_out == 0ULL && st->ev_pruned == 0ULL && r_rem > 0ULL &&
            (st->ev_z_sum > 1.45 * (f64)r_rem || st->ev_z_sum < 0.55 * (f64)r_rem)) {
          f64 mu2 = (st->ev_z_sum > 1.45 * (f64)r_rem)
                    ? ((par_mu > 0.0) ? (par_mu * 2.5) : 1e-4) : (par_mu * 0.4);
          f64 prev_d_lo = st->ev_D_lo; u64 prev_bv = st->ev_bvar;
          f64 prev_mu = st->ev_mu_used;
          l0c_eval_node(st, st->cur_assign, ck1, mu2, 5ULL, true);
          screen_d_lo = st->cert.D_lo;
          screen_mu = st->cert_mu;
          if (st->timed_out == 0ULL && st->ev_pruned == 0ULL) {
            if (st->emit_enabled != 0ULL) {
              scr_th_slot = l0c_emit_save_theta(st, st->cert_mu, st->theta_buf);
            }
            if (iv_is_finite(prev_d_lo) &&
                (!iv_is_finite(st->ev_D_lo) || prev_d_lo > st->ev_D_lo)) {
              st->ev_D_lo = prev_d_lo;
              st->ev_bvar = prev_bv;
              st->ev_mu_used = prev_mu;
            } else {
              c_mu = mu2;
              best_th_slot = scr_th_slot;
            }
          }
        }
        if (bmode == 0ULL && iv_is_finite(st->ev_D_lo) && iv_is_finite(par_lb)) {
          f64 lift = st->ev_D_lo - par_lb;
          if (lift < 0.0) { lift = 0.0; }
          if (side == 0ULL) {
            st->pc_sum1[bvar] = st->pc_sum1[bvar] + lift;
            st->pc_cnt1[bvar] = st->pc_cnt1[bvar] + 1u;
          } else {
            st->pc_sum0[bvar] = st->pc_sum0[bvar] + lift;
            st->pc_cnt0[bvar] = st->pc_cnt0[bvar] + 1u;
          }
        }
        if (st->timed_out != 0ULL) {
          hit_limit = 1ULL;
        } else if (st->ev_pruned != 0ULL) {
          if (st->emit_enabled != 0ULL) {
            u8 lkind = L0_NODE_KIND_PRUNED;
            u8 cop = 0u; u32 pidx = 0u;
            if (!iv_is_finite(st->ev_D_lo) && st->ev_D_lo > 0.0) {
              lkind = L0_NODE_KIND_INFEAS;
            } else {
              if (ck1 == k_cap && child_mm == 0ULL) { cop = 1u; }
              if (st->ev_pruned == 2ULL) {
                lkind = L0_NODE_KIND_CLOSED_LEAF;
                pidx = (st->ev_pool_hit < st->pool_len) ? (u32)st->ev_pool_hit : 0u;
              }
            }
            rec_cid = l0c_emit_record_leaf(st, nid, lkind, cop, pidx, st->cert_mu);
            if (rec_cid != 0xFFFFFFFFu) {
              st->tree_nodes[rec_cid].bvar = child_bvar;
              st->tree_nodes[rec_cid].bval = child_bval;
              st->tree_nodes[rec_cid].fix_off = (u32)pre_fix_start;
              st->tree_nodes[rec_cid].fix_len = (u16)pre_fix_cnt;
            }
          } else {
            st->fix_len = pre_fix_start;
          }
        } else {
          f64 clb = iv_is_finite(st->ev_D_lo) ? st->ev_D_lo : iv_ninf();
          if (iv_is_finite(par_lb) && par_lb > clb) {
            clb = par_lb;
            if (st->emit_enabled != 0ULL && st->emit_meta[nid].theta_slot != 0xFFFFFFFFu) {
              best_th_slot = st->emit_meta[nid].theta_slot;
            }
          }
          u64 fix_cnt = 0ULL;
          u64 scr_fix_off = st->fix_len;
          if ((st->flags & L0_CARD_FAST_FLAG_SCREEN) != 0ULL &&
              st->pool_len == st->pool_m && iv_is_finite(screen_d_lo)) {
            f64 gap_hi = f64_sub_hi(st->cutoff_P_hi, screen_d_lo);
            if (iv_is_finite(gap_hi) && gap_hi >= 0.0) {
              fix_cnt = l0c_screen_node(st, st->cur_assign, gap_hi, screen_mu);
            }
          }
          u64 tot_fix = pre_fix_cnt + fix_cnt;
          u64 eff_ck1 = ck1; bool child_done = false;
          if (fix_cnt > 0ULL) {
            eff_ck1 = 0ULL; u64 n_und = 0ULL; si = 0ULL;
            while (si < ps) {
              u64 j = (u64)st->surv[si];
              if (st->cur_assign[j] == L0_CARD_FAST_FIXED1) { eff_ck1 = eff_ck1 + 1ULL; }
              else if (st->cur_assign[j] == L0_CARD_FAST_UNDEC ||
                       st->cur_assign[j] >= L0_CARD_FAST_MP_BASE) { n_und = n_und + 1ULL; }
              si = si + 1ULL;
            }
            bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
            if (eff_ck1 > k_cap || (exact_k && (eff_ck1 + n_und < k_cap))) {
              if (st->cutoff_P_hi < st->min_leaf_D_lo) { st->min_leaf_D_lo = st->cutoff_P_hi; }
              child_done = true;
              if (st->emit_enabled != 0ULL) {
                rec_cid = l0c_emit_record_leaf(st, nid, L0_NODE_KIND_INFEAS, 0u, 0u, 0.0);
                if (rec_cid != 0xFFFFFFFFu) {
                  st->emit_meta[rec_cid].scr_theta_slot = scr_th_slot;
                  st->emit_meta[rec_cid].scr_fix_off = (u32)scr_fix_off;
                  st->emit_meta[rec_cid].scr_fix_len = (u32)fix_cnt;
                }
              }
            } else if ((eff_ck1 == k_cap || n_und == 0ULL) && child_mm == 0ULL) {
              l0c_eval_node(st, st->cur_assign, eff_ck1, c_mu, 1ULL, false);
              if (st->ev_pruned == 0ULL || st->timed_out != 0ULL) {
                hit_limit = 1ULL; st->timed_out = 1ULL;
              } else if (st->emit_enabled != 0ULL) {
                u8 lkind = (st->ev_pruned == 2ULL)
                  ? L0_NODE_KIND_CLOSED_LEAF : L0_NODE_KIND_PRUNED;
                u32 pidx = (st->ev_pool_hit < st->pool_len) ? (u32)st->ev_pool_hit : 0u;
                u8 cop = (eff_ck1 == k_cap) ? 1u : 0u;
                rec_cid = l0c_emit_record_leaf(st, nid, lkind, cop, pidx, st->cert_mu);
                if (rec_cid != 0xFFFFFFFFu) {
                  st->tree_nodes[rec_cid].bvar = child_bvar;
                  st->tree_nodes[rec_cid].bval = child_bval;
                  st->tree_nodes[rec_cid].fix_off = (u32)pre_fix_start;
                  st->tree_nodes[rec_cid].fix_len = (u16)tot_fix;
                  st->emit_meta[rec_cid].scr_theta_slot = scr_th_slot;
                  st->emit_meta[rec_cid].scr_fix_off = (u32)scr_fix_off;
                  st->emit_meta[rec_cid].scr_fix_len = (u32)fix_cnt;
                }
              }
              child_done = true;
            }
          }
          bool pushed = false;
          if (!child_done && hit_limit == 0ULL && st->timed_out == 0ULL) {
            if (st->tree_len < st->tree_cap && l0c_heap_push(st, clb, (u32)st->tree_len)) {
              u32 cid = (u32)st->tree_len;
              L0CardTreeNode *cn = &st->tree_nodes[cid];
              cn->D_lo = clb; cn->mu_hint = st->ev_mu_used; cn->must_mask = child_mm;
              cn->parent = nid; cn->bvar = child_bvar; cn->next_bvar = (u32)st->ev_bvar;
              cn->fix_off = (u32)pre_fix_start; cn->fix_len = (u16)tot_fix;
              cn->mp_lo = 0u; cn->mp_len = 0u; cn->depth = (u16)(par_depth + 1u);
              cn->bval = child_bval; cn->k1 = (u8)eff_ck1; cn->bkind = 0u;
              cn->mp_g = 0u; cn->pad0 = 0u;
              st->tree_len = st->tree_len + 1ULL;
              l0c_emit_init_meta(st, cid);
              if (st->emit_enabled != 0ULL) {
                st->emit_meta[cid].theta_slot = best_th_slot;
                if (fix_cnt > 0ULL) {
                  st->emit_meta[cid].scr_theta_slot = scr_th_slot;
                  st->emit_meta[cid].scr_fix_off = (u32)scr_fix_off;
                  st->emit_meta[cid].scr_fix_len = (u32)fix_cnt;
                }
              }
              rec_cid = cid;
              pushed = true;
            } else { hit_limit = 1ULL; st->timed_out = 1ULL; }
          }
          if (!pushed && !(child_done && st->emit_enabled != 0ULL && fix_cnt > 0ULL)) {
            st->fix_len = pre_fix_start;
          }
        }
      }
      if (st->emit_enabled != 0ULL) {
        if (side == 0ULL) { st->emit_meta[nid].child0 = rec_cid; }
        else { st->emit_meta[nid].child1 = rec_cid; }
      }
      if (hit_limit != 0ULL || st->timed_out != 0ULL) { hit_limit = 1ULL; break; }
      side = side + 1ULL;
    }
    if (hit_limit != 0ULL || st->timed_out != 0ULL) {
      u64 ji = 0ULL;
      while (ji < p) { st->cur_assign[ji] = st->root_assign[ji]; ji = ji + 1ULL; }
      hit_limit = 1ULL; break;
    }
  }
  if (hit_limit == 0ULL && st->timed_out == 0ULL && st->heap_len == 0ULL &&
      st->pool_len > 0ULL && iv_is_finite(st->best_P_hi) &&
      iv_is_finite(st->min_leaf_D_lo) && st->min_leaf_D_lo <= st->best_P_hi &&
      st->min_leaf_D_lo <= st->cutoff_P_hi) {
    bool prune_ok = true;
    f64 tol_cert = l0c_tol_eff(st, st->best_P_hi);
    if (st->pool_len == st->pool_m && iv_is_finite(st->min_prune_D_lo)) {
      f64 tol_c = l0c_tol_eff(st, st->cutoff_P_hi);
      if (tol_c > tol_cert) { tol_cert = tol_c; }
      f64 gap_c = f64_sub_hi(st->cutoff_P_hi, st->min_prune_D_lo);
      prune_ok = iv_is_finite(st->cutoff_P_hi) && iv_is_finite(gap_c) && (gap_c <= tol_c);
    } else if (st->pool_len < st->pool_m && iv_is_finite(st->min_prune_D_lo)) {
      prune_ok = false;
    }
    f64 tol_fin = l0c_tol_eff(st, st->best_P_hi);
    f64 gap_hi = f64_sub_hi(st->best_P_hi, st->min_leaf_D_lo);
    if (prune_ok && iv_is_finite(gap_hi) && gap_hi <= tol_fin) {
      st->min_D_lo = st->min_leaf_D_lo;
      st->max_gap_hi = (gap_hi > 0.0) ? gap_hi : 0.0;
      st->cert.certified = 1ULL; st->cert.err_code = BWEN_OK;
      if (st->emit_enabled != 0ULL) { (void)l0c_emit_l0c1_cert(st, tol_cert); }
      return true;
    }
  }
  f64 cur_lb = global_lb;
  if (!iv_is_finite(st->min_leaf_D_lo)) {
    if (st->min_leaf_D_lo < 0.0) { cur_lb = iv_ninf(); }
  } else if (!iv_is_finite(cur_lb) || st->min_leaf_D_lo < cur_lb) {
    cur_lb = st->min_leaf_D_lo;
  }
  if (!iv_is_finite(cur_lb)) {
    if (cur_lb < 0.0) { st->min_D_lo = iv_ninf(); }
  } else if (!iv_is_finite(st->min_D_lo) || cur_lb > st->min_D_lo) {
    st->min_D_lo = cur_lb;
  }
  f64 gap_hi = f64_sub_hi(st->best_P_hi, st->min_D_lo);
  st->max_gap_hi = iv_is_finite(gap_hi) ? ((gap_hi > 0.0) ? gap_hi : 0.0) : iv_pinf();
  st->cert.certified = 0ULL;
  if (!iv_is_finite(st->min_leaf_D_lo) && st->min_leaf_D_lo < 0.0) {
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
  } else {
    st->cert.err_code = BWEN_ERR_GAP_ABOVE_TOL;
  }
  return false;
}

BWEN_FN L0CardState *l0c_setup_state(const u8 *prob_buf, u64 plen, const u8 *cfg_buf,
                                     u64 clen, u8 *work, u64 pool_m) {
  u64 n = bwen_rd_u64(prob_buf, 16ULL); u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 k_cap = bwen_rd_u64(cfg_buf, 24ULL); u64 ps = bwen_align8(p);
  u64 off = L0_CARD_FAST_OUT_HDR;
  f64 *beta_best = (f64 *)(work + off); off = off + p * 8ULL;
  f64 *pool_P_hi = (f64 *)(work + off); off = off + pool_m * 8ULL;
  u64 *pool_nnz = (u64 *)(work + off); off = off + pool_m * 8ULL;
  u32 *pool_supp = (u32 *)(work + off); off = off + bwen_align8(pool_m * k_cap * 4ULL);
  f64 *pool_vals = (f64 *)(work + off); off = off + pool_m * k_cap * 8ULL;
  BwenProb *prob = (BwenProb *)(work + off); off = off + bwen_align8((u64)sizeof(BwenProb));
  if (!bwen_parse_prob_bytes(prob_buf, plen, prob)) { return NULL; }
  L0CardState *st = (L0CardState *)(work + off);
  off = off + bwen_align8((u64)sizeof(L0CardState));
  st->prob = prob; st->beta_best = beta_best; st->pool_P_hi = pool_P_hi;
  st->pool_nnz = pool_nnz; st->pool_supp = pool_supp; st->pool_vals = pool_vals;
  st->k_cap = k_cap; st->pool_m = pool_m; st->p_stride = ps; st->prev_supp_len = 0ULL;
  st->tol = bwen_rd_f64(cfg_buf, 0ULL); st->max_nodes = bwen_rd_u64(cfg_buf, 8ULL);
  if (st->max_nodes == 0ULL) { st->max_nodes = L0_CARD_FAST_DEF_NODES; }
  st->flags = bwen_rd_u64(cfg_buf, 16ULL);
  st->max_time_us = bwen_rd_u64(cfg_buf, 40ULL); st->start_us = l0c_now_us();
  st->delta_min = ((st->flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL)
    ? bwen_rd_f64(cfg_buf, 48ULL) : 0.0;
  st->lam0_buf = (f64 *)(work + off); off = off + p * 8ULL;
  st->col_norm2 = (f64 *)(work + off); off = off + p * 8ULL;
  st->col_norm2_lo = (f64 *)(work + off); off = off + p * 8ULL;
  st->col_norm_iv_hi = (f64 *)(work + off); off = off + p * 8ULL;
  st->xty = (f64 *)(work + off); off = off + p * 8ULL;
  st->xty_lo = (f64 *)(work + off); off = off + p * 8ULL;
  st->xty_hi = (f64 *)(work + off); off = off + p * 8ULL;
  if (clen == L0_CARD_FAST_CFG_HDR) {
    u64 j = 0ULL;
    while (j < p) { st->lam0_buf[j] = 0.0; j = j + 1ULL; }
    st->lam0 = st->lam0_buf;
    st->comp_id = NULL;
  } else {
    st->lam0 = (const f64 *)(cfg_buf + L0_CARD_FAST_CFG_HDR);
    st->comp_id = (clen > L0_CARD_FAST_CFG_HDR + p * 8ULL)
      ? (const u32 *)(cfg_buf + L0_CARD_FAST_CFG_HDR + p * 8ULL) : NULL;
  }
  if (p <= L0_CARD_FAST_GRAM_P) {
    st->full_gram = 1ULL; st->res_mode = 0ULL; st->cache_cap = p;
    st->G_mat = (f64 *)(work + off); off = off + p * p * 8ULL;
    st->G_err = (f64 *)(work + off); off = off + p * p * 8ULL;
    st->slot_col = NULL; st->slot_stamp = NULL; st->col_to_slot = NULL;
  } else if (p <= L0_CARD_FAST_RES_P) {
    st->full_gram = 0ULL; st->res_mode = 0ULL; st->cache_cap = L0_CARD_FAST_CACHE_COLS;
    st->G_mat = (f64 *)(work + off); off = off + L0_CARD_FAST_CACHE_COLS * p * 8ULL;
    st->G_err = NULL;
    st->slot_col = (u32 *)(work + off); off = off + bwen_align8(L0_CARD_FAST_CACHE_COLS * 4ULL);
    st->slot_stamp = (u64 *)(work + off); off = off + L0_CARD_FAST_CACHE_COLS * 8ULL;
    st->col_to_slot = (i32 *)(work + off); off = off + bwen_align8(p * 4ULL);
  } else {
    st->full_gram = 0ULL; st->res_mode = 1ULL; st->cache_cap = 0ULL;
    st->G_mat = NULL; st->G_err = NULL;
    st->slot_col = NULL; st->slot_stamp = NULL; st->col_to_slot = NULL;
  }
  st->work_2n = (f64 *)(work + off); off = off + 2ULL * n * 8ULL;
  st->r_buf = (f64 *)(work + off); off = off + n * 8ULL;
  st->r_prev = (f64 *)(work + off); off = off + n * 8ULL;
  st->theta_buf = (f64 *)(work + off); off = off + n * 8ULL;
  st->beta_cand = (f64 *)(work + off); off = off + p * 8ULL;
  st->beta_tmp = (f64 *)(work + off); off = off + p * 8ULL;
  st->beta_unc = (f64 *)(work + off); off = off + p * 8ULL;
  st->xtr = (f64 *)(work + off); off = off + p * 8ULL;
  st->g_scores = (f64 *)(work + off); off = off + p * 8ULL;
  st->cl_g = (f64 *)(work + off); off = off + p * 8ULL;
  st->dot_lo = (f64 *)(work + off); off = off + p * 8ULL;
  st->dot_hi = (f64 *)(work + off); off = off + p * 8ULL;
  st->tau_pos = (f64 *)(work + off); off = off + p * 8ULL;
  st->tau_neg = (f64 *)(work + off); off = off + p * 8ULL;
  st->slope_pos = (f64 *)(work + off); off = off + p * 8ULL;
  st->slope_neg = (f64 *)(work + off); off = off + p * 8ULL;
  st->pc_sum0 = (f64 *)(work + off); off = off + p * 8ULL;
  st->pc_sum1 = (f64 *)(work + off); off = off + p * 8ULL;
  st->surv = (u32 *)(work + off); off = off + p * 8ULL;
  st->persp_cands = (u32 *)(work + off); off = off + p * 8ULL;
  st->sos_comp_id = (u32 *)(work + off); off = off + bwen_align8(p * 4ULL);
  st->sos_off = (u32 *)(work + off); off = off + bwen_align8((p + 1ULL) * 4ULL);
  st->sos_cols = (u32 *)(work + off); off = off + bwen_align8(p * 4ULL);
  st->pc_cnt0 = (u32 *)(work + off); off = off + bwen_align8(p * 4ULL);
  st->pc_cnt1 = (u32 *)(work + off); off = off + bwen_align8(p * 4ULL);
  st->n_comps = 0ULL;
  if (st->comp_id != NULL) {
    u32 max_c = 0u;
    u64 j = 0ULL;
    while (j < p) {
      if (st->comp_id[j] > max_c) { max_c = st->comp_id[j]; }
      j = j + 1ULL;
    }
    st->n_comps = (u64)max_c + 1ULL;
  }
  st->p_surv = p; st->surv_compacted = 0ULL;
  {
    u64 j = 0ULL;
    while (j < p) { st->surv[j] = (u32)j; st->cl_g[j] = 0.0; j = j + 1ULL; }
  }
  st->root_assign = work + off; off = off + ps;
  st->cur_assign = work + off; off = off + ps;
  st->in_ws = work + off; off = off + ps;
  st->in_act = work + off; off = off + ps;
  st->vis_flag = work + off; off = off + ps;
  st->ws_idx = (u32 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->ws_bw = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->ws_grad = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->qp_rhs = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->qp_sol = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->qp_cur = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->qp_act = (u32 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->qp_in = (u32 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->sb_cands = (u32 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->sb_scores = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->sb_grad0 = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * 8ULL;
  st->tmp4 = (f64 *)(work + off); off = off + 4ULL * L0_CARD_FAST_MAX_WS * 8ULL;
  st->G_ws = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS * 8ULL;
  st->chol_L = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS * 8ULL;
  st->top_heap = (f64 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 4ULL) * 8ULL;
  st->mp_max = (f64 *)(work + off); off = off + 64ULL * 8ULL;
  st->mp_cnt = (u32 *)(work + off); off = off + 64ULL * 4ULL;
  st->tmp4_idx = (u32 *)(work + off); off = off + 32ULL;
  st->cand_supp = (u32 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->cand_vals = (f64 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->cand_supp2 = (u32 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->cand_vals2 = (f64 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->pool_supp_tmp = (u32 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->pool_vals_tmp = (f64 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->best_supp = (u32 *)(work + off); off = off + (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->beam_supp = (u32 *)(work + off); off = off + 4ULL * (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->next_beam_supp = (u32 *)(work + off); off = off + 4ULL * (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->beam_obj = (f64 *)(work + off); off = off + 8ULL * (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  st->tree_cap = L0_CARD_FAST_MAX_TREE;
  st->tree_nodes = (L0CardTreeNode *)(work + off);
  off = off + L0_CARD_FAST_MAX_TREE * (u64)sizeof(L0CardTreeNode);
  st->heap_lb = (f64 *)(work + off); off = off + L0_CARD_FAST_MAX_TREE * 8ULL;
  st->heap_nid = (u32 *)(work + off); off = off + L0_CARD_FAST_MAX_TREE * 8ULL;
  st->fix_cap = L0_CARD_FAST_MAX_FIX;
  st->fix_ops = (L0CardFixOp *)(work + off);
  st->emit_enabled = 0ULL;
  st->l0c1_out_ptr = NULL; st->l0c1_out_cap = 0ULL; st->l0c1_out_bytes = 0ULL;
  st->emit_meta = NULL; st->emit_thetas = NULL;
  st->emit_theta_cap = 0ULL; st->emit_theta_len = 0ULL;
  st->emit_dfs_stack = NULL; st->emit_dfs_cap = 0ULL;
  return st;
}

BWEN_FN void l0c_attach_emit_arena(L0CardState *st, u8 *tail, u64 tail_bytes) {
  u64 meta_sz = L0_CARD_FAST_MAX_TREE * (u64)sizeof(L0CardEmitMeta);
  u64 dfs_sz = L0_CARD_FAST_MAX_TREE * 4ULL;
  u64 min_need = meta_sz + dfs_sz + 4096ULL;
  if (tail == NULL || tail_bytes < min_need) { return; }
  u64 rem = tail_bytes - meta_sz - dfs_sz;
  u64 out_cap = bwen_align8((rem * 55ULL) / 100ULL);
  if (out_cap + 1024ULL > rem) { return; }
  u64 th_bytes = rem - out_cap;
  u64 th_stride = (st->prob->n + 1ULL) * 8ULL;
  st->l0c1_out_ptr = tail;
  st->l0c1_out_cap = out_cap;
  bwen_wr_u64(tail, 0ULL, 0ULL);
  st->emit_meta = (L0CardEmitMeta *)(tail + out_cap);
  st->emit_dfs_stack = (u32 *)(tail + out_cap + meta_sz);
  st->emit_dfs_cap = L0_CARD_FAST_MAX_TREE;
  st->emit_thetas = (f64 *)(tail + out_cap + meta_sz + dfs_sz);
  st->emit_theta_cap = th_bytes / th_stride;
  st->emit_theta_len = 0ULL;
  st->emit_enabled = (st->emit_theta_cap >= 4ULL) ? 1ULL : 0ULL;
}

BWEN_FN L0CardState *l0c_prepare_call(const u8 *prob_buf, u64 plen, const u8 *cfg_buf,
                                      u64 clen, u8 *work, u64 pool_m) {
  if (prob_buf == NULL || cfg_buf == NULL || clen < L0_CARD_FAST_CFG_HDR ||
      (((u64)cfg_buf | clen) & 7ULL) != 0ULL || plen < BWEN_WIRE_HDR_BYTES ||
      (((u64)prob_buf | plen) & 7ULL) != 0ULL) { return NULL; }
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  if (p == 0ULL || p > L0_CARD_FAST_MAX_P) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
  }
  f64 tol = bwen_rd_f64(cfg_buf, 0ULL);
  u64 flags = bwen_rd_u64(cfg_buf, 16ULL);
  u64 resv = bwen_rd_u64(cfg_buf, 48ULL);
  if (!iv_is_finite(tol) || !(tol >= 0.0)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
  }
  if ((flags & L0_CARD_FAST_FLAG_MIN_EFFECT) == 0ULL) {
    if (resv != 0ULL) { bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL; }
  } else {
    f64 dmin = bwen_rd_f64(cfg_buf, 48ULL);
    if (!iv_is_finite(dmin) || !(dmin > 0.0)) {
      bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
    }
  }
  u64 comp_bytes = bwen_align8(p * 4ULL);
  bool has_comp = (clen == L0_CARD_FAST_CFG_HDR + p * 8ULL + comp_bytes);
  if (clen != L0_CARD_FAST_CFG_HDR && clen != L0_CARD_FAST_CFG_HDR + p * 8ULL && !has_comp) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
  }
  if ((flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL && !has_comp) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
  }
  L0CardState *st = l0c_setup_state(prob_buf, plen, cfg_buf, clen, work, pool_m);
  if (st == NULL || !l0c_validate_prob(st->prob, st->lam0)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
  }
  if (st->comp_id != NULL) {
    u64 j = 0ULL;
    while (j < p) {
      if (st->comp_id[j] >= (u32)p) {
        bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
      }
      j = j + 1ULL;
    }
  }
  if (!l0c_init_precomp(st)) {
    bwen_wr_u64(work, 32ULL, BWEN_ERR_PRIMAL_NONFIN); return NULL;
  }
  return st;
}

BWEN_FN u64 bwen_l0_card_fast_solve_bytes(const u8 *prob_buf, u64 plen,
                                          const u8 *cfg_buf, u64 clen,
                                          u8 *work, u64 wlen) {
  if (work == NULL || wlen < L0_CARD_FAST_OUT_HDR || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 0ULL); bwen_wr_f64(work, 8ULL, iv_ninf());
  bwen_wr_f64(work, 16ULL, iv_pinf()); bwen_wr_f64(work, 24ULL, iv_pinf());
  bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_BUF); bwen_wr_u64(work, 40ULL, 0ULL);
  bwen_wr_u64(work, 48ULL, 0ULL); bwen_wr_u64(work, 56ULL, 0ULL);
  if (prob_buf == NULL || cfg_buf == NULL || plen < BWEN_WIRE_HDR_BYTES ||
      clen < L0_CARD_FAST_CFG_HDR || (((u64)prob_buf | plen) & 7ULL) != 0ULL ||
      (((u64)cfg_buf | clen) & 7ULL) != 0ULL) { return 0ULL; }
  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 k_cap = bwen_rd_u64(cfg_buf, 24ULL);
  u64 pool_m = bwen_rd_u64(cfg_buf, 32ULL);
  u64 need = bwen_l0_card_fast_work_bytes(n, p, k_cap, pool_m);
  if (need == 0ULL || wlen < need) { return 0ULL; }
  bwen_wr_u64(work, 56ULL, p);
  L0CardState *st = l0c_prepare_call(prob_buf, plen, cfg_buf, clen, work, pool_m);
  if (st == NULL) { return 0ULL; }
  if ((st->flags & L0_CARD_FAST_FLAG_EMIT_L0C1) != 0ULL && wlen > need) {
    l0c_attach_emit_arena(st, work + need, wlen - need);
  }
  bool ok = l0c_bnb_solve(st);
  bwen_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, st->min_D_lo);
  bwen_wr_f64(work, 16ULL, st->best_P_hi);
  bwen_wr_f64(work, 24ULL, st->max_gap_hi);
  bwen_wr_u64(work, 32ULL, st->cert.err_code);
  bwen_wr_u64(work, 40ULL, st->nodes_explored);
  bwen_wr_u64(work, 48ULL, st->pool_len);
  return ok ? 1ULL : 0ULL;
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

BWEN_FN u64 bwen_l0_card_fast_path_bytes(const u8 *prob_buf, u64 plen,
                                         const u8 *cfg_buf, u64 clen,
                                         u8 *work, u64 wlen) {
  if (work == NULL || wlen < L0_CARD_FAST_OUT_HDR || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 0ULL); bwen_wr_u64(work, 8ULL, 0ULL);
  bwen_wr_u64(work, 16ULL, 0ULL); bwen_wr_u64(work, 24ULL, 0ULL);
  bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_BUF); bwen_wr_u64(work, 40ULL, 0ULL);
  if (prob_buf == NULL || cfg_buf == NULL || plen < BWEN_WIRE_HDR_BYTES ||
      clen < L0_CARD_FAST_CFG_HDR || (((u64)prob_buf | plen) & 7ULL) != 0ULL ||
      (((u64)cfg_buf | clen) & 7ULL) != 0ULL) { return 0ULL; }
  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 q_max = bwen_rd_u64(cfg_buf, 24ULL);
  u64 need = bwen_l0_card_fast_path_work_bytes(n, p, q_max);
  if (need == 0ULL || wlen < need) { return 0ULL; }
  L0CardState *st = l0c_prepare_call(prob_buf, plen, cfg_buf, clen, work, 1ULL);
  if (st == NULL) { return 0ULL; }
  u64 base_sz = bwen_l0_card_fast_work_bytes(n, p, q_max, 1ULL);
  u8 *path_out = work + base_sz;
  u64 rec_stride = L0_CARD_FAST_PATH_REC + p * 8ULL;
  u64 total_budget_us = st->max_time_us;
  u64 path_start_us = st->start_us;
  u64 n_cert = 0ULL; u64 tot_nodes = 0ULL;
  bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  st->unc_D_lo = iv_ninf(); st->unc_nnz = p + 1ULL;
  if (!exact_k) { l0c_solve_unc_root(st); }
  f64 prev_best_P = iv_pinf();
  st->prev_supp_len = 0ULL;
  u64 q = 1ULL;
  while (q <= q_max) {
    st->k_cap = q; st->pool_m = 1ULL;
    u64 now = l0c_now_us();
    if (total_budget_us > 0ULL) {
      u64 elapsed = (now >= path_start_us) ? (now - path_start_us) : 0ULL;
      u64 rem = (total_budget_us > elapsed) ? (total_budget_us - elapsed) : 0ULL;
      if (rem < 20000ULL) { st->max_time_us = 1ULL; st->start_us = now; }
      else {
        st->max_time_us = rem / (q_max - q + 1ULL);
        if (st->max_time_us < 20000ULL) { st->max_time_us = rem; }
        st->start_us = now;
      }
    }
    bool ok_q = false;
    if (q == 1ULL) {
      st->nodes_explored = 1ULL; st->pool_len = 0ULL;
      st->best_P_hi = iv_pinf(); st->cutoff_P_hi = iv_pinf();
      if (!exact_k) { (void)l0c_pool_try_insert(st, st->cand_supp, st->cand_vals, 0ULL); }
      f64 base_lo = f64_mul_lo(0.5, st->y2_lo);
      f64 best_1d_lo = (!exact_k) ? base_lo : iv_pinf();
      u64 j = 0ULL; u32 best_j = 0u; f64 best_fast = iv_pinf();
      while (j < p) {
        f64 b1 = l0c_prox_fixed1(st->prob, j, st->col_norm2[j], st->xty[j]);
        f64 fj = 0.5 * st->y2;
        if (b1 != 0.0) {
          f64 pen1 = (b1 > 0.0) ? (st->prob->lam_pos[j] * b1) : (st->prob->lam_neg[j] * (-b1));
          fj = fj - b1 * st->xty[j] + 0.5 * (st->col_norm2[j] + st->prob->rho[j]) * b1 * b1 +
               pen1 + st->lam0[j];
        }
        if (fj < best_fast) { best_fast = fj; best_j = (u32)j; }
        f64 L_lo = f64_add_lo(st->col_norm2_lo[j], st->prob->rho[j]);
        f64 psi_hi = 0.0;
        if (st->prob->hi[j] > 0.0) {
          f64 pp = bwen_half_conj_hi(f64_sub_hi(st->xty_hi[j], st->prob->lam_pos[j]),
                                     L_lo, 0.0, st->prob->hi[j]);
          if (!iv_is_finite(pp) || pp > psi_hi) { psi_hi = pp; }
        }
        if (st->prob->lo[j] < 0.0) {
          f64 pn = bwen_half_conj_hi(f64_sub_hi(-st->xty_lo[j], st->prob->lam_neg[j]),
                                     L_lo, 0.0, -st->prob->lo[j]);
          if (!iv_is_finite(pn)) { psi_hi = pn; }
          else if (iv_is_finite(psi_hi) && pn > psi_hi) { psi_hi = pn; }
        }
        f64 vlo = iv_ninf();
        if (iv_is_finite(base_lo) && iv_is_finite(psi_hi)) {
          f64 diff_lo = f64_sub_lo(base_lo, psi_hi);
          if (iv_is_finite(diff_lo) && iv_is_finite(st->lam0[j])) {
            f64 sum_lo = f64_add_lo(diff_lo, st->lam0[j]);
            if (iv_is_finite(sum_lo)) { vlo = sum_lo; }
          }
        }
        if (!exact_k && iv_is_finite(base_lo) && base_lo < vlo) { vlo = base_lo; }
        if (vlo < best_1d_lo) { best_1d_lo = vlo; }
        j = j + 1ULL;
      }
      st->cand_supp[0] = best_j;
      (void)l0c_eval_and_offer_supp(st, st->cand_supp, 1ULL);
      f64 gh = f64_sub_hi(st->best_P_hi, best_1d_lo);
      if (st->pool_len == 1ULL && iv_is_finite(st->best_P_hi) &&
          iv_is_finite(best_1d_lo) && best_1d_lo <= st->best_P_hi &&
          iv_is_finite(gh) && gh <= l0c_tol_eff(st, st->best_P_hi)) {
        st->min_D_lo = best_1d_lo;
        st->max_gap_hi = (gh > 0.0) ? gh : 0.0;
        st->cert.err_code = BWEN_OK;
        ok_q = true;
      } else if (iv_is_finite(st->best_P_hi) && iv_is_finite(best_1d_lo) &&
                 best_1d_lo > st->best_P_hi) {
        st->min_D_lo = iv_ninf(); st->max_gap_hi = iv_pinf();
        st->cert.err_code = BWEN_ERR_DUAL_NONFIN; ok_q = false;
      } else { ok_q = l0c_bnb_solve(st); }
    } else if (!exact_k && st->unc_nnz <= q && iv_is_finite(st->unc_D_lo)) {
      st->nodes_explored = 1ULL; st->pool_len = 0ULL;
      st->best_P_hi = iv_pinf(); st->cutoff_P_hi = iv_pinf();
      u64 um = 0ULL; u64 j = 0ULL;
      while (j < p) {
        if (st->beta_unc[j] != 0.0) {
          st->cand_supp2[um] = (u32)j; st->cand_vals2[um] = st->beta_unc[j]; um = um + 1ULL;
        }
        j = j + 1ULL;
      }
      (void)l0c_pool_try_insert(st, st->cand_supp2, st->cand_vals2, um);
      st->min_D_lo = st->unc_D_lo;
      f64 g_hi = f64_sub_hi(st->best_P_hi, st->min_D_lo);
      st->max_gap_hi = iv_is_finite(g_hi) ? ((g_hi > 0.0) ? g_hi : 0.0) : iv_pinf();
      ok_q = (st->pool_len == 1ULL && iv_is_finite(st->best_P_hi) &&
              iv_is_finite(st->min_D_lo) && iv_is_finite(g_hi) &&
              st->min_D_lo <= st->best_P_hi && st->max_gap_hi <= l0c_tol_eff(st, st->best_P_hi));
      if (ok_q) { st->cert.err_code = BWEN_OK; }
      else { ok_q = l0c_bnb_solve(st); }
    } else {
      ok_q = l0c_bnb_solve(st);
      if (!exact_k && iv_is_finite(prev_best_P) && st->best_P_hi > prev_best_P) {
        (void)l0c_eval_and_offer_supp(st, st->best_supp, st->prev_supp_len);
      }
      if (!exact_k && !ok_q && iv_is_finite(st->unc_D_lo)) {
        if (st->unc_D_lo > st->min_D_lo) { st->min_D_lo = st->unc_D_lo; }
        f64 tol_eff = l0c_tol_eff(st, st->best_P_hi);
        f64 g_hi = f64_sub_hi(st->best_P_hi, st->min_D_lo);
        if (st->pool_len > 0ULL && iv_is_finite(st->best_P_hi) &&
            iv_is_finite(st->min_D_lo) && st->min_D_lo <= st->best_P_hi &&
            iv_is_finite(g_hi) && g_hi <= tol_eff) {
          st->max_gap_hi = (g_hi > 0.0) ? g_hi : 0.0;
          ok_q = true; st->cert.err_code = BWEN_OK;
        }
      }
    }
    if (ok_q) { n_cert = n_cert + 1ULL; }
    tot_nodes = tot_nodes + st->nodes_explored;
    if (st->pool_len > 0ULL) {
      prev_best_P = st->best_P_hi;
      st->prev_supp_len = st->pool_nnz[0];
      u64 t = 0ULL;
      while (t < st->prev_supp_len) { st->best_supp[t] = st->pool_supp[t]; t = t + 1ULL; }
    }
    u8 *rec = path_out + (q - 1ULL) * rec_stride;
    bwen_wr_u64(rec, 0ULL, ok_q ? 1ULL : 0ULL);
    bwen_wr_f64(rec, 8ULL, st->min_D_lo);
    bwen_wr_f64(rec, 16ULL, st->best_P_hi);
    bwen_wr_f64(rec, 24ULL, st->max_gap_hi);
    bwen_wr_u64(rec, 32ULL, st->cert.err_code);
    bwen_wr_u64(rec, 40ULL, st->nodes_explored);
    bwen_wr_u64(rec, 48ULL, (st->pool_len > 0ULL) ? st->pool_nnz[0] : 0ULL);
    bwen_wr_u64(rec, 56ULL, q);
    f64 *rec_beta = (f64 *)(rec + L0_CARD_FAST_PATH_REC);
    u64 j = 0ULL;
    while (j < p) { rec_beta[j] = st->beta_best[j]; j = j + 1ULL; }
    q = q + 1ULL;
  }
  u64 all_ok = (n_cert == q_max) ? 1ULL : 0ULL;
  bwen_wr_u64(work, 0ULL, n_cert);
  bwen_wr_u64(work, 8ULL, tot_nodes);
  bwen_wr_u64(work, 16ULL, q_max);
  bwen_wr_u64(work, 24ULL, p);
  bwen_wr_u64(work, 32ULL, (all_ok != 0ULL) ? BWEN_OK : BWEN_ERR_GAP_ABOVE_TOL);
  bwen_wr_u64(work, 40ULL, all_ok);
  return all_ok;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_H */
