#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_HEUR_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_HEUR_H

/*
 * bwen_l0_card_fast_heur.h - Part 4 of 7 for Stage-1 fast exact L0-Card / Path / Top-M:
 *   Top-M pool insertion (with COMP_DISTINCT & MinEffectFeas), 1-swap / 2-swap local search,
 *   beam OMP warm-start, and node evaluation with guarded EL0PS-2 mid-relaxation simpruning,
 *   reliability/pseudocost branching, and MUST_PICK handling.
 */

#include "bwen_l0_card_fast_screen.h"

BWEN_FN bool l0c_comp_conflict(const L0CardState *st, const u32 *supp, u64 m, u32 col) {
  if ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) == 0ULL || st->comp_id == NULL) {
    return false;
  }
  u32 cid = st->comp_id[col];
  u64 t = 0ULL;
  while (t < m) {
    if (st->comp_id[supp[t]] == cid) { return true; }
    t = t + 1ULL;
  }
  return false;
}

BWEN_FN bool l0c_comp_same_set(const L0CardState *st, const u32 *s1, const u32 *s2, u64 nnz) {
  const u32 *cid = st->comp_id;
  u64 a = 0ULL;
  while (a < nnz) {
    u32 ca = cid[s1[a]];
    bool hit = false;
    u64 b = 0ULL;
    while (b < nnz) {
      if (cid[s2[b]] == ca) { hit = true; break; }
      b = b + 1ULL;
    }
    if (!hit) { return false; }
    a = a + 1ULL;
  }
  return true;
}

BWEN_FN bool l0c_pool_try_insert(L0CardState *st, const u32 *supp_in,
                                 const f64 *vals_in, u64 len_in) {
  u64 p = st->prob->p;
  u64 k_cap = st->k_cap;
  bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  bool comp_dist = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                   (st->comp_id != NULL);
  bool min_eff = ((st->flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL) &&
                 (st->delta_min > 0.0);
  u64 nnz = 0ULL;
  u64 i = 0ULL;
  while (i < len_in) {
    f64 vi = vals_in[i];
    if (vi != 0.0) {
      if (min_eff && iv_abs(vi) < st->delta_min) { return false; }
      if (nnz >= k_cap) { return false; }
      st->pool_supp_tmp[nnz] = supp_in[i];
      st->pool_vals_tmp[nnz] = vi;
      nnz = nnz + 1ULL;
    }
    i = i + 1ULL;
  }
  i = 1ULL;
  while (i < nnz) {
    u32 kv = st->pool_supp_tmp[i];
    f64 vv = st->pool_vals_tmp[i];
    u64 pos = i;
    while (pos > 0ULL && st->pool_supp_tmp[pos - 1ULL] > kv) {
      st->pool_supp_tmp[pos] = st->pool_supp_tmp[pos - 1ULL];
      st->pool_vals_tmp[pos] = st->pool_vals_tmp[pos - 1ULL];
      pos = pos - 1ULL;
    }
    st->pool_supp_tmp[pos] = kv;
    st->pool_vals_tmp[pos] = vv;
    i = i + 1ULL;
  }
  if (nnz > k_cap || (exact_k && nnz != k_cap)) { return false; }
  if (comp_dist && nnz > 1ULL) {
    u64 a = 0ULL;
    while (a < nnz) {
      u64 b = a + 1ULL;
      u32 ca = st->comp_id[st->pool_supp_tmp[a]];
      while (b < nnz) {
        if (st->comp_id[st->pool_supp_tmp[b]] == ca) { return false; }
        b = b + 1ULL;
      }
      a = a + 1ULL;
    }
  }
  u64 repl_m = st->pool_m;
  u64 m = 0ULL;
  while (m < st->pool_len) {
    if (st->pool_nnz[m] == nnz) {
      bool same = true;
      u64 t = 0ULL;
      while (t < nnz) {
        if (st->pool_supp[m * k_cap + t] != st->pool_supp_tmp[t]) { same = false; break; }
        t = t + 1ULL;
      }
      if (same) { repl_m = m; break; }
      if (comp_dist && st->emit_enabled == 0ULL &&
          l0c_comp_same_set(st, st->pool_supp_tmp, st->pool_supp + m * k_cap, nnz)) {
        repl_m = m; break;
      }
    }
    m = m + 1ULL;
  }
  u64 j = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (p >= 16ULL) {
    v4f64 vz = c0_v4f64_zero();
    u64 p4 = p & ~3ULL;
    while (j < p4) { c0_v4f64_storeu(st->beta_tmp + j, vz); j = j + 4ULL; }
  }
#endif
  while (j < p) { st->beta_tmp[j] = 0.0; j = j + 1ULL; }
  i = 0ULL;
  while (i < nnz) { st->beta_tmp[st->pool_supp_tmp[i]] = st->pool_vals_tmp[i]; i = i + 1ULL; }
  if (!bwen_l0_card_fast_primal_upper(st->prob, st->lam0, st->beta_tmp, st->work_2n, &st->cert)) {
    return false;
  }
  f64 p_hi = st->cert.P_hi;
  if (repl_m < st->pool_len) {
    if (p_hi >= st->pool_P_hi[repl_m]) { return false; }
    u64 mv = repl_m;
    while (mv + 1ULL < st->pool_len) {
      st->pool_P_hi[mv] = st->pool_P_hi[mv + 1ULL];
      st->pool_nnz[mv] = st->pool_nnz[mv + 1ULL];
      u64 t = 0ULL;
      while (t < k_cap) {
        st->pool_supp[mv * k_cap + t] = st->pool_supp[(mv + 1ULL) * k_cap + t];
        st->pool_vals[mv * k_cap + t] = st->pool_vals[(mv + 1ULL) * k_cap + t];
        t = t + 1ULL;
      }
      mv = mv + 1ULL;
    }
    st->pool_len = st->pool_len - 1ULL;
    st->cutoff_P_hi = iv_pinf();
  } else if (st->pool_len == st->pool_m && p_hi >= st->cutoff_P_hi) {
    return false;
  }
  u64 ins = st->pool_len;
  while (ins > 0ULL && st->pool_P_hi[ins - 1ULL] > p_hi) { ins = ins - 1ULL; }
  if (ins >= st->pool_m) { return false; }
  u64 new_len = (st->pool_len < st->pool_m) ? (st->pool_len + 1ULL) : st->pool_m;
  u64 mv = new_len - 1ULL;
  while (mv > ins) {
    st->pool_P_hi[mv] = st->pool_P_hi[mv - 1ULL];
    st->pool_nnz[mv] = st->pool_nnz[mv - 1ULL];
    u64 t = 0ULL;
    while (t < k_cap) {
      st->pool_supp[mv * k_cap + t] = st->pool_supp[(mv - 1ULL) * k_cap + t];
      st->pool_vals[mv * k_cap + t] = st->pool_vals[(mv - 1ULL) * k_cap + t];
      t = t + 1ULL;
    }
    mv = mv - 1ULL;
  }
  st->pool_P_hi[ins] = p_hi;
  st->pool_nnz[ins] = nnz;
  u64 t = 0ULL;
  while (t < nnz) {
    st->pool_supp[ins * k_cap + t] = st->pool_supp_tmp[t];
    st->pool_vals[ins * k_cap + t] = st->pool_vals_tmp[t];
    t = t + 1ULL;
  }
  st->pool_len = new_len;
  if (p_hi < st->best_P_hi) {
    st->best_P_hi = p_hi;
    j = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
    if (p >= 16ULL) {
      u64 p4 = p & ~3ULL;
      while (j < p4) {
        c0_v4f64_storeu(st->beta_best + j, c0_v4f64_loadu(st->beta_tmp + j));
        j = j + 4ULL;
      }
    }
#endif
    while (j < p) { st->beta_best[j] = st->beta_tmp[j]; j = j + 1ULL; }
  }
  if (st->pool_len == st->pool_m) { st->cutoff_P_hi = st->pool_P_hi[st->pool_m - 1ULL]; }
  return true;
}

BWEN_FN f64 l0c_eval_and_offer_supp(L0CardState *st, const u32 *supp, u64 m) {
  f64 fast_obj = l0c_solve_active_qp(st, supp, m, st->cand_vals2);
  u64 i = 0ULL;
  while (i < m) {
    if (st->cand_vals2[i] != 0.0) { fast_obj = fast_obj + st->lam0[supp[i]]; }
    i = i + 1ULL;
  }
  if (st->pool_len < st->pool_m || fast_obj <= st->cutoff_P_hi * (1.0 + 1e-6) + 1e-10) {
    (void)l0c_pool_try_insert(st, supp, st->cand_vals2, m);
  }
  return fast_obj;
}

BWEN_FN f64 l0c_polish_1swap(L0CardState *st, u32 *supp, u64 *m_io, u64 max_rounds) {
  u64 m = *m_io;
  if (m == 0ULL) { return 0.5 * st->y2; }
  u64 ps = st->p_surv;
  f64 best_obj = l0c_eval_and_offer_supp(st, supp, m);
  u64 rd = 0ULL;
  while (rd < max_rounds) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    bool improved = false;
    u64 drop_i = 0ULL;
    while (drop_i < m) {
      u64 rm = 0ULL;
      u64 t = 0ULL;
      while (t < m) {
        if (t != drop_i) { st->cand_supp2[rm] = supp[t]; rm = rm + 1ULL; }
        t = t + 1ULL;
      }
      if (rm > 0ULL) { (void)l0c_solve_active_qp(st, st->cand_supp2, rm, st->cand_vals2); }
      l0c_grad_from_supp(st, st->cand_supp2, st->cand_vals2, rm);
      u64 si = 0ULL;
      while (si < ps) { st->in_act[st->surv[si]] = 0u; si = si + 1ULL; }
      t = 0ULL;
      while (t < m) { st->in_act[supp[t]] = 1u; t = t + 1ULL; }
      u64 top_n = (st->pool_m > 1ULL && rd == 0ULL) ? 6ULL : 3ULL;
      u64 found = 0ULL;
      si = 0ULL;
      while (si < ps) {
        u64 j = (u64)st->surv[si];
        if (st->in_act[j] == 0u && !l0c_comp_conflict(st, st->cand_supp2, rm, (u32)j)) {
          f64 sc = l0c_fast_psi(st->prob, j, st->xtr[j]) - st->lam0[j];
          if (sc > 0.0) { l0c_topk_push(st, &found, top_n, (u32)j, sc); }
        }
        si = si + 1ULL;
      }
      u64 c_i = 0ULL;
      while (c_i < found) {
        st->cand_supp2[rm] = st->sb_cands[c_i];
        f64 cand_obj = l0c_eval_and_offer_supp(st, st->cand_supp2, rm + 1ULL);
        if (cand_obj < best_obj - 1e-11 * (1.0 + iv_abs(best_obj))) {
          best_obj = cand_obj;
          t = 0ULL;
          while (t < rm + 1ULL) { supp[t] = st->cand_supp2[t]; t = t + 1ULL; }
          m = rm + 1ULL;
          improved = true;
          break;
        }
        c_i = c_i + 1ULL;
      }
      if (improved) { break; }
      drop_i = drop_i + 1ULL;
    }
    if (!improved) { break; }
    rd = rd + 1ULL;
  }
  *m_io = m;
  return best_obj;
}

BWEN_FN f64 l0c_splice_polish(L0CardState *st, u32 *supp, u64 *m_io, u64 max_rounds) {
  u64 m = *m_io;
  if (m < 2ULL) { return l0c_polish_1swap(st, supp, m_io, max_rounds); }
  u64 ps = st->p_surv;
  f64 best_obj = l0c_polish_1swap(st, supp, &m, max_rounds);
  u64 max_s = (m < 3ULL) ? m : 3ULL;
  u64 rd = 0ULL;
  while (rd < max_rounds) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    (void)l0c_solve_active_qp(st, supp, m, st->cand_vals2);
    u64 i = 0ULL;
    while (i < m) {
      u32 ci = supp[i];
      st->ws_bw[i] = iv_abs(st->cand_vals2[i]) *
                     c0_f64_sqrt(st->col_norm2[ci] + st->prob->rho[ci]);
      st->ws_idx[i] = (u32)i;
      i = i + 1ULL;
    }
    i = 0ULL;
    while (i < m) {
      u64 k = i + 1ULL;
      while (k < m) {
        if (st->ws_bw[k] < st->ws_bw[i]) {
          f64 tv = st->ws_bw[i]; st->ws_bw[i] = st->ws_bw[k]; st->ws_bw[k] = tv;
          u32 ti = st->ws_idx[i]; st->ws_idx[i] = st->ws_idx[k]; st->ws_idx[k] = ti;
        }
        k = k + 1ULL;
      }
      i = i + 1ULL;
    }
    bool improved = false;
    u64 s_try = 2ULL;
    while (s_try <= max_s) {
      u64 rm = 0ULL;
      i = 0ULL;
      while (i < m) {
        bool drop = false;
        u64 d = 0ULL;
        while (d < s_try) {
          if (st->ws_idx[d] == (u32)i) { drop = true; break; }
          d = d + 1ULL;
        }
        if (!drop) { st->cand_supp2[rm] = supp[i]; rm = rm + 1ULL; }
        i = i + 1ULL;
      }
      if (rm > 0ULL) { (void)l0c_solve_active_qp(st, st->cand_supp2, rm, st->cand_vals2); }
      l0c_grad_from_supp(st, st->cand_supp2, st->cand_vals2, rm);
      u64 si = 0ULL;
      while (si < ps) { st->in_act[st->surv[si]] = 0u; si = si + 1ULL; }
      i = 0ULL;
      while (i < m) { st->in_act[supp[i]] = 1u; i = i + 1ULL; }
      u64 add_k = 0ULL;
      while (add_k < s_try) {
        u32 best_c = 0u;
        f64 best_sc = -1.0;
        si = 0ULL;
        while (si < ps) {
          u64 j = (u64)st->surv[si];
          if (st->in_act[j] == 0u &&
              !l0c_comp_conflict(st, st->cand_supp2, rm + add_k, (u32)j)) {
            f64 sc = l0c_fast_psi(st->prob, j, st->xtr[j]) - st->lam0[j];
            if (sc > best_sc) { best_sc = sc; best_c = (u32)j; }
          }
          si = si + 1ULL;
        }
        if (best_sc <= 0.0) { break; }
        st->cand_supp2[rm + add_k] = best_c;
        st->in_act[best_c] = 1u;
        add_k = add_k + 1ULL;
        if (add_k < s_try) {
          (void)l0c_solve_active_qp(st, st->cand_supp2, rm + add_k, st->cand_vals2);
          l0c_grad_from_supp(st, st->cand_supp2, st->cand_vals2, rm + add_k);
        }
      }
      if (add_k == s_try) {
        f64 cand_obj = l0c_eval_and_offer_supp(st, st->cand_supp2, m);
        if (cand_obj < best_obj - 1e-11 * (1.0 + iv_abs(best_obj))) {
          best_obj = cand_obj;
          i = 0ULL;
          while (i < m) { supp[i] = st->cand_supp2[i]; i = i + 1ULL; }
          best_obj = l0c_polish_1swap(st, supp, &m, 4ULL);
          improved = true;
          break;
        }
      }
      s_try = s_try + 1ULL;
    }
    if (!improved) { break; }
    rd = rd + 1ULL;
  }
  *m_io = m;
  return best_obj;
}

BWEN_FN void l0c_run_beam_omp(L0CardState *st, u64 k_cap, u64 beam_w) {
  if (k_cap == 0ULL || beam_w == 0ULL) { return; }
  u64 ps = st->p_surv;
  if (beam_w > 8ULL) { beam_w = 8ULL; }
  u64 cur_b = 1ULL;
  st->beam_obj[0] = 0.5 * st->y2;
  u64 step = 0ULL;
  while (step < k_cap) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    u64 next_b = 0ULL;
    u64 b = 0ULL;
    while (b < cur_b) {
      u64 si = 0ULL;
      while (si < ps) { st->in_act[st->surv[si]] = 0u; si = si + 1ULL; }
      if (step > 0ULL) {
        u32 *bsupp = st->beam_supp + b * k_cap;
        (void)l0c_solve_active_qp(st, bsupp, step, st->cand_vals2);
        l0c_grad_from_supp(st, bsupp, st->cand_vals2, step);
        u64 t = 0ULL;
        while (t < step) { st->in_act[bsupp[t]] = 1u; t = t + 1ULL; }
      } else {
        si = 0ULL;
        while (si < ps) {
          u64 j = (u64)st->surv[si];
          st->xtr[j] = st->xty[j];
          si = si + 1ULL;
        }
      }
      u64 top_f = (step + 1ULL == k_cap && st->pool_m > 1ULL) ? 6ULL : beam_w;
      if (top_f > 8ULL) { top_f = 8ULL; }
      u64 fn = 0ULL;
      si = 0ULL;
      while (si < ps) {
        u64 j = (u64)st->surv[si];
        bool ok_c = (st->in_act[j] == 0u);
        if (ok_c && step > 0ULL &&
            l0c_comp_conflict(st, st->beam_supp + b * k_cap, step, (u32)j)) {
          ok_c = false;
        }
        if (ok_c) {
          f64 sc = l0c_fast_psi(st->prob, j, st->xtr[j]) - st->lam0[j];
          if (sc > 0.0) { l0c_topk_push(st, &fn, top_f, (u32)j, sc); }
        }
        si = si + 1ULL;
      }
      u64 fi = 0ULL;
      while (fi < fn) {
        u64 t = 0ULL;
        while (t < step) { st->cand_supp2[t] = st->beam_supp[b * k_cap + t]; t = t + 1ULL; }
        st->cand_supp2[step] = st->sb_cands[fi];
        t = step;
        while (t > 0ULL && st->cand_supp2[t] < st->cand_supp2[t - 1ULL]) {
          u32 tmp = st->cand_supp2[t];
          st->cand_supp2[t] = st->cand_supp2[t - 1ULL];
          st->cand_supp2[t - 1ULL] = tmp;
          t = t - 1ULL;
        }
        bool dup = false;
        u64 nb_i = 0ULL;
        while (nb_i < next_b) {
          bool same = true;
          t = 0ULL;
          while (t <= step) {
            if (st->next_beam_supp[nb_i * k_cap + t] != st->cand_supp2[t]) {
              same = false; break;
            }
            t = t + 1ULL;
          }
          if (same) { dup = true; break; }
          nb_i = nb_i + 1ULL;
        }
        if (!dup) {
          f64 obj_new = l0c_eval_and_offer_supp(st, st->cand_supp2, step + 1ULL);
          if (next_b < beam_w || obj_new < st->sb_grad0[next_b - 1ULL]) {
            u64 ins = (next_b < beam_w) ? next_b : (beam_w - 1ULL);
            while (ins > 0ULL && st->sb_grad0[ins - 1ULL] > obj_new) {
              if (ins < beam_w) {
                st->sb_grad0[ins] = st->sb_grad0[ins - 1ULL];
                t = 0ULL;
                while (t <= step) {
                  st->next_beam_supp[ins * k_cap + t] =
                    st->next_beam_supp[(ins - 1ULL) * k_cap + t];
                  t = t + 1ULL;
                }
              }
              ins = ins - 1ULL;
            }
            st->sb_grad0[ins] = obj_new;
            t = 0ULL;
            while (t <= step) {
              st->next_beam_supp[ins * k_cap + t] = st->cand_supp2[t];
              t = t + 1ULL;
            }
            if (next_b < beam_w) { next_b = next_b + 1ULL; }
          }
        }
        fi = fi + 1ULL;
      }
      b = b + 1ULL;
    }
    if (next_b == 0ULL) { break; }
    cur_b = next_b;
    b = 0ULL;
    while (b < cur_b) {
      st->beam_obj[b] = st->sb_grad0[b];
      u64 t = 0ULL;
      while (t <= step) {
        st->beam_supp[b * k_cap + t] = st->next_beam_supp[b * k_cap + t];
        t = t + 1ULL;
      }
      b = b + 1ULL;
    }
    step = step + 1ULL;
  }
  if (step == 0ULL) { return; }
  u64 polish_n = (cur_b < 2ULL) ? cur_b : 2ULL;
  u64 b = 0ULL;
  while (b < polish_n) {
    u64 m = step;
    u64 t = 0ULL;
    while (t < m) { st->cand_supp[t] = st->beam_supp[b * k_cap + t]; t = t + 1ULL; }
    (void)l0c_polish_1swap(st, st->cand_supp, &m, 8ULL);
    b = b + 1ULL;
  }
}

BWEN_FN bool l0c_pool_covers_leaf(L0CardState *st) {
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL);
  u64 nnz = 0ULL;
  u64 si = 0ULL;
  while (si < st->p_surv) {
    u32 j = st->surv[si];
    if (st->beta_cand[j] != 0.0) {
      if (nnz >= st->k_cap + 2ULL) { return false; }
      st->cand_supp[nnz] = j;
      nnz = nnz + 1ULL;
    }
    si = si + 1ULL;
  }
  u64 t = 1ULL;
  while (t < nnz) {
    u32 kv = st->cand_supp[t];
    u64 pos = t;
    while (pos > 0ULL && st->cand_supp[pos - 1ULL] > kv) {
      st->cand_supp[pos] = st->cand_supp[pos - 1ULL];
      pos = pos - 1ULL;
    }
    st->cand_supp[pos] = kv;
    t = t + 1ULL;
  }
  u64 m = 0ULL;
  while (m < st->pool_len) {
    if (st->pool_nnz[m] == nnz) {
      const u32 *psupp = st->pool_supp + m * st->k_cap;
      bool match = true;
      u64 i = 0ULL;
      while (i < nnz) {
        if (psupp[i] != st->cand_supp[i]) { match = false; break; }
        i = i + 1ULL;
      }
      if (!match && comp_d && st->emit_enabled == 0ULL) {
        match = l0c_comp_same_set(st, st->cand_supp, psupp, nnz);
      }
      if (match) {
        f64 tol_m = l0c_tol_eff(st, st->pool_P_hi[m]);
        f64 gap_m = f64_sub_hi(st->pool_P_hi[m], st->ev_D_lo);
        if (iv_is_finite(gap_m) && gap_m <= tol_m) {
          st->ev_pool_hit = m;
          return true;
        }
      }
    }
    m = m + 1ULL;
  }
  return false;
}

BWEN_FN u64 l0c_compact_ws_nz(L0CardState *st, u64 ws_len) {
  u64 nz = 0ULL;
  u64 k = 0ULL;
  while (k < ws_len) {
    u32 ck = st->ws_idx[k];
    if (st->beta_cand[ck] != 0.0) {
      st->ws_idx[nz] = ck;
      nz = nz + 1ULL;
    }
    k = k + 1ULL;
  }
  return nz;
}

BWEN_FN void l0c_close_fixed_leaf(L0CardState *st, const u8 *assign) {
  const BwenProb *prob = st->prob;
  u64 ps = st->p_surv;
  bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  u64 m1 = 0ULL;
  u64 si = 0ULL;
  while (si < ps) {
    u64 j = (u64)st->surv[si];
    st->beta_cand[j] = 0.0;
    if (assign[j] == L0_CARD_FAST_FIXED1) { st->ws_idx[m1] = (u32)j; m1 = m1 + 1ULL; }
    si = si + 1ULL;
  }
  f64 leaf_obj = l0c_solve_active_qp(st, st->ws_idx, m1, st->cand_vals2);
  u64 t = 0ULL;
  while (t < m1) { st->beta_cand[st->ws_idx[t]] = st->cand_vals2[t]; t = t + 1ULL; }
  (void)l0c_eval_and_offer_supp(st, st->ws_idx, m1);
  f64 ytr = 0.0; f64 r2 = 0.0;
  l0c_compute_xtr(st, assign, m1, &ytr, &r2);
  f64 mu_tmp = 0.0; f64 alpha_tmp = 1.0;
  si = 0ULL;
  while (si < ps) {
    u64 j = (u64)st->surv[si];
    st->vis_flag[j] = (assign[j] == L0_CARD_FAST_FIXED1)
      ? L0_CARD_FAST_FIXED1 : L0_CARD_FAST_FIXED0;
    si = si + 1ULL;
  }
  f64 d_fast = l0c_eval_fast_dual(st, st->vis_flag, 0ULL, ytr, r2, &mu_tmp, &alpha_tmp);
  st->ev_D_fast = (d_fast > leaf_obj) ? leaf_obj : d_fast;
  u64 nz_m1 = l0c_compact_ws_nz(st, m1);
  bool cert_ok = l0c_certify_node_dual(st, st->vis_flag, 0ULL, 0.0, alpha_tmp, nz_m1);
  if ((exact_k || (st->emit_enabled != 0ULL && st->pool_m > 1ULL)) && nz_m1 < m1) {
    u64 nm = 0ULL;
    si = 0ULL;
    while (si < ps && nm < m1) {
      u64 j = (u64)st->surv[si];
      if (assign[j] == L0_CARD_FAST_FIXED1) {
        f64 bj = st->beta_cand[j];
        if (bj == 0.0) {
          f64 sc = 1.0 + st->col_norm2[j] + prob->rho[j] + iv_abs(st->xty[j]) +
                   prob->lam_pos[j] + prob->lam_neg[j];
          f64 t_fac = (st->tol > 0.0 && st->tol < 1.0) ? st->tol : 1e-6;
          f64 eps = (1e-12 * t_fac) / sc;
          if (!(eps > 0.0)) { eps = 1e-300; }
          if ((st->flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL && eps < st->delta_min) {
            eps = st->delta_min;
          }
          if (prob->hi[j] > 0.0 && eps <= prob->hi[j]) {
            bj = eps; st->beta_cand[j] = bj;
          } else if (prob->lo[j] < 0.0 && -eps >= prob->lo[j]) {
            bj = -eps; st->beta_cand[j] = bj;
          }
        }
        st->cand_supp2[nm] = (u32)j;
        st->cand_vals2[nm] = bj;
        nm = nm + 1ULL;
      }
      si = si + 1ULL;
    }
    if (nm == m1) { (void)l0c_pool_try_insert(st, st->cand_supp2, st->cand_vals2, nm); }
  }
  bool leaf_ok = iv_is_finite(st->ev_D_lo) && (cert_ok || l0c_pool_covers_leaf(st));
  if (!leaf_ok) {
    st->ev_D_lo = iv_ninf();
    st->min_leaf_D_lo = iv_ninf();
    st->timed_out = 1ULL;
    st->ev_pruned = 0ULL;
    return;
  }
  if (st->ev_D_lo < st->min_leaf_D_lo) { st->min_leaf_D_lo = st->ev_D_lo; }
  if (cert_ok && st->ev_D_lo < st->min_prune_D_lo) { st->min_prune_D_lo = st->ev_D_lo; }
  st->ev_pruned = cert_ok ? 1ULL : 2ULL;
}

BWEN_FN void l0c_eval_node(L0CardState *st, u8 *assign, u64 k1,
                           f64 mu_in, u64 max_outer, bool allow_screen) {
  const BwenProb *prob = st->prob;
  u64 n = prob->n;
  u64 p = prob->p;
  u64 k_cap = st->k_cap;
  u64 r_rem = (k_cap > k1) ? (k_cap - k1) : 0ULL;
  bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  st->ev_D_fast = iv_ninf();
  st->ev_D_lo = iv_ninf();
  st->cert.D_lo = iv_ninf();
  st->ev_mu_used = mu_in;
  st->ev_alpha = 1.0;
  st->ev_z_sum = 0.0;
  st->ev_pruned = 0ULL;
  st->ev_ws_len = 0ULL;
  st->ev_bvar = p;
  st->ev_pool_hit = st->pool_m;
  st->ev_k1_out = k1;
  st->r_prev_valid = 0ULL;
  u64 ps = st->p_surv;
  u64 n_undec = 0ULL;
  u64 g = 0ULL;
  while (g < 64ULL) { st->mp_cnt[g] = 0u; g = g + 1ULL; }
  u64 si = 0ULL;
  while (si < ps) {
    u8 ast = assign[st->surv[si]];
    if (ast == L0_CARD_FAST_UNDEC) { n_undec = n_undec + 1ULL; }
    else if (ast >= L0_CARD_FAST_MP_BASE) {
      n_undec = n_undec + 1ULL;
      u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
      if (mg < 64ULL) { st->mp_cnt[mg] = st->mp_cnt[mg] + 1u; }
    }
    si = si + 1ULL;
  }
  u64 mp_active = 0ULL;
  bool mp_empty_infeas = false;
  if (st->cur_must_mask != 0ULL) {
    g = 0ULL;
    while (g < 64ULL) {
      if (((st->cur_must_mask >> g) & 1ULL) != 0ULL) {
        mp_active = mp_active + 1ULL;
        if (st->mp_cnt[g] == 0u) { mp_empty_infeas = true; }
      }
      g = g + 1ULL;
    }
  }
  if (mp_empty_infeas || k1 + mp_active > k_cap ||
      (exact_k && (k1 + n_undec < k_cap))) {
    st->ev_D_lo = iv_pinf();
    st->ev_D_fast = iv_pinf();
    st->ev_pruned = 1ULL;
    return;
  }
  if ((r_rem == 0ULL || n_undec == 0ULL) && mp_active == 0ULL) {
    l0c_close_fixed_leaf(st, assign);
    return;
  }
  if (!exact_k && k1 > 0ULL && mp_active == 0ULL && st->pool_m > 1ULL) {
    u64 m1 = 0ULL;
    si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      if (assign[j] == L0_CARD_FAST_FIXED1) { st->cand_supp2[m1] = (u32)j; m1 = m1 + 1ULL; }
      si = si + 1ULL;
    }
    (void)l0c_eval_and_offer_supp(st, st->cand_supp2, m1);
  }
  l0c_update_persp_params(st, mu_in);
  u64 ws_len = 0ULL;
  si = 0ULL;
  while (si < ps) {
    u64 j = (u64)st->surv[si];
    st->in_ws[j] = 0u;
    if (assign[j] == L0_CARD_FAST_FIXED0) {
      st->beta_cand[j] = 0.0;
    } else if (assign[j] == L0_CARD_FAST_FIXED1 || st->beta_cand[j] != 0.0) {
      if (ws_len < L0_CARD_FAST_MAX_WS) {
        st->in_ws[j] = 1u;
        st->ws_idx[ws_len] = (u32)j;
        ws_len = ws_len + 1ULL;
      } else { st->beta_cand[j] = 0.0; }
    }
    si = si + 1ULL;
  }
  if (ws_len < 16ULL) {
    u64 add_lim = 16ULL - ws_len;
    u64 found = 0ULL;
    si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      u8 ast = assign[j];
      if ((ast == L0_CARD_FAST_UNDEC || ast >= L0_CARD_FAST_MP_BASE) && st->in_ws[j] == 0u) {
        f64 sc = l0c_fast_psi(prob, j, st->xty[j]) - (st->lam0[j] + mu_in);
        if (ast >= L0_CARD_FAST_MP_BASE) { sc = sc + 1.0; }
        if (sc > 0.0) { l0c_topk_push(st, &found, add_lim, (u32)j, sc); }
      }
      si = si + 1ULL;
    }
    u64 t = 0ULL;
    while (t < found && ws_len < L0_CARD_FAST_MAX_WS) {
      u32 cj = st->sb_cands[t];
      st->in_ws[cj] = 1u;
      st->ws_idx[ws_len] = cj;
      ws_len = ws_len + 1ULL;
      t = t + 1ULL;
    }
  }
  f64 cutoff = st->cutoff_P_hi;
  f64 tol_eff = l0c_tol_eff(st, cutoff);
  bool use_el0ps2_mid = allow_screen && (st->allow_mid_simprune != 0ULL) &&
                        ((st->flags & L0_CARD_FAST_FLAG_EL0PS2) != 0ULL) &&
                        ((st->flags & L0_CARD_FAST_FLAG_SCREEN) != 0ULL) &&
                        !(st->pool_m > 1ULL && p > 2048ULL);
  u64 mid_runs = 0ULL;
  f64 mid_best_d_lo = iv_ninf();
  f64 mid_best_mu = 0.0;
  bool have_mid_th = false;
  bool need_full_xtr = false;
  u64 outer = 0ULL;
  while (outer < max_outer) {
    l0c_solve_ws_persp(st, assign, ws_len, mu_in);
    f64 ytr = 0.0; f64 r2 = 0.0;
    l0c_compute_xtr(st, assign, ws_len, &ytr, &r2);
    need_full_xtr = false;
    f64 mu_opt = mu_in; f64 alpha_opt = 1.0;
    f64 d_fast = l0c_eval_fast_dual(st, assign, r_rem, ytr, r2, &mu_opt, &alpha_opt);
    if (d_fast > st->ev_D_fast) {
      st->ev_D_fast = d_fast;
      st->ev_mu_used = mu_opt;
      st->ev_alpha = alpha_opt;
    }
    cutoff = st->cutoff_P_hi;
    tol_eff = l0c_tol_eff(st, cutoff);
    if (st->pool_len == st->pool_m &&
        d_fast >= cutoff - tol_eff - 1e-10 * (1.0 + iv_abs(cutoff))) {
      u64 k_sv = 0ULL;
      while (k_sv < ws_len) { st->cand_supp2[k_sv] = st->ws_idx[k_sv]; k_sv = k_sv + 1ULL; }
      u64 nz_ws = l0c_compact_ws_nz(st, ws_len);
      if (l0c_certify_node_dual(st, assign, r_rem, mu_opt, alpha_opt, nz_ws) &&
          iv_is_finite(st->ev_D_lo)) {
        if (st->ev_D_lo < st->min_leaf_D_lo) { st->min_leaf_D_lo = st->ev_D_lo; }
        if (st->ev_D_lo < st->min_prune_D_lo) { st->min_prune_D_lo = st->ev_D_lo; }
        st->ev_pruned = 1ULL;
        st->ev_ws_len = nz_ws;
        return;
      }
      if (iv_is_finite(st->cert.D_lo) && (!have_mid_th || st->cert.D_lo > mid_best_d_lo)) {
        mid_best_d_lo = st->cert.D_lo;
        mid_best_mu = st->cert_mu;
        u64 ti = 0ULL;
        while (ti < n) { st->mc_thetas[ti] = st->theta_buf[ti]; ti = ti + 1ULL; }
        have_mid_th = true;
      }
      k_sv = 0ULL;
      while (k_sv < ws_len) { st->ws_idx[k_sv] = st->cand_supp2[k_sv]; k_sv = k_sv + 1ULL; }
    }
    /* EL0PS-2: Mid-relaxation simpruning (gated off for pool_m > 1 && p > 2048) */
    if (use_el0ps2_mid && mid_runs < 1ULL && st->pool_len == st->pool_m &&
        iv_is_finite(d_fast) && iv_is_finite(cutoff)) {
      f64 gap_fast = cutoff - d_fast;
      if (gap_fast < 0.0) { gap_fast = 0.0; }
      bool trigger_mid = false;
      u64 wk = 0ULL;
      while (wk < ws_len) {
        u64 ck = (u64)st->ws_idx[wk];
        u8 ast = assign[ck];
        if (ast == L0_CARD_FAST_UNDEC || ast >= L0_CARD_FAST_MP_BASE) {
          f64 gs = st->g_scores[ck];
          if ((st->beta_cand[ck] != 0.0 && gs + gap_fast < mu_opt) ||
              (ast == L0_CARD_FAST_UNDEC && gs > mu_opt + gap_fast)) {
            trigger_mid = true; break;
          }
        }
        wk = wk + 1ULL;
      }
      if (trigger_mid) {
        mid_runs = mid_runs + 1ULL;
        u64 k_sv = 0ULL;
        while (k_sv < ws_len) { st->cand_supp2[k_sv] = st->ws_idx[k_sv]; k_sv = k_sv + 1ULL; }
        u64 nz_ws = l0c_compact_ws_nz(st, ws_len);
        bool pruned_mid = l0c_certify_node_dual(st, assign, r_rem, mu_opt, alpha_opt, nz_ws);
        k_sv = 0ULL;
        while (k_sv < ws_len) { st->ws_idx[k_sv] = st->cand_supp2[k_sv]; k_sv = k_sv + 1ULL; }
        if (pruned_mid && iv_is_finite(st->ev_D_lo)) {
          if (st->ev_D_lo < st->min_leaf_D_lo) { st->min_leaf_D_lo = st->ev_D_lo; }
          if (st->ev_D_lo < st->min_prune_D_lo) { st->min_prune_D_lo = st->ev_D_lo; }
          st->ev_pruned = 1ULL;
          st->ev_ws_len = nz_ws;
          return;
        }
        if (iv_is_finite(st->cert.D_lo)) {
          if (!have_mid_th || st->cert.D_lo > mid_best_d_lo) {
            mid_best_d_lo = st->cert.D_lo;
            mid_best_mu = st->cert_mu;
            u64 ti = 0ULL;
            while (ti < n) { st->mc_thetas[ti] = st->theta_buf[ti]; ti = ti + 1ULL; }
            have_mid_th = true;
          }
          u64 old_k1 = k1;
          f64 gap_mid = f64_sub_hi(cutoff, st->cert.D_lo);
          if (iv_is_finite(gap_mid) && gap_mid >= 0.0) {
            u64 n_mf = l0c_screen_node(st, assign, gap_mid, st->cert_mu);
            if (n_mf > 0ULL) {
              k1 = 0ULL; n_undec = 0ULL;
              g = 0ULL;
              while (g < 64ULL) { st->mp_cnt[g] = 0u; g = g + 1ULL; }
              si = 0ULL;
              while (si < ps) {
                u64 j = (u64)st->surv[si];
                u8 ast = assign[j];
                if (ast == L0_CARD_FAST_FIXED1) { k1 = k1 + 1ULL; }
                else if (ast == L0_CARD_FAST_UNDEC) { n_undec = n_undec + 1ULL; }
                else if (ast >= L0_CARD_FAST_MP_BASE) {
                  n_undec = n_undec + 1ULL;
                  u64 mg = (u64)(ast - L0_CARD_FAST_MP_BASE);
                  if (mg < 64ULL) { st->mp_cnt[mg] = st->mp_cnt[mg] + 1u; }
                }
                si = si + 1ULL;
              }
              st->ev_k1_out = k1;
              mp_active = 0ULL; mp_empty_infeas = false;
              if (st->cur_must_mask != 0ULL) {
                g = 0ULL;
                while (g < 64ULL) {
                  if (((st->cur_must_mask >> g) & 1ULL) != 0ULL) {
                    mp_active = mp_active + 1ULL;
                    if (st->mp_cnt[g] == 0u) { mp_empty_infeas = true; }
                  }
                  g = g + 1ULL;
                }
              }
              if (mp_empty_infeas || k1 + mp_active > k_cap ||
                  (exact_k && (k1 + n_undec < k_cap))) {
                st->ev_D_lo = iv_pinf();
                st->ev_D_fast = iv_pinf();
                st->ev_pruned = 1ULL;
                return;
              }
              r_rem = (k_cap > k1) ? (k_cap - k1) : 0ULL;
              if ((r_rem == 0ULL || n_undec == 0ULL) && mp_active == 0ULL) {
                l0c_close_fixed_leaf(st, assign);
                return;
              }
              if (k1 > old_k1 && mp_active == 0ULL && r_rem > 0ULL && st->cert_mu > 0.0) {
                mu_in = st->cert_mu;
                l0c_update_persp_params(st, mu_in);
              }
              u64 keep_w = 0ULL;
              wk = 0ULL;
              while (wk < ws_len) {
                u32 cj = st->ws_idx[wk];
                if (assign[cj] == L0_CARD_FAST_FIXED0) {
                  st->beta_cand[cj] = 0.0;
                  st->in_ws[cj] = 0u;
                } else {
                  st->ws_idx[keep_w] = cj;
                  keep_w = keep_w + 1ULL;
                }
                wk = wk + 1ULL;
              }
              ws_len = keep_w;
              si = 0ULL;
              while (si < ps) {
                u32 cj = st->surv[si];
                if (assign[cj] == L0_CARD_FAST_FIXED1 && st->in_ws[cj] == 0u &&
                    ws_len < L0_CARD_FAST_MAX_WS) {
                  st->in_ws[cj] = 1u;
                  st->ws_idx[ws_len] = cj;
                  ws_len = ws_len + 1ULL;
                }
                si = si + 1ULL;
              }
              need_full_xtr = true;
              continue;
            }
          }
        }
      }
    }
    /* Save residual snapshot for Celer dual extrapolation on final certification */
    if (outer == 0ULL && max_outer >= 2ULL && st->res_mode != 0ULL) {
      u64 i = 0ULL;
      while (i < n) { st->r_prev[i] = st->r_buf[i]; i = i + 1ULL; }
      st->r_prev_valid = 1ULL;
    }
    u64 vn = 0ULL;
    si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      u8 ast = assign[j];
      if ((ast == L0_CARD_FAST_UNDEC || ast >= L0_CARD_FAST_MP_BASE) && st->in_ws[j] == 0u) {
        f64 s = st->xtr[j];
        f64 v = 0.0;
        if (s > st->slope_pos[j] && prob->hi[j] > 0.0) { v = s - st->slope_pos[j]; }
        else if (-s > st->slope_neg[j] && prob->lo[j] < 0.0) { v = -s - st->slope_neg[j]; }
        if (v > 1e-9) { l0c_topk_push(st, &vn, 8ULL, (u32)j, v); }
      }
      si = si + 1ULL;
    }
    if (outer >= 1ULL && ws_len + vn > L0_CARD_FAST_MAX_WS) {
      u64 keep = 0ULL;
      u64 k = 0ULL;
      while (k < ws_len) {
        u64 ck = (u64)st->ws_idx[k];
        if (assign[ck] == L0_CARD_FAST_FIXED1 || st->beta_cand[ck] != 0.0) {
          st->ws_idx[keep] = (u32)ck; keep = keep + 1ULL;
        } else { st->in_ws[ck] = 0u; }
        k = k + 1ULL;
      }
      ws_len = keep;
    }
    if (vn == 0ULL) { break; }
    u64 t = 0ULL;
    while (t < vn && ws_len < L0_CARD_FAST_MAX_WS) {
      u32 cj = st->sb_cands[t];
      st->in_ws[cj] = 1u;
      st->ws_idx[ws_len] = cj;
      ws_len = ws_len + 1ULL;
      t = t + 1ULL;
    }
    outer = outer + 1ULL;
  }
  if (need_full_xtr) {
    f64 ytr_f = 0.0; f64 r2_f = 0.0;
    l0c_compute_xtr(st, assign, ws_len, &ytr_f, &r2_f);
    f64 mu_opt = mu_in; f64 alpha_opt = 1.0;
    f64 d_fast = l0c_eval_fast_dual(st, assign, r_rem, ytr_f, r2_f, &mu_opt, &alpha_opt);
    if (d_fast > st->ev_D_fast) {
      st->ev_D_fast = d_fast;
      st->ev_mu_used = mu_opt;
      st->ev_alpha = alpha_opt;
    }
  }
  f64 z_sum = 0.0;
  u64 k = 0ULL;
  while (k < ws_len) {
    u64 ck = (u64)st->ws_idx[k];
    f64 bk = st->beta_cand[ck];
    if ((assign[ck] == L0_CARD_FAST_UNDEC || assign[ck] >= L0_CARD_FAST_MP_BASE) && bk != 0.0) {
      f64 tj = (bk >= 0.0) ? st->tau_pos[ck] : st->tau_neg[ck];
      f64 zj = (iv_is_finite(tj) && tj > 0.0) ? (iv_abs(bk) / tj) : 1.0;
      if (zj > 1.0) { zj = 1.0; }
      z_sum = z_sum + zj;
    }
    k = k + 1ULL;
  }
  st->ev_z_sum = z_sum;
  st->ev_ws_len = ws_len;
  u64 act_n = 0ULL;
  k = 0ULL;
  while (k < ws_len) {
    u64 ck = (u64)st->ws_idx[k];
    if (st->beta_cand[ck] != 0.0) {
      st->cand_supp2[act_n] = (u32)ck;
      st->cand_vals2[act_n] = st->beta_cand[ck];
      act_n = act_n + 1ULL;
    }
    k = k + 1ULL;
  }
  if (act_n > 0ULL) {
    if (act_n > k_cap) {
      u64 keep_n = 0ULL;
      u64 t = 0ULL;
      while (t < act_n) {
        u32 cj = st->cand_supp2[t];
        if (assign[cj] == L0_CARD_FAST_FIXED1) {
          st->cand_supp[keep_n] = cj; keep_n = keep_n + 1ULL;
        }
        t = t + 1ULL;
      }
      while (keep_n < k_cap) {
        u64 best_t = act_n; f64 best_v = -1.0;
        t = 0ULL;
        while (t < act_n) {
          u32 cj = st->cand_supp2[t];
          if (assign[cj] != L0_CARD_FAST_FIXED1 && st->cand_vals2[t] != 0.0 &&
              !l0c_comp_conflict(st, st->cand_supp, keep_n, cj)) {
            f64 sc = iv_abs(st->cand_vals2[t]) *
                     c0_f64_sqrt(st->col_norm2[cj] + prob->rho[cj]);
            if (sc > best_v) { best_v = sc; best_t = t; }
          }
          t = t + 1ULL;
        }
        if (best_t >= act_n) { break; }
        st->cand_supp[keep_n] = st->cand_supp2[best_t];
        st->cand_vals2[best_t] = 0.0;
        keep_n = keep_n + 1ULL;
      }
      (void)l0c_eval_and_offer_supp(st, st->cand_supp, keep_n);
    } else {
      (void)l0c_eval_and_offer_supp(st, st->cand_supp2, act_n);
    }
  }
  if (allow_screen) {
    u64 nz_ws = l0c_compact_ws_nz(st, ws_len);
    st->ev_ws_len = nz_ws;
    if (l0c_certify_node_dual(st, assign, r_rem, st->ev_mu_used, st->ev_alpha, nz_ws) &&
        iv_is_finite(st->ev_D_lo)) {
      if (have_mid_th && (!iv_is_finite(st->cert.D_lo) || mid_best_d_lo > st->cert.D_lo)) {
        u64 ti = 0ULL;
        while (ti < n) { st->theta_buf[ti] = st->mc_thetas[ti]; ti = ti + 1ULL; }
        st->cert.D_lo = mid_best_d_lo;
        st->cert_mu = mid_best_mu;
        st->dot_cache_valid = 0ULL;
      }
      if (st->ev_D_lo < st->min_leaf_D_lo) { st->min_leaf_D_lo = st->ev_D_lo; }
      if (st->ev_D_lo < st->min_prune_D_lo) { st->min_prune_D_lo = st->ev_D_lo; }
      st->ev_pruned = 1ULL;
      return;
    }
    if (have_mid_th && (!iv_is_finite(st->cert.D_lo) || mid_best_d_lo > st->cert.D_lo)) {
      u64 ti = 0ULL;
      while (ti < n) { st->theta_buf[ti] = st->mc_thetas[ti]; ti = ti + 1ULL; }
      st->cert.D_lo = mid_best_d_lo;
      st->cert_mu = mid_best_mu;
      st->ev_D_lo = mid_best_d_lo;
      st->dot_cache_valid = 0ULL;
    }
    ws_len = nz_ws;
  }
  /* Choose branch variable: prioritize active MUST_PICK group if present */
  u64 bvar = p;
  f64 best_sc = -1.0;
  if (mp_active > 0ULL) {
    si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      if (assign[j] >= L0_CARD_FAST_MP_BASE) {
        f64 sc = iv_abs(st->beta_cand[j]) * c0_f64_sqrt(st->col_norm2[j] + prob->rho[j]) +
                 1e-6 * l0c_fast_psi(prob, j, st->xtr[j]);
        if (bvar >= p || sc > best_sc) { best_sc = sc; bvar = j; }
      }
      si = si + 1ULL;
    }
    st->ev_bvar = bvar;
    return;
  }
  u64 sb_n = 0ULL;
  k = 0ULL;
  while (k < ws_len) {
    u64 ck = (u64)st->ws_idx[k];
    if (assign[ck] == L0_CARD_FAST_UNDEC && st->beta_cand[ck] != 0.0) {
      f64 ab = iv_abs(st->beta_cand[ck]);
      f64 tj = (st->beta_cand[ck] >= 0.0) ? st->tau_pos[ck] : st->tau_neg[ck];
      f64 zj = (iv_is_finite(tj) && tj > 0.0) ? (ab / tj) : 1.0;
      if (zj > 1.0) { zj = 1.0; }
      f64 sc = ab * (1.0 + 2.0 * zj * (1.0 - zj));
      l0c_topk_push(st, &sb_n, 4ULL, (u32)ck, sc);
      if (sc > best_sc) { best_sc = sc; bvar = ck; }
    }
    k = k + 1ULL;
  }
  /* Reliability / Pseudocost branching for p <= 256 (avoids 4x ws_persp at depth > 3!) */
  if (allow_screen && (st->flags & L0_CARD_FAST_FLAG_STRONG) != 0ULL && p <= 256ULL &&
      st->pool_len == st->pool_m && r_rem > 0ULL && sb_n >= 2ULL) {
    bool use_pc = (st->ev_depth > 3ULL);
    if (use_pc) {
      u64 ci = 0ULL;
      while (ci < sb_n) {
        u32 cv = st->sb_cands[ci];
        if (st->pc_cnt0[cv] < 2u || st->pc_cnt1[cv] < 2u) { use_pc = false; break; }
        ci = ci + 1ULL;
      }
    }
    if (use_pc) {
      f64 best_pc = -1.0;
      u64 ci = 0ULL;
      while (ci < sb_n) {
        u32 cv = st->sb_cands[ci];
        f64 p0 = st->pc_sum0[cv] / (f64)st->pc_cnt0[cv];
        f64 p1 = st->pc_sum1[cv] / (f64)st->pc_cnt1[cv];
        if (p0 < 1e-9) { p0 = 1e-9; }
        if (p1 < 1e-9) { p1 = 1e-9; }
        f64 prod = p0 * p1;
        if (prod > best_pc) { best_pc = prod; bvar = (u64)cv; }
        ci = ci + 1ULL;
      }
    } else {
      k = 0ULL;
      while (k < sb_n) { st->cand_supp[k] = st->sb_cands[k]; k = k + 1ULL; }
      k = 0ULL;
      while (k < ws_len) { st->beam_obj[k] = st->beta_cand[st->ws_idx[k]]; k = k + 1ULL; }
      si = 0ULL;
      while (si < ps) { st->vis_flag[st->surv[si]] = assign[st->surv[si]]; si = si + 1ULL; }
      f64 best_lift = iv_ninf();
      u64 ci = 0ULL;
      while (ci < sb_n) {
        u32 cv = st->cand_supp[ci];
        st->vis_flag[cv] = L0_CARD_FAST_FIXED0;
        k = 0ULL;
        while (k < ws_len) { st->beta_cand[st->ws_idx[k]] = st->beam_obj[k]; k = k + 1ULL; }
        st->beta_cand[cv] = 0.0;
        l0c_solve_ws_persp(st, st->vis_flag, ws_len, st->ev_mu_used);
        f64 ytr_s = 0.0; f64 r2_s = 0.0;
        l0c_compute_xtr(st, st->vis_flag, ws_len, &ytr_s, &r2_s);
        f64 mu_s = st->ev_mu_used; f64 al_s = 1.0;
        f64 df_s = l0c_eval_fast_dual(st, st->vis_flag, r_rem, ytr_s, r2_s, &mu_s, &al_s);
        if (df_s > best_lift) { best_lift = df_s; bvar = (u64)cv; }
        st->vis_flag[cv] = L0_CARD_FAST_UNDEC;
        ci = ci + 1ULL;
      }
      k = 0ULL;
      while (k < ws_len) { st->beta_cand[st->ws_idx[k]] = st->beam_obj[k]; k = k + 1ULL; }
    }
  }
  if (bvar >= p) {
    si = 0ULL;
    while (si < ps) {
      u64 j = (u64)st->surv[si];
      if (assign[j] == L0_CARD_FAST_UNDEC) {
        f64 sc = l0c_fast_psi(prob, j, st->xtr[j]) + 1e-18 * iv_abs(st->xtr[j]);
        if (bvar >= p || sc > best_sc) { best_sc = sc; bvar = j; }
      }
      si = si + 1ULL;
    }
  }
  st->ev_bvar = bvar;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_HEUR_H */
