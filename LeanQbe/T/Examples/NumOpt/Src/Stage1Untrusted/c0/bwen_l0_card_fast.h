#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_H

#include "bwen_l0_card_fast_accel.h"

BWEN_FN bool l0c_comp_conflict(const L0CardState *st, const u32 *supp, u64 m, u32 col) {
 if ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) == 0ULL || st->comp_id == NULL) { return false; }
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
 bool comp_dist = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) && (st->comp_id != NULL);
 u64 nnz = 0ULL;
 u64 i = 0ULL;
 while (i < len_in) {
  if (vals_in[i] != 0.0) {
   if (nnz >= k_cap) { return false; }
   st->pool_supp_tmp[nnz] = supp_in[i];
   st->pool_vals_tmp[nnz] = vals_in[i];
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
   if (same) {
    repl_m = m;
    break;
   }
   if (comp_dist && l0c_comp_same_set(st, st->pool_supp_tmp, st->pool_supp + m * k_cap, nnz)) {
    repl_m = m;
    break;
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
 bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) && (st->comp_id != NULL);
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
   if (!match && comp_d) {
    match = l0c_comp_same_set(st, st->cand_supp, psupp, nnz);
   }
   if (match) {
    f64 tol_m = l0c_tol_eff(st, st->pool_P_hi[m]);
    f64 gap_m = f64_sub_hi(st->pool_P_hi[m], st->ev_D_lo);
    if (iv_is_finite(gap_m) && gap_m <= tol_m) { return true; }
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

BWEN_FN void l0c_eval_node(L0CardState *st, const u8 *assign, u64 k1,
              f64 mu_in, u64 max_outer, bool allow_screen) {
 const BwenProb *prob = st->prob;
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
 u64 ps = st->p_surv;
 u64 n_undec = 0ULL;
 u64 si = 0ULL;
 while (si < ps) {
  if (assign[st->surv[si]] == L0_CARD_FAST_UNDEC) { n_undec = n_undec + 1ULL; }
  si = si + 1ULL;
 }
 if (k1 > k_cap || (exact_k && (k1 + n_undec < k_cap))) {
  st->ev_D_lo = iv_pinf();
  st->ev_D_fast = iv_pinf();
  st->ev_pruned = 1ULL;
  return;
 }
 if (r_rem == 0ULL || n_undec == 0ULL) {
  u64 m1 = 0ULL;
  si = 0ULL;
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
  f64 ytr = 0.0;
  f64 r2 = 0.0;
  l0c_compute_xtr(st, assign, m1, &ytr, &r2);
  f64 mu_tmp = 0.0;
  f64 alpha_tmp = 1.0;
  si = 0ULL;
  while (si < ps) {
   u64 j = (u64)st->surv[si];
   st->vis_flag[j] = (assign[j] == L0_CARD_FAST_FIXED1) ? L0_CARD_FAST_FIXED1 : L0_CARD_FAST_FIXED0;
   si = si + 1ULL;
  }
  f64 d_fast = l0c_eval_fast_dual(st, st->vis_flag, 0ULL, ytr, r2, &mu_tmp, &alpha_tmp);
  st->ev_D_fast = (d_fast > leaf_obj) ? leaf_obj : d_fast;
  u64 nz_m1 = l0c_compact_ws_nz(st, m1);
  bool cert_ok = l0c_certify_node_dual(st, st->vis_flag, 0ULL, 0.0, alpha_tmp, nz_m1);
  if (exact_k && m1 == k_cap && nz_m1 < m1) {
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
      if (prob->hi[j] > 0.0) {
       bj = (eps > prob->hi[j]) ? prob->hi[j] : eps;
       st->beta_cand[j] = bj;
      } else if (prob->lo[j] < 0.0) {
       bj = (-eps < prob->lo[j]) ? prob->lo[j] : -eps;
       st->beta_cand[j] = bj;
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
  st->ev_pruned = 1ULL;
  return;
 }
 if (!exact_k && k1 > 0ULL && st->pool_m > 1ULL) {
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
   if (assign[j] == L0_CARD_FAST_UNDEC && st->in_ws[j] == 0u) {
    f64 sc = l0c_fast_psi(prob, j, st->xty[j]) - (st->lam0[j] + mu_in);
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
 u64 outer = 0ULL;
 while (outer < max_outer) {
  l0c_solve_ws_persp(st, assign, ws_len, mu_in);
  f64 ytr = 0.0;
  f64 r2 = 0.0;
  l0c_compute_xtr(st, assign, ws_len, &ytr, &r2);
  f64 mu_opt = mu_in;
  f64 alpha_opt = 1.0;
  f64 d_fast = l0c_eval_fast_dual(st, assign, r_rem, ytr, r2, &mu_opt, &alpha_opt);
  if (d_fast > st->ev_D_fast) {
   st->ev_D_fast = d_fast;
   st->ev_mu_used = mu_opt;
   st->ev_alpha = alpha_opt;
  }
  if (st->pool_len == st->pool_m &&
    d_fast >= cutoff - tol_eff - 1e-10 * (1.0 + iv_abs(cutoff))) {
   u64 k_sv = 0ULL;
   while (k_sv < ws_len) { st->cand_supp2[k_sv] = st->ws_idx[k_sv]; k_sv = k_sv + 1ULL; }
   u64 nz_ws = l0c_compact_ws_nz(st, ws_len);
   if (l0c_certify_node_dual(st, assign, r_rem, mu_opt, alpha_opt, nz_ws) &&
     iv_is_finite(st->ev_D_lo)) {
    if (st->ev_D_lo < st->min_leaf_D_lo) {
     st->min_leaf_D_lo = st->ev_D_lo;
    }
    if (st->ev_D_lo < st->min_prune_D_lo) {
     st->min_prune_D_lo = st->ev_D_lo;
    }
    st->ev_pruned = 1ULL;
    st->ev_ws_len = nz_ws;
    return;
   }
   k_sv = 0ULL;
   while (k_sv < ws_len) { st->ws_idx[k_sv] = st->cand_supp2[k_sv]; k_sv = k_sv + 1ULL; }
  }
  u64 vn = 0ULL;
  si = 0ULL;
  while (si < ps) {
   u64 j = (u64)st->surv[si];
   if (assign[j] == L0_CARD_FAST_UNDEC && st->in_ws[j] == 0u) {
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
 f64 z_sum = 0.0;
 u64 k = 0ULL;
 while (k < ws_len) {
  u64 ck = (u64)st->ws_idx[k];
  f64 bk = st->beta_cand[ck];
  if (assign[ck] == L0_CARD_FAST_UNDEC && bk != 0.0) {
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
    u64 best_t = act_n;
    f64 best_v = -1.0;
    t = 0ULL;
    while (t < act_n) {
     u32 cj = st->cand_supp2[t];
     if (assign[cj] == L0_CARD_FAST_UNDEC) {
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
   if (st->ev_D_lo < st->min_leaf_D_lo) {
    st->min_leaf_D_lo = st->ev_D_lo;
   }
   if (st->ev_D_lo < st->min_prune_D_lo) {
    st->min_prune_D_lo = st->ev_D_lo;
   }
   st->ev_pruned = 1ULL;
   return;
  }
  ws_len = nz_ws;
 }
 u64 bvar = p;
 f64 best_sc = -1.0;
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
 if (allow_screen && (st->flags & L0_CARD_FAST_FLAG_STRONG) != 0ULL && p <= 256ULL &&
   st->pool_len == st->pool_m && r_rem > 0ULL && sb_n >= 2ULL) {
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

BWEN_FN u64 l0c_screen_node(L0CardState *st, u8 *assign, f64 gap_hi, f64 mu) {
 if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0) || !iv_is_finite(mu) || !(mu >= 0.0)) {
  return 0ULL;
 }
 const BwenProb *prob = st->prob;
 const f64 *lam0 = st->lam0;
 BwenCertOut *out = &st->cert;
 u64 n = prob->n;
 f64 *theta = st->theta_buf;
 if (!l0c_iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) { return 0ULL; }
 f64 coeff_tau_hi = f64_mul_hi(st->n_coeff_hi, f64_sqrt_hi(out->tmp_hi));
 bool fast_cs = iv_is_finite(coeff_tau_hi) && iv_is_finite(st->eta_n);
 bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) && (st->comp_id != NULL);
 u64 fixed = 0ULL;
 u64 ps = st->p_surv;
 u64 si = 0ULL;
 while (si < ps) {
  u64 j = (u64)st->surv[si];
  if (assign[j] == L0_CARD_FAST_UNDEC) {
   if (st->fix_len >= st->fix_cap) { break; }
   const f64 *xj = prob->X + j * n;
   f64 cj_hi = iv_pinf();
   f64 cj_lo = 0.0;
   bool did_cs = false;
   if (fast_cs) {
    f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_iv_hi[j], coeff_tau_hi), st->eta_n);
    if (iv_is_finite(err_hi) &&
      l0c_iv_dot_norm_f64(xj, theta, n, err_hi, &out->tmp_lo, &out->tmp_hi)) {
     cj_hi = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
     cj_lo = l0c_coord_conj_lo_p(prob, j, out->tmp_lo, out->tmp_hi);
     did_cs = true;
    }
   }
   if (!did_cs && l0c_iv_dot_f64(xj, theta, n, &out->tmp_lo, &out->tmp_hi)) {
    cj_hi = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
    cj_lo = l0c_coord_conj_lo_p(prob, j, out->tmp_lo, out->tmp_hi);
   }
   f64 thr_lo = f64_add_lo(lam0[j], mu);
   if (iv_is_finite(cj_hi)) {
    f64 sum_hi = f64_add_hi(cj_hi, gap_hi);
    if (iv_is_finite(sum_hi) && sum_hi < thr_lo) {
     if (st->fix_len >= st->fix_cap) { break; }
     assign[j] = L0_CARD_FAST_FIXED0;
     st->fix_ops[st->fix_len].var = (u32)j;
     st->fix_ops[st->fix_len].val = (u32)L0_CARD_FAST_FIXED0;
     st->fix_len = st->fix_len + 1ULL;
     fixed = fixed + 1ULL;
    }
   }
   if (!comp_d && assign[j] == L0_CARD_FAST_UNDEC && cj_lo > 0.0) {
    f64 exc_lo = f64_sub_lo(cj_lo, f64_add_hi(lam0[j], mu));
    if (iv_is_finite(exc_lo) && exc_lo > gap_hi) {
     if (st->fix_len >= st->fix_cap) { break; }
     assign[j] = L0_CARD_FAST_FIXED1;
     st->fix_ops[st->fix_len].var = (u32)j;
     st->fix_ops[st->fix_len].val = (u32)L0_CARD_FAST_FIXED1;
     st->fix_len = st->fix_len + 1ULL;
     fixed = fixed + 1ULL;
    }
   }
  }
  si = si + 1ULL;
 }
 return fixed;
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
 st->p_surv = p;
 if (st->full_gram == 0ULL && st->surv_compacted != 0ULL) {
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
 /* Cascade warm-start from q - 1 if provided */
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
  u64 best_add = p;
  f64 best_sc = -1.0;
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
   u32 bc = 0u;
   f64 bsc = -1.0;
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
 f64 lo_mu = 0.0;
 f64 hi_mu = iv_pinf();
 f64 cur_mu = mu_est;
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
   u32 best_c = 0u;
   f64 best_sc = -1.0;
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
   u64 nfix = l0c_screen_node(st, st->root_assign, gap_hi, st->ev_mu_used);
   st->fix_len = save_fix;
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
     if (st->full_gram == 0ULL) {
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
  f64 tlb = st->heap_lb[par];
  u32 tnd = st->heap_nid[par];
  st->heap_lb[par] = st->heap_lb[idx];
  st->heap_nid[par] = st->heap_nid[idx];
  st->heap_lb[idx] = tlb;
  st->heap_nid[idx] = tnd;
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
   u64 l = (idx << 1) + 1ULL;
   u64 r = l + 1ULL;
   u64 sm = idx;
   if (l < n && st->heap_lb[l] < st->heap_lb[sm]) { sm = l; }
   if (r < n && st->heap_lb[r] < st->heap_lb[sm]) { sm = r; }
   if (sm == idx) { break; }
   f64 tlb = st->heap_lb[idx];
   u32 tnd = st->heap_nid[idx];
   st->heap_lb[idx] = st->heap_lb[sm];
   st->heap_nid[idx] = st->heap_nid[sm];
   st->heap_lb[sm] = tlb;
   st->heap_nid[sm] = tnd;
   idx = sm;
  }
 }
 return ret;
}

BWEN_FN void l0c_reconstruct_assign(L0CardState *st, u32 nid, u64 *k1_out) {
 u64 p = st->prob->p;
 u64 ps = st->p_surv;
 u64 si = 0ULL;
 while (si < ps) {
  u64 j = (u64)st->surv[si];
  st->cur_assign[j] = st->root_assign[j];
  si = si + 1ULL;
 }
 u32 cur = nid;
 while (cur != 0xFFFFFFFFu) {
  const L0CardTreeNode *tn = &st->tree_nodes[cur];
  if (tn->bvar < (u32)p) { st->cur_assign[tn->bvar] = tn->bval; }
  u64 fi = 0ULL;
  while (fi < (u64)tn->fix_len) {
   const L0CardFixOp *op = &st->fix_ops[(u64)tn->fix_off + fi];
   st->cur_assign[op->var] = (u8)op->val;
   fi = fi + 1ULL;
  }
  cur = tn->parent;
 }
 u64 k1 = 0ULL;
 si = 0ULL;
 while (si < ps) {
  if (st->cur_assign[st->surv[si]] == L0_CARD_FAST_FIXED1) { k1 = k1 + 1ULL; }
  si = si + 1ULL;
 }
 *k1_out = k1;
}

BWEN_FN bool l0c_bnb_solve(L0CardState *st) {
 u64 p = st->prob->p; u64 k_cap = st->k_cap;
 u64 hit_limit = 0ULL;
 st->nodes_explored = 1ULL; st->timed_out = 0ULL; st->cert.certified = 0ULL;
 st->tree_len = 0ULL; st->heap_len = 0ULL; st->fix_len = 0ULL; st->max_gap_hi = iv_pinf();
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
 rn->mu_hint = root_mu; rn->parent = 0xFFFFFFFFu; rn->bvar = 0xFFFFFFFFu;
 rn->next_bvar = (u32)st->ev_bvar; rn->fix_off = 0u; rn->fix_len = 0u;
 rn->bval = 0u; rn->k1 = 0u; st->tree_len = 1ULL;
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
  f64 par_mu = st->tree_nodes[nid].mu_hint;
  f64 par_lb = st->tree_nodes[nid].D_lo;
  u64 bvar = (u64)st->tree_nodes[nid].next_bvar;
  if (bvar >= p || st->cur_assign[bvar] != L0_CARD_FAST_UNDEC) {
   bvar = p; u64 si = 0ULL;
   while (si < ps) {
    u64 j = (u64)st->surv[si];
    if (st->cur_assign[j] == L0_CARD_FAST_UNDEC) { bvar = j; break; }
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
  u64 side = 0ULL;
  while (side < 2ULL) {
   u8 bval = (side == 0ULL) ? L0_CARD_FAST_FIXED1 : L0_CARD_FAST_FIXED0;
   u64 ck1 = k1 + ((bval == L0_CARD_FAST_FIXED1) ? 1ULL : 0ULL);
   if (ck1 <= k_cap) {
    u64 pre_fix_start = st->fix_len;
    u64 pre_fix_cnt = 0ULL;
    bool fix_ok = true;
    st->cur_assign[bvar] = bval;
    if (bval == L0_CARD_FAST_FIXED1 && (st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL &&
      st->comp_id != NULL) {
     u32 bcomp = st->comp_id[bvar];
     u64 si = 0ULL;
     while (si < ps) {
      u64 j = (u64)st->surv[si];
      if (j != bvar && st->cur_assign[j] == L0_CARD_FAST_UNDEC && st->comp_id[j] == bcomp) {
       if (st->fix_len >= st->fix_cap) { fix_ok = false; break; }
       st->cur_assign[j] = L0_CARD_FAST_FIXED0;
       st->fix_ops[st->fix_len].var = (u32)j;
       st->fix_ops[st->fix_len].val = (u32)L0_CARD_FAST_FIXED0;
       st->fix_len = st->fix_len + 1ULL;
       pre_fix_cnt = pre_fix_cnt + 1ULL;
      }
      si = si + 1ULL;
     }
    }
    if (!fix_ok) {
     u64 pfi = 0ULL;
     while (pfi < pre_fix_cnt) {
      st->cur_assign[st->fix_ops[pre_fix_start + pfi].var] = L0_CARD_FAST_UNDEC;
      pfi = pfi + 1ULL;
     }
     st->fix_len = pre_fix_start;
     st->cur_assign[bvar] = L0_CARD_FAST_UNDEC;
     hit_limit = 1ULL; st->timed_out = 1ULL;
     break;
    }
    st->nodes_explored = st->nodes_explored + 1ULL;
    u64 si = 0ULL;
    while (si < ps) { st->beta_cand[st->surv[si]] = 0.0; si = si + 1ULL; }
    l0c_eval_node(st, st->cur_assign, ck1, par_mu, 5ULL, true);
    f64 screen_d_lo = st->cert.D_lo;
    f64 screen_mu = st->ev_mu_used;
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
     screen_mu = st->ev_mu_used;
     if (st->timed_out == 0ULL && st->ev_pruned == 0ULL) {
      if (iv_is_finite(prev_d_lo) &&
        (!iv_is_finite(st->ev_D_lo) || prev_d_lo > st->ev_D_lo)) {
       st->ev_D_lo = prev_d_lo;
       st->ev_bvar = prev_bv;
       st->ev_mu_used = prev_mu;
      } else { c_mu = mu2; }
     }
    }
    if (st->timed_out != 0ULL) {
     hit_limit = 1ULL;
    } else if (st->ev_pruned == 0ULL) {
     f64 clb = iv_is_finite(st->ev_D_lo) ? st->ev_D_lo : iv_ninf();
     if (iv_is_finite(par_lb) && par_lb > clb) { clb = par_lb; }
     u64 fix_cnt = 0ULL;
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
       else if (st->cur_assign[j] == L0_CARD_FAST_UNDEC) { n_und = n_und + 1ULL; }
       si = si + 1ULL;
      }
      bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
      if (eff_ck1 > k_cap || (exact_k && (eff_ck1 + n_und < k_cap))) {
       if (st->cutoff_P_hi < st->min_leaf_D_lo) { st->min_leaf_D_lo = st->cutoff_P_hi; }
       child_done = true;
      } else if (eff_ck1 == k_cap || n_und == 0ULL) {
       l0c_eval_node(st, st->cur_assign, eff_ck1, c_mu, 1ULL, false);
       if (st->ev_pruned == 0ULL || st->timed_out != 0ULL) {
        hit_limit = 1ULL; st->timed_out = 1ULL;
       }
       child_done = true;
      }
     }
     bool pushed = false;
     if (!child_done && hit_limit == 0ULL && st->timed_out == 0ULL) {
      if (st->tree_len < st->tree_cap && l0c_heap_push(st, clb, (u32)st->tree_len)) {
       u32 cid = (u32)st->tree_len;
       L0CardTreeNode *cn = &st->tree_nodes[cid];
       cn->D_lo = clb; cn->mu_hint = st->ev_mu_used; cn->parent = nid;
       cn->bvar = (u32)bvar; cn->next_bvar = (u32)st->ev_bvar;
       cn->fix_off = (u32)pre_fix_start; cn->fix_len = (u16)tot_fix;
       cn->bval = bval; cn->k1 = (u8)eff_ck1;
       st->tree_len = st->tree_len + 1ULL;
       pushed = true;
      } else { hit_limit = 1ULL; st->timed_out = 1ULL; }
     }
     u64 fi = 0ULL;
     while (fi < fix_cnt && pre_fix_start + pre_fix_cnt + fi < st->fix_cap) {
      st->cur_assign[st->fix_ops[pre_fix_start + pre_fix_cnt + fi].var] = L0_CARD_FAST_UNDEC;
      fi = fi + 1ULL;
     }
     if (!pushed) { st->fix_len = pre_fix_start; }
    } else {
     st->fix_len = pre_fix_start;
    }
    u64 pfi = 0ULL;
    while (pfi < pre_fix_cnt && pre_fix_start + pfi < st->fix_cap) {
     st->cur_assign[st->fix_ops[pre_fix_start + pfi].var] = L0_CARD_FAST_UNDEC;
     pfi = pfi + 1ULL;
    }
    st->cur_assign[bvar] = L0_CARD_FAST_UNDEC;
    if (hit_limit != 0ULL || st->timed_out != 0ULL) { hit_limit = 1ULL; break; }
   }
   side = side + 1ULL;
  }
  if (hit_limit != 0ULL || st->timed_out != 0ULL) { hit_limit = 1ULL; break; }
 }
 if (hit_limit == 0ULL && st->timed_out == 0ULL && st->heap_len == 0ULL &&
   st->pool_len > 0ULL && iv_is_finite(st->best_P_hi) &&
   iv_is_finite(st->min_leaf_D_lo) && st->min_leaf_D_lo <= st->best_P_hi &&
   st->min_leaf_D_lo <= st->cutoff_P_hi) {
  bool prune_ok = true;
  if (st->pool_len == st->pool_m && iv_is_finite(st->min_prune_D_lo)) {
   f64 tol_c = l0c_tol_eff(st, st->cutoff_P_hi);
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
 L0CardState *st = (L0CardState *)(work + off); off = off + bwen_align8((u64)sizeof(L0CardState));
 st->prob = prob; st->beta_best = beta_best; st->pool_P_hi = pool_P_hi;
 st->pool_nnz = pool_nnz; st->pool_supp = pool_supp; st->pool_vals = pool_vals;
 st->k_cap = k_cap; st->pool_m = pool_m; st->p_stride = ps; st->prev_supp_len = 0ULL;
 st->tol = bwen_rd_f64(cfg_buf, 0ULL); st->max_nodes = bwen_rd_u64(cfg_buf, 8ULL);
 if (st->max_nodes == 0ULL) { st->max_nodes = L0_CARD_FAST_DEF_NODES; }
 st->flags = bwen_rd_u64(cfg_buf, 16ULL);
 st->max_time_us = bwen_rd_u64(cfg_buf, 40ULL); st->start_us = l0c_now_us();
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
  st->full_gram = 1ULL; st->cache_cap = p;
  st->G_mat = (f64 *)(work + off); off = off + p * p * 8ULL;
  st->G_err = (f64 *)(work + off); off = off + p * p * 8ULL;
  st->slot_col = NULL; st->slot_stamp = NULL; st->col_to_slot = NULL;
 } else {
  st->full_gram = 0ULL; st->cache_cap = L0_CARD_FAST_CACHE_COLS;
  st->G_mat = (f64 *)(work + off); off = off + L0_CARD_FAST_CACHE_COLS * p * 8ULL;
  st->G_err = NULL;
  st->slot_col = (u32 *)(work + off); off = off + bwen_align8(L0_CARD_FAST_CACHE_COLS * 4ULL);
  st->slot_stamp = (u64 *)(work + off); off = off + L0_CARD_FAST_CACHE_COLS * 8ULL;
  st->col_to_slot = (i32 *)(work + off); off = off + bwen_align8(p * 4ULL);
 }
 st->work_2n = (f64 *)(work + off); off = off + 2ULL * n * 8ULL;
 st->r_buf = (f64 *)(work + off); off = off + n * 8ULL;
 st->theta_buf = (f64 *)(work + off); off = off + n * 8ULL;
 st->beta_cand = (f64 *)(work + off); off = off + p * 8ULL;
 st->beta_tmp = (f64 *)(work + off); off = off + p * 8ULL;
 st->beta_unc = (f64 *)(work + off); off = off + p * 8ULL;
 st->xtr = (f64 *)(work + off); off = off + p * 8ULL;
 st->g_scores = (f64 *)(work + off); off = off + p * 8ULL;
 st->cl_g = (f64 *)(work + off); off = off + p * 8ULL;
 st->surv = (u32 *)(work + off); off = off + p * 8ULL;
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
 st->p_surv = p;
 st->surv_compacted = 0ULL;
 {
  u64 j = 0ULL;
  while (j < p) {
   st->surv[j] = (u32)j;
   st->cl_g[j] = 0.0;
   j = j + 1ULL;
  }
 }
 st->tau_pos = (f64 *)(work + off); off = off + p * 8ULL;
 st->tau_neg = (f64 *)(work + off); off = off + p * 8ULL;
 st->slope_pos = (f64 *)(work + off); off = off + p * 8ULL;
 st->slope_neg = (f64 *)(work + off); off = off + p * 8ULL;
 st->persp_cands = (u32 *)(work + off); off = off + p * 8ULL;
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
 return st;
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
 if (!iv_is_finite(tol) || !(tol >= 0.0) || resv != 0ULL) {
  bwen_wr_u64(work, 32ULL, BWEN_ERR_BAD_PROB); return NULL;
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
 u64 n_cert = 0ULL;
 u64 tot_nodes = 0ULL;
 bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
 st->unc_D_lo = iv_ninf();
 st->unc_nnz = p + 1ULL;
 if (!exact_k) { l0c_solve_unc_root(st); }
 f64 prev_best_P = iv_pinf();
 st->prev_supp_len = 0ULL;
 u64 q = 1ULL;
 while (q <= q_max) {
  st->k_cap = q;
  st->pool_m = 1ULL;
  u64 now = l0c_now_us();
  if (total_budget_us > 0ULL) {
   u64 elapsed = (now >= path_start_us) ? (now - path_start_us) : 0ULL;
   u64 rem = (total_budget_us > elapsed) ? (total_budget_us - elapsed) : 0ULL;
   if (rem < 20000ULL) {
    st->max_time_us = 1ULL; st->start_us = now;
   } else {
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
    st->min_D_lo = iv_ninf();
    st->max_gap_hi = iv_pinf();
    st->cert.err_code = BWEN_ERR_DUAL_NONFIN;
    ok_q = false;
   } else { ok_q = l0c_bnb_solve(st); }
  } else if (!exact_k && st->unc_nnz <= q && iv_is_finite(st->unc_D_lo)) {
   /* Unconstrained convex optimum already has <= q nonzeros => immediate 0-node OPT! */
   st->nodes_explored = 1ULL;
   st->pool_len = 0ULL;
   st->best_P_hi = iv_pinf();
   st->cutoff_P_hi = iv_pinf();
   u64 um = 0ULL;
   u64 j = 0ULL;
   while (j < p) {
    if (st->beta_unc[j] != 0.0) {
     st->cand_supp2[um] = (u32)j;
     st->cand_vals2[um] = st->beta_unc[j];
     um = um + 1ULL;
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
     ok_q = true;
     st->cert.err_code = BWEN_OK;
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
