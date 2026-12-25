#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_OBBT_RINS_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_OBBT_RINS_H

/*
 * bwen_l0_card_fast_obbt_rins.h - Part 5b of 8 for Stage-1 fast exact L0-Card:
 *   Approved #5 Stage-1 RINS + Guided 2-Swap + 3-Swap Incumbent Polish (0 TCB) and
 *   Approved #4 Nonnegative Dual-Sphere / Primal-Sphere OBBT (tag 15, modes 0 & 1).
 *
 * Strict LeanQbe C0 rules: <= 6 args/fn, 0 recursion, 0 malloc, 0 for loops,
 * 0 &local, 0 local arrays, 0 struct copies, braced if/while, <= 100 cols.
 */

#include "bwen_l0_card_fast_kelley.h"

/* ============================================================================
 * #5: Stage-1 RINS + Guided 2-Swap + 3-Swap Incumbent Polish (L1-cached 64x64)
 * ============================================================================ */

BWEN_FN f64 l0c_rins_local_obj(L0CardState *st, const u32 *lsupp, u64 m,
                               const f64 *x_out, bool with_l1) {
  const BwenProb *prob = st->prob;
  const f64 *G = st->G_ws;
  const f64 *b = st->qp_rhs;
  f64 lin = 0.0; f64 quad = 0.0; f64 pen = 0.0;
  u64 i = 0ULL;
  while (i < m) {
    f64 xi = x_out[i];
    if (xi != 0.0) {
      u64 ci = (u64)st->rins_pool[lsupp[i]];
      lin = lin + xi * b[i];
      pen = pen + st->lam0[ci];
      if (with_l1) {
        pen = pen + ((xi > 0.0) ? (prob->lam_pos[ci] * xi) : (prob->lam_neg[ci] * (-xi)));
      }
      f64 gx = 0.0; const f64 *gi = G + i * m; u64 l = 0ULL;
      while (l < m) { gx = gx + gi[l] * x_out[l]; l = l + 1ULL; }
      quad = quad + xi * gx;
    }
    i = i + 1ULL;
  }
  f64 obj = 0.5 * st->y2 - lin + 0.5 * quad + pen;
  return (obj > 0.0) ? obj : 0.0;
}

BWEN_FN f64 l0c_rins_solve_local_qp(L0CardState *st, u64 nc, const u32 *lsupp,
                                    u64 m, f64 *x_out) {
  if (m == 0ULL) { return 0.5 * st->y2; }
  if (m > L0_CARD_FAST_MAX_WS) { return iv_pinf(); }
  const BwenProb *prob = st->prob;
  const f64 *GC = st->rins_G;
  f64 *G = st->G_ws; f64 *b = st->qp_rhs;
  u64 i = 0ULL;
  while (i < m) {
    u64 li = (u64)lsupp[i]; u64 ci = (u64)st->rins_pool[li];
    b[i] = st->xty[ci]; x_out[i] = 0.0;
    const f64 *grow = GC + li * nc; f64 *drow = G + i * m;
    u64 j = 0ULL;
    while (j < m) { drow[j] = grow[lsupp[j]]; j = j + 1ULL; }
    drow[i] = drow[i] + prob->rho[ci];
    i = i + 1ULL;
  }
  if (st->is_pure_nnls != 0ULL) {
    i = 0ULL;
    while (i < m) { st->qp_in[i] = 1u; i = i + 1ULL; }
    u64 max_it = 3ULL * m + 12ULL; u64 it = 0ULL; bool chol_ok = true;
    while (it < max_it) {
      u64 pc = 0ULL; u64 k = 0ULL;
      while (k < m) {
        if (st->qp_in[k] != 0u) { st->qp_act[pc] = (u32)k; pc = pc + 1ULL; }
        k = k + 1ULL;
      }
      if (pc > 0ULL) {
        if (pc == m) {
          if (!l0c_chol_solve(G, b, m, st->qp_sol, st->chol_L)) { chol_ok = false; break; }
        } else {
          f64 *GP = G + m * m;
          if (m * m + pc * pc > L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS) {
            chol_ok = false; break;
          }
          u64 a = 0ULL;
          while (a < pc) {
            u64 ia = (u64)st->qp_act[a]; st->qp_cur[a] = b[ia];
            u64 c = 0ULL;
            while (c < pc) { GP[a * pc + c] = G[ia * m + st->qp_act[c]]; c = c + 1ULL; }
            a = a + 1ULL;
          }
          if (!l0c_chol_solve(GP, st->qp_cur, pc, st->qp_sol, st->chol_L)) {
            chol_ok = false; break;
          }
        }
      }
      bool all_pos = true; k = 0ULL;
      while (k < pc) { if (st->qp_sol[k] <= 0.0) { all_pos = false; break; } k = k + 1ULL; }
      if (all_pos) {
        k = 0ULL; while (k < m) { x_out[k] = 0.0; k = k + 1ULL; }
        k = 0ULL; while (k < pc) { x_out[st->qp_act[k]] = st->qp_sol[k]; k = k + 1ULL; }
        u64 best_add = m; f64 min_g = -1e-11; k = 0ULL;
        while (k < m) {
          if (st->qp_in[k] == 0u) {
            f64 gr = -b[k]; const f64 *gk = G + k * m; u64 l = 0ULL;
            while (l < m) { gr = gr + gk[l] * x_out[l]; l = l + 1ULL; }
            if (gr < min_g) { min_g = gr; best_add = k; }
          }
          k = k + 1ULL;
        }
        if (best_add >= m) { break; }
        st->qp_in[best_add] = 1u;
      } else {
        f64 al = 1e300; u64 drop = m; k = 0ULL;
        while (k < pc) {
          if (st->qp_sol[k] <= 0.0) {
            u64 pk = (u64)st->qp_act[k]; f64 den = x_out[pk] - st->qp_sol[k];
            f64 a = (den > 1e-18) ? (x_out[pk] / den) : 0.0;
            if (a < al) { al = a; drop = pk; }
          }
          k = k + 1ULL;
        }
        if (al < 0.0) { al = 0.0; }
        if (al > 1.0) { al = 1.0; }
        k = 0ULL;
        while (k < pc) {
          u64 pk = (u64)st->qp_act[k];
          f64 nv = x_out[pk] + al * (st->qp_sol[k] - x_out[pk]);
          if (nv <= 1e-15) { nv = 0.0; st->qp_in[pk] = 0u; }
          x_out[pk] = nv; k = k + 1ULL;
        }
        if (drop < m) { x_out[drop] = 0.0; st->qp_in[drop] = 0u; }
      }
      it = it + 1ULL;
    }
    if (chol_ok) {
      bool hi_ok = true; i = 0ULL;
      while (i < m) {
        u64 ci = (u64)st->rins_pool[lsupp[i]];
        if (x_out[i] > prob->hi[ci]) { hi_ok = false; break; }
        i = i + 1ULL;
      }
      if (hi_ok) { return l0c_rins_local_obj(st, lsupp, m, x_out, false); }
    }
  }
  bool try_unc = true; i = 0ULL;
  while (i < m) {
    u64 ci = (u64)st->rins_pool[lsupp[i]];
    if (prob->lam_pos[ci] != 0.0 || prob->lam_neg[ci] != 0.0) { try_unc = false; break; }
    i = i + 1ULL;
  }
  if (try_unc && l0c_chol_solve(G, b, m, x_out, st->chol_L)) {
    bool feas = true; i = 0ULL;
    while (i < m) {
      u64 ci = (u64)st->rins_pool[lsupp[i]];
      if (x_out[i] < prob->lo[ci] || x_out[i] > prob->hi[ci]) { feas = false; break; }
      i = i + 1ULL;
    }
    if (feas) { return l0c_rins_local_obj(st, lsupp, m, x_out, false); }
  }
  i = 0ULL;
  while (i < m) { st->ws_grad[i] = b[i]; x_out[i] = 0.0; i = i + 1ULL; }
  u64 sw = 0ULL;
  while (sw < 60ULL) {
    f64 md = 0.0; i = 0ULL;
    while (i < m) {
      u64 ci = (u64)st->rins_pool[lsupp[i]]; f64 ob = x_out[i];
      f64 g = st->ws_grad[i] + st->col_norm2[ci] * ob;
      f64 nb = l0c_prox_fixed1(prob, ci, st->col_norm2[ci], g);
      f64 d = nb - ob;
      if (d != 0.0) {
        x_out[i] = nb; const f64 *gi = G + i * m; u64 l = 0ULL;
        while (l < m) { st->ws_grad[l] = st->ws_grad[l] - d * gi[l]; l = l + 1ULL; }
        st->ws_grad[i] = st->ws_grad[i] + d * prob->rho[ci];
        if (iv_abs(d) > md) { md = iv_abs(d); }
      }
      i = i + 1ULL;
    }
    if (md < 1e-11) { break; }
    sw = sw + 1ULL;
  }
  return l0c_rins_local_obj(st, lsupp, m, x_out, true);
}

BWEN_FN void l0c_rins_grad_local(L0CardState *st, u64 nc, const u32 *lsupp,
                                 const f64 *vals, u64 m) {
  const f64 *GC = st->rins_G; u64 u = 0ULL;
  while (u < nc) { st->rins_grad[u] = st->xty[st->rins_pool[u]]; u = u + 1ULL; }
  u64 k = 0ULL;
  while (k < m) {
    f64 bk = vals[k];
    if (bk != 0.0) {
      const f64 *gk = GC + (u64)lsupp[k] * nc; u = 0ULL;
      while (u < nc) { st->rins_grad[u] = st->rins_grad[u] - bk * gk[u]; u = u + 1ULL; }
    }
    k = k + 1ULL;
  }
}

BWEN_FN bool l0c_rins_comp_conflict(const L0CardState *st, const u32 *lsupp,
                                    u64 m, u32 cand_local) {
  if ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) == 0ULL || st->comp_id == NULL) {
    return false;
  }
  u32 cid = st->comp_id[st->rins_pool[cand_local]]; u64 t = 0ULL;
  while (t < m) {
    if (st->comp_id[st->rins_pool[lsupp[t]]] == cid) { return true; }
    t = t + 1ULL;
  }
  return false;
}

BWEN_FN u64 l0c_rins_build_pool(L0CardState *st) {
  const BwenProb *prob = st->prob;
  u64 n = prob->n; u64 p = prob->p; u64 ps = st->p_surv; u64 k_cap = st->k_cap;
  /* Zero full in_act[0..p-1] so FIXED1 cols outside surv never carry stale 1u (R1 P2-4) */
  u64 j = 0ULL;
  while (j < p) { st->in_act[j] = 0u; j = j + 1ULL; }
  u64 nc = 0ULL; u64 pm = 0ULL;
  while (pm < st->pool_len && nc < 64ULL) {
    u64 nnz = st->pool_nnz[pm]; const u32 *psupp = st->pool_supp + pm * k_cap; u64 t = 0ULL;
    while (t < nnz && nc < 64ULL) {
      u32 cj = psupp[t];
      if (st->root_assign[cj] != L0_CARD_FAST_FIXED0 && st->in_act[cj] == 0u) {
        st->in_act[cj] = 1u; st->rins_pool[nc] = cj; nc = nc + 1ULL;
      }
      t = t + 1ULL;
    }
    pm = pm + 1ULL;
  }
  u64 pi = 0ULL;
  while (pi < st->persp_cands_len && nc < 40ULL) {
    u32 cj = st->persp_cands[pi];
    if (st->root_assign[cj] != L0_CARD_FAST_FIXED0 && st->in_act[cj] == 0u) {
      st->in_act[cj] = 1u; st->rins_pool[nc] = cj; nc = nc + 1ULL;
    }
    pi = pi + 1ULL;
  }
  u64 m0 = st->pool_nnz[0];
  if (m0 > 0ULL && nc < 56ULL && n * ps <= 18000000ULL && l0c_time_exceeded(st) == 0ULL) {
    u64 inc_k = 0ULL;
    while (inc_k < m0 && nc < 56ULL) {
      u32 ci = st->pool_supp[inc_k];
      f64 inv_ni = 1.0 / c0_f64_sqrt(st->col_norm2[ci] + 1e-30);
      const f64 *xi = prob->X + (u64)ci * n;
      u64 fn = 0ULL; u64 b_cnt = 0ULL; u64 si = 0ULL;
      while (si < ps) {
        u32 cj = st->surv[si];
        if (st->in_act[cj] == 0u && st->root_assign[cj] != L0_CARD_FAST_FIXED0) {
          st->tmp4_idx[b_cnt] = cj; b_cnt = b_cnt + 1ULL;
          if (b_cnt == 4ULL) {
            l0c_dot4_indexed(prob->X, st->tmp4_idx, xi, n, st->tmp4);
            u64 tt = 0ULL;
            while (tt < 4ULL) {
              u32 cc = st->tmp4_idx[tt];
              f64 corr = iv_abs(st->tmp4[tt]) * inv_ni /
                         c0_f64_sqrt(st->col_norm2[cc] + 1e-30);
              if (corr > 0.35) { l0c_topk_push(st, &fn, 3ULL, cc, corr); }
              tt = tt + 1ULL;
            }
            b_cnt = 0ULL;
          }
        }
        si = si + 1ULL;
      }
      u64 tt = 0ULL;
      while (tt < b_cnt) {
        u32 cc = st->tmp4_idx[tt];
        f64 d = l0c_dot(xi, prob->X + (u64)cc * n, n);
        f64 corr = iv_abs(d) * inv_ni / c0_f64_sqrt(st->col_norm2[cc] + 1e-30);
        if (corr > 0.35) { l0c_topk_push(st, &fn, 3ULL, cc, corr); }
        tt = tt + 1ULL;
      }
      u64 fi = 0ULL;
      while (fi < fn && nc < 56ULL) {
        u32 cc = st->sb_cands[fi];
        if (st->in_act[cc] == 0u) {
          st->in_act[cc] = 1u; st->rins_pool[nc] = cc; nc = nc + 1ULL;
        }
        fi = fi + 1ULL;
      }
      inc_k = inc_k + 1ULL;
    }
  }
  if (nc < 64ULL && m0 > 0ULL) {
    l0c_grad_from_supp(st, st->pool_supp, st->pool_vals, m0);
    u64 want = 64ULL - nc; u64 fn = 0ULL; u64 si = 0ULL;
    while (si < ps) {
      u32 cj = st->surv[si];
      if (st->in_act[cj] == 0u && st->root_assign[cj] != L0_CARD_FAST_FIXED0) {
        f64 sc = l0c_fast_psi(prob, (u64)cj, st->xtr[cj]) - st->lam0[cj];
        if (sc > 0.0) { l0c_topk_push(st, &fn, want, cj, sc); }
      }
      si = si + 1ULL;
    }
    u64 fi = 0ULL;
    while (fi < fn && nc < 64ULL) {
      u32 cc = st->sb_cands[fi];
      if (st->in_act[cc] == 0u) {
        st->in_act[cc] = 1u; st->rins_pool[nc] = cc; nc = nc + 1ULL;
      }
      fi = fi + 1ULL;
    }
  }
  if (nc <= m0 || nc < 3ULL) { return 0ULL; }
  f64 *GC = st->rins_G; u64 a = 0ULL;
  while (a < nc) {
    u32 ca = st->rins_pool[a]; GC[a * nc + a] = st->col_norm2[ca];
    const f64 *xa = prob->X + (u64)ca * n; u64 b = a + 1ULL;
    while (b + 4ULL <= nc) {
      st->tmp4_idx[0] = st->rins_pool[b]; st->tmp4_idx[1] = st->rins_pool[b + 1ULL];
      st->tmp4_idx[2] = st->rins_pool[b + 2ULL]; st->tmp4_idx[3] = st->rins_pool[b + 3ULL];
      l0c_dot4_indexed(prob->X, st->tmp4_idx, xa, n, st->tmp4);
      u64 tt = 0ULL;
      while (tt < 4ULL) {
        GC[a * nc + (b + tt)] = st->tmp4[tt]; GC[(b + tt) * nc + a] = st->tmp4[tt];
        tt = tt + 1ULL;
      }
      b = b + 4ULL;
    }
    while (b < nc) {
      f64 d = l0c_dot(xa, prob->X + (u64)st->rins_pool[b] * n, n);
      GC[a * nc + b] = d; GC[b * nc + a] = d; b = b + 1ULL;
    }
    a = a + 1ULL;
  }
  return nc;
}

BWEN_FN f64 l0c_rins_phase_2swap(L0CardState *st, u64 nc, u64 m, f64 cur_obj) {
  const BwenProb *prob = st->prob;
  u64 k2 = L0_CARD_FAST_MAX_K + 2ULL;
  u32 *cur_l = st->rins_u32;
  u32 *tmp_l = st->rins_u32 + k2;
  u32 *top1 = st->rins_u32 + 14ULL * k2;
  u32 *top2 = top1 + 8ULL;
  f64 *tmp_v = st->rins_f64;
  f64 *sc1 = st->rins_f64 + 2ULL * k2;
  f64 *sc2 = sc1 + 8ULL;
  u8 *in_s = st->rins_in_s;
  u64 rd = 0ULL;
  while (rd < 3ULL) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    bool rd_imp = false; u64 da = 0ULL;
    while (da < m && !rd_imp) {
      u64 db = da + 1ULL;
      while (db < m && !rd_imp) {
        if (l0c_time_exceeded(st) != 0ULL) { break; }
        u64 rm = 0ULL; u64 u = 0ULL;
        while (u < nc) { in_s[u] = 0u; u = u + 1ULL; }
        u64 t = 0ULL;
        while (t < m) {
          in_s[cur_l[t]] = 1u;
          if (t != da && t != db) { tmp_l[rm] = cur_l[t]; rm = rm + 1ULL; }
          t = t + 1ULL;
        }
        (void)l0c_rins_solve_local_qp(st, nc, tmp_l, rm, tmp_v);
        l0c_rins_grad_local(st, nc, tmp_l, tmp_v, rm);
        u64 n1 = 0ULL; u = 0ULL;
        while (u < nc) {
          if (in_s[u] == 0u && !l0c_rins_comp_conflict(st, tmp_l, rm, (u32)u)) {
            u64 gj = (u64)st->rins_pool[u];
            f64 sc = l0c_fast_psi(prob, gj, st->rins_grad[u]) - st->lam0[gj];
            if (sc > 0.0) {
              u64 ins = n1;
              if (n1 < 6ULL) { n1 = n1 + 1ULL; }
              else if (sc <= sc1[5]) { u = u + 1ULL; continue; }
              else { ins = 5ULL; }
              while (ins > 0ULL && sc1[ins - 1ULL] < sc) {
                sc1[ins] = sc1[ins - 1ULL]; top1[ins] = top1[ins - 1ULL]; ins = ins - 1ULL;
              }
              sc1[ins] = sc; top1[ins] = (u32)u;
            }
          }
          u = u + 1ULL;
        }
        u64 i1 = 0ULL;
        while (i1 < n1 && !rd_imp) {
          u32 c1 = top1[i1]; tmp_l[rm] = c1;
          (void)l0c_rins_solve_local_qp(st, nc, tmp_l, rm + 1ULL, tmp_v);
          l0c_rins_grad_local(st, nc, tmp_l, tmp_v, rm + 1ULL);
          u64 n2 = 0ULL; u = 0ULL;
          while (u < nc) {
            if (in_s[u] == 0u && (u32)u != c1 &&
                !l0c_rins_comp_conflict(st, tmp_l, rm + 1ULL, (u32)u)) {
              u64 gj = (u64)st->rins_pool[u];
              f64 sc = l0c_fast_psi(prob, gj, st->rins_grad[u]) - st->lam0[gj];
              if (sc > 0.0) {
                u64 ins = n2;
                if (n2 < 3ULL) { n2 = n2 + 1ULL; }
                else if (sc <= sc2[2]) { u = u + 1ULL; continue; }
                else { ins = 2ULL; }
                while (ins > 0ULL && sc2[ins - 1ULL] < sc) {
                  sc2[ins] = sc2[ins - 1ULL]; top2[ins] = top2[ins - 1ULL]; ins = ins - 1ULL;
                }
                sc2[ins] = sc; top2[ins] = (u32)u;
              }
            }
            u = u + 1ULL;
          }
          u64 i2 = 0ULL;
          while (i2 < n2) {
            tmp_l[rm + 1ULL] = top2[i2];
            f64 cand_o = l0c_rins_solve_local_qp(st, nc, tmp_l, m, tmp_v);
            bool beat_cur = (cand_o < cur_obj - 1e-10 * (1.0 + iv_abs(cur_obj)));
            bool beat_pool = (st->pool_len < st->pool_m) ||
                             (cand_o < st->cutoff_P_hi * (1.0 + 1e-6));
            if (beat_cur || beat_pool) {
              t = 0ULL;
              while (t < m) { st->cand_supp[t] = st->rins_pool[tmp_l[t]]; t = t + 1ULL; }
              (void)l0c_eval_and_offer_supp(st, st->cand_supp, m);
            }
            if (beat_cur) {
              cur_obj = cand_o; t = 0ULL;
              while (t < m) { cur_l[t] = tmp_l[t]; t = t + 1ULL; }
              rd_imp = true; break;
            }
            i2 = i2 + 1ULL;
          }
          i1 = i1 + 1ULL;
        }
        db = db + 1ULL;
      }
      da = da + 1ULL;
    }
    if (!rd_imp) { break; }
    rd = rd + 1ULL;
  }
  return cur_obj;
}

BWEN_FN f64 l0c_rins_phase_3swap(L0CardState *st, u64 nc, u64 m, f64 cur_obj) {
  const BwenProb *prob = st->prob;
  u64 k2 = L0_CARD_FAST_MAX_K + 2ULL;
  u32 *cur_l = st->rins_u32;
  u32 *tmp_l = st->rins_u32 + k2;
  u32 *t3 = st->rins_u32 + 2ULL * k2;
  u32 *ord = st->rins_u32 + 4ULL * k2;
  u32 *b1 = st->rins_u32 + 14ULL * k2 + 12ULL;
  f64 *tmp_v = st->rins_f64;
  f64 *mag = st->rins_f64 + k2;
  f64 *bs1 = st->rins_f64 + 2ULL * k2 + 12ULL;
  u8 *in_s = st->rins_in_s;
  (void)l0c_rins_solve_local_qp(st, nc, cur_l, m, tmp_v);
  u64 t = 0ULL;
  while (t < m) {
    u64 gj = (u64)st->rins_pool[cur_l[t]]; ord[t] = (u32)t;
    mag[t] = iv_abs(tmp_v[t]) * c0_f64_sqrt(st->col_norm2[gj] + prob->rho[gj]);
    t = t + 1ULL;
  }
  t = 0ULL;
  while (t < m) {
    u64 k = t + 1ULL;
    while (k < m) {
      if (mag[k] < mag[t]) {
        f64 fm = mag[t]; mag[t] = mag[k]; mag[k] = fm;
        u32 fo = ord[t]; ord[t] = ord[k]; ord[k] = fo;
      }
      k = k + 1ULL;
    }
    t = t + 1ULL;
  }
  u64 wlim = (m < 5ULL) ? m : 5ULL; u64 i0 = 0ULL;
  while (i0 < wlim) {
    u64 i1 = i0 + 1ULL;
    while (i1 < wlim) {
      u64 i2 = i1 + 1ULL;
      while (i2 < wlim) {
        if (l0c_time_exceeded(st) != 0ULL) { break; }
        u32 d0 = ord[i0]; u32 d1 = ord[i1]; u32 d2 = ord[i2];
        u64 u = 0ULL; while (u < nc) { in_s[u] = 0u; u = u + 1ULL; }
        u64 rm = 0ULL; t = 0ULL;
        while (t < m) {
          in_s[cur_l[t]] = 1u;
          if ((u32)t != d0 && (u32)t != d1 && (u32)t != d2) {
            tmp_l[rm] = cur_l[t]; rm = rm + 1ULL;
          }
          t = t + 1ULL;
        }
        (void)l0c_rins_solve_local_qp(st, nc, tmp_l, rm, tmp_v);
        l0c_rins_grad_local(st, nc, tmp_l, tmp_v, rm);
        u64 nb1 = 0ULL; u = 0ULL;
        while (u < nc) {
          if (in_s[u] == 0u && !l0c_rins_comp_conflict(st, tmp_l, rm, (u32)u)) {
            u64 gj = (u64)st->rins_pool[u];
            f64 sc = l0c_fast_psi(prob, gj, st->rins_grad[u]) - st->lam0[gj];
            if (sc > 0.0) {
              if (nb1 < 2ULL) { b1[nb1] = (u32)u; bs1[nb1] = sc; nb1 = nb1 + 1ULL; }
              else if (sc > bs1[1]) { b1[1] = (u32)u; bs1[1] = sc; }
              if (nb1 == 2ULL && bs1[1] > bs1[0]) {
                f64 ts = bs1[0]; bs1[0] = bs1[1]; bs1[1] = ts;
                u32 tb = b1[0]; b1[0] = b1[1]; b1[1] = tb;
              }
            }
          }
          u = u + 1ULL;
        }
        u64 br = 0ULL;
        while (br < nb1) {
          t = 0ULL; while (t < rm) { t3[t] = tmp_l[t]; t = t + 1ULL; }
          t3[rm] = b1[br]; u64 cur_sz = rm + 1ULL; bool ok3 = true;
          while (cur_sz < m) {
            (void)l0c_rins_solve_local_qp(st, nc, t3, cur_sz, tmp_v);
            l0c_rins_grad_local(st, nc, t3, tmp_v, cur_sz);
            u32 best_u = 64u; f64 best_sc = 0.0; u = 0ULL;
            while (u < nc) {
              bool used_u = (in_s[u] != 0u); u64 q = rm;
              while (!used_u && q < cur_sz) {
                if (t3[q] == (u32)u) { used_u = true; }
                q = q + 1ULL;
              }
              if (!used_u && !l0c_rins_comp_conflict(st, t3, cur_sz, (u32)u)) {
                u64 gj = (u64)st->rins_pool[u];
                f64 sc = l0c_fast_psi(prob, gj, st->rins_grad[u]) - st->lam0[gj];
                if (sc > best_sc) { best_sc = sc; best_u = (u32)u; }
              }
              u = u + 1ULL;
            }
            if (best_u >= 64u) { ok3 = false; break; }
            t3[cur_sz] = best_u; cur_sz = cur_sz + 1ULL;
          }
          if (ok3) {
            f64 cand_o = l0c_rins_solve_local_qp(st, nc, t3, m, tmp_v);
            if (cand_o < cur_obj - 1e-10 * (1.0 + iv_abs(cur_obj)) ||
                st->pool_len < st->pool_m || cand_o < st->cutoff_P_hi * (1.0 + 1e-6)) {
              t = 0ULL;
              while (t < m) { st->cand_supp[t] = st->rins_pool[t3[t]]; t = t + 1ULL; }
              (void)l0c_eval_and_offer_supp(st, st->cand_supp, m);
              if (cand_o < cur_obj - 1e-10 * (1.0 + iv_abs(cur_obj))) {
                cur_obj = cand_o; t = 0ULL;
                while (t < m) { cur_l[t] = t3[t]; t = t + 1ULL; }
              }
            }
          }
          br = br + 1ULL;
        }
        i2 = i2 + 1ULL;
      }
      i1 = i1 + 1ULL;
    }
    i0 = i0 + 1ULL;
  }
  return cur_obj;
}

BWEN_FN void l0c_rins_phase_beam(L0CardState *st, u64 nc, u64 m, f64 cur_obj) {
  const BwenProb *prob = st->prob;
  u64 k_cap = st->k_cap; u64 k2 = L0_CARD_FAST_MAX_K + 2ULL;
  u32 *cur_l = st->rins_u32;
  u32 *core = st->rins_u32 + 3ULL * k2;
  u32 *cand_s = st->rins_u32 + 5ULL * k2;
  u32 *bm = st->rins_u32 + 6ULL * k2;
  u32 *nbm = st->rins_u32 + 10ULL * k2;
  u32 *top_b = st->rins_u32 + 14ULL * k2 + 16ULL;
  f64 *tmp_v = st->rins_f64;
  f64 *bsc = st->rins_f64 + 2ULL * k2 + 16ULL;
  f64 *top_s = st->rins_f64 + 2ULL * k2 + 20ULL;
  u8 *used_b = st->rins_in_s;
  u64 core_n = 0ULL;
  u64 f_lim = (st->persp_cands_len < k_cap + 2ULL) ? st->persp_cands_len : (k_cap + 2ULL);
  u64 t = 0ULL;
  while (t < m) {
    u32 gcol = st->rins_pool[cur_l[t]]; u64 fi = 0ULL; bool in_f = false;
    while (fi < f_lim) {
      if (st->persp_cands[fi] == gcol) { in_f = true; break; }
      fi = fi + 1ULL;
    }
    if (in_f) { core[core_n] = cur_l[t]; core_n = core_n + 1ULL; }
    t = t + 1ULL;
  }
  if (core_n >= m || m - core_n > 4ULL) { return; }
  t = 0ULL; while (t < core_n) { bm[t] = core[t]; t = t + 1ULL; }
  u64 cb = 1ULL; u64 step_r = core_n;
  while (step_r < m && cb > 0ULL && l0c_time_exceeded(st) == 0ULL) {
    u64 nb = 0ULL; u64 bi = 0ULL;
    while (bi < cb) {
      const u32 *bm_bi = bm + bi * k2;
      u64 u = 0ULL; while (u < nc) { used_b[u] = 0u; u = u + 1ULL; }
      t = 0ULL; while (t < step_r) { used_b[bm_bi[t]] = 1u; t = t + 1ULL; }
      (void)l0c_rins_solve_local_qp(st, nc, bm_bi, step_r, tmp_v);
      l0c_rins_grad_local(st, nc, bm_bi, tmp_v, step_r);
      u64 nt = 0ULL; u = 0ULL;
      while (u < nc) {
        if (used_b[u] == 0u && !l0c_rins_comp_conflict(st, bm_bi, step_r, (u32)u)) {
          u64 gj = (u64)st->rins_pool[u];
          f64 sc = l0c_fast_psi(prob, gj, st->rins_grad[u]) - st->lam0[gj];
          if (sc > 0.0) {
            u64 ins = nt;
            if (nt < 4ULL) { nt = nt + 1ULL; }
            else if (sc <= top_s[3]) { u = u + 1ULL; continue; }
            else { ins = 3ULL; }
            while (ins > 0ULL && top_s[ins - 1ULL] < sc) {
              top_s[ins] = top_s[ins - 1ULL]; top_b[ins] = top_b[ins - 1ULL]; ins = ins - 1ULL;
            }
            top_s[ins] = sc; top_b[ins] = (u32)u;
          }
        }
        u = u + 1ULL;
      }
      u64 ti = 0ULL;
      while (ti < nt) {
        t = 0ULL; while (t < step_r) { cand_s[t] = bm_bi[t]; t = t + 1ULL; }
        cand_s[step_r] = top_b[ti]; t = step_r;
        while (t > 0ULL && cand_s[t] < cand_s[t - 1ULL]) {
          u32 swp = cand_s[t]; cand_s[t] = cand_s[t - 1ULL]; cand_s[t - 1ULL] = swp;
          t = t - 1ULL;
        }
        bool dup = false; u64 qi = 0ULL;
        while (qi < nb) {
          const u32 *nb_q = nbm + qi * k2; bool eq = true; t = 0ULL;
          while (t <= step_r) { if (nb_q[t] != cand_s[t]) { eq = false; break; } t = t + 1ULL; }
          if (eq) { dup = true; break; }
          qi = qi + 1ULL;
        }
        if (!dup) {
          f64 co = l0c_rins_solve_local_qp(st, nc, cand_s, step_r + 1ULL, tmp_v);
          if (step_r + 1ULL == m && (co < cur_obj || st->pool_len < st->pool_m ||
              co < st->cutoff_P_hi * (1.0 + 1e-6))) {
            t = 0ULL;
            while (t < m) { st->cand_supp[t] = st->rins_pool[cand_s[t]]; t = t + 1ULL; }
            (void)l0c_eval_and_offer_supp(st, st->cand_supp, m);
          }
          if (nb < 4ULL || co < bsc[nb - 1ULL]) {
            u64 ins = (nb < 4ULL) ? nb : 3ULL;
            while (ins > 0ULL && bsc[ins - 1ULL] > co) {
              if (ins < 4ULL) {
                bsc[ins] = bsc[ins - 1ULL];
                u32 *dst = nbm + ins * k2; const u32 *src = nbm + (ins - 1ULL) * k2;
                t = 0ULL; while (t <= step_r) { dst[t] = src[t]; t = t + 1ULL; }
              }
              ins = ins - 1ULL;
            }
            bsc[ins] = co; u32 *dst = nbm + ins * k2;
            t = 0ULL; while (t <= step_r) { dst[t] = cand_s[t]; t = t + 1ULL; }
            if (nb < 4ULL) { nb = nb + 1ULL; }
          }
        }
        ti = ti + 1ULL;
      }
      bi = bi + 1ULL;
    }
    cb = nb; bi = 0ULL;
    while (bi < cb) {
      u32 *dst = bm + bi * k2; const u32 *src = nbm + bi * k2;
      t = 0ULL; while (t <= step_r) { dst[t] = src[t]; t = t + 1ULL; }
      bi = bi + 1ULL;
    }
    step_r = step_r + 1ULL;
  }
}

BWEN_FN void l0c_rins_polish(L0CardState *st) {
  if ((st->flags & L0_CARD_FAST_FLAG_RINS) == 0ULL || st->pool_len == 0ULL ||
      st->k_cap < 2ULL || l0c_time_exceeded(st) != 0ULL) { return; }
  f64 P_before = st->best_P_hi;
  u64 nc = l0c_rins_build_pool(st);
  if (nc == 0ULL) { return; }
  u64 k_cap = st->k_cap;
  u32 *cur_l = st->rins_u32; f64 *tmp_v = st->rins_f64;
  u64 n_seeds = (st->pool_m > 1ULL && st->pool_len > 1ULL) ? 2ULL : 1ULL;
  u64 seed_i = 0ULL;
  while (seed_i < n_seeds) {
    if (l0c_time_exceeded(st) != 0ULL) { break; }
    u64 m = st->pool_nnz[seed_i];
    if (m < 2ULL || m > k_cap) { seed_i = seed_i + 1ULL; continue; }
    u64 mapped = 0ULL; u64 t = 0ULL;
    while (t < m) {
      u32 gcol = st->pool_supp[seed_i * k_cap + t]; u64 u = 0ULL;
      while (u < nc) {
        if (st->rins_pool[u] == gcol) { cur_l[mapped] = (u32)u; mapped = mapped + 1ULL; break; }
        u = u + 1ULL;
      }
      t = t + 1ULL;
    }
    if (mapped != m) { seed_i = seed_i + 1ULL; continue; }
    f64 cur_obj = l0c_rins_solve_local_qp(st, nc, cur_l, m, tmp_v);
    cur_obj = l0c_rins_phase_2swap(st, nc, m, cur_obj);
    if (seed_i == 0ULL && m >= 3ULL && l0c_time_exceeded(st) == 0ULL) {
      cur_obj = l0c_rins_phase_3swap(st, nc, m, cur_obj);
    }
    if (seed_i == 0ULL && st->persp_cands_len >= 2ULL && l0c_time_exceeded(st) == 0ULL) {
      l0c_rins_phase_beam(st, nc, m, cur_obj);
    }
    seed_i = seed_i + 1ULL;
  }
  if (st->best_P_hi < P_before - 1e-12 * (1.0 + iv_abs(P_before))) {
    st->rins_improvements = st->rins_improvements + 1ULL;
    u64 m_fin = st->pool_nnz[0]; u64 t = 0ULL;
    while (t < m_fin) { st->cand_supp[t] = st->pool_supp[t]; t = t + 1ULL; }
    (void)l0c_polish_1swap(st, st->cand_supp, &m_fin, 4ULL);
  }
}

/* ============================================================================
 * #4: Root Nonnegative Dual-Sphere / Primal-Sphere OBBT (tag 15, modes 0 & 1)
 * ============================================================================ */

BWEN_FN void l0c_obbt_init(L0CardState *st) {
  BwenProb *prob = st->prob_mut;
  u64 n = prob->n; u64 p = prob->p;
  prob->hi = st->orig_hi;
  st->obbt_nonneg_ok = 0ULL; st->obbt_emit_cnt = 0ULL; st->emit_kkt_len = 0ULL;
  st->obbt_tightened_cnt = 0ULL; st->obbt_pool_len = 0ULL;
  st->obbt_P_cut = iv_pinf(); st->obbt_best_P_hi = iv_pinf();
  u64 j = 0ULL; bool ok = true;
  while (j < p) {
    st->obbt_hi[j] = st->orig_hi[j];
    if (!iv_is_finite(prob->lo[j]) || !(prob->lo[j] >= 0.0)) { ok = false; }
    j = j + 1ULL;
  }
  if ((st->flags & (L0_CARD_FAST_FLAG_OBBT | L0_CARD_FAST_FLAG_KKT_OBBT)) == 0ULL || !ok) {
    return;
  }
  u64 tot = n * p; u64 i = 0ULL;
  while (i < tot) {
    if (!iv_is_finite(prob->X[i]) || !(prob->X[i] >= 0.0)) { ok = false; break; }
    i = i + 1ULL;
  }
  if (ok) {
    st->obbt_nonneg_ok = 1ULL;
    prob->hi = st->obbt_hi;
  }
}

BWEN_FN void l0c_obbt_refresh_unbounded(L0CardState *st) {
  const BwenProb *prob = st->prob; u64 p = prob->p;
  st->has_unbounded_l1 = 0ULL; u64 j = 0ULL;
  while (j < p) {
    if (prob->rho[j] == 0.0 && (!iv_is_finite(prob->lo[j]) || !iv_is_finite(prob->hi[j]))) {
      st->has_unbounded_l1 = 1ULL; break;
    }
    j = j + 1ULL;
  }
}

BWEN_FN void l0c_obbt_snapshot_pool(L0CardState *st) {
  u64 m = st->pool_len; u64 k_cap = st->k_cap;
  st->obbt_pool_len = m;
  st->obbt_P_cut = st->cutoff_P_hi;
  st->obbt_best_P_hi = st->best_P_hi;
  u64 a = 0ULL;
  while (a < m) {
    u64 nnz = st->pool_nnz[a]; st->obbt_pool_nnz[a] = nnz;
    u64 t = 0ULL;
    while (t < nnz) {
      st->obbt_pool_supp[a * k_cap + t] = st->pool_supp[a * k_cap + t];
      st->obbt_pool_vals[a * k_cap + t] = st->pool_vals[a * k_cap + t];
      t = t + 1ULL;
    }
    a = a + 1ULL;
  }
}

/* Single outward-rounded nonneg u = X_j OBBT pass (mode 1 primal or mode 0 dual) */
BWEN_FN u64 l0c_obbt_round(L0CardState *st, bool use_dual, const f64 *theta,
                           f64 d_lo, f64 mu) {
  if (st->obbt_nonneg_ok == 0ULL || st->pool_len != st->pool_m ||
      !iv_is_finite(st->cutoff_P_hi) || !(st->cutoff_P_hi >= 0.0)) { return 0ULL; }
  if (st->emit_enabled != 0ULL &&
      (st->obbt_emit_cnt + 2ULL > L0_CARD_FAST_MAX_OBBT ||
       (use_dual && st->emit_theta_len >= st->emit_theta_cap))) {
    return 0ULL;
  }
  const BwenProb *prob = st->prob;
  u64 n = prob->n; u64 p = prob->p;
  f64 P_cut = st->cutoff_P_hi;
  f64 delta_hi = P_cut;
  if (use_dual) {
    if (theta == NULL || !iv_is_finite(d_lo) || !iv_is_finite(mu) || !(mu >= 0.0)) {
      return 0ULL;
    }
    f64 g_ref = f64_sub_hi(P_cut, d_lo);
    if (!iv_is_finite(g_ref)) { return 0ULL; }
    delta_hi = (g_ref > 0.0) ? g_ref : 0.0;
  }
  f64 r_hi = f64_sqrt_hi(f64_mul_hi(2.0, delta_hi));
  if (!iv_is_finite(r_hi)) { return 0ULL; }
  if (use_dual) {
    if (st->dot_cache_valid == 0ULL || l0c_hash_vec(theta, n) != st->dot_cache_hash) {
      u64 j = 0ULL;
      while (j < p) {
        if (!iv_dot_f64(prob->X + j * n, theta, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
          return 0ULL;
        }
        st->dot_lo[j] = st->cert.tmp_lo; st->dot_hi[j] = st->cert.tmp_hi;
        j = j + 1ULL;
      }
      st->dot_cache_hash = l0c_hash_vec(theta, n);
      st->dot_cache_valid = 1ULL;
    }
  }
  u64 tightened = 0ULL; u64 j = 0ULL;
  while (j < p) {
    if (st->col_norm2_lo[j] > 1e-18) {
      f64 base = use_dual ? f64_sub_hi(st->xty_hi[j], st->dot_lo[j]) : st->xty_hi[j];
      f64 num = f64_add_hi(base, f64_mul_hi(st->col_norm_iv_hi[j], r_hi));
      f64 hi_n = f64_div_hi(num, st->col_norm2_lo[j]);
      if (iv_is_finite(hi_n) && hi_n >= 0.0 && hi_n < st->obbt_hi[j]) {
        st->obbt_hi[j] = hi_n; tightened = tightened + 1ULL;
      }
    }
    j = j + 1ULL;
  }
  if (tightened > 0ULL) {
    if (st->obbt_emit_cnt == 0ULL) { l0c_obbt_snapshot_pool(st); }
    st->obbt_tightened_cnt = st->obbt_tightened_cnt + tightened;
    /* Keep st->is_pure_nnls intact so NNLS ray scaling stays active (R1 P2-5 / R2 P2-2) */
    l0c_obbt_refresh_unbounded(st);
    if (st->emit_enabled != 0ULL) {
      u32 th_sl = use_dual ? l0c_emit_save_theta(st, mu, theta) : 0xFFFFFFFFu;
      if (!use_dual || th_sl != 0xFFFFFFFFu) {
        u64 k = st->obbt_emit_cnt; st->obbt_emit_cnt = k + 1ULL;
        st->obbt_emit_mode[k] = use_dual ? L0C1_OBBT_DUAL_XJ : L0C1_OBBT_PRIMAL_XJ;
        st->obbt_emit_mu[k] = use_dual ? mu : 0.0;
        st->obbt_emit_th_slot[k] = th_sl;
      }
    }
  }
  return tightened;
}

BWEN_FN bool l0c_emit_pool_entries(const L0CardState *st, bool use_obbt_snap, u64 *w,
                                   u64 cap_w, u64 *pos_io, u64 *nev_io) {
  u64 pos = *pos_io; u64 nev = *nev_io; u64 k_cap = st->k_cap;
  u64 plen = use_obbt_snap ? st->obbt_pool_len : st->pool_len;
  const u64 *pnnz = use_obbt_snap ? st->obbt_pool_nnz : st->pool_nnz;
  const u32 *psupp = use_obbt_snap ? st->obbt_pool_supp : st->pool_supp;
  const f64 *pvals = use_obbt_snap ? st->obbt_pool_vals : st->pool_vals;
  u64 m = 0ULL;
  while (m < plen) {
    u64 k = pnnz[m];
    if (pos + 2ULL + 2ULL * k > cap_w) { return false; }
    w[pos] = L0C1_OP_SPARSE_BETA; pos = pos + 1ULL;
    w[pos] = k; pos = pos + 1ULL;
    u64 r = 0ULL;
    while (r < k) {
      w[pos] = (u64)psupp[m * k_cap + r]; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(pvals[m * k_cap + r]); pos = pos + 1ULL;
      r = r + 1ULL;
    }
    nev = nev + 1ULL; m = m + 1ULL;
  }
  *pos_io = pos; *nev_io = nev;
  return true;
}

BWEN_FN bool l0c_emit_obbt_ops(const L0CardState *st, u64 *w, u64 cap_w,
                               u64 *pos_io, u64 *nev_io) {
  u64 pos = *pos_io; u64 nev = *nev_io; u64 n = st->prob->n;
  u64 oi = 0ULL;
  while (oi < st->obbt_emit_cnt) {
    u64 omode = st->obbt_emit_mode[oi];
    if (omode == L0C1_OBBT_DUAL_KKT) {
      u32 tsl = st->obbt_emit_th_slot[oi];
      if (tsl == 0xFFFFFFFFu || st->obbt_emit_kkt_off == NULL ||
          st->obbt_emit_kkt_len == NULL || st->emit_kkt_col == NULL ||
          st->emit_kkt_tau == NULL) { return false; }
      u64 koff = (u64)st->obbt_emit_kkt_off[oi];
      u64 nk = (u64)st->obbt_emit_kkt_len[oi];
      u64 need_w = 4ULL + n + 2ULL * nk;
      if (koff + nk > st->emit_kkt_len || pos + need_w > cap_w) { return false; }
      w[pos] = L0C1_OP_OBBT_TIGHTEN; pos = pos + 1ULL;
      w[pos] = L0C1_OBBT_DUAL_KKT; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(st->obbt_emit_mu[oi]); pos = pos + 1ULL;
      w[pos] = nk; pos = pos + 1ULL;
      const f64 *th = st->emit_thetas + (u64)tsl * (n + 1ULL);
      u64 i = 0ULL;
      while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
      u64 k = 0ULL;
      while (k < nk) {
        w[pos] = (u64)st->emit_kkt_col[koff + k]; pos = pos + 1ULL;
        w[pos] = c0_f64_to_bits(st->emit_kkt_tau[koff + k]); pos = pos + 1ULL;
        k = k + 1ULL;
      }
      nev = nev + 1ULL; oi = oi + 1ULL;
      continue;
    }
    bool use_dual = (omode == L0C1_OBBT_DUAL_XJ);
    u32 tsl = st->obbt_emit_th_slot[oi];
    u64 need_w = 3ULL + (use_dual ? n : 0ULL);
    if ((use_dual && tsl == 0xFFFFFFFFu) || pos + need_w > cap_w) { return false; }
    w[pos] = L0C1_OP_OBBT_TIGHTEN; pos = pos + 1ULL;
    w[pos] = omode; pos = pos + 1ULL;
    w[pos] = c0_f64_to_bits(st->obbt_emit_mu[oi]); pos = pos + 1ULL;
    if (use_dual) {
      const f64 *th = st->emit_thetas + (u64)tsl * (n + 1ULL); u64 i = 0ULL;
      while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
    }
    nev = nev + 1ULL; oi = oi + 1ULL;
  }
  *pos_io = pos; *nev_io = nev;
  return true;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_OBBT_RINS_H */
