/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.LiraTableau
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.LraSimplex`: Dutertre-de Moura `QDelta` Dual Simplex & Bland Pivoting (`P1-5`)

Data-pure, acyclic `C0++` incremental Dual Simplex engine over `Std.BigNum`'s `QDelta = a + b * δ`:
- Canonical coprime slack-row sharing (`lra_assert_hyp`), immediate $O(1)$ opposite-bound cross
  conflict detection, and LIFO `bound_trail` `lra_push_level` / `lra_backtrack` ($O(\Delta)$ with
  zero tableau copying and deterministic RAII `SimplexScopeGuard`).
- Minimum-index leaving basic variables; sparsest (fewest column entries) entering columns for the
  first `n_rows` pivots of a check, then Bland's minimum-index anti-cycling rule (exploiting
  sorted sparse row columns in $O(\text{nnz})$).
- Exact infeasible basic-row `SimplexConflict` extraction (`lra_extract_row_conflict`) mapping bound
  multipliers back through `LiraTableau` provenance to the original input hypotheses, plus concrete
  rational $\delta^* > 0$ model materialization (`lra_materialize_model`), run only when a final
  model is requested rather than on every `lra_simplex_check`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.LraSimplex

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.LiraTableau

@[expose] public section

cpp0_header! "sundance_p1_5_simplex.hpp" "
#ifndef SUNDANCE_P1_5_SIMPLEX_HPP
#define SUNDANCE_P1_5_SIMPLEX_HPP

#include \"sundance_p1_5_tableau.hpp\"

namespace sundance::lira {

bool lra_push_level(LiraTableau *tab);
void lra_backtrack(LiraTableau *tab, u32 target_lvl);
bool lra_update_nonbasic(LiraTableau *tab, u32 nb_var, QDelta *new_val);
bool lra_pivot_and_update(LiraTableau *tab, u32 row_r, u32 entering_nb, QDelta *new_basic_val);
bool lra_assert_var_bound(LiraTableau *tab, u32 var_id, bool is_upper,
                          QDelta *bnd, u32 hyp_id, BigRat *mult);
bool lra_assert_hyp(LiraTableau *tab, u32 hyp_id);
bool lra_extract_row_conflict(LiraTableau *tab, u32 row_r, i32 viol_dir);
bool lra_materialize_model(LiraTableau *tab);
u64 lra_simplex_check(LiraTableau *tab, u32 max_pivots);

class SimplexScopeGuard {
private:
  LiraTableau *m_tab;
  u32 m_saved_lvl;
public:
  inline SimplexScopeGuard(LiraTableau *tab) : m_tab(tab), m_saved_lvl(tab->decision_level) {
    lra_push_level(m_tab);
  }
  inline ~SimplexScopeGuard() {
    if (m_tab != nullptr) {
      lra_backtrack(m_tab, m_saved_lvl);
    }
  }
};

} // namespace sundance::lira

#endif
"

cpp0_decl! (wf := true, prune_inline := true) lra_bounds_trail "
#include \"sundance_p1_5_simplex.hpp\"

namespace sundance::lira {

bool lra_push_level(LiraTableau *tab) {
  if (tab->decision_level + 1u >= tab->cap_levels) {
    u32 oc = tab->cap_levels;
    u32 nc = oc * 2u;
    u64 np = grow_arr(tab->heap, reinterpret_cast<u64>(tab->level_lim), oc, nc, 4ULL);
    if (np == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->level_lim = reinterpret_cast<u32 *>(np);
    tab->cap_levels = nc;
  }
  tab->level_lim[tab->decision_level] = tab->trail_len;
  tab->decision_level = tab->decision_level + 1u;
  return true;
}

void lra_backtrack(LiraTableau *tab, u32 target_lvl) {
  if (target_lvl >= tab->decision_level) {
    tab->has_conflict = 0u;
    return;
  }
  u32 lim = tab->level_lim[target_lvl];
  while (tab->trail_len > lim) {
    tab->trail_len = tab->trail_len - 1u;
    BoundUndo *u = &tab->bound_trail[tab->trail_len];
    u32 v = u->var_id;
    bool is_up = (u->side_and_has & 1u) != 0u;
    u8 old_has = static_cast<u8>((u->side_and_has >> 1u) & 1u);
    if (is_up) {
      tab->has_ub[v] = old_has;
      qd_copy(&tab->ub[v], &u->old_bound);
      tab->ub_hyp[v] = u->old_hyp;
      br_copy(&tab->ub_mult[v], &u->old_mult);
    } else {
      tab->has_lb[v] = old_has;
      qd_copy(&tab->lb[v], &u->old_bound);
      tab->lb_hyp[v] = u->old_hyp;
      br_copy(&tab->lb_mult[v], &u->old_mult);
    }
  }
  tab->decision_level = target_lvl;
  tab->has_conflict = 0u;
}

bool lra_update_nonbasic(LiraTableau *tab, u32 nb_var, QDelta *new_val) {
  BiPool *pool = tab->pool;
  QDelta *delta = &tab->qd_scr[4];
  QDelta *step  = &tab->qd_scr[5];
  BigRat *a_rc  = &tab->rat_scr[16];

  if (qd_sub(pool, delta, new_val, &tab->val[nb_var]) == 0ULL) {
    tab->oom_flag = 1u;
    return false;
  }
  if (qd_is_zero(delta)) { return true; }
  qd_copy(&tab->val[nb_var], new_val);

  u32 clen = tab->col_len[nb_var];
  const u32 *crows = reinterpret_cast<const u32 *>(tab->col_rows[nb_var]);
  for (u32 i = 0u; i < clen; i = i + 1u) {
    u32 r = crows[i];
    if (!lira_row_find_coeff(tab, r, nb_var, a_rc) || br_is_zero(a_rc)) { continue; }
    if (qd_mul_rat(pool, step, delta, a_rc) == 0ULL) { tab->oom_flag = 1u; return false; }
    u32 bv = tab->row_basic[r];
    if (qd_add(pool, &tab->val[bv], &tab->val[bv], step) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
  }
  return true;
}

bool lra_pivot_and_update(LiraTableau *tab, u32 row_r, u32 entering_nb, QDelta *new_basic_val) {
  BiPool *pool = tab->pool;
  u32 leaving_b = tab->row_basic[row_r];
  BigRat *a_re  = &tab->rat_scr[17];
  BigRat *inv_a = &tab->rat_scr[18];
  BigRat *one_r = &tab->rat_scr[19];
  BigRat *a_ie  = &tab->rat_scr[20];
  QDelta *diff  = &tab->qd_scr[6];
  QDelta *theta = &tab->qd_scr[7];
  QDelta *step  = &tab->qd_scr[8];

  if (!lira_row_find_coeff(tab, row_r, entering_nb, a_re) || br_is_zero(a_re)) { return false; }
  br_set_one(one_r);
  if (br_div(pool, inv_a, one_r, a_re) == 0ULL) { tab->oom_flag = 1u; return false; }
  if (qd_sub(pool, diff, new_basic_val, &tab->val[leaving_b]) == 0ULL) {
    tab->oom_flag = 1u;
    return false;
  }
  if (qd_mul_rat(pool, theta, diff, inv_a) == 0ULL) { tab->oom_flag = 1u; return false; }

  qd_copy(&tab->val[leaving_b], new_basic_val);
  if (qd_add(pool, &tab->val[entering_nb], &tab->val[entering_nb], theta) == 0ULL) {
    tab->oom_flag = 1u;
    return false;
  }

  u32 clen = tab->col_len[entering_nb];
  const u32 *crows = reinterpret_cast<const u32 *>(tab->col_rows[entering_nb]);
  for (u32 i = 0u; i < clen; i = i + 1u) {
    u32 ri = crows[i];
    if (ri == row_r) { continue; }
    if (!lira_row_find_coeff(tab, ri, entering_nb, a_ie) || br_is_zero(a_ie)) { continue; }
    if (qd_mul_rat(pool, step, theta, a_ie) == 0ULL) { tab->oom_flag = 1u; return false; }
    u32 bi = tab->row_basic[ri];
    if (qd_add(pool, &tab->val[bi], &tab->val[bi], step) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
  }
  return lira_pivot_row_algebra(tab, row_r, entering_nb);
}

bool lra_assert_var_bound(LiraTableau *tab, u32 var_id, bool is_upper,
                          QDelta *bnd, u32 hyp_id, BigRat *mult) {
  if (tab->has_conflict != 0u) { return true; }
  BiPool *pool = tab->pool;
  QDelta *bnd_saved  = &tab->qd_scr[9];
  BigRat *mult_saved = &tab->rat_scr[21];
  qd_copy(bnd_saved, bnd);
  br_copy(mult_saved, mult);

  if (is_upper) {
    if (tab->has_ub[var_id] != static_cast<u8>(0u)) {
      i64 c_same = qd_cmp(pool, bnd_saved, &tab->ub[var_id]);
      if (c_same == -2) { tab->oom_flag = 1u; return false; }
      if (c_same >= 0) { return true; }
    }
    if (tab->has_lb[var_id] != static_cast<u8>(0u)) {
      i64 c_opp = qd_cmp(pool, bnd_saved, &tab->lb[var_id]);
      if (c_opp == -2) { tab->oom_flag = 1u; return false; }
      if (c_opp < 0) {
        tab->has_conflict = 1u;
        tab->conflict_basic_var = var_id;
        tab->n_conf = 0u;
        tab->stat_conflicts = tab->stat_conflicts + 1ULL;
        if (!lira_accum_orig_provenance(tab, tab->lb_hyp[var_id], &tab->lb_mult[var_id])) {
          return false;
        }
        return lira_accum_orig_provenance(tab, hyp_id, mult_saved);
      }
    }
  } else {
    if (tab->has_lb[var_id] != static_cast<u8>(0u)) {
      i64 c_same = qd_cmp(pool, bnd_saved, &tab->lb[var_id]);
      if (c_same == -2) { tab->oom_flag = 1u; return false; }
      if (c_same <= 0) { return true; }
    }
    if (tab->has_ub[var_id] != static_cast<u8>(0u)) {
      i64 c_opp = qd_cmp(pool, bnd_saved, &tab->ub[var_id]);
      if (c_opp == -2) { tab->oom_flag = 1u; return false; }
      if (c_opp > 0) {
        tab->has_conflict = 1u;
        tab->conflict_basic_var = var_id;
        tab->n_conf = 0u;
        tab->stat_conflicts = tab->stat_conflicts + 1ULL;
        if (!lira_accum_orig_provenance(tab, hyp_id, mult_saved)) { return false; }
        return lira_accum_orig_provenance(tab, tab->ub_hyp[var_id], &tab->ub_mult[var_id]);
      }
    }
  }

  if (tab->trail_len >= tab->cap_trail) {
    u32 oc = tab->cap_trail;
    u32 nc = oc * 2u;
    u64 np = grow_arr(tab->heap, reinterpret_cast<u64>(tab->bound_trail),
                      oc, nc, sizeof(BoundUndo));
    if (np == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->bound_trail = reinterpret_cast<BoundUndo *>(np);
    tab->cap_trail = nc;
  }

  BoundUndo *u = &tab->bound_trail[tab->trail_len];
  u->var_id = var_id;
  u->pad = 0u;
  if (is_upper) {
    u->side_and_has = 1u | (static_cast<u32>(tab->has_ub[var_id]) << 1u);
    qd_copy(&u->old_bound, &tab->ub[var_id]);
    u->old_hyp = tab->ub_hyp[var_id];
    br_copy(&u->old_mult, &tab->ub_mult[var_id]);
    tab->trail_len = tab->trail_len + 1u;

    tab->has_ub[var_id] = static_cast<u8>(1u);
    qd_copy(&tab->ub[var_id], bnd_saved);
    tab->ub_hyp[var_id] = hyp_id;
    br_copy(&tab->ub_mult[var_id], mult_saved);

    if (tab->var_is_basic[var_id] == static_cast<u8>(0u)) {
      i64 cv = qd_cmp(pool, &tab->val[var_id], &tab->ub[var_id]);
      if (cv == -2) { tab->oom_flag = 1u; return false; }
      if (cv > 0) { return lra_update_nonbasic(tab, var_id, &tab->ub[var_id]); }
    }
  } else {
    u->side_and_has = 0u | (static_cast<u32>(tab->has_lb[var_id]) << 1u);
    qd_copy(&u->old_bound, &tab->lb[var_id]);
    u->old_hyp = tab->lb_hyp[var_id];
    br_copy(&u->old_mult, &tab->lb_mult[var_id]);
    tab->trail_len = tab->trail_len + 1u;

    tab->has_lb[var_id] = static_cast<u8>(1u);
    qd_copy(&tab->lb[var_id], bnd_saved);
    tab->lb_hyp[var_id] = hyp_id;
    br_copy(&tab->lb_mult[var_id], mult_saved);

    if (tab->var_is_basic[var_id] == static_cast<u8>(0u)) {
      i64 cv = qd_cmp(pool, &tab->val[var_id], &tab->lb[var_id]);
      if (cv == -2) { tab->oom_flag = 1u; return false; }
      if (cv < 0) { return lra_update_nonbasic(tab, var_id, &tab->lb[var_id]); }
    }
  }
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lra_simplex_core "
#include \"sundance_p1_5_simplex.hpp\"

namespace sundance::lira {

bool lra_assert_hyp(LiraTableau *tab, u32 hyp_id) {
  if (hyp_id >= tab->n_hyps || tab->has_conflict != 0u) { return true; }
  BiPool *pool = tab->pool;
  LiraHyp *h = &tab->hyps[hyp_id];
  u32 nt = h->n_terms;
  u32 toff = h->term_off;

  if (nt == 0u) {
    u64 c0 = h->const_bi;
    bool c0_neg = bi_is_neg(pool, c0) != 0ULL;
    bool ok = false;
    if (h->kind == HYP_LE) { ok = (c0 == BI_ZERO) || c0_neg; }
    else if (h->kind == HYP_LT) { ok = (c0 != BI_ZERO) && c0_neg; }
    else { ok = (c0 == BI_ZERO); }
    if (ok) { return true; }

    BigRat *w = &tab->rat_scr[22];
    w->num = (h->kind == HYP_EQ && c0_neg) ? BI_NEG_ONE : BI_ONE;
    w->den = BI_ONE;
    tab->has_conflict = 1u;
    tab->conflict_basic_var = LIRA_NONE;
    tab->n_conf = 0u;
    tab->stat_conflicts = tab->stat_conflicts + 1ULL;
    return lira_accum_orig_provenance(tab, hyp_id, w);
  }

  u32 target_v = LIRA_NONE;
  u64 kappa = BI_ONE;
  if (nt == 1u) {
    target_v = tab->hyp_vars[toff];
    kappa = tab->hyp_coeffs[toff];
  } else {
    u64 g = BI_ZERO;
    for (u32 i = 0u; i < nt; i = i + 1u) {
      g = bi_gcd(pool, g, tab->hyp_coeffs[toff + i]);
      if (g == BI_OOM) { tab->oom_flag = 1u; return false; }
    }
    if (g == BI_ZERO) { g = BI_ONE; }
    bool lead_neg = bi_is_neg(pool, tab->hyp_coeffs[toff]) != 0ULL;
    kappa = lead_neg ? bi_neg(pool, g) : g;
    if (kappa == BI_OOM) { tab->oom_flag = 1u; return false; }

    if (!lira_tab_ensure_merge(tab, nt + 4u)) { return false; }
    for (u32 i = 0u; i < nt; i = i + 1u) {
      tab->merge_cols2[i] = tab->hyp_vars[toff + i];
      if (br_normalize(pool, &tab->merge_rats2[i], tab->hyp_coeffs[toff + i], kappa) == 0ULL) {
        tab->oom_flag = 1u;
        return false;
      }
    }
    target_v = lira_intern_slack(tab, tab->merge_cols2, tab->merge_rats2, nt);
    if (target_v == LIRA_NONE) { return false; }
  }

  u64 neg_c0 = bi_neg(pool, h->const_bi);
  if (neg_c0 == BI_OOM) { tab->oom_flag = 1u; return false; }
  BigRat *b_rat    = &tab->rat_scr[23];
  BigRat *pos_mult = &tab->rat_scr[24];
  BigRat *neg_mult = &tab->rat_scr[25];
  QDelta *bnd_qd   = &tab->qd_scr[10];

  if (br_normalize(pool, b_rat, neg_c0, kappa) == 0ULL) { tab->oom_flag = 1u; return false; }
  if (br_normalize(pool, pos_mult, BI_ONE, kappa) == 0ULL) { tab->oom_flag = 1u; return false; }
  if (br_normalize(pool, neg_mult, BI_NEG_ONE, kappa) == 0ULL) { tab->oom_flag = 1u; return false; }

  br_copy(&bnd_qd->rat, b_rat);
  br_set_zero(&bnd_qd->inf);

  if (h->kind == HYP_EQ) {
    if (!lra_assert_var_bound(tab, target_v, true, bnd_qd, hyp_id, pos_mult)) { return false; }
    if (tab->has_conflict != 0u) { return true; }
    br_copy(&bnd_qd->rat, b_rat);
    br_set_zero(&bnd_qd->inf);
    return lra_assert_var_bound(tab, target_v, false, bnd_qd, hyp_id, neg_mult);
  }

  bool kappa_neg = bi_is_neg(pool, kappa) != 0ULL;
  if (!kappa_neg) {
    if (h->kind == HYP_LT) {
      bnd_qd->inf.num = BI_NEG_ONE;
      bnd_qd->inf.den = BI_ONE;
    }
    return lra_assert_var_bound(tab, target_v, true, bnd_qd, hyp_id, pos_mult);
  }
  if (h->kind == HYP_LT) {
    bnd_qd->inf.num = BI_ONE;
    bnd_qd->inf.den = BI_ONE;
  }
  return lra_assert_var_bound(tab, target_v, false, bnd_qd, hyp_id, neg_mult);
}

bool lra_extract_row_conflict(LiraTableau *tab, u32 row_r, i32 viol_dir) {
  BiPool *pool = tab->pool;
  u32 bv = tab->row_basic[row_r];
  tab->has_conflict = 1u;
  tab->conflict_basic_var = bv;
  tab->n_conf = 0u;
  tab->stat_conflicts = tab->stat_conflicts + 1ULL;

  BigRat *term_w  = &tab->rat_scr[26];
  BigRat *neg_a   = &tab->rat_scr[27];

  if (viol_dir < 0) {
    // val[bv] < lb[bv]: +1*(lb_bv - bv) + sum_{a>0} a*(nb - ub_nb) + sum_{a<0} (-a)*(lb_nb - nb)
    if (!lira_accum_orig_provenance(tab, tab->lb_hyp[bv], &tab->lb_mult[bv])) { return false; }
    u32 rlen = tab->row_len[row_r];
    const u32 *cols = reinterpret_cast<const u32 *>(tab->row_cols[row_r]);
    BigRat *rats = reinterpret_cast<BigRat *>(tab->row_coeffs[row_r]);
    for (u32 k = 0u; k < rlen; k = k + 1u) {
      u32 nb = cols[k];
      if (br_is_pos(pool, &rats[k])) {
        if (br_mul(pool, term_w, &rats[k], &tab->ub_mult[nb]) == 0ULL) {
          tab->oom_flag = 1u;
          return false;
        }
        if (!lira_accum_orig_provenance(tab, tab->ub_hyp[nb], term_w)) { return false; }
      } else if (br_is_neg(pool, &rats[k])) {
        if (!br_neg(pool, neg_a, &rats[k])) { tab->oom_flag = 1u; return false; }
        if (br_mul(pool, term_w, neg_a, &tab->lb_mult[nb]) == 0ULL) {
          tab->oom_flag = 1u;
          return false;
        }
        if (!lira_accum_orig_provenance(tab, tab->lb_hyp[nb], term_w)) { return false; }
      }
    }
    return true;
  }

  // val[bv] > ub[bv]: +1*(bv - ub_bv) + sum_{a<0} (-a)*(nb - ub_nb) + sum_{a>0} a*(lb_nb - nb)
  if (!lira_accum_orig_provenance(tab, tab->ub_hyp[bv], &tab->ub_mult[bv])) { return false; }
  u32 rlen = tab->row_len[row_r];
  const u32 *cols = reinterpret_cast<const u32 *>(tab->row_cols[row_r]);
  BigRat *rats = reinterpret_cast<BigRat *>(tab->row_coeffs[row_r]);
  for (u32 k = 0u; k < rlen; k = k + 1u) {
    u32 nb = cols[k];
    if (br_is_neg(pool, &rats[k])) {
      if (!br_neg(pool, neg_a, &rats[k])) { tab->oom_flag = 1u; return false; }
      if (br_mul(pool, term_w, neg_a, &tab->ub_mult[nb]) == 0ULL) {
        tab->oom_flag = 1u;
        return false;
      }
      if (!lira_accum_orig_provenance(tab, tab->ub_hyp[nb], term_w)) { return false; }
    } else if (br_is_pos(pool, &rats[k])) {
      if (br_mul(pool, term_w, &rats[k], &tab->lb_mult[nb]) == 0ULL) {
        tab->oom_flag = 1u;
        return false;
      }
      if (!lira_accum_orig_provenance(tab, tab->lb_hyp[nb], term_w)) { return false; }
    }
  }
  return true;
}

bool lra_materialize_model(LiraTableau *tab) {
  BiPool *pool = tab->pool;
  BigRat *d_star  = &tab->rat_scr[28];
  BigRat *r_diff  = &tab->rat_scr[29];
  BigRat *i_diff  = &tab->rat_scr[30];
  BigRat *cand    = &tab->rat_scr[31];
  BigRat *half_r  = &tab->rat_scr[32];
  BigRat *scaled  = &tab->rat_scr[33];

  br_set_one(d_star);
  if (br_from_i64_pair(pool, half_r, 1, 2) == 0ULL) { tab->oom_flag = 1u; return false; }

  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
    if (tab->has_ub[v] != static_cast<u8>(0u)) {
      i64 cr = br_cmp(pool, &tab->val[v].rat, &tab->ub[v].rat);
      if (cr == -2) { tab->oom_flag = 1u; return false; }
      if (cr < 0) {
        if (br_sub(pool, i_diff, &tab->val[v].inf, &tab->ub[v].inf) == 0ULL) {
          tab->oom_flag = 1u;
          return false;
        }
        if (br_is_pos(pool, i_diff)) {
          if (br_sub(pool, r_diff, &tab->ub[v].rat, &tab->val[v].rat) == 0ULL) {
            tab->oom_flag = 1u;
            return false;
          }
          if (br_div(pool, cand, r_diff, i_diff) == 0ULL) { tab->oom_flag = 1u; return false; }
          if (!br_is_zero(&tab->ub[v].inf)) {
            if (br_mul(pool, cand, cand, half_r) == 0ULL) { tab->oom_flag = 1u; return false; }
          }
          if (br_is_pos(pool, cand) && br_cmp(pool, cand, d_star) < 0) {
            br_copy(d_star, cand);
          }
        }
      }
    }
    if (tab->has_lb[v] != static_cast<u8>(0u)) {
      i64 cr = br_cmp(pool, &tab->val[v].rat, &tab->lb[v].rat);
      if (cr == -2) { tab->oom_flag = 1u; return false; }
      if (cr > 0) {
        if (br_sub(pool, i_diff, &tab->lb[v].inf, &tab->val[v].inf) == 0ULL) {
          tab->oom_flag = 1u;
          return false;
        }
        if (br_is_pos(pool, i_diff)) {
          if (br_sub(pool, r_diff, &tab->val[v].rat, &tab->lb[v].rat) == 0ULL) {
            tab->oom_flag = 1u;
            return false;
          }
          if (br_div(pool, cand, r_diff, i_diff) == 0ULL) { tab->oom_flag = 1u; return false; }
          if (!br_is_zero(&tab->lb[v].inf)) {
            if (br_mul(pool, cand, cand, half_r) == 0ULL) { tab->oom_flag = 1u; return false; }
          }
          if (br_is_pos(pool, cand) && br_cmp(pool, cand, d_star) < 0) {
            br_copy(d_star, cand);
          }
        }
      }
    }
  }

  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
    if (br_mul(pool, scaled, &tab->val[v].inf, d_star) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
    if (br_add(pool, &tab->model_val[v], &tab->val[v].rat, scaled) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
  }
  return lira_eq_elim_reconstruct_model(tab);
}

// Whether non-basic `nb` may move up (`up`) or down within its bounds: 1 yes, 0 no, -1 OOM.
static inline i32 lra_nb_can_move(LiraTableau *tab, u32 nb, bool up) {
  if (up) {
    if (tab->has_ub[nb] == static_cast<u8>(0u)) { return 1; }
    i64 c = qd_cmp(tab->pool, &tab->val[nb], &tab->ub[nb]);
    if (c == -2) { return -1; }
    return (c < 0) ? 1 : 0;
  }
  if (tab->has_lb[nb] == static_cast<u8>(0u)) { return 1; }
  i64 c = qd_cmp(tab->pool, &tab->val[nb], &tab->lb[nb]);
  if (c == -2) { return -1; }
  return (c > 0) ? 1 : 0;
}

// Feasibility only: `lira_bb_solve` materializes `model_val[]` when it returns SAT.
u64 lra_simplex_check(LiraTableau *tab, u32 max_pivots) {
  if (tab->oom_flag != 0u) { return LIRA_UNKNOWN; }
  if (tab->has_conflict != 0u) { return LIRA_UNSAT; }
  BiPool *pool = tab->pool;

  u32 pivots = 0u;
  while (true) {
    u32 viol_b = LIRA_NONE;
    i32 viol_dir = 0;
    for (u32 b = 0u; b < tab->n_vars; b = b + 1u) {
      if (tab->var_is_basic[b] == static_cast<u8>(0u)) { continue; }
      if (tab->has_lb[b] != static_cast<u8>(0u)) {
        i64 cl = qd_cmp(pool, &tab->val[b], &tab->lb[b]);
        if (cl == -2) { tab->oom_flag = 1u; return LIRA_UNKNOWN; }
        if (cl < 0) {
          viol_b = b;
          viol_dir = -1;
          break;
        }
      }
      if (tab->has_ub[b] != static_cast<u8>(0u)) {
        i64 cu = qd_cmp(pool, &tab->val[b], &tab->ub[b]);
        if (cu == -2) { tab->oom_flag = 1u; return LIRA_UNKNOWN; }
        if (cu > 0) {
          viol_b = b;
          viol_dir = 1;
          break;
        }
      }
    }

    if (viol_b == LIRA_NONE) { return LIRA_SAT; }

    u32 r = tab->var_row[viol_b];
    u32 rlen = tab->row_len[r];
    const u32 *cols = reinterpret_cast<const u32 *>(tab->row_cols[r]);
    BigRat *rats = reinterpret_cast<BigRat *>(tab->row_coeffs[r]);
    u32 entering = LIRA_NONE;
    // Sparsest eligible column (a pivot rewrites each of its rows) for the first `n_rows`
    // pivots, then Bland's minimum index (rows are sorted) to guarantee termination.
    bool bland = pivots >= tab->n_rows;
    u32 best_len = 0u;

    for (u32 k = 0u; k < rlen; k = k + 1u) {
      u32 nb = cols[k];
      bool a_pos = br_is_pos(pool, &rats[k]);
      if (!a_pos && !br_is_neg(pool, &rats[k])) { continue; }
      i32 ok = lra_nb_can_move(tab, nb, (viol_dir < 0) == a_pos);
      if (ok < 0) { tab->oom_flag = 1u; return LIRA_UNKNOWN; }
      if (ok == 0) { continue; }
      if (bland) { entering = nb; break; }
      u32 len = tab->col_len[nb];
      if (entering == LIRA_NONE || len < best_len) {
        entering = nb;
        best_len = len;
      }
    }

    if (entering == LIRA_NONE) {
      if (!lra_extract_row_conflict(tab, r, viol_dir)) { return LIRA_UNKNOWN; }
      return LIRA_UNSAT;
    }

    if (pivots >= max_pivots) { return LIRA_UNKNOWN; }
    QDelta *target_bnd = (viol_dir < 0) ? &tab->lb[viol_b] : &tab->ub[viol_b];
    if (!lra_pivot_and_update(tab, r, entering, target_bnd)) { return LIRA_UNKNOWN; }
    pivots = pivots + 1u;
  }
}

} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.LraSimplex`. -/
def lraSimplexFns : List Fn :=
  lra_bounds_trail_fns ++ lra_simplex_core_fns

theorem lraSimplexFns_wf : ∀ f ∈ lraSimplexFns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact lra_bounds_trail_fns_wf f h
  · exact lra_simplex_core_fns_wf f h

end

#guard lraSimplexFns.length > 0
#guard (lraSimplexFns.map Fn.name).eraseDups.length == lraSimplexFns.length

end LeanQbe.T.Examples.Sundance.Src.LraSimplex
