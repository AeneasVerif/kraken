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
bool idl_decode_hyp(LiraTableau *tab, u32 hyp_id);
bool idl_sync_nodes(LiraTableau *tab);
bool idl_ensure_conf_cap(LiraTableau *tab, u32 need);
i32  idl_extract_cycle_conflict(LiraTableau *tab, u32 start_node, u32 edge_bound);
i32  idl_recenter_potentials(LiraTableau *tab);
bool lra_idl_fallback_to_tableau(LiraTableau *tab);
bool lra_idl_can_keep_int_model(const LiraTableau *tab);
i32  lra_idl_check(LiraTableau *tab);
bool lra_idl_materialize_model(LiraTableau *tab);
u64  farkas_try_emit_unit_lfk1(LiraTableau *tab, const u32 *hyp_ids, const BigRat *weights,
                               u32 n_entries, u8 *dst, u64 dst_cap);
bool lra_extract_row_conflict(LiraTableau *tab, u32 row_r, i32 viol_dir);
bool lra_materialize_model(LiraTableau *tab);
u64 lra_simplex_check(LiraTableau *tab, u32 max_pivots);

static inline bool idl_lex_lt(i64 d1, i64 e1, i64 d2, i64 e2) {
  return (d1 < d2) || (d1 == d2 && e1 < e2);
}

static inline u32 idl_next_stamp(LiraTableau *tab) {
  if (tab->idl_stamp_gen >= 0x7FFFFFF0u) {
    for (u32 i = 0u; i < tab->idl_n_nodes; i = i + 1u) {
      tab->idl_seen_stamp[i] = 0u;
    }
    tab->idl_stamp_gen = 1u;
  } else {
    tab->idl_stamp_gen = tab->idl_stamp_gen + 1u;
  }
  return tab->idl_stamp_gen;
}

static inline u32 idl_level_of_trail_idx(const LiraTableau *tab, u32 t_idx) {
  for (u32 lvl = 0u; lvl < tab->decision_level; lvl = lvl + 1u) {
    if (t_idx < tab->idl_level_lim[lvl]) { return lvl; }
  }
  return tab->decision_level;
}

static inline void lra_mark_conflict_at(LiraTableau *tab, u32 clvl) {
  tab->has_conflict = 1u;
  tab->idl_lfk_meta[3u] = clvl + 1u;
}

static inline void lra_clear_conflict_if_below(LiraTableau *tab, u32 target_lvl) {
  u32 cl1 = tab->idl_lfk_meta[3u];
  if (cl1 == 0u || target_lvl + 1u < cl1) {
    tab->has_conflict = 0u;
    tab->has_gcd_conflict = 0u;
    tab->idl_lfk_meta[3u] = 0u;
    tab->n_conf = 0u;
  }
}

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

static bool lra_push_level_tableau(LiraTableau *tab) {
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

static void lra_backtrack_tableau(LiraTableau *tab, u32 target_lvl) {
  if (target_lvl >= tab->decision_level) {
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
  lra_clear_conflict_if_below(tab, target_lvl);
}

bool lra_push_level(LiraTableau *tab) {
  if (tab->idl_mode == 0u) { return lra_push_level_tableau(tab); }
  if (!lira_idl_ensure_levels(tab, tab->decision_level + 2u)) { return false; }
  tab->idl_level_lim[tab->decision_level] = tab->idl_trail_len;
  tab->decision_level = tab->decision_level + 1u;
  return true;
}

void lra_backtrack(LiraTableau *tab, u32 target_lvl) {
  if (tab->idl_mode == 0u) {
    lra_backtrack_tableau(tab, target_lvl);
    return;
  }
  if (target_lvl >= tab->decision_level) {
    return;
  }
  u32 lim = tab->idl_level_lim[target_lvl];
  if (tab->idl_checked_len > lim) {
    u32 target_edges = tab->idl_trail_eoff[lim];
    while (tab->idl_n_edges > target_edges) {
      tab->idl_n_edges = tab->idl_n_edges - 1u;
      IdlEdge *e = &tab->idl_edges[tab->idl_n_edges];
      tab->idl_adj_head[e->src] = e->next_adj;
      if (e->strict_eps < 0 && tab->idl_has_strict > 0u) {
        tab->idl_has_strict = tab->idl_has_strict - 1u;
      }
    }
    tab->idl_checked_len = lim;
  }
  tab->idl_trail_len = lim;
  tab->decision_level = target_lvl;
  lra_clear_conflict_if_below(tab, target_lvl);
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
        lra_mark_conflict_at(tab, tab->decision_level);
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
        lra_mark_conflict_at(tab, tab->decision_level);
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

def lraBoundsTrailFns : List Fn := lra_bounds_trail_fns

cpp0_decl! (wf := true, prune_inline := true) lra_idl_base "
#include \"sundance_p1_5_simplex.hpp\"

namespace sundance::lira {

static inline bool idl_unpack_i64_lim(LiraTableau *tab, u64 bi, u64 max_mag) {
  if (bi == BI_ZERO) {
    tab->limb_scr[194u] = 0ULL;
    return true;
  }
  if (bi_limb_len(tab->pool, bi) > 1ULL) { return false; }
  u64 hdr = bi_unpack_mag(tab->pool, bi, &tab->limb_scr[192u]);
  u64 mag = tab->limb_scr[192u];
  if ((hdr >> 1ULL) > 1ULL || mag > max_mag) { return false; }
  i64 val = ((hdr & 1ULL) != 0ULL) ? -static_cast<i64>(mag) : static_cast<i64>(mag);
  tab->limb_scr[194u] = static_cast<u64>(val);
  return true;
}

// Decodes `hyp_id` as unit-coeff difference logic (`x_u - x_v + c0 {<=,<,=} 0` with node `0 = 0`).
// Writes `u_node` to `col_snap[8]`, `v_node` to `col_snap[9]`, and `c0` to `limb_scr[194]`.
bool idl_decode_hyp(LiraTableau *tab, u32 hyp_id) {
  if (tab->n_elim != 0u || hyp_id >= tab->n_hyps || tab->prov_len[hyp_id] != 1u) { return false; }
  const ProvEntry *pe = &tab->prov_pool[tab->prov_off[hyp_id]];
  if (pe->orig_hyp != hyp_id || pe->mult.num != BI_ONE || pe->mult.den != BI_ONE) { return false; }
  const LiraHyp *h = &tab->hyps[hyp_id];
  if (h->kind > HYP_EQ || h->n_terms > 2u) { return false; }
  if (!idl_unpack_i64_lim(tab, h->const_bi, static_cast<u64>(IDL_COEFF_LIM))) { return false; }
  if (h->n_terms == 0u) {
    tab->col_snap[8u] = LIRA_NONE;
    tab->col_snap[9u] = LIRA_NONE;
    return true;
  }
  u32 toff = h->term_off;
  if (h->n_terms == 1u) {
    u32 v0 = tab->hyp_vars[toff];
    u64 a0 = tab->hyp_coeffs[toff];
    if (v0 >= tab->n_vars || tab->var_is_orig[v0] == static_cast<u8>(0u)) { return false; }
    if (a0 == BI_ONE) {
      tab->col_snap[8u] = v0 + 1u;
      tab->col_snap[9u] = 0u;
      return true;
    }
    if (a0 == BI_NEG_ONE) {
      tab->col_snap[8u] = 0u;
      tab->col_snap[9u] = v0 + 1u;
      return true;
    }
    return false;
  }
  u32 v0 = tab->hyp_vars[toff];
  u32 v1 = tab->hyp_vars[toff + 1u];
  u64 a0 = tab->hyp_coeffs[toff];
  u64 a1 = tab->hyp_coeffs[toff + 1u];
  if (v0 >= tab->n_vars || v1 >= tab->n_vars || v0 == v1 ||
      tab->var_is_orig[v0] == static_cast<u8>(0u) ||
      tab->var_is_orig[v1] == static_cast<u8>(0u)) {
    return false;
  }
  if (a0 == BI_ONE && a1 == BI_NEG_ONE) {
    tab->col_snap[8u] = v0 + 1u;
    tab->col_snap[9u] = v1 + 1u;
    return true;
  }
  if (a0 == BI_NEG_ONE && a1 == BI_ONE) {
    tab->col_snap[8u] = v1 + 1u;
    tab->col_snap[9u] = v0 + 1u;
    return true;
  }
  return false;
}

bool idl_sync_nodes(LiraTableau *tab) {
  u32 need = tab->n_vars + 1u;
  if (!lira_idl_ensure_nodes(tab, need)) { return false; }
  u32 old_n = tab->idl_n_nodes;
  if (old_n == 0u) {
    for (u32 i = 0u; i < need; i = i + 1u) {
      tab->idl_d[i] = 0LL;
      tab->idl_eps[i] = 0LL;
      tab->idl_adj_head[i] = LIRA_NONE;
      tab->idl_pred_edge[i] = LIRA_NONE;
      tab->idl_seen_stamp[i] = 0u;
      tab->idl_in_q[i] = static_cast<u8>(0u);
    }
    tab->idl_n_nodes = need;
    return true;
  }
  if (need > old_n) {
    i64 d0 = tab->idl_d[0u];
    i64 e0 = tab->idl_eps[0u];
    for (u32 i = old_n; i < need; i = i + 1u) {
      tab->idl_d[i] = d0;
      tab->idl_eps[i] = e0;
      tab->idl_adj_head[i] = LIRA_NONE;
      tab->idl_pred_edge[i] = LIRA_NONE;
      tab->idl_seen_stamp[i] = 0u;
      tab->idl_in_q[i] = static_cast<u8>(0u);
    }
    tab->idl_n_nodes = need;
  }
  return true;
}

bool idl_ensure_conf_cap(LiraTableau *tab, u32 need) {
  if (need <= tab->cap_conf) { return true; }
  u32 oc = tab->cap_conf;
  u32 nc = (oc < 64u) ? 64u : oc;
  while (nc < need) { nc = nc * 2u; }
  C0Heap *h = tab->heap;
  u64 ph = grow_arr(h, reinterpret_cast<u64>(tab->conf_hyps), oc, nc, 4ULL);
  if (ph == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->conf_hyps = reinterpret_cast<u32 *>(ph);
  u64 pw = grow_arr(h, reinterpret_cast<u64>(tab->conf_weights), oc, nc, sizeof(BigRat));
  if (pw == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->conf_weights = reinterpret_cast<BigRat *>(pw);
  tab->cap_conf = nc;
  return true;
}

// Walks `idl_pred_node` / `idl_pred_edge` from `start_node` to the first repeated vertex,
// extracting a simple elementary negative cycle with unit weights (`+1` or `-1` on `HYP_EQ`).
// Returns: 20 on recorded conflict, 0 on OOM, -1 on unexpected non-negative cycle (fallback).
i32 idl_extract_cycle_conflict(LiraTableau *tab, u32 start_node, u32 edge_bound) {
  u32 n_nodes = tab->idl_n_nodes;
  if (!lira_tab_ensure_merge(tab, n_nodes + 8u)) { return 0; }
  u32 *path_edges = tab->merge_cols2;
  u32 stamp = idl_next_stamp(tab);
  u32 cur = start_node;
  u32 len = 0u;
  while (len <= n_nodes) {
    if (cur >= n_nodes) { return -1; }
    if (tab->idl_seen_stamp[cur] == stamp) {
      u32 cyc_start = tab->idl_hop_len[cur];
      if (cyc_start >= len) { return -1; }
      u32 cyc_len = len - cyc_start;
      i64 sum_w = 0LL;
      i64 sum_s = 0LL;
      for (u32 k = cyc_start; k < len; k = k + 1u) {
        u32 ei = path_edges[k];
        if (ei >= edge_bound) { return -1; }
        const IdlEdge *ce = &tab->idl_edges[ei];
        sum_w = sum_w + ce->weight;
        sum_s = sum_s + static_cast<i64>(ce->strict_eps);
        if (sum_w < -IDL_DIST_LIM || sum_w > IDL_DIST_LIM) { return -1; }
      }
      if (!idl_lex_lt(sum_w, sum_s, 0LL, 0LL)) { return -1; }
      if (!idl_ensure_conf_cap(tab, cyc_len)) { return 0; }
      u32 clvl = (tab->idl_checked_len < tab->idl_trail_len)
        ? idl_level_of_trail_idx(tab, tab->idl_checked_len) : tab->decision_level;
      lra_mark_conflict_at(tab, clvl);
      tab->has_gcd_conflict = 0u;
      tab->gcd_div_bi = BI_ZERO;
      tab->conflict_basic_var = LIRA_NONE;
      tab->n_conf = 0u;
      tab->stat_conflicts = tab->stat_conflicts + 1ULL;
      for (u32 k = len; k > cyc_start; k = k - 1u) {
        const IdlEdge *ce = &tab->idl_edges[path_edges[k - 1u]];
        u32 pos = tab->n_conf;
        tab->conf_hyps[pos] = ce->hyp_id;
        tab->conf_weights[pos].num = (ce->mult_sgn < 0) ? BI_NEG_ONE : BI_ONE;
        tab->conf_weights[pos].den = BI_ONE;
        tab->n_conf = pos + 1u;
      }
      return 20;
    }
    u32 pe = tab->idl_pred_edge[cur];
    if (pe >= edge_bound) { return -1; }
    tab->idl_seen_stamp[cur] = stamp;
    tab->idl_hop_len[cur] = len;
    path_edges[len] = pe;
    len = len + 1u;
    cur = tab->idl_pred_node[cur];
  }
  return -1;
}

// Re-centers `(idl_d, idl_eps)` from `(0, 0)` across all currently linked edges.
// Returns: 10 if feasible, 20 if negative cycle extracted, 0 on OOM, -1 on `i64` overflow.
i32 idl_recenter_potentials(LiraTableau *tab) {
  u32 n_nodes = tab->idl_n_nodes;
  u32 q_mask = tab->idl_cap_nodes - 1u;
  for (u32 i = 0u; i < n_nodes; i = i + 1u) {
    tab->idl_d[i] = 0LL;
    tab->idl_eps[i] = 0LL;
    tab->idl_hop_len[i] = 0u;
    tab->idl_pred_edge[i] = LIRA_NONE;
    tab->idl_queue[i] = i;
    tab->idl_in_q[i] = static_cast<u8>(1u);
  }
  u32 q_head = 0u;
  u32 q_tail = n_nodes & q_mask;
  while (q_head != q_tail) {
    u32 x = tab->idl_queue[q_head];
    q_head = (q_head + 1u) & q_mask;
    tab->idl_in_q[x] = static_cast<u8>(0u);
    i64 dx = tab->idl_d[x];
    i64 ex = tab->idl_eps[x];
    u32 hx = tab->idl_hop_len[x];
    for (u32 ei = tab->idl_adj_head[x]; ei != LIRA_NONE; ei = tab->idl_edges[ei].next_adj) {
      const IdlEdge *ed = &tab->idl_edges[ei];
      u32 y = ed->dst;
      i64 nd = dx + ed->weight;
      i64 ne = ex + static_cast<i64>(ed->strict_eps);
      if (!idl_lex_lt(nd, ne, tab->idl_d[y], tab->idl_eps[y])) { continue; }
      if (nd < -IDL_DIST_LIM || nd > IDL_DIST_LIM ||
          ne < -IDL_EPS_LIM || ne > IDL_EPS_LIM) {
        while (q_head != q_tail) {
          tab->idl_in_q[tab->idl_queue[q_head]] = static_cast<u8>(0u);
          q_head = (q_head + 1u) & q_mask;
        }
        return -1;
      }
      tab->idl_d[y] = nd;
      tab->idl_eps[y] = ne;
      tab->idl_pred_node[y] = x;
      tab->idl_pred_edge[y] = ei;
      tab->idl_hop_len[y] = hx + 1u;
      if (hx + 1u >= n_nodes) {
        while (q_head != q_tail) {
          tab->idl_in_q[tab->idl_queue[q_head]] = static_cast<u8>(0u);
          q_head = (q_head + 1u) & q_mask;
        }
        return idl_extract_cycle_conflict(tab, y, tab->idl_n_edges);
      }
      if (tab->idl_in_q[y] == static_cast<u8>(0u)) {
        tab->idl_in_q[y] = static_cast<u8>(1u);
        tab->idl_queue[q_tail] = y;
        q_tail = (q_tail + 1u) & q_mask;
      }
    }
  }
  tab->idl_pot_dirty = 0u;
  return 10;
}

} // namespace sundance::lira
"

def lraIdlBaseFns : List Fn := lra_idl_base_fns

cpp0_decl! (wf := true, prune_inline := true) lra_idl_spfa "
#include \"sundance_p1_5_simplex.hpp\"

namespace sundance::lira {

// Cotton-Maler single-edge incremental SPFA on candidate `tab->idl_edges[e0_idx]`.
// Returns: 10 (committed & feasible), 20 (negative cycle recorded, potentials rolled back),
// 0 (OOM), -1 (fallback), or -2 (potential drift > limit -> caller runs recenter).
static i32 idl_propagate_one_edge(LiraTableau *tab, u32 e0_idx) {
  IdlEdge *e0 = &tab->idl_edges[e0_idx];
  u32 v0 = e0->src;
  u32 u0 = e0->dst;
  i64 cand_d = tab->idl_d[v0] + e0->weight;
  i64 cand_e = tab->idl_eps[v0] + static_cast<i64>(e0->strict_eps);
  if (cand_d < -IDL_DIST_LIM || cand_d > IDL_DIST_LIM ||
      cand_e < -IDL_EPS_LIM || cand_e > IDL_EPS_LIM) {
    return -2;
  }
  if (!idl_lex_lt(cand_d, cand_e, tab->idl_d[u0], tab->idl_eps[u0])) {
    e0->next_adj = tab->idl_adj_head[v0];
    tab->idl_adj_head[v0] = e0_idx;
    if (e0->strict_eps < 0) { tab->idl_has_strict = tab->idl_has_strict + 1u; }
    tab->idl_n_edges = e0_idx + 1u;
    return 10;
  }
  if (u0 == v0) {
    tab->idl_pred_node[v0] = v0;
    tab->idl_pred_edge[v0] = e0_idx;
    return idl_extract_cycle_conflict(tab, v0, e0_idx + 1u);
  }

  u32 stamp = idl_next_stamp(tab);
  tab->idl_seen_stamp[u0] = stamp;
  tab->idl_undo_nodes[0u] = u0;
  tab->idl_undo_d[0u] = tab->idl_d[u0];
  tab->idl_undo_eps[0u] = tab->idl_eps[u0];
  u32 n_undo = 1u;

  tab->idl_d[u0] = cand_d;
  tab->idl_eps[u0] = cand_e;
  tab->idl_pred_node[u0] = v0;
  tab->idl_pred_edge[u0] = e0_idx;
  tab->idl_hop_len[u0] = 1u;

  u32 q_mask = tab->idl_cap_nodes - 1u;
  u32 n_nodes = tab->idl_n_nodes;
  tab->idl_queue[0u] = u0;
  tab->idl_in_q[u0] = static_cast<u8>(1u);
  u32 q_head = 0u;
  u32 q_tail = 1u;

  while (q_head != q_tail) {
    u32 x = tab->idl_queue[q_head];
    q_head = (q_head + 1u) & q_mask;
    tab->idl_in_q[x] = static_cast<u8>(0u);
    i64 dx = tab->idl_d[x];
    i64 ex = tab->idl_eps[x];
    u32 hx = tab->idl_hop_len[x];
    for (u32 ei = tab->idl_adj_head[x]; ei != LIRA_NONE; ei = tab->idl_edges[ei].next_adj) {
      const IdlEdge *ed = &tab->idl_edges[ei];
      u32 y = ed->dst;
      i64 nd = dx + ed->weight;
      i64 ne = ex + static_cast<i64>(ed->strict_eps);
      if (!idl_lex_lt(nd, ne, tab->idl_d[y], tab->idl_eps[y])) { continue; }
      if (nd < -IDL_DIST_LIM || nd > IDL_DIST_LIM ||
          ne < -IDL_EPS_LIM || ne > IDL_EPS_LIM) {
        while (q_head != q_tail) {
          tab->idl_in_q[tab->idl_queue[q_head]] = static_cast<u8>(0u);
          q_head = (q_head + 1u) & q_mask;
        }
        for (u32 u = 0u; u < n_undo; u = u + 1u) {
          u32 nd_u = tab->idl_undo_nodes[u];
          tab->idl_d[nd_u] = tab->idl_undo_d[u];
          tab->idl_eps[nd_u] = tab->idl_undo_eps[u];
        }
        return -2;
      }
      if (tab->idl_seen_stamp[y] != stamp) {
        tab->idl_seen_stamp[y] = stamp;
        tab->idl_undo_nodes[n_undo] = y;
        tab->idl_undo_d[n_undo] = tab->idl_d[y];
        tab->idl_undo_eps[n_undo] = tab->idl_eps[y];
        n_undo = n_undo + 1u;
      }
      tab->idl_d[y] = nd;
      tab->idl_eps[y] = ne;
      tab->idl_pred_node[y] = x;
      tab->idl_pred_edge[y] = ei;
      tab->idl_hop_len[y] = hx + 1u;
      if (y == v0 || hx + 1u > n_nodes) {
        while (q_head != q_tail) {
          tab->idl_in_q[tab->idl_queue[q_head]] = static_cast<u8>(0u);
          q_head = (q_head + 1u) & q_mask;
        }
        i32 rc_c = idl_extract_cycle_conflict(tab, y, e0_idx + 1u);
        for (u32 u = 0u; u < n_undo; u = u + 1u) {
          u32 nd_u = tab->idl_undo_nodes[u];
          tab->idl_d[nd_u] = tab->idl_undo_d[u];
          tab->idl_eps[nd_u] = tab->idl_undo_eps[u];
        }
        return rc_c;
      }
      if (tab->idl_in_q[y] == static_cast<u8>(0u)) {
        tab->idl_in_q[y] = static_cast<u8>(1u);
        tab->idl_queue[q_tail] = y;
        q_tail = (q_tail + 1u) & q_mask;
      }
    }
  }
  e0->next_adj = tab->idl_adj_head[v0];
  tab->idl_adj_head[v0] = e0_idx;
  if (e0->strict_eps < 0) { tab->idl_has_strict = tab->idl_has_strict + 1u; }
  tab->idl_n_edges = e0_idx + 1u;
  return 10;
}

static i32 idl_try_commit_edge(LiraTableau *tab, u32 e0_idx) {
  i32 r = idl_propagate_one_edge(tab, e0_idx);
  if (r != -2) { return r; }
  IdlEdge *e0 = &tab->idl_edges[e0_idx];
  e0->next_adj = tab->idl_adj_head[e0->src];
  tab->idl_adj_head[e0->src] = e0_idx;
  if (e0->strict_eps < 0) { tab->idl_has_strict = tab->idl_has_strict + 1u; }
  tab->idl_n_edges = e0_idx + 1u;
  i32 rr = idl_recenter_potentials(tab);
  if (rr == 10) { return 10; }
  tab->idl_n_edges = e0_idx;
  tab->idl_adj_head[e0->src] = e0->next_adj;
  if (e0->strict_eps < 0 && tab->idl_has_strict > 0u) {
    tab->idl_has_strict = tab->idl_has_strict - 1u;
  }
  tab->idl_pot_dirty = 1u;
  return rr;
}

i32 lra_idl_check(LiraTableau *tab) {
  if (tab->oom_flag != 0u) { return 0; }
  if (tab->has_conflict != 0u) { return 20; }
  if (!idl_sync_nodes(tab)) { return 0; }
  if (tab->idl_pot_dirty != 0u) {
    i32 rp = idl_recenter_potentials(tab);
    if (rp != 10) { return rp; }
  }
  while (tab->idl_checked_len < tab->idl_trail_len) {
    u32 t = tab->idl_checked_len;
    u32 hid = tab->idl_trail[t];
    if (!idl_decode_hyp(tab, hid)) { return -1; }
    const LiraHyp *h = &tab->hyps[hid];
    i64 c0 = static_cast<i64>(tab->limb_scr[194u]);
    u32 u_node = tab->col_snap[8u];
    u32 v_node = tab->col_snap[9u];
    tab->idl_trail_eoff[t] = tab->idl_n_edges;
    tab->idl_trail_ecnt[t] = static_cast<u8>(0u);

    if (h->n_terms == 0u) {
      bool ok = (h->kind == HYP_LE) ? (c0 <= 0LL)
              : ((h->kind == HYP_LT) ? (c0 < 0LL) : (c0 == 0LL));
      if (ok) {
        tab->idl_checked_len = t + 1u;
        continue;
      }
      if (!idl_ensure_conf_cap(tab, 4u)) { return 0; }
      lra_mark_conflict_at(tab, idl_level_of_trail_idx(tab, t));
      tab->has_gcd_conflict = 0u;
      tab->gcd_div_bi = BI_ZERO;
      tab->conflict_basic_var = LIRA_NONE;
      tab->n_conf = 1u;
      tab->conf_hyps[0u] = hid;
      tab->conf_weights[0u].num = (h->kind == HYP_EQ && c0 < 0LL) ? BI_NEG_ONE : BI_ONE;
      tab->conf_weights[0u].den = BI_ONE;
      tab->stat_conflicts = tab->stat_conflicts + 1ULL;
      return 20;
    }

    if (!lira_idl_ensure_edges(tab, tab->idl_n_edges + 2u)) { return 0; }
    u32 e1_idx = tab->idl_n_edges;
    IdlEdge *e1 = &tab->idl_edges[e1_idx];
    e1->weight = -c0;
    e1->strict_eps = (h->kind == HYP_LT) ? -1 : 0;
    e1->mult_sgn = 1;
    e1->src = v_node;
    e1->dst = u_node;
    e1->hyp_id = hid;
    e1->next_adj = LIRA_NONE;
    i32 r1 = idl_try_commit_edge(tab, e1_idx);
    if (r1 != 10) { return r1; }

    if (h->kind == HYP_EQ) {
      u32 e2_idx = tab->idl_n_edges;
      IdlEdge *e2 = &tab->idl_edges[e2_idx];
      e2->weight = c0;
      e2->strict_eps = 0;
      e2->mult_sgn = -1;
      e2->src = u_node;
      e2->dst = v_node;
      e2->hyp_id = hid;
      e2->next_adj = LIRA_NONE;
      i32 r2 = idl_try_commit_edge(tab, e2_idx);
      if (r2 != 10) {
        tab->idl_n_edges = e1_idx;
        tab->idl_adj_head[v_node] = tab->idl_edges[e1_idx].next_adj;
        return r2;
      }
      tab->idl_trail_ecnt[t] = static_cast<u8>(2u);
    } else {
      tab->idl_trail_ecnt[t] = static_cast<u8>(1u);
    }
    tab->idl_checked_len = t + 1u;
  }
  return 10;
}

} // namespace sundance::lira
"

def lraIdlSpfaFns : List Fn := lra_idl_spfa_fns

cpp0_decl! (wf := true, prune_inline := true) lra_idl_emit "
#include \"sundance_p1_5_simplex.hpp\"

namespace sundance::lira {

static inline bool idl_emit_unpack_i64(LiraTableau *tab, u64 bi, u64 max_mag) {
  if (bi == BI_ZERO) {
    tab->limb_scr[194u] = 0ULL;
    return true;
  }
  if (bi_limb_len(tab->pool, bi) > 1ULL) { return false; }
  u64 hdr = bi_unpack_mag(tab->pool, bi, &tab->limb_scr[192u]);
  u64 mag = tab->limb_scr[192u];
  if ((hdr >> 1ULL) > 1ULL || mag > max_mag) { return false; }
  i64 val = ((hdr & 1ULL) != 0ULL) ? -static_cast<i64>(mag) : static_cast<i64>(mag);
  tab->limb_scr[194u] = static_cast<u64>(val);
  return true;
}

bool lra_idl_can_keep_int_model(const LiraTableau *tab) {
  if (tab->idl_mode == 0u) { return false; }
  if (tab->idl_has_strict == 0u) { return true; }
  i64 e0 = (tab->idl_n_nodes > 0u) ? tab->idl_eps[0u] : 0LL;
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
    if (tab->var_is_int[v] == static_cast<u8>(0u)) { continue; }
    if (v + 1u < tab->idl_n_nodes && tab->idl_eps[v + 1u] != e0) {
      return false;
    }
  }
  return true;
}

bool lra_idl_materialize_model(LiraTableau *tab) {
  if (!lira_ensure_bipool(tab, static_cast<u64>(tab->n_vars) * 16ULL + 512ULL)) {
    tab->oom_flag = 1u;
    return false;
  }
  BiPool *pool = tab->pool;
  i64 d0 = (tab->idl_n_nodes > 0u) ? tab->idl_d[0u] : 0LL;
  i64 e0 = (tab->idl_n_nodes > 0u) ? tab->idl_eps[0u] : 0LL;
  i64 max_abs_e = 0LL;
  if (tab->idl_has_strict != 0u) {
    for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
      if (v + 1u >= tab->idl_n_nodes) { continue; }
      i64 ev = tab->idl_eps[v + 1u] - e0;
      i64 aev = (ev < 0LL) ? -ev : ev;
      if (aev > max_abs_e) { max_abs_e = aev; }
    }
  }
  if (max_abs_e == 0LL) {
    for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
      i64 xv = (v + 1u < tab->idl_n_nodes) ? (tab->idl_d[v + 1u] - d0) : 0LL;
      u64 xbi = bi_from_i64(pool, xv);
      if (xbi == BI_OOM) { tab->oom_flag = 1u; return false; }
      tab->model_val[v].num = xbi;
      tab->model_val[v].den = BI_ONE;
    }
    return true;
  }
  u64 d_bi = bi_from_i64(pool, 2LL * max_abs_e + 2LL);
  if (d_bi == BI_OOM) { tab->oom_flag = 1u; return false; }
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
    i64 xv = (v + 1u < tab->idl_n_nodes) ? (tab->idl_d[v + 1u] - d0) : 0LL;
    i64 ev = (v + 1u < tab->idl_n_nodes) ? (tab->idl_eps[v + 1u] - e0) : 0LL;
    u64 xbi = bi_from_i64(pool, xv);
    if (xbi == BI_OOM) { tab->oom_flag = 1u; return false; }
    if (ev == 0LL) {
      tab->model_val[v].num = xbi;
      tab->model_val[v].den = BI_ONE;
    } else {
      u64 ebi = bi_from_i64(pool, ev);
      u64 pr = (ebi == BI_OOM) ? BI_OOM : bi_mul(pool, xbi, d_bi);
      u64 nm = (pr == BI_OOM) ? BI_OOM : bi_add(pool, pr, ebi);
      if (nm == BI_OOM || br_normalize(pool, &tab->model_val[v], nm, d_bi) == 0ULL) {
        tab->oom_flag = 1u;
        return false;
      }
    }
  }
  return true;
}

static inline void idl_wr_u32_le(u8 *p, u32 v) {
  p[0] = static_cast<u8>(v & 0xFFu);
  p[1] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[2] = static_cast<u8>((v >> 16u) & 0xFFu);
  p[3] = static_cast<u8>((v >> 24u) & 0xFFu);
}

static inline void idl_wr_u64_le(u8 *p, u64 v) {
  idl_wr_u32_le(p, static_cast<u32>(v & 0xFFFFFFFFULL));
  idl_wr_u32_le(p + 4ULL, static_cast<u32>(v >> 32ULL));
}

// Fast checked-i64 unit-weight (`+1`, or `-1` on `HYP_EQ`) `LFK1` (`flags = 0`) serializer:
// zero `BigNum` `bi_gcd`/`bi_divmod`/`bi_mul`/`bi_add` calls; leaves `vmap` in `tab->merge_cols2`
// and `[prob_bytes, cert_bytes, 0]` in `tab->idl_lfk_meta`.
u64 farkas_try_emit_unit_lfk1(LiraTableau *tab, const u32 *hyp_ids, const BigRat *weights,
                              u32 n_entries, u8 *dst, u64 dst_cap) {
  u64 need_m = static_cast<u64>(tab->n_vars) + static_cast<u64>(n_entries) + 16ULL;
  if (n_entries == 0u || need_m > 0x0FFFFFFFULL ||
      !lira_tab_ensure_merge(tab, static_cast<u32>(need_m)) ||
      tab->cap_merge < static_cast<u32>(need_m)) {
    return 0ULL;
  }
  u32 *act_hyps = tab->merge_cols;
  i64 *w_i64 = reinterpret_cast<i64 *>(tab->merge_rats);
  u32 m = 0u;
  for (u32 i = 0u; i < n_entries; i = i + 1u) {
    if (br_is_zero(&weights[i])) { continue; }
    if (weights[i].den != BI_ONE) { return 0ULL; }
    if (weights[i].num == BI_ONE) { w_i64[m] = 1LL; }
    else if (weights[i].num == BI_NEG_ONE) { w_i64[m] = -1LL; }
    else { return 0ULL; }
    act_hyps[m] = hyp_ids[i];
    m = m + 1u;
  }
  if (m == 0u) { return 0ULL; }

  u32 *vmap = tab->merge_cols2;
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) { vmap[v] = LIRA_NONE; }
  u32 lfk_n_vars = 1u;
  u64 tot_terms = 0ULL;
  bool has_real_v = (tab->is_inexact != 0u);
  bool has_strict = false;
  i64 c_sum = 0LL;

  for (u32 i = 0u; i < m; i = i + 1u) {
    if (act_hyps[i] >= tab->n_hyps) { return 0ULL; }
    const LiraHyp *h = &tab->hyps[act_hyps[i]];
    if (h->kind != HYP_EQ && w_i64[i] < 0LL) { return 0ULL; }
    if (h->kind == HYP_LT) { has_strict = true; }
    if (!idl_emit_unpack_i64(tab, h->orig_const_bi, static_cast<u64>(IDL_COEFF_LIM))) {
      return 0ULL;
    }
    i64 c0 = static_cast<i64>(tab->limb_scr[194u]);
    c_sum = c_sum + ((w_i64[i] < 0LL) ? -c0 : c0);
    if (c_sum < -IDL_DIST_LIM || c_sum > IDL_DIST_LIM) { return 0ULL; }
    if (h->orig_const_bi != BI_ZERO || h->flags != HYP_FLAG_ORIG) {
      tot_terms = tot_terms + 1ULL;
    }
    tot_terms = tot_terms + static_cast<u64>(h->orig_n_terms);
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (rv >= tab->n_vars) { return 0ULL; }
      if (!idl_emit_unpack_i64(tab, tab->hyp_coeffs[h->orig_term_off + t], 0x7FFFFFFFFFFFFFFFULL)) {
        return 0ULL;
      }
      if (tab->var_is_int[rv] == 0u) { has_real_v = true; }
      if (vmap[rv] == LIRA_NONE) {
        vmap[rv] = lfk_n_vars;
        lfk_n_vars = lfk_n_vars + 1u;
      }
    }
  }
  if (c_sum < 0LL) { return 0ULL; }
  bool add_homog = (c_sum > 0LL);
  if (!add_homog && !has_strict) { return 0ULL; }
  if (add_homog) {
    tot_terms = tot_terms + 1ULL;
    w_i64[m] = c_sum;
  }
  u32 n_out_hyps = add_homog ? (m + 1u) : m;
  for (u32 rv = 0u; rv < tab->n_vars && lfk_n_vars < 4096u; rv = rv + 1u) {
    if (tab->var_is_shared[rv] == 2u && vmap[rv] == LIRA_NONE &&
        tab->var_dag_tid[rv] != LIRA_NONE && (tab->var_is_int[rv] != 0u || has_real_v)) {
      vmap[rv] = lfk_n_vars;
      lfk_n_vars = lfk_n_vars + 1u;
    }
  }

  u64 prob_bytes = (2ULL + static_cast<u64>(n_out_hyps) + 2ULL * tot_terms) * 8ULL;
  u64 cert_bytes = (2ULL + static_cast<u64>(n_out_hyps)) * 8ULL;
  if (prob_bytes + cert_bytes > dst_cap) { return 0ULL; }

  idl_wr_u64_le(dst + 0ULL, 0x314B464CULL | (static_cast<u64>(lfk_n_vars) << 32ULL));
  idl_wr_u64_le(dst + 8ULL, static_cast<u64>(n_out_hyps) | (tot_terms << 32ULL));
  u64 pos = 16ULL;
  for (u32 i = 0u; i < m; i = i + 1u) {
    const LiraHyp *h = &tab->hyps[act_hyps[i]];
    bool emit_cst = (h->orig_const_bi != BI_ZERO) || (h->flags != HYP_FLAG_ORIG);
    u64 nt = static_cast<u64>(h->orig_n_terms) + (emit_cst ? 1ULL : 0ULL);
    idl_wr_u64_le(dst + pos, static_cast<u64>(h->kind) | (nt << 8ULL));
    pos = pos + 8ULL;
    if (emit_cst) {
      if (!idl_emit_unpack_i64(tab, h->orig_const_bi, 0x7FFFFFFFFFFFFFFFULL)) { return 0ULL; }
      idl_wr_u64_le(dst + pos, 0ULL);
      idl_wr_u64_le(dst + pos + 8ULL, tab->limb_scr[194u]);
      pos = pos + 16ULL;
    }
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (!idl_emit_unpack_i64(tab, tab->hyp_coeffs[h->orig_term_off + t], 0x7FFFFFFFFFFFFFFFULL)) {
        return 0ULL;
      }
      idl_wr_u64_le(dst + pos, static_cast<u64>(vmap[rv]));
      idl_wr_u64_le(dst + pos + 8ULL, tab->limb_scr[194u]);
      pos = pos + 16ULL;
    }
  }
  if (add_homog) {
    idl_wr_u64_le(dst + pos, static_cast<u64>(HYP_LT) | (1ULL << 8ULL));
    idl_wr_u64_le(dst + pos + 8ULL, 0ULL);
    idl_wr_u64_le(dst + pos + 16ULL, 0xFFFFFFFFFFFFFFFFULL);
  }
  u8 *cdst = dst + prob_bytes;
  idl_wr_u64_le(cdst + 0ULL, static_cast<u64>(n_out_hyps) | (1ULL << 32ULL));
  idl_wr_u64_le(cdst + 8ULL, 0ULL);
  for (u32 i = 0u; i < n_out_hyps; i = i + 1u) {
    idl_wr_u64_le(cdst + 16ULL + static_cast<u64>(i) * 8ULL, static_cast<u64>(w_i64[i]));
  }
  tab->idl_lfk_meta[0u] = static_cast<u32>(prob_bytes);
  tab->idl_lfk_meta[1u] = static_cast<u32>(cert_bytes);
  tab->idl_lfk_meta[2u] = 0u;
  return prob_bytes + cert_bytes;
}

} // namespace sundance::lira
"

def lraIdlEmitFns : List Fn := lra_idl_emit_fns

cpp0_decl! (wf := true, prune_inline := true) lra_simplex_core "
#include \"sundance_p1_5_simplex.hpp\"

namespace sundance::lira {

static bool lra_assert_hyp_tableau(LiraTableau *tab, u32 hyp_id) {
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
    lra_mark_conflict_at(tab, tab->decision_level);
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

bool lra_idl_fallback_to_tableau(LiraTableau *tab) {
  if (tab->idl_mode == 0u) { return true; }
  u32 saved_dl = tab->decision_level;
  tab->idl_mode = 0u;
  tab->has_conflict = 0u;
  tab->idl_lfk_meta[3u] = 0u;
  tab->n_conf = 0u;
  tab->decision_level = 0u;
  tab->trail_len = 0u;
  u32 t_idx = 0u;
  for (u32 lvl = 0u; lvl <= saved_dl; lvl = lvl + 1u) {
    u32 end_idx = (lvl < saved_dl) ? tab->idl_level_lim[lvl] : tab->idl_trail_len;
    while (t_idx < end_idx) {
      if (!lra_assert_hyp_tableau(tab, tab->idl_trail[t_idx])) { return false; }
      t_idx = t_idx + 1u;
    }
    if (lvl < saved_dl) {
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
    }
  }
  return true;
}

bool lra_assert_hyp(LiraTableau *tab, u32 hyp_id) {
  if (hyp_id >= tab->n_hyps || tab->has_conflict != 0u) { return true; }
  if (tab->idl_mode != 0u) {
    if (!idl_decode_hyp(tab, hyp_id)) {
      if (!lra_idl_fallback_to_tableau(tab)) { return false; }
      return lra_assert_hyp_tableau(tab, hyp_id);
    }
    if (!lira_idl_ensure_trail(tab, tab->idl_trail_len + 1u)) { return false; }
    u32 pos = tab->idl_trail_len;
    tab->idl_trail[pos] = hyp_id;
    tab->idl_trail_eoff[pos] = 0u;
    tab->idl_trail_ecnt[pos] = static_cast<u8>(0u);
    tab->idl_trail_len = pos + 1u;
    return true;
  }
  return lra_assert_hyp_tableau(tab, hyp_id);
}

bool lra_extract_row_conflict(LiraTableau *tab, u32 row_r, i32 viol_dir) {
  BiPool *pool = tab->pool;
  u32 bv = tab->row_basic[row_r];
  lra_mark_conflict_at(tab, tab->decision_level);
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
  if (tab->idl_mode != 0u) { return lra_idl_materialize_model(tab); }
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
  if (tab->idl_mode != 0u) {
    i32 irc = lra_idl_check(tab);
    if (irc == 10) { return LIRA_SAT; }
    if (irc == 20) { return LIRA_UNSAT; }
    if (irc == 0) { return LIRA_UNKNOWN; }
    if (!lra_idl_fallback_to_tableau(tab)) { return LIRA_UNKNOWN; }
  }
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
  lraBoundsTrailFns ++ lraIdlBaseFns ++ lraIdlSpfaFns ++ lraIdlEmitFns ++ lra_simplex_core_fns

theorem lraSimplexFns_wf : ∀ f ∈ lraSimplexFns, f.Wf := by
  intro f hf
  simp only [lraSimplexFns, lraBoundsTrailFns, lraIdlBaseFns, lraIdlSpfaFns, lraIdlEmitFns,
    List.mem_append] at hf
  rcases hf with (((h | h) | h) | h) | h
  · exact lra_bounds_trail_fns_wf f h
  · exact lra_idl_base_fns_wf f h
  · exact lra_idl_spfa_fns_wf f h
  · exact lra_idl_emit_fns_wf f h
  · exact lra_simplex_core_fns_wf f h

end

#guard lraSimplexFns.length > 0
#guard (lraSimplexFns.map Fn.name).eraseDups.length == lraSimplexFns.length

end LeanQbe.T.Examples.Sundance.Src.LraSimplex
