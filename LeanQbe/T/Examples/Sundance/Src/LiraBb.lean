/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.LiraTableau
public import LeanQbe.T.Examples.Sundance.Src.LraSimplex
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.LiraBb`: Iterative B&B Proof-Tree Solver & Nelson-Oppen Coordinator (`P1-5`)

Data-pure, acyclic `C0++` (`0` recursion, `0` stack `alloca`) integer/mixed LIRA Branch-and-Bound
and Nelson-Oppen theory combination coordinator:
- Explicit heap-allocated `BranchFrame` stack machine branching on `x <= qd_floor(val[x])` vs
  `qd_floor(val[x]) + 1 <= x` whenever an integer-sorted variable has a fractional or non-zero
  $\delta$ `QDelta` assignment (preserving integrality independent of Real $\delta^* > 0$ in LIRA),
  exploring the branch nearer to `val[x]` first (the ceiling side when its fractional part exceeds
  `1/2`) while recording the split tree in canonical floor-left / ceiling-right order.
- Final-model materialization (`lra_materialize_model`) only on an integral SAT leaf.
- Conflict-directed B&B pruning on both left and right branches whenever a leaf/subtree refutation
  does not depend on the branch split hypothesis, followed by iterative post-order topological
  compaction (`left_idx < self`, `right_idx < self`, `root = n_final_nodes - 1`).
- Nelson-Oppen shared-variable model-equality discovery (`lira_no_discover_model_equalities`),
  `SimplexScopeGuard` RAII convex implied-equality probing (`lira_no_is_implied_equality`), and
  deduplicated trichotomy lemma registration (`x < y ∨ x = y ∨ x > y`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.LiraBb

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex

@[expose] public section

cpp0_header! "sundance_p1_5_bb.hpp" "
#ifndef SUNDANCE_P1_5_BB_HPP
#define SUNDANCE_P1_5_BB_HPP

#include \"sundance_p1_5_simplex.hpp\"

namespace sundance::lira {

static constexpr u32 BB_RAW_LEAF  = 0u;
static constexpr u32 BB_RAW_SPLIT = 1u;

// `ceil_first` frames explore the `ceil_bi <= x` branch before `x <= floor_bi`;
// `first_raw_idx` is the refutation of whichever branch ran first.
struct BranchFrame {
  u64 floor_bi;
  u32 ceil_first;
  u32 frame_pad;
  u32 split_var;
  u32 simplex_lvl;
  u32 left_hyp_id;
  u32 right_hyp_id;
  u32 phase;
  u32 first_raw_idx;
};

struct BbRawNode {
  u64 floor_bi;
  u32 tag;
  u32 split_var;
  u32 left_or_off;
  u32 right_or_len;
  u32 used_off;
  u32 used_len;
};

struct NoPair {
  u32 u_var;
  u32 v_var;
};

_Static_assert(sizeof(BranchFrame) == 40, \"BranchFrame must be 40B\");
_Static_assert(sizeof(BbRawNode) == 32, \"BbRawNode must be 32B\");
_Static_assert(sizeof(NoPair) == 8, \"NoPair must be 8B\");

struct LiraBbState {
  LiraTableau *tab;
  u32 max_bb_depth;
  u32 max_bb_nodes;
  u32 max_pivots;
  u32 last_nodes_explored;

  u32 cap_frames;
  BranchFrame *frames;

  u32 n_raw_nodes;
  u32 cap_raw_nodes;
  BbRawNode *raw_nodes;

  u32 n_final_nodes;
  u32 cap_final_nodes;
  BbRawNode *final_nodes;

  u32 n_leaf_entries;
  u32 cap_leaf_entries;
  u32 *leaf_hyps;
  BigRat *leaf_weights;

  u32 n_used_entries;
  u32 cap_used_entries;
  u32 *used_hyps;

  u32 cap_compact;
  u32 *compact_map;
  u32 *compact_stk;

  u32 n_model_eqs;
  u32 cap_model_eqs;
  NoPair *model_eqs;

  u32 n_emitted_trich;
  u32 cap_emitted_trich;
  NoPair *emitted_trich;

  const u64 *cpcp_prob_lits;
  u32 cpcp_n_prob_lits;
  u32 cpcp_concl_tid;
  u32 cpcp_require_prob_lits;
  u32 cpcp_pad;

  u64 stat_bb_splits;
  u64 stat_bb_pruned;
  u64 stat_no_eqs;
  u64 stat_no_trich;
};

LiraBbState *lira_bb_init(LiraTableau *tab, u32 max_depth, u32 max_nodes, u32 max_pivots);
u32 lira_find_fractional_var(LiraTableau *tab);
bool lira_bb_subtree_uses_hyp(const LiraBbState *bb, u32 raw_idx, u32 hyp_id);
u32 lira_bb_record_leaf(LiraBbState *bb);
u32 lira_bb_record_split(LiraBbState *bb, u32 split_var, u64 floor_bi,
                         u32 left_idx, u32 right_idx, u32 drop_h1, u32 drop_h2);
bool lira_bb_compact_postorder(LiraBbState *bb, u32 root_raw_idx);
u64 lira_bb_solve(LiraBbState *bb);
u32 lira_bb_extract_conflict_lits(const LiraBbState *bb, i32 *out_lits, u32 max_lits);

u32 lira_no_discover_model_equalities(LiraBbState *bb);
bool lira_no_is_implied_equality(LiraBbState *bb, u32 u_var, u32 v_var);
bool lira_no_request_trichotomy(LiraBbState *bb, u32 u_var, u32 v_var, u32 *out_hyps3);
bool lira_check_direct_eq_gcd(LiraTableau *tab);
bool lira_check_row_eq_gcd(LiraTableau *tab);

} // namespace sundance::lira

#endif
"

cpp0_decl! (wf := true, prune_inline := true) lira_bb_tree "
#include \"sundance_p1_5_bb.hpp\"

namespace sundance::lira {

LiraBbState *lira_bb_init(LiraTableau *tab, u32 max_depth, u32 max_nodes, u32 max_pivots) {
  if (tab == nullptr) { return nullptr; }
  C0Heap *h = tab->heap;
  u64 bb_addr = c0_calloc(h, 1ULL, sizeof(LiraBbState));
  if (bb_addr == 0ULL) { tab->oom_flag = 1u; return nullptr; }
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(bb_addr);

  u32 md = (max_depth == 0u) ? 64u : max_depth;
  u32 mn = (max_nodes == 0u) ? 1024u : max_nodes;
  u32 mp = (max_pivots == 0u) ? 16384u : max_pivots;

  bb->tab = tab;
  bb->max_bb_depth = md;
  bb->max_bb_nodes = mn;
  bb->max_pivots = mp;
  bb->cap_frames = md + 4u;
  bb->cap_raw_nodes = 128u;
  bb->cap_final_nodes = 128u;
  bb->cap_leaf_entries = 512u;
  bb->cap_used_entries = 512u;
  bb->cap_compact = 256u;
  bb->cap_model_eqs = 64u;
  bb->cap_emitted_trich = 64u;
  bb->cpcp_concl_tid = LIRA_NONE;

  bb->frames = reinterpret_cast<BranchFrame *>(c0_calloc(h, bb->cap_frames, sizeof(BranchFrame)));
  bb->raw_nodes = reinterpret_cast<BbRawNode *>(c0_calloc(h, bb->cap_raw_nodes, sizeof(BbRawNode)));
  bb->final_nodes = reinterpret_cast<BbRawNode *>(
      c0_calloc(h, bb->cap_final_nodes, sizeof(BbRawNode)));
  bb->leaf_hyps = reinterpret_cast<u32 *>(c0_calloc(h, bb->cap_leaf_entries, 4ULL));
  bb->leaf_weights = reinterpret_cast<BigRat *>(
      c0_calloc(h, bb->cap_leaf_entries, sizeof(BigRat)));
  bb->used_hyps = reinterpret_cast<u32 *>(c0_calloc(h, bb->cap_used_entries, 4ULL));
  bb->compact_map = reinterpret_cast<u32 *>(c0_calloc(h, bb->cap_compact, 4ULL));
  bb->compact_stk = reinterpret_cast<u32 *>(c0_calloc(h, bb->cap_compact * 2u, 4ULL));
  bb->model_eqs = reinterpret_cast<NoPair *>(c0_calloc(h, bb->cap_model_eqs, sizeof(NoPair)));
  bb->emitted_trich = reinterpret_cast<NoPair *>(
      c0_calloc(h, bb->cap_emitted_trich, sizeof(NoPair)));

  if (bb->frames == nullptr || bb->raw_nodes == nullptr || bb->final_nodes == nullptr ||
      bb->leaf_hyps == nullptr || bb->leaf_weights == nullptr || bb->used_hyps == nullptr ||
      bb->compact_map == nullptr || bb->compact_stk == nullptr ||
      bb->model_eqs == nullptr || bb->emitted_trich == nullptr) {
    tab->oom_flag = 1u;
    return nullptr;
  }
  return bb;
}

// Finds minimum-index integer variable without an exact-integer QDelta value;
// writes qd_floor(val[v]) into tab->limb_scr[0].
u32 lira_find_fractional_var(LiraTableau *tab) {
  BiPool *pool = tab->pool;
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
    if (tab->var_is_orig[v] == static_cast<u8>(0u)) { continue; }
    if (tab->var_is_int[v] == static_cast<u8>(0u)) { continue; }
    if (tab->var_is_elim[v] != static_cast<u8>(0u)) { continue; }
    if (qd_is_exact_int(&tab->val[v])) { continue; }
    u64 fl = qd_floor(pool, &tab->val[v]);
    if (fl == BI_OOM) {
      tab->oom_flag = 1u;
      return LIRA_NONE;
    }
    tab->limb_scr[0u] = fl;
    return v;
  }
  return LIRA_NONE;
}

bool lira_bb_subtree_uses_hyp(const LiraBbState *bb, u32 raw_idx, u32 hyp_id) {
  if (raw_idx >= bb->n_raw_nodes) { return false; }
  u32 off = bb->raw_nodes[raw_idx].used_off;
  u32 len = bb->raw_nodes[raw_idx].used_len;
  for (u32 i = 0u; i < len; i = i + 1u) {
    if (bb->used_hyps[off + i] == hyp_id) { return true; }
  }
  return false;
}

static inline bool bb_ensure_raw(LiraBbState *bb, u32 add_nodes) {
  if (bb->n_raw_nodes + add_nodes <= bb->cap_raw_nodes) { return true; }
  u32 oc = bb->cap_raw_nodes;
  u32 nc = oc * 2u;
  while (nc < bb->n_raw_nodes + add_nodes) { nc = nc * 2u; }
  u64 np = grow_arr(bb->tab->heap, reinterpret_cast<u64>(bb->raw_nodes), oc, nc, sizeof(BbRawNode));
  if (np == 0ULL) { bb->tab->oom_flag = 1u; return false; }
  bb->raw_nodes = reinterpret_cast<BbRawNode *>(np);
  bb->cap_raw_nodes = nc;
  return true;
}

static inline bool bb_ensure_used(LiraBbState *bb, u32 add_u) {
  if (bb->n_used_entries + add_u <= bb->cap_used_entries) { return true; }
  u32 oc = bb->cap_used_entries;
  u32 nc = oc * 2u;
  while (nc < bb->n_used_entries + add_u) { nc = nc * 2u; }
  u64 np = grow_arr(bb->tab->heap, reinterpret_cast<u64>(bb->used_hyps), oc, nc, 4ULL);
  if (np == 0ULL) { bb->tab->oom_flag = 1u; return false; }
  bb->used_hyps = reinterpret_cast<u32 *>(np);
  bb->cap_used_entries = nc;
  return true;
}

u32 lira_bb_record_leaf(LiraBbState *bb) {
  LiraTableau *tab = bb->tab;
  u32 nc = tab->n_conf;
  if (!bb_ensure_raw(bb, 1u) || !bb_ensure_used(bb, nc)) { return LIRA_NONE; }
  if (bb->n_leaf_entries + nc > bb->cap_leaf_entries) {
    u32 oc = bb->cap_leaf_entries;
    u32 nc_cap = oc * 2u;
    while (nc_cap < bb->n_leaf_entries + nc) { nc_cap = nc_cap * 2u; }
    C0Heap *h = tab->heap;
    u64 ph = grow_arr(h, reinterpret_cast<u64>(bb->leaf_hyps), oc, nc_cap, 4ULL);
    if (ph == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    bb->leaf_hyps = reinterpret_cast<u32 *>(ph);
    u64 pw = grow_arr(h, reinterpret_cast<u64>(bb->leaf_weights), oc, nc_cap, sizeof(BigRat));
    if (pw == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    bb->leaf_weights = reinterpret_cast<BigRat *>(pw);
    bb->cap_leaf_entries = nc_cap;
  }

  u32 loff = bb->n_leaf_entries;
  u32 uoff = bb->n_used_entries;
  u32 cnt = 0u;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    if (br_is_zero(&tab->conf_weights[i])) { continue; }
    u32 hid = tab->conf_hyps[i];
    bb->leaf_hyps[loff + cnt] = hid;
    br_copy(&bb->leaf_weights[loff + cnt], &tab->conf_weights[i]);
    bb->used_hyps[uoff + cnt] = hid;
    cnt = cnt + 1u;
  }
  bb->n_leaf_entries = loff + cnt;
  bb->n_used_entries = uoff + cnt;

  u32 idx = bb->n_raw_nodes;
  bb->raw_nodes[idx].floor_bi = (tab->has_gcd_conflict != 0u) ? tab->gcd_div_bi : BI_ZERO;
  bb->raw_nodes[idx].tag = BB_RAW_LEAF;
  bb->raw_nodes[idx].split_var = LIRA_NONE;
  bb->raw_nodes[idx].left_or_off = loff;
  bb->raw_nodes[idx].right_or_len = cnt;
  bb->raw_nodes[idx].used_off = uoff;
  bb->raw_nodes[idx].used_len = cnt;
  bb->n_raw_nodes = idx + 1u;
  return idx;
}

u32 lira_bb_record_split(LiraBbState *bb, u32 split_var, u64 floor_bi,
                         u32 left_idx, u32 right_idx, u32 drop_h1, u32 drop_h2) {
  u32 lu_off = bb->raw_nodes[left_idx].used_off;
  u32 lu_len = bb->raw_nodes[left_idx].used_len;
  u32 ru_off = bb->raw_nodes[right_idx].used_off;
  u32 ru_len = bb->raw_nodes[right_idx].used_len;
  if (!bb_ensure_raw(bb, 1u) || !bb_ensure_used(bb, lu_len + ru_len)) { return LIRA_NONE; }

  lu_off = bb->raw_nodes[left_idx].used_off;
  ru_off = bb->raw_nodes[right_idx].used_off;
  u32 uoff = bb->n_used_entries;
  u32 cnt = 0u;
  for (u32 i = 0u; i < lu_len; i = i + 1u) {
    u32 h = bb->used_hyps[lu_off + i];
    if (h == drop_h1 || h == drop_h2) { continue; }
    bb->used_hyps[uoff + cnt] = h;
    cnt = cnt + 1u;
  }
  for (u32 j = 0u; j < ru_len; j = j + 1u) {
    u32 h = bb->used_hyps[ru_off + j];
    if (h == drop_h1 || h == drop_h2) { continue; }
    bool dup = false;
    for (u32 i = 0u; i < cnt; i = i + 1u) {
      if (bb->used_hyps[uoff + i] == h) { dup = true; break; }
    }
    if (!dup) {
      bb->used_hyps[uoff + cnt] = h;
      cnt = cnt + 1u;
    }
  }
  bb->n_used_entries = uoff + cnt;

  u32 idx = bb->n_raw_nodes;
  bb->raw_nodes[idx].floor_bi = floor_bi;
  bb->raw_nodes[idx].tag = BB_RAW_SPLIT;
  bb->raw_nodes[idx].split_var = split_var;
  bb->raw_nodes[idx].left_or_off = left_idx;
  bb->raw_nodes[idx].right_or_len = right_idx;
  bb->raw_nodes[idx].used_off = uoff;
  bb->raw_nodes[idx].used_len = cnt;
  bb->n_raw_nodes = idx + 1u;
  return idx;
}

bool lira_bb_compact_postorder(LiraBbState *bb, u32 root_raw_idx) {
  u32 nr = bb->n_raw_nodes;
  if (root_raw_idx >= nr) { return false; }
  C0Heap *h = bb->tab->heap;
  if (nr > bb->cap_compact) {
    u32 oc = bb->cap_compact;
    u32 nc = oc * 2u;
    while (nc < nr) { nc = nc * 2u; }
    u64 pm = grow_arr(h, reinterpret_cast<u64>(bb->compact_map), oc, nc, 4ULL);
    if (pm == 0ULL) { bb->tab->oom_flag = 1u; return false; }
    bb->compact_map = reinterpret_cast<u32 *>(pm);
    u64 ps = grow_arr(h, reinterpret_cast<u64>(bb->compact_stk), oc * 2u, nc * 2u, 4ULL);
    if (ps == 0ULL) { bb->tab->oom_flag = 1u; return false; }
    bb->compact_stk = reinterpret_cast<u32 *>(ps);
    bb->cap_compact = nc;
  }
  if (nr > bb->cap_final_nodes) {
    u32 oc = bb->cap_final_nodes;
    u32 nc = oc * 2u;
    while (nc < nr) { nc = nc * 2u; }
    u64 pf = grow_arr(h, reinterpret_cast<u64>(bb->final_nodes), oc, nc, sizeof(BbRawNode));
    if (pf == 0ULL) { bb->tab->oom_flag = 1u; return false; }
    bb->final_nodes = reinterpret_cast<BbRawNode *>(pf);
    bb->cap_final_nodes = nc;
  }
  for (u32 i = 0u; i < nr; i = i + 1u) { bb->compact_map[i] = LIRA_NONE; }

  bb->n_final_nodes = 0u;
  bb->compact_stk[0u] = root_raw_idx;
  bb->compact_stk[1u] = 0u;
  u32 sp = 1u;
  while (sp > 0u) {
    u32 u = bb->compact_stk[(sp - 1u) * 2u];
    u32 vis = bb->compact_stk[(sp - 1u) * 2u + 1u];
    sp = sp - 1u;
    if (bb->compact_map[u] != LIRA_NONE) { continue; }
    BbRawNode *rn = &bb->raw_nodes[u];
    if (rn->tag == BB_RAW_LEAF || vis != 0u) {
      u32 out_i = bb->n_final_nodes;
      bb->final_nodes[out_i].floor_bi = rn->floor_bi;
      bb->final_nodes[out_i].tag = rn->tag;
      bb->final_nodes[out_i].split_var = rn->split_var;
      if (rn->tag == BB_RAW_LEAF) {
        bb->final_nodes[out_i].left_or_off = rn->left_or_off;
        bb->final_nodes[out_i].right_or_len = rn->right_or_len;
      } else {
        bb->final_nodes[out_i].left_or_off = bb->compact_map[rn->left_or_off];
        bb->final_nodes[out_i].right_or_len = bb->compact_map[rn->right_or_len];
      }
      bb->final_nodes[out_i].used_off = rn->used_off;
      bb->final_nodes[out_i].used_len = rn->used_len;
      bb->compact_map[u] = out_i;
      bb->n_final_nodes = out_i + 1u;
    } else {
      bb->compact_stk[sp * 2u] = u;
      bb->compact_stk[sp * 2u + 1u] = 1u;
      sp = sp + 1u;
      bb->compact_stk[sp * 2u] = rn->right_or_len;
      bb->compact_stk[sp * 2u + 1u] = 0u;
      sp = sp + 1u;
      bb->compact_stk[sp * 2u] = rn->left_or_off;
      bb->compact_stk[sp * 2u + 1u] = 0u;
      sp = sp + 1u;
    }
  }
  return bb->n_final_nodes > 0u;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_bb_gcd "
#include \"sundance_p1_5_bb.hpp\"

namespace sundance::lira {

static inline bool bb_bi_fits_i52(BiPool *pool, u64 bi, u64 *scr2) {
  if (bi == BI_ZERO) { return true; }
  if (bi_limb_len(pool, bi) > 1ULL) { return false; }
  u64 hdr = bi_unpack_mag(pool, bi, scr2);
  return (hdr >> 1ULL) <= 1ULL && scr2[0u] < 0x10000000000000ULL;
}

static bool lira_hyp_is_pure_int_eq(const LiraTableau *tab, u32 hyp_id) {
  if (hyp_id >= tab->n_hyps || tab->prov_len[hyp_id] == 0u) { return false; }
  BiPool *pool = tab->pool;
  u32 poff = tab->prov_off[hyp_id];
  u32 plen = tab->prov_len[hyp_id];
  for (u32 p = 0u; p < plen; p = p + 1u) {
    u32 oh = tab->prov_pool[poff + p].orig_hyp;
    if (oh >= tab->n_hyps) { return false; }
    const LiraHyp *h = &tab->hyps[oh];
    if (h->kind != HYP_EQ || h->flags != HYP_FLAG_ORIG || h->orig_n_terms == 0u) {
      return false;
    }
    if (!bb_bi_fits_i52(pool, h->orig_const_bi, &tab->limb_scr[16u])) { return false; }
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (rv >= tab->n_vars || tab->var_is_int[rv] == static_cast<u8>(0u)) {
        return false;
      }
      if (!bb_bi_fits_i52(pool, tab->hyp_coeffs[h->orig_term_off + t], &tab->limb_scr[16u])) {
        return false;
      }
    }
  }
  return true;
}

static bool lira_var_is_int_comb(const LiraTableau *tab, u32 v) {
  if (v >= tab->n_vars) { return false; }
  if (tab->var_is_orig[v] != static_cast<u8>(0u)) {
    return tab->var_is_int[v] != static_cast<u8>(0u);
  }
  for (u32 s = 0u; s < tab->n_slacks; s = s + 1u) {
    if (tab->slack_var[s] != v) { continue; }
    u32 off = tab->slack_def_off[s];
    u32 len = tab->slack_def_len[s];
    for (u32 k = 0u; k < len; k = k + 1u) {
      u32 dv = tab->slack_def_vars[off + k];
      if (dv >= tab->n_vars || tab->var_is_int[dv] == static_cast<u8>(0u) ||
          tab->slack_def_rats[off + k].den != BI_ONE) {
        return false;
      }
    }
    return len > 0u;
  }
  return false;
}

static bool lira_hyp_is_orig_int_ineq(const LiraTableau *tab, u32 hid) {
  if (hid >= tab->n_hyps || tab->prov_len[hid] != 1u) { return false; }
  const ProvEntry *pe = &tab->prov_pool[tab->prov_off[hid]];
  if (pe->orig_hyp != hid || pe->mult.num != BI_ONE || pe->mult.den != BI_ONE) { return false; }
  const LiraHyp *h = &tab->hyps[hid];
  if (h->flags != HYP_FLAG_ORIG || h->kind >= HYP_EQ || h->orig_n_terms == 0u) { return false; }
  BiPool *pool = tab->pool;
  u64 c_bi = (h->kind == HYP_LT) ? bi_add(pool, h->orig_const_bi, BI_ONE) : h->orig_const_bi;
  if (c_bi == BI_OOM || !bb_bi_fits_i52(pool, c_bi, &tab->limb_scr[16u])) { return false; }
  for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
    u32 rv = tab->hyp_vars[h->orig_term_off + t];
    if (rv >= tab->n_vars || tab->var_is_int[rv] == static_cast<u8>(0u) ||
        !bb_bi_fits_i52(pool, tab->hyp_coeffs[h->orig_term_off + t], &tab->limb_scr[16u])) {
      return false;
    }
  }
  return true;
}

static bool lira_verify_eq_gcd_cand(LiraTableau *tab) {
  u32 nc = tab->n_conf;
  if (nc == 0u) { return false; }
  if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return false; }
  if (!lira_tab_ensure_merge(tab, tab->n_vars + nc + 16u)) { return false; }
  BiPool *pool = tab->pool;

  u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  u64 *acc_v = reinterpret_cast<u64 *>(tab->merge_rats2);
  u64 lcm_den = BI_ONE;
  u32 m = 0u;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    if (br_is_zero(&tab->conf_weights[i])) { continue; }
    u32 oh = tab->conf_hyps[i];
    if (oh >= tab->n_hyps || tab->hyps[oh].kind != HYP_EQ ||
        tab->hyps[oh].flags != HYP_FLAG_ORIG) {
      return false;
    }
    u64 d = tab->conf_weights[i].den;
    u64 g = bi_gcd(pool, lcm_den, d);
    if (g == BI_OOM) { tab->oom_flag = 1u; return false; }
    u64 dq = bi_divmod(pool, d, g, nullptr);
    if (dq == BI_OOM) { tab->oom_flag = 1u; return false; }
    lcm_den = bi_mul(pool, lcm_den, dq);
    if (lcm_den == BI_OOM) { tab->oom_flag = 1u; return false; }
    m = m + 1u;
  }
  if (m == 0u) { return false; }

  u64 g_all = BI_ZERO;
  u32 pos = 0u;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    if (br_is_zero(&tab->conf_weights[i])) { continue; }
    u64 sc = bi_divmod(pool, lcm_den, tab->conf_weights[i].den, nullptr);
    if (sc == BI_OOM) { tab->oom_flag = 1u; return false; }
    u64 wb = bi_mul(pool, tab->conf_weights[i].num, sc);
    if (wb == BI_OOM) { tab->oom_flag = 1u; return false; }
    w_bi[pos] = wb;
    g_all = bi_gcd(pool, g_all, wb);
    if (g_all == BI_OOM) { tab->oom_flag = 1u; return false; }
    pos = pos + 1u;
  }
  if (g_all != BI_ZERO && g_all != BI_ONE) {
    for (u32 i = 0u; i < m; i = i + 1u) {
      w_bi[i] = bi_divmod(pool, w_bi[i], g_all, nullptr);
      if (w_bi[i] == BI_OOM) { tab->oom_flag = 1u; return false; }
    }
  }

  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) { acc_v[v] = BI_ZERO; }
  u64 c_sum = BI_ZERO;
  pos = 0u;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    if (br_is_zero(&tab->conf_weights[i])) { continue; }
    u64 wi = w_bi[pos];
    pos = pos + 1u;
    const LiraHyp *h = &tab->hyps[tab->conf_hyps[i]];
    u64 pc = bi_mul(pool, wi, h->orig_const_bi);
    if (pc == BI_OOM) { tab->oom_flag = 1u; return false; }
    c_sum = bi_add(pool, c_sum, pc);
    if (c_sum == BI_OOM) { tab->oom_flag = 1u; return false; }
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      u64 pt = bi_mul(pool, wi, tab->hyp_coeffs[h->orig_term_off + t]);
      if (pt == BI_OOM) { tab->oom_flag = 1u; return false; }
      acc_v[rv] = bi_add(pool, acc_v[rv], pt);
      if (acc_v[rv] == BI_OOM) { tab->oom_flag = 1u; return false; }
    }
  }

  u64 g = BI_ZERO;
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
    if (acc_v[v] != BI_ZERO) {
      g = bi_gcd(pool, g, acc_v[v]);
      if (g == BI_OOM) { tab->oom_flag = 1u; return false; }
    }
  }
  if (g == BI_ZERO || g == BI_ONE) { return false; }
  tab->limb_scr[8u] = BI_ZERO;
  if (bi_divmod(pool, c_sum, g, &tab->limb_scr[8u]) == BI_OOM) {
    tab->oom_flag = 1u;
    return false;
  }
  if (tab->limb_scr[8u] == BI_ZERO) { return false; }
  lra_mark_conflict_at(tab, tab->decision_level);
  tab->has_gcd_conflict = 1u;
  tab->gcd_div_bi = g;
  tab->conflict_basic_var = LIRA_NONE;
  tab->stat_conflicts = tab->stat_conflicts + 1ULL;
  return true;
}

bool lira_check_direct_eq_gcd(LiraTableau *tab) {
  if (tab->allow_cutsat == 0u || tab->oom_flag != 0u || tab->has_conflict != 0u) {
    return false;
  }
  if (!lira_ensure_bipool(tab, 2048ULL)) { tab->oom_flag = 1u; return false; }
  BiPool *pool = tab->pool;
  BigRat *one_w = &tab->rat_scr[40];
  br_set_one(one_w);
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) {
    u32 uh = LIRA_NONE;
    if (tab->has_ub[v] != static_cast<u8>(0u) && lira_hyp_is_pure_int_eq(tab, tab->ub_hyp[v])) {
      uh = tab->ub_hyp[v];
      tab->n_conf = 0u;
      if (!lira_accum_orig_provenance(tab, uh, one_w)) { return false; }
      if (lira_verify_eq_gcd_cand(tab)) { return true; }
      tab->n_conf = 0u;
    }
    if (tab->has_lb[v] != static_cast<u8>(0u) && tab->lb_hyp[v] != uh &&
        lira_hyp_is_pure_int_eq(tab, tab->lb_hyp[v])) {
      tab->n_conf = 0u;
      if (!lira_accum_orig_provenance(tab, tab->lb_hyp[v], one_w)) { return false; }
      if (lira_verify_eq_gcd_cand(tab)) { return true; }
      tab->n_conf = 0u;
    }
    if (tab->has_ub[v] != static_cast<u8>(0u) && tab->has_lb[v] != static_cast<u8>(0u) &&
        tab->ub_hyp[v] != tab->lb_hyp[v] && lira_var_is_int_comb(tab, v) &&
        lira_hyp_is_orig_int_ineq(tab, tab->ub_hyp[v]) &&
        lira_hyp_is_orig_int_ineq(tab, tab->lb_hyp[v])) {
      u64 u_fl = qd_floor(pool, &tab->ub[v]);
      QDelta *nlb = &tab->qd_scr[16];
      if (u_fl == BI_OOM || !br_neg(pool, &nlb->rat, &tab->lb[v].rat) ||
          !br_neg(pool, &nlb->inf, &tab->lb[v].inf)) {
        tab->oom_flag = 1u;
        return false;
      }
      u64 nl_fl = qd_floor(pool, nlb);
      u64 l_cl = (nl_fl == BI_OOM) ? BI_OOM : bi_neg(pool, nl_fl);
      if (l_cl == BI_OOM) { tab->oom_flag = 1u; return false; }
      if (bi_cmp(pool, l_cl, u_fl) > 0) {
        tab->n_conf = 0u;
        if (!lira_accum_orig_provenance(tab, tab->ub_hyp[v], one_w) ||
            !lira_accum_orig_provenance(tab, tab->lb_hyp[v], one_w)) {
          return false;
        }
        lra_mark_conflict_at(tab, tab->decision_level);
        tab->has_gcd_conflict = 1u;
        tab->gcd_div_bi = BI_ONE;
        tab->conflict_basic_var = v;
        tab->stat_conflicts = tab->stat_conflicts + 1ULL;
        return true;
      }
    }
  }
  return false;
}

bool lira_check_row_eq_gcd(LiraTableau *tab) {
  if (tab->allow_cutsat == 0u || tab->oom_flag != 0u || tab->has_conflict != 0u) {
    return false;
  }
  BiPool *pool = tab->pool;
  BigRat *tw = &tab->rat_scr[41];
  for (u32 r = 0u; r < tab->n_rows; r = r + 1u) {
    u32 bv = tab->row_basic[r];
    if (qd_is_exact_int(&tab->val[bv])) { continue; }
    tab->n_conf = 0u;
    u32 rlen = tab->row_len[r];
    const u32 *cols = reinterpret_cast<const u32 *>(tab->row_cols[r]);
    BigRat *rats = reinterpret_cast<BigRat *>(tab->row_coeffs[r]);
    for (u32 k = 0u; k < rlen; k = k + 1u) {
      u32 nb = cols[k];
      if (tab->has_ub[nb] == static_cast<u8>(0u) || tab->has_lb[nb] == static_cast<u8>(0u)) {
        continue;
      }
      i64 ceq = qd_cmp(pool, &tab->lb[nb], &tab->ub[nb]);
      if (ceq == -2) { tab->oom_flag = 1u; return false; }
      if (ceq != 0) { continue; }
      u32 eh = LIRA_NONE;
      BigRat *em = nullptr;
      if (lira_hyp_is_pure_int_eq(tab, tab->ub_hyp[nb])) {
        eh = tab->ub_hyp[nb];
        em = &tab->ub_mult[nb];
      } else if (lira_hyp_is_pure_int_eq(tab, tab->lb_hyp[nb])) {
        eh = tab->lb_hyp[nb];
        em = &tab->lb_mult[nb];
      }
      if (eh != LIRA_NONE) {
        if (br_mul(pool, tw, &rats[k], em) == 0ULL) { tab->oom_flag = 1u; return false; }
        if (!lira_accum_orig_provenance(tab, eh, tw)) { return false; }
      }
    }
    if (tab->n_conf > 0u && lira_verify_eq_gcd_cand(tab)) { return true; }
    tab->n_conf = 0u;
  }
  return false;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_bb_loop_and_no "
#include \"sundance_p1_5_bb.hpp\"

namespace sundance::lira {

// Whether `val[v]` lies strictly above `floor_bi + 1/2` (explore the nearer, ceiling side first).
static inline i32 bb_prefer_ceil(LiraTableau *tab, u32 v, u64 floor_bi) {
  BiPool *pool = tab->pool;
  BigRat *fl_r = &tab->rat_scr[42];
  BigRat *frac = &tab->rat_scr[43];
  BigRat *half = &tab->rat_scr[44];
  fl_r->num = floor_bi;
  fl_r->den = BI_ONE;
  if (br_sub(pool, frac, &tab->val[v].rat, fl_r) == 0ULL ||
      br_from_i64_pair(pool, half, 1, 2) == 0ULL) {
    return -1;
  }
  i64 c = br_cmp(pool, frac, half);
  if (c == -2) { return -1; }
  return (c > 0) ? 1 : 0;
}

static inline bool bb_open_split_frame(LiraBbState *bb, u32 frame_idx,
                                       u32 split_var, u64 floor_bi) {
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;
  u64 ceil_bi = bi_add(pool, floor_bi, BI_ONE);
  u64 neg_fl  = bi_neg(pool, floor_bi);
  i32 ceil_first = bb_prefer_ceil(tab, split_var, floor_bi);
  if (ceil_bi == BI_OOM || neg_fl == BI_OOM || ceil_first < 0) {
    tab->oom_flag = 1u;
    return false;
  }

  // Left hypothesis: 1 * x_v + (-floor_bi) <= 0
  tab->col_snap[0u] = split_var;
  tab->limb_scr[1u] = BI_ONE;
  u32 l_hid = lira_register_hyp(tab, HYP_LE, neg_fl, tab->col_snap, &tab->limb_scr[1u],
                                1u, 0, LIRA_NONE, HYP_FLAG_BB_UB);
  // Right hypothesis: (-1) * x_v + ceil_bi <= 0  (i.e. ceil_bi <= x_v)
  tab->col_snap[0u] = split_var;
  tab->limb_scr[1u] = BI_NEG_ONE;
  u32 r_hid = lira_register_hyp(tab, HYP_LE, ceil_bi, tab->col_snap, &tab->limb_scr[1u],
                                1u, 0, LIRA_NONE, HYP_FLAG_BB_LB);
  if (l_hid == LIRA_NONE || r_hid == LIRA_NONE) { return false; }

  u32 saved_lvl = tab->decision_level;
  if (!lra_push_level(tab)) { return false; }
  if (!lra_assert_hyp(tab, (ceil_first != 0) ? r_hid : l_hid)) { return false; }

  BranchFrame *fr = &bb->frames[frame_idx];
  fr->floor_bi = floor_bi;
  fr->ceil_first = static_cast<u32>(ceil_first);
  fr->frame_pad = 0u;
  fr->split_var = split_var;
  fr->simplex_lvl = saved_lvl;
  fr->left_hyp_id = l_hid;
  fr->right_hyp_id = r_hid;
  fr->phase = 0u;
  fr->first_raw_idx = LIRA_NONE;
  bb->stat_bb_splits = bb->stat_bb_splits + 1ULL;
  return true;
}

u64 lira_bb_solve(LiraBbState *bb) {
  LiraTableau *tab = bb->tab;
  bb->n_raw_nodes = 0u;
  bb->n_final_nodes = 0u;
  bb->n_leaf_entries = 0u;
  bb->n_used_entries = 0u;
  bb->last_nodes_explored = 0u;
  tab->has_gcd_conflict = 0u;
  tab->gcd_div_bi = BI_ZERO;

  if (tab->idl_mode != 0u) {
    u64 rc_idl = lra_simplex_check(tab, bb->max_pivots);
    if (rc_idl == LIRA_UNKNOWN) { return LIRA_UNKNOWN; }
    if (rc_idl == LIRA_UNSAT) {
      u32 leaf_idl = lira_bb_record_leaf(bb);
      if (leaf_idl == LIRA_NONE || !lira_bb_compact_postorder(bb, leaf_idl)) {
        return LIRA_UNKNOWN;
      }
      return LIRA_UNSAT;
    }
    if (tab->idl_mode != 0u) {
      if (lra_idl_can_keep_int_model(tab)) {
        if (!lra_materialize_model(tab)) { return LIRA_UNKNOWN; }
        return LIRA_SAT;
      }
      if (!lra_idl_fallback_to_tableau(tab)) { return LIRA_UNKNOWN; }
    }
  }

  u32 base_lvl = tab->decision_level;
  if (lira_check_direct_eq_gcd(tab)) {
    u32 leafg0 = lira_bb_record_leaf(bb);
    if (leafg0 == LIRA_NONE || !lira_bb_compact_postorder(bb, leafg0)) { return LIRA_UNKNOWN; }
    return LIRA_UNSAT;
  }
  if (tab->oom_flag != 0u) { return LIRA_UNKNOWN; }
  u64 rc0 = lra_simplex_check(tab, bb->max_pivots);
  if (rc0 == LIRA_UNKNOWN) { return LIRA_UNKNOWN; }
  if (rc0 == LIRA_UNSAT) {
    u32 leaf0 = lira_bb_record_leaf(bb);
    if (leaf0 == LIRA_NONE || !lira_bb_compact_postorder(bb, leaf0)) { return LIRA_UNKNOWN; }
    return LIRA_UNSAT;
  }

  u32 fv0 = lira_find_fractional_var(tab);
  if (fv0 == LIRA_NONE) {
    if (tab->oom_flag != 0u || !lra_materialize_model(tab)) { return LIRA_UNKNOWN; }
    return LIRA_SAT;
  }
  u64 fl0 = tab->limb_scr[0u];
  if (lira_check_row_eq_gcd(tab)) {
    u32 leafg1 = lira_bb_record_leaf(bb);
    if (leafg1 == LIRA_NONE || !lira_bb_compact_postorder(bb, leafg1)) { return LIRA_UNKNOWN; }
    return LIRA_UNSAT;
  }
  if (tab->oom_flag != 0u) { return LIRA_UNKNOWN; }
  if (bb->max_bb_depth == 0u || bb->max_bb_nodes == 0u) { return LIRA_UNKNOWN; }
  if (!bb_open_split_frame(bb, 0u, fv0, fl0)) {
    lra_backtrack(tab, base_lvl);
    return LIRA_UNKNOWN;
  }

  u32 sp = 1u;
  u32 explored = 0u;
  while (sp > 0u) {
    explored = explored + 1u;
    bb->last_nodes_explored = explored;
    tab->has_gcd_conflict = 0u;
    tab->gcd_div_bi = BI_ZERO;
    u64 rc = lra_simplex_check(tab, bb->max_pivots);
    if (rc == LIRA_UNKNOWN) {
      lra_backtrack(tab, base_lvl);
      return LIRA_UNKNOWN;
    }
    if (rc == LIRA_SAT) {
      u32 fv = lira_find_fractional_var(tab);
      if (fv == LIRA_NONE) {
        if (tab->oom_flag != 0u || !lra_materialize_model(tab)) {
          lra_backtrack(tab, base_lvl);
          return LIRA_UNKNOWN;
        }
        // Materialized under the B&B bounds (any delta valid there stays valid once they are
        // removed); unwind the temporary B&B bounds.
        lra_backtrack(tab, base_lvl);
        return LIRA_SAT;
      }
      u64 fl = tab->limb_scr[0u];
      if (!lira_check_direct_eq_gcd(tab) && !lira_check_row_eq_gcd(tab)) {
        if (tab->oom_flag != 0u || explored >= bb->max_bb_nodes || sp >= bb->max_bb_depth) {
          lra_backtrack(tab, base_lvl);
          return LIRA_UNKNOWN;
        }
        if (!bb_open_split_frame(bb, sp, fv, fl)) {
          lra_backtrack(tab, base_lvl);
          return LIRA_UNKNOWN;
        }
        sp = sp + 1u;
        continue;
      }
    }

    // rc == LIRA_UNSAT (or GCD leaf): record leaf and unwind / switch branches iteratively!
    u32 child_idx = lira_bb_record_leaf(bb);
    tab->has_gcd_conflict = 0u;
    tab->gcd_div_bi = BI_ZERO;
    if (child_idx == LIRA_NONE) {
      lra_backtrack(tab, base_lvl);
      return LIRA_UNKNOWN;
    }

    bool switched_branch = false;
    while (sp > 0u) {
      BranchFrame *top = &bb->frames[sp - 1u];
      lra_backtrack(tab, top->simplex_lvl);
      u32 first_hid = (top->ceil_first != 0u) ? top->right_hyp_id : top->left_hyp_id;
      u32 second_hid = (top->ceil_first != 0u) ? top->left_hyp_id : top->right_hyp_id;
      if (top->phase == 0u) {
        if (!lira_bb_subtree_uses_hyp(bb, child_idx, first_hid)) {
          bb->stat_bb_pruned = bb->stat_bb_pruned + 1ULL;
          sp = sp - 1u;
          continue;
        }
        top->first_raw_idx = child_idx;
        top->phase = 1u;
        if (!lra_push_level(tab) || !lra_assert_hyp(tab, second_hid)) {
          lra_backtrack(tab, base_lvl);
          return LIRA_UNKNOWN;
        }
        switched_branch = true;
        break;
      } else {
        if (!lira_bb_subtree_uses_hyp(bb, child_idx, second_hid)) {
          bb->stat_bb_pruned = bb->stat_bb_pruned + 1ULL;
          sp = sp - 1u;
          continue;
        }
        u32 left_idx = (top->ceil_first != 0u) ? child_idx : top->first_raw_idx;
        u32 right_idx = (top->ceil_first != 0u) ? top->first_raw_idx : child_idx;
        u32 sp_node = lira_bb_record_split(bb, top->split_var, top->floor_bi,
                                           left_idx, right_idx,
                                           top->left_hyp_id, top->right_hyp_id);
        if (sp_node == LIRA_NONE) {
          lra_backtrack(tab, base_lvl);
          return LIRA_UNKNOWN;
        }
        child_idx = sp_node;
        sp = sp - 1u;
      }
    }
    if (!switched_branch && sp == 0u) {
      if (!lira_bb_compact_postorder(bb, child_idx)) { return LIRA_UNKNOWN; }
      return LIRA_UNSAT;
    }
  }
  lra_backtrack(tab, base_lvl);
  return LIRA_UNKNOWN;
}

u32 lira_bb_extract_conflict_lits(const LiraBbState *bb, i32 *out_lits, u32 max_lits) {
  if (bb->n_final_nodes == 0u) { return 0u; }
  const LiraTableau *tab = bb->tab;
  const BbRawNode *root = &bb->final_nodes[bb->n_final_nodes - 1u];
  u32 uoff = root->used_off;
  u32 ulen = root->used_len;
  u32 n_out = 0u;
  for (u32 i = 0u; i < ulen; i = i + 1u) {
    u32 hid = bb->used_hyps[uoff + i];
    if (hid >= tab->n_hyps) { continue; }
    i32 lit = tab->hyps[hid].lit;
    if (lit == 0) { continue; }
    i32 neg_lit = -lit;
    bool dup = false;
    for (u32 j = 0u; j < n_out; j = j + 1u) {
      if (out_lits[j] == neg_lit) { dup = true; break; }
    }
    if (!dup && n_out < max_lits) {
      out_lits[n_out] = neg_lit;
      n_out = n_out + 1u;
    }
  }
  return n_out;
}

u32 lira_no_discover_model_equalities(LiraBbState *bb) {
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;
  bb->n_model_eqs = 0u;
  for (u32 u = 0u; u < tab->n_vars; u = u + 1u) {
    if (tab->var_is_orig[u] == static_cast<u8>(0u)) { continue; }
    if (tab->var_is_shared[u] == static_cast<u8>(0u)) { continue; }
    for (u32 v = u + 1u; v < tab->n_vars; v = v + 1u) {
      if (tab->var_is_orig[v] == static_cast<u8>(0u)) { continue; }
      if (tab->var_is_shared[v] == static_cast<u8>(0u)) { continue; }
      if (tab->var_is_int[u] != tab->var_is_int[v]) { continue; }
      i64 c = br_cmp(pool, &tab->model_val[u], &tab->model_val[v]);
      if (c == -2) { tab->oom_flag = 1u; return 0u; }
      if (c == 0) {
        if (bb->n_model_eqs >= bb->cap_model_eqs) {
          u32 oc = bb->cap_model_eqs;
          u32 nc = oc * 2u;
          u64 np = grow_arr(tab->heap, reinterpret_cast<u64>(bb->model_eqs),
                            oc, nc, sizeof(NoPair));
          if (np == 0ULL) { tab->oom_flag = 1u; return bb->n_model_eqs; }
          bb->model_eqs = reinterpret_cast<NoPair *>(np);
          bb->cap_model_eqs = nc;
        }
        bb->model_eqs[bb->n_model_eqs].u_var = u;
        bb->model_eqs[bb->n_model_eqs].v_var = v;
        bb->n_model_eqs = bb->n_model_eqs + 1u;
        bb->stat_no_eqs = bb->stat_no_eqs + 1ULL;
      }
    }
  }
  return bb->n_model_eqs;
}

bool lira_no_is_implied_equality(LiraBbState *bb, u32 u_var, u32 v_var) {
  LiraTableau *tab = bb->tab;
  if (tab->oom_flag != 0u) { return false; }
  if (u_var >= tab->n_vars || v_var >= tab->n_vars) { return false; }
  if (tab->var_is_orig[u_var] == static_cast<u8>(0u) ||
      tab->var_is_orig[v_var] == static_cast<u8>(0u)) {
    return false;
  }
  if (u_var == v_var) { return true; }
  if (tab->has_conflict != 0u) { return true; }

  tab->col_snap[0u] = u_var;
  tab->col_snap[1u] = v_var;
  tab->limb_scr[2u] = BI_ONE;
  tab->limb_scr[3u] = BI_NEG_ONE;
  u32 h_lt = lira_register_hyp(tab, HYP_LT, BI_ZERO, tab->col_snap, &tab->limb_scr[2u],
                               2u, 0, LIRA_NONE, HYP_FLAG_ORIG);
  tab->col_snap[0u] = v_var;
  tab->col_snap[1u] = u_var;
  tab->limb_scr[2u] = BI_ONE;
  tab->limb_scr[3u] = BI_NEG_ONE;
  u32 h_gt = lira_register_hyp(tab, HYP_LT, BI_ZERO, tab->col_snap, &tab->limb_scr[2u],
                               2u, 0, LIRA_NONE, HYP_FLAG_ORIG);
  if (h_lt == LIRA_NONE || h_gt == LIRA_NONE) { return false; }
  if (!lira_apply_active_eq_elims(tab, h_lt) ||
      !lira_apply_active_eq_elims(tab, h_gt)) {
    return false;
  }

  {
    SimplexScopeGuard g1(tab);
    if (tab->oom_flag != 0u || !lra_assert_hyp(tab, h_lt)) { return false; }
    if (lra_simplex_check(tab, bb->max_pivots) != LIRA_UNSAT) { return false; }
  }
  {
    SimplexScopeGuard g2(tab);
    if (tab->oom_flag != 0u || !lra_assert_hyp(tab, h_gt)) { return false; }
    if (lra_simplex_check(tab, bb->max_pivots) != LIRA_UNSAT) { return false; }
  }
  return true;
}

bool lira_no_request_trichotomy(LiraBbState *bb, u32 u_var, u32 v_var, u32 *out_hyps3) {
  LiraTableau *tab = bb->tab;
  if (u_var == v_var || u_var >= tab->n_vars || v_var >= tab->n_vars) { return false; }
  if (tab->var_is_orig[u_var] == static_cast<u8>(0u) ||
      tab->var_is_orig[v_var] == static_cast<u8>(0u)) {
    return false;
  }
  u32 a = (u_var < v_var) ? u_var : v_var;
  u32 b = (u_var < v_var) ? v_var : u_var;

  for (u32 i = 0u; i < bb->n_emitted_trich; i = i + 1u) {
    if (bb->emitted_trich[i].u_var == a && bb->emitted_trich[i].v_var == b) {
      return false;
    }
  }
  if (bb->n_emitted_trich >= bb->cap_emitted_trich) {
    u32 oc = bb->cap_emitted_trich;
    u32 nc = oc * 2u;
    u64 np = grow_arr(tab->heap, reinterpret_cast<u64>(bb->emitted_trich), oc, nc, sizeof(NoPair));
    if (np == 0ULL) { tab->oom_flag = 1u; return false; }
    bb->emitted_trich = reinterpret_cast<NoPair *>(np);
    bb->cap_emitted_trich = nc;
  }

  tab->col_snap[0u] = a;
  tab->col_snap[1u] = b;
  tab->limb_scr[2u] = BI_ONE;
  tab->limb_scr[3u] = BI_NEG_ONE;
  u32 h_lt = lira_register_hyp(tab, HYP_LT, BI_ZERO, tab->col_snap, &tab->limb_scr[2u],
                               2u, 0, LIRA_NONE, HYP_FLAG_ORIG);
  u32 h_eq = lira_register_hyp(tab, HYP_EQ, BI_ZERO, tab->col_snap, &tab->limb_scr[2u],
                               2u, 0, LIRA_NONE, HYP_FLAG_ORIG);
  tab->col_snap[0u] = b;
  tab->col_snap[1u] = a;
  u32 h_gt = lira_register_hyp(tab, HYP_LT, BI_ZERO, tab->col_snap, &tab->limb_scr[2u],
                               2u, 0, LIRA_NONE, HYP_FLAG_ORIG);
  if (h_lt == LIRA_NONE || h_eq == LIRA_NONE || h_gt == LIRA_NONE) { return false; }
  if (!lira_apply_active_eq_elims(tab, h_lt) ||
      !lira_apply_active_eq_elims(tab, h_eq) ||
      !lira_apply_active_eq_elims(tab, h_gt)) {
    return false;
  }

  bb->emitted_trich[bb->n_emitted_trich].u_var = a;
  bb->emitted_trich[bb->n_emitted_trich].v_var = b;
  bb->n_emitted_trich = bb->n_emitted_trich + 1u;
  bb->stat_no_trich = bb->stat_no_trich + 1ULL;

  out_hyps3[0u] = h_lt;
  out_hyps3[1u] = h_eq;
  out_hyps3[2u] = h_gt;
  return true;
}

} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.LiraBb`. -/
def liraBbFns : List Fn :=
  lira_bb_tree_fns ++ lira_bb_gcd_fns ++ lira_bb_loop_and_no_fns

theorem liraBbFns_wf : ∀ f ∈ liraBbFns, f.Wf := by
  intro f hf
  simp only [liraBbFns, List.mem_append] at hf
  rcases hf with (h | h) | h
  · exact lira_bb_tree_fns_wf f h
  · exact lira_bb_gcd_fns_wf f h
  · exact lira_bb_loop_and_no_fns_wf f h

end

#guard liraBbFns.length > 0
#guard (liraBbFns.map Fn.name).eraseDups.length == liraBbFns.length

end LeanQbe.T.Examples.Sundance.Src.LiraBb
