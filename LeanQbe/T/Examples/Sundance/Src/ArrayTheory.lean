/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.Egraph
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.Egraph

/-!
# `Sundance.Src.ArrayTheory`: Lazy ROW1/ROW2/ROW-Contra/Const/Ext Propagator (`SUN-ROAD-11a`)

Data-pure `C0++` Theory-of-Arrays (`ArraysEx` + `constArray`) propagator over `DagView` & `Egraph`
(`0` recursion, `0` dynamic heap maps, `<= 6` arguments per function):
- Canonical `CPC1` DAG constructors (`dag_mk_array_select`, `dag_mk_array_store`,
  `dag_mk_array_const`, `dag_mk_array_deq_diff`) matching `Check/Validate.lean` and
  `Spec/SmtExt.lean` bit-for-bit.
- Incremental DAG ingestion (`arr_import_dag`) registering `select`, `store`, and `constArray`
  nodes into flat `ArenaBump` tables and eagerly emitting syntactic `ROW1` (`0x00B2`) and
  `constArray` read collapse (`0x00B2`) unit equalities.
- Lazy E-graph congruence & read-over-write saturation (`arr_propagate_row`):
  - `select`, `store`, and `constArray` E-graph congruence clauses (`0x00B2`),
  - Congruent `constArray` read collapse across e-classes (`0x00B2`),
  - Congruent same-index `ROW1` (`0x00B2`), distinct-index `ROW-contra` (`0x00B1`) when
    `select(store(a, i, v), j) ≠ select(a, j)` is active in `Egraph`, and lazy `ROW2` (`0x00B0`)
    index-split clauses `(i = j) ∨ (select(store(a, i, v), j) = select(a, j))`.
- Lazy extensionality propagator (`arr_propagate_ext`) over active array disequalities
  (both explicit `arr_notify_diseq` trail entries and `Egraph` `diseq_edge`s), constructing
  `k = arrayDeqDiff(a, b)` and emitting `StepOp.arraysExt` (`0x00B3`):
  `(a = b) ∨ ¬(select(a, k) = select(b, k))`.
- Open-addressed `FxHash` deduplication (`ArrDedupSlot`) preventing duplicate lemma emission, plus
  $O(1)$ `arr_push_level` / `arr_backtrack` over the active disequality trail and standalone
  `CPC1`/`CPCP` wire serializers (`arr_serialize_prob_bytes`, `arr_serialize_cert_bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_p1_3_array.hpp" "
#ifndef SUNDANCE_P1_3_ARRAY_HPP
#define SUNDANCE_P1_3_ARRAY_HPP

#include \"sundance_p1_3_egraph.hpp\"

namespace sundance {

static constexpr u32 OP_ARRAY_SELECT   = 0x0080u;
static constexpr u32 OP_ARRAY_STORE    = 0x0081u;
static constexpr u32 OP_ARRAY_CONST    = 0x0082u;
static constexpr u32 OP_ARRAY_DEQ_DIFF = 0x0094u;

static constexpr u32 STEP_ARRAYS_ROW        = 0x00B0u;
static constexpr u32 STEP_ARRAYS_ROW_CONTRA = 0x00B1u;
static constexpr u32 STEP_ARRAYS_ROW1       = 0x00B2u;
static constexpr u32 STEP_ARRAYS_EXT        = 0x00B3u;

static constexpr u32 ARR_DEDUP_ROW1       = 1u;
static constexpr u32 ARR_DEDUP_ROW2       = 2u;
static constexpr u32 ARR_DEDUP_ROW_CONTRA = 3u;
static constexpr u32 ARR_DEDUP_CONST      = 4u;
static constexpr u32 ARR_DEDUP_EXT        = 5u;
static constexpr u32 ARR_DEDUP_CONG       = 6u;

struct ArrSelectRec {
  u32 sel_tid;
  u32 sel_eid;
  u32 arr_tid;
  u32 arr_eid;
  u32 idx_tid;
  u32 idx_eid;
  u32 arr_sort;
  u32 elem_sort;
};

struct ArrStoreRec {
  u32 store_tid;
  u32 store_eid;
  u32 base_tid;
  u32 base_eid;
  u32 idx_tid;
  u32 idx_eid;
  u32 val_tid;
  u32 val_eid;
  u32 arr_sort;
  u32 idx_sort;
  u32 elem_sort;
  u32 row1_done;
};

struct ArrConstRec {
  u32 const_tid;
  u32 const_eid;
  u32 val_tid;
  u32 val_eid;
  u32 arr_sort;
  u32 idx_sort;
  u32 elem_sort;
  u32 _pad;
};

struct ArrDiseqAsn {
  u32 lhs_tid;
  u32 lhs_eid;
  u32 rhs_tid;
  u32 rhs_eid;
  i32 lit;
  u32 arr_sort;
};

struct ArrDedupSlot {
  u32 a;
  u32 b;
  u32 kind;
  u32 used;
};

struct ArrLemma {
  u32 step_op;
  u32 concl_tid;
  u32 n_lits;
  u32 lits_off;
};

_Static_assert(sizeof(ArrSelectRec) == 32, \"ArrSelectRec must be 32B\");
_Static_assert(sizeof(ArrStoreRec) == 48, \"ArrStoreRec must be 48B\");
_Static_assert(sizeof(ArrConstRec) == 32, \"ArrConstRec must be 32B\");
_Static_assert(sizeof(ArrDiseqAsn) == 24, \"ArrDiseqAsn must be 24B\");
_Static_assert(sizeof(ArrDedupSlot) == 16, \"ArrDedupSlot must be 16B\");
_Static_assert(sizeof(ArrLemma) == 16, \"ArrLemma must be 16B\");

struct ArrayTheoryEngine {
  DagView * dag;
  ArrSelectRec * selects;
  ArrStoreRec * stores;
  ArrConstRec * consts;
  ArrDiseqAsn * diseqs;
  u32 * diseq_level_marks;
  ArrDedupSlot * dedup_slots;
  ArrLemma * lemmas;
  u32 * lemma_lits;

  u32 scanned_nodes;
  u32 n_selects;
  u32 cap_selects;
  u32 n_stores;
  u32 cap_stores;
  u32 n_consts;
  u32 cap_consts;
  u32 n_diseqs;
  u32 cap_diseqs;
  u32 decision_level;
  u32 max_levels;
  u32 dedup_cap;
  u32 dedup_mask;

  u32 lemma_head;
  u32 lemma_tail;
  u32 cap_lemmas;
  u32 n_lemma_lits;
  u32 cap_lemma_lits;

  u64 stat_row1;
  u64 stat_row2;
  u64 stat_row_contra;
  u64 stat_const_read;
  u64 stat_ext;
  u64 stat_cong;
  u32 scr_lits[4];
  u32 scr_hl[4];
  u32 scr_hr[4];
  u32 overflowed;
  u32 _pad_ov;
};

u32 dag_mk_array_select(DagView * d, u32 arr_tid, u32 idx_tid);
u32 dag_mk_array_store(DagView * d, u32 arr_tid, u32 idx_tid, u32 val_tid);
u32 dag_mk_array_const(DagView * d, u32 val_tid, u32 arr_sort_id);
u32 dag_mk_array_deq_diff(DagView * d, u32 a_tid, u32 b_tid);
u32 dag_mk_eq_node(DagView * d, u32 lhs_tid, u32 rhs_tid);
u32 dag_mk_neq_node(DagView * d, u32 lhs_tid, u32 rhs_tid);

bool arr_init(ArrayTheoryEngine * at, ArenaBump * ab, DagView * d,
              u32 cap_items, u32 max_levels);
void arr_clear_lemmas(ArrayTheoryEngine * at);
u32  arr_num_pending_lemmas(const ArrayTheoryEngine * at);
u32  arr_pop_lemma_idx(ArrayTheoryEngine * at);
bool arr_push_level(ArrayTheoryEngine * at);
void arr_backtrack(ArrayTheoryEngine * at, u32 target_lvl);
bool arr_notify_diseq(ArrayTheoryEngine * at, Egraph * eg,
                      u32 lhs_tid, u32 rhs_tid, i32 diseq_lit);
bool arr_import_dag(ArrayTheoryEngine * at, Egraph * eg);
void arr_refresh_eids(ArrayTheoryEngine * at, Egraph * eg);
u32  arr_propagate_row(ArrayTheoryEngine * at, Egraph * eg);
u32  arr_propagate_ext(ArrayTheoryEngine * at, Egraph * eg);
u32  arr_propagate_all(ArrayTheoryEngine * at, Egraph * eg);

u64 arr_serialize_prob_bytes(const DagView * d, const u32 * asserts_ptr,
                             u32 n_asserts, u8 * dst, u64 cap);
u64 arr_serialize_cert_bytes(const ArrayTheoryEngine * at, const u32 * asserts_ptr,
                             u32 n_asserts, u8 * dst, u64 cap);

static inline bool arr_is_array_term(const DagView * d, u32 tid) {
  if (d == nullptr || tid >= d->n_nodes) { return false; }
  u32 sid = d->nodes[tid].sort_id;
  return sid < d->n_sorts && d->sorts[sid].kind == SORT_ARRAY;
}

static inline bool arr_dedup_insert(ArrayTheoryEngine * at, u32 a, u32 b, u32 kind) {
  u64 h = fx_mix64((static_cast<u64>(a) << 32ULL) | static_cast<u64>(b));
  h = fx_mix64(h ^ static_cast<u64>(kind));
  u32 slot = static_cast<u32>(h) & at->dedup_mask;
  for (u32 step = 0u; step < at->dedup_cap; step = step + 1u) {
    ArrDedupSlot const & cur = at->dedup_slots[slot];
    if (cur.used == 0u) {
      at->dedup_slots[slot].a = a;
      at->dedup_slots[slot].b = b;
      at->dedup_slots[slot].kind = kind;
      at->dedup_slots[slot].used = 1u;
      return true;
    }
    if (cur.a == a && cur.b == b && cur.kind == kind) {
      return false;
    }
    slot = (slot + 1u) & at->dedup_mask;
  }
  at->overflowed = 1u;
  return false;
}

static inline bool arr_eids_disequal(const Egraph * eg, u32 u, u32 v) {
  u32 ru = eg_find(eg, u);
  u32 rv = eg_find(eg, v);
  if (ru == rv || ru >= eg->n_terms || rv >= eg->n_terms) { return false; }
  u32 de = eg->diseq_head[ru];
  u32 steps = 0u;
  while (de != CPC_NONE_ID && steps <= eg->n_diseq_edges) {
    if (eg_find(eg, eg->diseq_edge[de].other_eid) == rv) { return true; }
    de = eg->diseq_edge[de].next_edge;
    steps = steps + 1u;
  }
  return false;
}

static inline bool arr_push_lemma(ArrayTheoryEngine * at, u32 step_op,
                                  const u32 * lit_tids, u32 n_lits) {
  if (n_lits == 0u || at->lemma_tail >= at->cap_lemmas ||
      n_lits > at->cap_lemma_lits - at->n_lemma_lits) {
    at->overflowed = 1u;
    return false;
  }
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    if (lit_tids[i] == CPC_NONE_ID) {
      at->overflowed = 1u;
      return false;
    }
  }
  u32 concl = (n_lits == 1u) ? lit_tids[0u] : dag_mk_or(at->dag, lit_tids, n_lits);
  if (concl == CPC_NONE_ID) {
    at->overflowed = 1u;
    return false;
  }
  u32 loff = at->n_lemma_lits;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    at->lemma_lits[loff + i] = lit_tids[i];
  }
  at->n_lemma_lits = loff + n_lits;
  u32 idx = at->lemma_tail;
  at->lemmas[idx].step_op = step_op;
  at->lemmas[idx].concl_tid = concl;
  at->lemmas[idx].n_lits = n_lits;
  at->lemmas[idx].lits_off = loff;
  at->lemma_tail = idx + 1u;
  return true;
}

static inline bool arr_push_lemma1(ArrayTheoryEngine * at, u32 step_op, u32 l0) {
  at->scr_lits[0] = l0;
  return arr_push_lemma(at, step_op, at->scr_lits, 1u);
}

static inline bool arr_push_lemma2(ArrayTheoryEngine * at, u32 step_op, u32 l0, u32 l1) {
  at->scr_lits[0] = l0;
  at->scr_lits[1] = l1;
  return arr_push_lemma(at, step_op, at->scr_lits, 2u);
}

static inline bool arr_emit_cong_clause(ArrayTheoryEngine * at, u32 lhs_tid, u32 rhs_tid,
                                        u32 n_hyps) {
  u32 l0 = (lhs_tid < rhs_tid) ? lhs_tid : rhs_tid;
  u32 r0 = (lhs_tid < rhs_tid) ? rhs_tid : lhs_tid;
  if (l0 == r0 || !arr_dedup_insert(at, l0, r0, ARR_DEDUP_CONG)) { return false; }
  u32 nl = 0u;
  for (u32 k = 0u; k < n_hyps && nl < 3u; k = k + 1u) {
    if (at->scr_hl[k] != at->scr_hr[k]) {
      u32 neq = dag_mk_neq_node(at->dag, at->scr_hl[k], at->scr_hr[k]);
      if (neq == CPC_NONE_ID) { at->overflowed = 1u; return false; }
      at->scr_lits[nl] = neq;
      nl = nl + 1u;
    }
  }
  u32 eq_concl = dag_mk_eq_node(at->dag, lhs_tid, rhs_tid);
  if (eq_concl == CPC_NONE_ID) { at->overflowed = 1u; return false; }
  at->scr_lits[nl] = eq_concl;
  nl = nl + 1u;
  if (!arr_push_lemma(at, STEP_ARRAYS_ROW1, at->scr_lits, nl)) { return false; }
  at->stat_cong = at->stat_cong + 1ULL;
  return true;
}

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) array_dag_builders "
#include \"sundance_p1_3_array.hpp\"

namespace sundance {

u32 dag_mk_array_select(DagView * d, u32 arr_tid, u32 idx_tid) {
  if (arr_tid >= d->n_nodes || idx_tid >= d->n_nodes) { return CPC_NONE_ID; }
  u32 asid = d->nodes[arr_tid].sort_id;
  if (asid >= d->n_sorts || d->sorts[asid].kind != SORT_ARRAY) { return CPC_NONE_ID; }
  if (d->nodes[idx_tid].sort_id != d->sorts[asid].a) { return CPC_NONE_ID; }
  return dag_mk_node(d, OP_ARRAY_SELECT, AR_INLINE2, arr_tid, idx_tid, d->sorts[asid].b);
}

u32 dag_mk_array_store(DagView * d, u32 arr_tid, u32 idx_tid, u32 val_tid) {
  if (arr_tid >= d->n_nodes || idx_tid >= d->n_nodes || val_tid >= d->n_nodes) {
    return CPC_NONE_ID;
  }
  u32 asid = d->nodes[arr_tid].sort_id;
  if (asid >= d->n_sorts || d->sorts[asid].kind != SORT_ARRAY) { return CPC_NONE_ID; }
  if (d->nodes[idx_tid].sort_id != d->sorts[asid].a ||
      d->nodes[val_tid].sort_id != d->sorts[asid].b) {
    return CPC_NONE_ID;
  }
  if (3u > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
  u32 saved_pool = d->n_pool;
  d->pool[saved_pool] = arr_tid;
  d->pool[saved_pool + 1u] = idx_tid;
  d->pool[saved_pool + 2u] = val_tid;
  d->n_pool = saved_pool + 3u;
  u32 nid = dag_mk_node(d, OP_ARRAY_STORE, AR_POOLED, saved_pool, 3u, asid);
  if (nid == CPC_NONE_ID || nid + 1u != d->n_nodes) {
    d->n_pool = saved_pool;
  }
  return nid;
}

u32 dag_mk_array_const(DagView * d, u32 val_tid, u32 arr_sort_id) {
  if (val_tid >= d->n_nodes || arr_sort_id >= d->n_sorts) { return CPC_NONE_ID; }
  if (d->sorts[arr_sort_id].kind != SORT_ARRAY ||
      d->nodes[val_tid].sort_id != d->sorts[arr_sort_id].b) {
    return CPC_NONE_ID;
  }
  return dag_mk_node(d, OP_ARRAY_CONST, AR_INLINE1, val_tid, 0u, arr_sort_id);
}

u32 dag_mk_array_deq_diff(DagView * d, u32 a_tid, u32 b_tid) {
  if (a_tid >= d->n_nodes || b_tid >= d->n_nodes) { return CPC_NONE_ID; }
  u32 asid = d->nodes[a_tid].sort_id;
  if (asid != d->nodes[b_tid].sort_id || asid >= d->n_sorts ||
      d->sorts[asid].kind != SORT_ARRAY) {
    return CPC_NONE_ID;
  }
  return dag_mk_node(d, OP_ARRAY_DEQ_DIFF, AR_INLINE2, a_tid, b_tid, d->sorts[asid].a);
}

u32 dag_mk_eq_node(DagView * d, u32 lhs_tid, u32 rhs_tid) {
  if (lhs_tid >= d->n_nodes || rhs_tid >= d->n_nodes) { return CPC_NONE_ID; }
  if (d->nodes[lhs_tid].sort_id != d->nodes[rhs_tid].sort_id) { return CPC_NONE_ID; }
  return dag_mk_node(d, OP_EQ, AR_INLINE2, lhs_tid, rhs_tid, d->bool_sort);
}

u32 dag_mk_neq_node(DagView * d, u32 lhs_tid, u32 rhs_tid) {
  u32 eq_tid = dag_mk_eq_node(d, lhs_tid, rhs_tid);
  if (eq_tid == CPC_NONE_ID) { return CPC_NONE_ID; }
  return dag_mk_node(d, OP_NOT, AR_INLINE1, eq_tid, 0u, d->bool_sort);
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) array_theory_state "
#include \"sundance_p1_3_array.hpp\"

namespace sundance {

bool arr_init(ArrayTheoryEngine * at, ArenaBump * ab, DagView * d,
              u32 cap_items, u32 max_levels) {
  if (cap_items < 16u) { cap_items = 16u; }
  if (max_levels < 8u) { max_levels = 8u; }
  bool big = (cap_items >= 256u);
  u32 cap_sel = big ? (cap_items * 4u) : cap_items;
  u32 cap_st = big ? (cap_items * 2u) : cap_items;
  u32 dedup_cap = next_pow2_u32(cap_items * (big ? 64u : 32u));
  u32 cap_lem = cap_items * (big ? 16u : 8u);
  u32 cap_llits = cap_lem * 4u;
  u32 cap_dis = cap_items * 4u;

  at->dag = d;
  at->selects = reinterpret_cast<ArrSelectRec *>(
      ab->alloc_bytes(static_cast<u64>(cap_sel) * sizeof(ArrSelectRec), 8ULL));
  at->stores = reinterpret_cast<ArrStoreRec *>(
      ab->alloc_bytes(static_cast<u64>(cap_st) * sizeof(ArrStoreRec), 8ULL));
  at->consts = reinterpret_cast<ArrConstRec *>(
      ab->alloc_bytes(static_cast<u64>(cap_items) * sizeof(ArrConstRec), 8ULL));
  at->diseqs = reinterpret_cast<ArrDiseqAsn *>(
      ab->alloc_bytes(static_cast<u64>(cap_dis) * sizeof(ArrDiseqAsn), 8ULL));
  at->diseq_level_marks = reinterpret_cast<u32 *>(
      ab->alloc_bytes(static_cast<u64>(max_levels + 1u) * 4ULL, 4ULL));
  at->dedup_slots = reinterpret_cast<ArrDedupSlot *>(
      ab->alloc_bytes(static_cast<u64>(dedup_cap) * sizeof(ArrDedupSlot), 8ULL));
  at->lemmas = reinterpret_cast<ArrLemma *>(
      ab->alloc_bytes(static_cast<u64>(cap_lem) * sizeof(ArrLemma), 8ULL));
  at->lemma_lits = reinterpret_cast<u32 *>(
      ab->alloc_bytes(static_cast<u64>(cap_llits) * 4ULL, 4ULL));

  if (at->selects == nullptr || at->stores == nullptr || at->consts == nullptr ||
      at->diseqs == nullptr || at->diseq_level_marks == nullptr ||
      at->dedup_slots == nullptr || at->lemmas == nullptr || at->lemma_lits == nullptr) {
    return false;
  }

  at->scanned_nodes = 0u;
  at->n_selects = 0u;
  at->cap_selects = cap_sel;
  at->n_stores = 0u;
  at->cap_stores = cap_st;
  at->n_consts = 0u;
  at->cap_consts = cap_items;
  at->n_diseqs = 0u;
  at->cap_diseqs = cap_dis;
  at->decision_level = 0u;
  at->max_levels = max_levels;
  at->dedup_cap = dedup_cap;
  at->dedup_mask = dedup_cap - 1u;
  at->lemma_head = 0u;
  at->lemma_tail = 0u;
  at->cap_lemmas = cap_lem;
  at->n_lemma_lits = 0u;
  at->cap_lemma_lits = cap_llits;
  at->stat_row1 = 0ULL;
  at->stat_row2 = 0ULL;
  at->stat_row_contra = 0ULL;
  at->stat_const_read = 0ULL;
  at->stat_ext = 0ULL;
  at->stat_cong = 0ULL;
  at->overflowed = 0u;
  at->_pad_ov = 0u;
  return true;
}

void arr_clear_lemmas(ArrayTheoryEngine * at) {
  at->lemma_head = 0u;
  at->lemma_tail = 0u;
  at->n_lemma_lits = 0u;
}

u32 arr_num_pending_lemmas(const ArrayTheoryEngine * at) {
  return (at->lemma_tail >= at->lemma_head) ? (at->lemma_tail - at->lemma_head) : 0u;
}

u32 arr_pop_lemma_idx(ArrayTheoryEngine * at) {
  if (at->lemma_head >= at->lemma_tail) { return CPC_NONE_ID; }
  u32 idx = at->lemma_head;
  at->lemma_head = idx + 1u;
  return idx;
}

bool arr_push_level(ArrayTheoryEngine * at) {
  if (at->decision_level >= at->max_levels) { at->overflowed = 1u; return false; }
  at->diseq_level_marks[at->decision_level] = at->n_diseqs;
  at->decision_level = at->decision_level + 1u;
  return true;
}

void arr_backtrack(ArrayTheoryEngine * at, u32 target_lvl) {
  if (target_lvl >= at->decision_level) { return; }
  at->n_diseqs = at->diseq_level_marks[target_lvl];
  at->decision_level = target_lvl;
}

bool arr_notify_diseq(ArrayTheoryEngine * at, Egraph * eg,
                      u32 lhs_tid, u32 rhs_tid, i32 diseq_lit) {
  DagView * d = at->dag;
  if (lhs_tid >= d->n_nodes || rhs_tid >= d->n_nodes) { return false; }
  u32 sid = d->nodes[lhs_tid].sort_id;
  if (sid != d->nodes[rhs_tid].sort_id || sid >= d->n_sorts ||
      d->sorts[sid].kind != SORT_ARRAY) {
    return false;
  }
  u32 le = eg_import_dag_term(eg, d, lhs_tid);
  u32 re = eg_import_dag_term(eg, d, rhs_tid);
  if (le == CPC_NONE_ID || re == CPC_NONE_ID || at->n_diseqs >= at->cap_diseqs) {
    at->overflowed = 1u;
    return false;
  }
  u32 idx = at->n_diseqs;
  at->diseqs[idx].lhs_tid = lhs_tid;
  at->diseqs[idx].lhs_eid = le;
  at->diseqs[idx].rhs_tid = rhs_tid;
  at->diseqs[idx].rhs_eid = re;
  at->diseqs[idx].lit = diseq_lit;
  at->diseqs[idx].arr_sort = sid;
  at->n_diseqs = idx + 1u;
  return true;
}

bool arr_import_dag(ArrayTheoryEngine * at, Egraph * eg) {
  DagView * d = at->dag;
  while (at->scanned_nodes < d->n_nodes) {
    u32 tid = at->scanned_nodes;
    at->scanned_nodes = tid + 1u;
    NodeRec const & nd = d->nodes[tid];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    if (op == OP_ARRAY_SELECT && ar == AR_INLINE2) {
      u32 arr_tid = nd.a0;
      u32 idx_tid = nd.a1;
      u32 sel_eid = eg_import_dag_term(eg, d, tid);
      u32 arr_eid = eg_import_dag_term(eg, d, arr_tid);
      u32 idx_eid = eg_import_dag_term(eg, d, idx_tid);
      if (sel_eid == CPC_NONE_ID || arr_eid == CPC_NONE_ID || idx_eid == CPC_NONE_ID) {
        at->overflowed = 1u;
        return false;
      }
      if (at->n_selects < at->cap_selects) {
        u32 si = at->n_selects;
        at->selects[si].sel_tid = tid;
        at->selects[si].sel_eid = sel_eid;
        at->selects[si].arr_tid = arr_tid;
        at->selects[si].arr_eid = arr_eid;
        at->selects[si].idx_tid = idx_tid;
        at->selects[si].idx_eid = idx_eid;
        at->selects[si].arr_sort = d->nodes[arr_tid].sort_id;
        at->selects[si].elem_sort = nd.sort_id;
        at->n_selects = si + 1u;
      } else {
        at->overflowed = 1u;
      }
      NodeRec const & and_rec = d->nodes[arr_tid];
      if (node_op(and_rec) == OP_ARRAY_STORE && node_ar(and_rec) == AR_POOLED &&
          and_rec.a1 == 3u) {
        u32 st_idx = d->pool[and_rec.a0 + 1u];
        u32 st_val = d->pool[and_rec.a0 + 2u];
        if (st_idx == idx_tid && arr_dedup_insert(at, tid, st_val, ARR_DEDUP_ROW1)) {
          u32 eq_tid = dag_mk_eq_node(d, tid, st_val);
          if (arr_push_lemma1(at, STEP_ARRAYS_ROW1, eq_tid)) {
            at->stat_row1 = at->stat_row1 + 1ULL;
          }
        }
      } else if (node_op(and_rec) == OP_ARRAY_CONST && node_ar(and_rec) == AR_INLINE1) {
        u32 c_val = and_rec.a0;
        if (arr_dedup_insert(at, tid, c_val, ARR_DEDUP_CONST)) {
          u32 eq_tid = dag_mk_eq_node(d, tid, c_val);
          if (arr_push_lemma1(at, STEP_ARRAYS_ROW1, eq_tid)) {
            at->stat_const_read = at->stat_const_read + 1ULL;
          }
        }
      }
    } else if (op == OP_ARRAY_STORE && ar == AR_POOLED && nd.a1 == 3u) {
      u32 b_tid = d->pool[nd.a0];
      u32 i_tid = d->pool[nd.a0 + 1u];
      u32 v_tid = d->pool[nd.a0 + 2u];
      u32 st_eid = eg_import_dag_term(eg, d, tid);
      u32 b_eid = eg_import_dag_term(eg, d, b_tid);
      u32 i_eid = eg_import_dag_term(eg, d, i_tid);
      u32 v_eid = eg_import_dag_term(eg, d, v_tid);
      if (st_eid == CPC_NONE_ID || b_eid == CPC_NONE_ID ||
          i_eid == CPC_NONE_ID || v_eid == CPC_NONE_ID) {
        at->overflowed = 1u;
        return false;
      }
      if (at->n_stores < at->cap_stores && nd.sort_id < d->n_sorts) {
        u32 wi = at->n_stores;
        at->stores[wi].store_tid = tid;
        at->stores[wi].store_eid = st_eid;
        at->stores[wi].base_tid = b_tid;
        at->stores[wi].base_eid = b_eid;
        at->stores[wi].idx_tid = i_tid;
        at->stores[wi].idx_eid = i_eid;
        at->stores[wi].val_tid = v_tid;
        at->stores[wi].val_eid = v_eid;
        at->stores[wi].arr_sort = nd.sort_id;
        at->stores[wi].idx_sort = d->sorts[nd.sort_id].a;
        at->stores[wi].elem_sort = d->sorts[nd.sort_id].b;
        at->stores[wi].row1_done = 0u;
        at->n_stores = wi + 1u;
      } else {
        at->overflowed = 1u;
      }
    } else if (op == OP_ARRAY_CONST && ar == AR_INLINE1) {
      u32 v_tid = nd.a0;
      u32 c_eid = eg_import_dag_term(eg, d, tid);
      u32 v_eid = eg_import_dag_term(eg, d, v_tid);
      if (c_eid == CPC_NONE_ID || v_eid == CPC_NONE_ID) {
        at->overflowed = 1u;
        return false;
      }
      if (at->n_consts < at->cap_consts && nd.sort_id < d->n_sorts) {
        u32 ci = at->n_consts;
        at->consts[ci].const_tid = tid;
        at->consts[ci].const_eid = c_eid;
        at->consts[ci].val_tid = v_tid;
        at->consts[ci].val_eid = v_eid;
        at->consts[ci].arr_sort = nd.sort_id;
        at->consts[ci].idx_sort = d->sorts[nd.sort_id].a;
        at->consts[ci].elem_sort = d->sorts[nd.sort_id].b;
        at->consts[ci]._pad = 0u;
        at->n_consts = ci + 1u;
      } else {
        at->overflowed = 1u;
      }
    } else if (op == OP_ARRAY_DEQ_DIFF && ar == AR_INLINE2) {
      eg_import_dag_term(eg, d, nd.a0);
      eg_import_dag_term(eg, d, nd.a1);
      eg_import_dag_term(eg, d, tid);
    }
  }
  return true;
}

void arr_refresh_eids(ArrayTheoryEngine * at, Egraph * eg) {
  DagView * d = at->dag;
  for (u32 i = 0u; i < at->n_selects; i = i + 1u) {
    at->selects[i].sel_eid = eg_import_dag_term(eg, d, at->selects[i].sel_tid);
    at->selects[i].arr_eid = eg_import_dag_term(eg, d, at->selects[i].arr_tid);
    at->selects[i].idx_eid = eg_import_dag_term(eg, d, at->selects[i].idx_tid);
  }
  for (u32 i = 0u; i < at->n_stores; i = i + 1u) {
    at->stores[i].store_eid = eg_import_dag_term(eg, d, at->stores[i].store_tid);
    at->stores[i].base_eid = eg_import_dag_term(eg, d, at->stores[i].base_tid);
    at->stores[i].idx_eid = eg_import_dag_term(eg, d, at->stores[i].idx_tid);
    at->stores[i].val_eid = eg_import_dag_term(eg, d, at->stores[i].val_tid);
  }
  for (u32 i = 0u; i < at->n_consts; i = i + 1u) {
    at->consts[i].const_eid = eg_import_dag_term(eg, d, at->consts[i].const_tid);
    at->consts[i].val_eid = eg_import_dag_term(eg, d, at->consts[i].val_tid);
  }
  for (u32 i = 0u; i < at->n_diseqs; i = i + 1u) {
    at->diseqs[i].lhs_eid = eg_import_dag_term(eg, d, at->diseqs[i].lhs_tid);
    at->diseqs[i].rhs_eid = eg_import_dag_term(eg, d, at->diseqs[i].rhs_tid);
  }
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) array_theory_prop "
#include \"sundance_p1_3_array.hpp\"

namespace sundance {

static u32 arr_propagate_congruence(ArrayTheoryEngine * at, Egraph * eg) {
  u32 before = at->lemma_tail;
  for (u32 i = 0u; i < at->n_selects; i = i + 1u) {
    ArrSelectRec const & s1 = at->selects[i];
    for (u32 j = i + 1u; j < at->n_selects; j = j + 1u) {
      ArrSelectRec const & s2 = at->selects[j];
      if (s1.arr_sort == s2.arr_sort &&
          !eg_are_equal(eg, s1.sel_eid, s2.sel_eid) &&
          eg_are_equal(eg, s1.arr_eid, s2.arr_eid) &&
          eg_are_equal(eg, s1.idx_eid, s2.idx_eid)) {
        at->scr_hl[0] = s1.arr_tid;
        at->scr_hl[1] = s1.idx_tid;
        at->scr_hr[0] = s2.arr_tid;
        at->scr_hr[1] = s2.idx_tid;
        arr_emit_cong_clause(at, s1.sel_tid, s2.sel_tid, 2u);
      }
    }
  }
  for (u32 i = 0u; i < at->n_consts; i = i + 1u) {
    ArrConstRec const & c1 = at->consts[i];
    for (u32 j = i + 1u; j < at->n_consts; j = j + 1u) {
      ArrConstRec const & c2 = at->consts[j];
      if (c1.arr_sort == c2.arr_sort &&
          !eg_are_equal(eg, c1.const_eid, c2.const_eid) &&
          eg_are_equal(eg, c1.val_eid, c2.val_eid)) {
        at->scr_hl[0] = c1.val_tid;
        at->scr_hr[0] = c2.val_tid;
        arr_emit_cong_clause(at, c1.const_tid, c2.const_tid, 1u);
      }
    }
  }
  for (u32 i = 0u; i < at->n_stores; i = i + 1u) {
    ArrStoreRec const & w1 = at->stores[i];
    for (u32 j = i + 1u; j < at->n_stores; j = j + 1u) {
      ArrStoreRec const & w2 = at->stores[j];
      if (w1.arr_sort == w2.arr_sort &&
          !eg_are_equal(eg, w1.store_eid, w2.store_eid) &&
          eg_are_equal(eg, w1.base_eid, w2.base_eid) &&
          eg_are_equal(eg, w1.idx_eid, w2.idx_eid) &&
          eg_are_equal(eg, w1.val_eid, w2.val_eid)) {
        at->scr_hl[0] = w1.base_tid;
        at->scr_hl[1] = w1.idx_tid;
        at->scr_hl[2] = w1.val_tid;
        at->scr_hr[0] = w2.base_tid;
        at->scr_hr[1] = w2.idx_tid;
        at->scr_hr[2] = w2.val_tid;
        arr_emit_cong_clause(at, w1.store_tid, w2.store_tid, 3u);
      }
    }
  }
  return at->lemma_tail - before;
}

static u32 arr_propagate_upward(ArrayTheoryEngine * at, Egraph * eg) {
  DagView * d = at->dag;
  u32 before = at->lemma_tail;
  for (u32 wi = 0u; wi < at->n_stores; wi = wi + 1u) {
    u32 st_r = eg_find(eg, at->stores[wi].store_eid);
    if (at->stores[wi].row1_done == 0u && st_r < eg->n_terms && eg->class_size[st_r] > 1u) {
      at->stores[wi].row1_done = 1u;
      u32 sw0 = dag_mk_array_select(d, at->stores[wi].store_tid, at->stores[wi].idx_tid);
      if (sw0 == CPC_NONE_ID) { at->overflowed = 1u; return at->lemma_tail - before; }
      arr_import_dag(at, eg);
    }
  }
  u32 n_sel_snap = at->n_selects;
  for (u32 si = 0u; si < n_sel_snap; si = si + 1u) {
    u32 sel_tid = at->selects[si].sel_tid;
    u32 b_tid = at->selects[si].arr_tid;
    u32 b_eid = at->selects[si].arr_eid;
    u32 j_tid = at->selects[si].idx_tid;
    u32 j_eid = at->selects[si].idx_eid;
    u32 asort = at->selects[si].arr_sort;
    for (u32 wi = 0u; wi < at->n_stores; wi = wi + 1u) {
      if (at->stores[wi].arr_sort != asort ||
          !eg_are_equal(eg, b_eid, at->stores[wi].base_eid)) { continue; }
      u32 st_tid = at->stores[wi].store_tid;
      u32 base_tid = at->stores[wi].base_tid;
      u32 i_tid = at->stores[wi].idx_tid;
      u32 i_eid = at->stores[wi].idx_eid;
      if (eg_are_equal(eg, i_eid, j_eid)) { continue; }
      u32 sw_tid = dag_mk_array_select(d, st_tid, j_tid);
      u32 sr_tid = (b_tid == base_tid) ? sel_tid : dag_mk_array_select(d, base_tid, j_tid);
      if (sw_tid == CPC_NONE_ID || sr_tid == CPC_NONE_ID) {
        at->overflowed = 1u; return at->lemma_tail - before;
      }
      u32 sw_eid = eg_import_dag_term(eg, d, sw_tid);
      u32 sr_eid = eg_import_dag_term(eg, d, sr_tid);
      arr_import_dag(at, eg);
      if (sw_eid == CPC_NONE_ID || sr_eid == CPC_NONE_ID) {
        at->overflowed = 1u; return at->lemma_tail - before;
      }
      if (b_tid != base_tid) {
        at->scr_hl[0] = b_tid; at->scr_hl[1] = j_tid;
        at->scr_hr[0] = base_tid; at->scr_hr[1] = j_tid;
        arr_emit_cong_clause(at, sel_tid, sr_tid, 2u);
      }
      if (arr_eids_disequal(eg, sw_eid, sr_eid)) {
        if (arr_dedup_insert(at, sw_tid, sr_tid, ARR_DEDUP_ROW_CONTRA)) {
          u32 eq_sr = dag_mk_eq_node(d, sw_tid, sr_tid);
          u32 eq_ij = dag_mk_eq_node(d, i_tid, j_tid);
          if (arr_push_lemma2(at, STEP_ARRAYS_ROW_CONTRA, eq_sr, eq_ij)) {
            at->stat_row_contra = at->stat_row_contra + 1ULL;
          }
        }
      } else if (arr_dedup_insert(at, sw_tid, sr_tid, ARR_DEDUP_ROW2)) {
        u32 eq_ij = dag_mk_eq_node(d, i_tid, j_tid);
        u32 eq_sr = dag_mk_eq_node(d, sw_tid, sr_tid);
        if (arr_push_lemma2(at, STEP_ARRAYS_ROW, eq_ij, eq_sr)) {
          at->stat_row2 = at->stat_row2 + 1ULL;
        }
      }
    }
  }
  arr_import_dag(at, eg);
  return at->lemma_tail - before;
}

u32 arr_propagate_row(ArrayTheoryEngine * at, Egraph * eg) {
  arr_import_dag(at, eg);
  arr_refresh_eids(at, eg);
  u32 before = at->lemma_tail;
  arr_propagate_congruence(at, eg);
  DagView * d = at->dag;

  u32 n_sel_snap = at->n_selects;
  for (u32 si = 0u; si < n_sel_snap; si = si + 1u) {
    u32 sel_tid = at->selects[si].sel_tid;
    u32 arr_tid = at->selects[si].arr_tid;
    u32 arr_eid = at->selects[si].arr_eid;
    u32 j_tid   = at->selects[si].idx_tid;
    u32 j_eid   = at->selects[si].idx_eid;
    u32 asort   = at->selects[si].arr_sort;

    for (u32 ci = 0u; ci < at->n_consts; ci = ci + 1u) {
      u32 c_tid = at->consts[ci].const_tid;
      u32 c_eid = at->consts[ci].const_eid;
      u32 v_tid = at->consts[ci].val_tid;
      if (at->consts[ci].arr_sort != asort || !eg_are_equal(eg, arr_eid, c_eid)) {
        continue;
      }
      u32 sc_tid = (arr_tid == c_tid) ? sel_tid : dag_mk_array_select(d, c_tid, j_tid);
      if (sc_tid == CPC_NONE_ID) { at->overflowed = 1u; continue; }
      arr_import_dag(at, eg);
      if (arr_tid != c_tid) {
        at->scr_hl[0] = arr_tid;
        at->scr_hl[1] = j_tid;
        at->scr_hr[0] = c_tid;
        at->scr_hr[1] = j_tid;
        arr_emit_cong_clause(at, sel_tid, sc_tid, 2u);
      }
      if (arr_dedup_insert(at, sc_tid, v_tid, ARR_DEDUP_CONST)) {
        u32 eq_tid = dag_mk_eq_node(d, sc_tid, v_tid);
        if (arr_push_lemma1(at, STEP_ARRAYS_ROW1, eq_tid)) {
          at->stat_const_read = at->stat_const_read + 1ULL;
        }
      }
    }

    for (u32 wi = 0u; wi < at->n_stores; wi = wi + 1u) {
      u32 st_tid   = at->stores[wi].store_tid;
      u32 st_eid   = at->stores[wi].store_eid;
      u32 base_tid = at->stores[wi].base_tid;
      u32 i_tid    = at->stores[wi].idx_tid;
      u32 i_eid    = at->stores[wi].idx_eid;
      u32 v_tid    = at->stores[wi].val_tid;
      if (at->stores[wi].arr_sort != asort || !eg_are_equal(eg, arr_eid, st_eid)) {
        continue;
      }
      u32 sw_tid = (arr_tid == st_tid) ? sel_tid : dag_mk_array_select(d, st_tid, j_tid);
      if (sw_tid == CPC_NONE_ID) { at->overflowed = 1u; continue; }
      u32 sw_eid = eg_import_dag_term(eg, d, sw_tid);
      arr_import_dag(at, eg);
      if (arr_tid != st_tid) {
        at->scr_hl[0] = arr_tid;
        at->scr_hl[1] = j_tid;
        at->scr_hr[0] = st_tid;
        at->scr_hr[1] = j_tid;
        arr_emit_cong_clause(at, sel_tid, sw_tid, 2u);
      }

      if (i_tid == j_tid) {
        if (arr_dedup_insert(at, sw_tid, v_tid, ARR_DEDUP_ROW1)) {
          u32 eq_tid = dag_mk_eq_node(d, sw_tid, v_tid);
          if (arr_push_lemma1(at, STEP_ARRAYS_ROW1, eq_tid)) {
            at->stat_row1 = at->stat_row1 + 1ULL;
          }
        }
      } else if (eg_are_equal(eg, i_eid, j_eid)) {
        if (arr_dedup_insert(at, sw_tid, v_tid, ARR_DEDUP_ROW1)) {
          u32 neq_ij = dag_mk_neq_node(d, i_tid, j_tid);
          u32 eq_sv = dag_mk_eq_node(d, sw_tid, v_tid);
          if (arr_push_lemma2(at, STEP_ARRAYS_ROW1, neq_ij, eq_sv)) {
            at->stat_row1 = at->stat_row1 + 1ULL;
          }
        }
      } else {
        u32 sr_tid = dag_mk_array_select(d, base_tid, j_tid);
        if (sr_tid == CPC_NONE_ID) { at->overflowed = 1u; continue; }
        u32 sr_eid = eg_import_dag_term(eg, d, sr_tid);
        arr_import_dag(at, eg);
        if (sw_eid != CPC_NONE_ID && sr_eid != CPC_NONE_ID &&
            arr_eids_disequal(eg, sw_eid, sr_eid)) {
          if (arr_dedup_insert(at, sw_tid, sr_tid, ARR_DEDUP_ROW_CONTRA)) {
            u32 eq_sr = dag_mk_eq_node(d, sw_tid, sr_tid);
            u32 eq_ij = dag_mk_eq_node(d, i_tid, j_tid);
            if (arr_push_lemma2(at, STEP_ARRAYS_ROW_CONTRA, eq_sr, eq_ij)) {
              at->stat_row_contra = at->stat_row_contra + 1ULL;
            }
          }
        } else if (arr_dedup_insert(at, sw_tid, sr_tid, ARR_DEDUP_ROW2)) {
          u32 eq_ij = dag_mk_eq_node(d, i_tid, j_tid);
          u32 eq_sr = dag_mk_eq_node(d, sw_tid, sr_tid);
          if (arr_push_lemma2(at, STEP_ARRAYS_ROW, eq_ij, eq_sr)) {
            at->stat_row2 = at->stat_row2 + 1ULL;
          }
        }
      }
    }
  }
  if (at->lemma_tail == before) {
    arr_propagate_upward(at, eg);
  }
  arr_import_dag(at, eg);
  return at->lemma_tail - before;
}

static void arr_try_emit_ext_pair(ArrayTheoryEngine * at, Egraph * eg,
                                  u32 a_tid, u32 a_eid, u32 b_tid, u32 b_eid) {
  DagView * d = at->dag;
  if (a_tid >= d->n_nodes || b_tid >= d->n_nodes || eg_are_equal(eg, a_eid, b_eid)) {
    return;
  }
  u32 sid = d->nodes[a_tid].sort_id;
  if (sid != d->nodes[b_tid].sort_id || sid >= d->n_sorts ||
      d->sorts[sid].kind != SORT_ARRAY) {
    return;
  }
  u32 lo = (a_tid < b_tid) ? a_tid : b_tid;
  u32 hi = (a_tid < b_tid) ? b_tid : a_tid;
  if (!arr_dedup_insert(at, lo, hi, ARR_DEDUP_EXT)) { return; }
  u32 k_tid = dag_mk_array_deq_diff(d, lo, hi);
  if (k_tid == CPC_NONE_ID) { at->overflowed = 1u; return; }
  u32 sa_tid = dag_mk_array_select(d, lo, k_tid);
  u32 sb_tid = dag_mk_array_select(d, hi, k_tid);
  if (sa_tid == CPC_NONE_ID || sb_tid == CPC_NONE_ID) { at->overflowed = 1u; return; }
  u32 eq_ab = dag_mk_eq_node(d, lo, hi);
  u32 neq_sab = dag_mk_neq_node(d, sa_tid, sb_tid);
  if (arr_push_lemma2(at, STEP_ARRAYS_EXT, eq_ab, neq_sab)) {
    at->stat_ext = at->stat_ext + 1ULL;
    arr_import_dag(at, eg);
  }
}

u32 arr_propagate_ext(ArrayTheoryEngine * at, Egraph * eg) {
  arr_import_dag(at, eg);
  arr_refresh_eids(at, eg);
  u32 before = at->lemma_tail;
  for (u32 i = 0u; i < at->n_diseqs; i = i + 1u) {
    ArrDiseqAsn const & dq = at->diseqs[i];
    arr_try_emit_ext_pair(at, eg, dq.lhs_tid, dq.lhs_eid, dq.rhs_tid, dq.rhs_eid);
  }
  for (u32 de = 0u; de < eg->n_diseq_edges; de = de + 1u) {
    u32 u = eg->diseq_edge[de].self_eid;
    u32 v = eg->diseq_edge[de].other_eid;
    if (u < eg->n_terms && v < eg->n_terms) {
      u32 ut = eg->node_term[u];
      u32 vt = eg->node_term[v];
      if (ut != CPC_NONE_ID && vt != CPC_NONE_ID) {
        arr_try_emit_ext_pair(at, eg, ut, u, vt, v);
      }
    }
  }
  return at->lemma_tail - before;
}

u32 arr_propagate_all(ArrayTheoryEngine * at, Egraph * eg) {
  u32 before = at->lemma_tail;
  arr_import_dag(at, eg);
  arr_propagate_ext(at, eg);
  arr_propagate_row(at, eg);
  return at->lemma_tail - before;
}

static inline void arr_wr32(u8 * p, u64 off, u32 v) {
  p[off]        = static_cast<u8>(v & 0xFFu);
  p[off + 1ULL] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16u) & 0xFFu);
  p[off + 3ULL] = static_cast<u8>((v >> 24u) & 0xFFu);
}

u64 arr_serialize_prob_bytes(const DagView * d, const u32 * asserts_ptr,
                             u32 n_asserts, u8 * dst, u64 cap) {
  u32 ns = d->n_sorts;
  u32 nsy = d->n_syms;
  u32 nn = d->n_nodes;
  u32 np = d->n_pool;
  u64 p_bytes = (static_cast<u64>(np) * 4ULL + 7ULL) & (~7ULL);
  u64 a_bytes = (static_cast<u64>(n_asserts) * 4ULL + 7ULL) & (~7ULL);
  u64 tot = 64ULL + static_cast<u64>(ns) * 16ULL + static_cast<u64>(nsy) * 16ULL +
            static_cast<u64>(nn) * 16ULL + p_bytes + a_bytes;
  if (tot > cap) { return 0ULL; }
  for (u64 z = 0ULL; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  arr_wr32(dst, 0ULL, CPC_PROB_MAGIC);
  arr_wr32(dst, 4ULL, CPC_WIRE_VERSION);
  arr_wr32(dst, 8ULL, ns);
  arr_wr32(dst, 12ULL, nsy);
  arr_wr32(dst, 16ULL, nn);
  arr_wr32(dst, 20ULL, np);
  arr_wr32(dst, 28ULL, n_asserts);
  arr_wr32(dst, 40ULL, static_cast<u32>(tot));
  u64 cur = 64ULL;
  for (u32 i = 0u; i < ns; i = i + 1u) {
    arr_wr32(dst, cur, d->sorts[i].self);
    arr_wr32(dst, cur + 4ULL, d->sorts[i].kind);
    arr_wr32(dst, cur + 8ULL, d->sorts[i].a);
    arr_wr32(dst, cur + 12ULL, d->sorts[i].b);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    arr_wr32(dst, cur, d->syms[i].self);
    arr_wr32(dst, cur + 4ULL, d->syms[i].kind_arity);
    arr_wr32(dst, cur + 8ULL, d->syms[i].ret_sort);
    arr_wr32(dst, cur + 12ULL, d->syms[i].pool_off);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    arr_wr32(dst, cur, d->nodes[i].a0);
    arr_wr32(dst, cur + 4ULL, d->nodes[i].a1);
    arr_wr32(dst, cur + 8ULL, d->nodes[i].op_ar);
    arr_wr32(dst, cur + 12ULL, d->nodes[i].sort_id);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < np; i = i + 1u) {
    arr_wr32(dst, cur + static_cast<u64>(i) * 4ULL, d->pool[i]);
  }
  cur = cur + p_bytes;
  for (u32 i = 0u; i < n_asserts; i = i + 1u) {
    arr_wr32(dst, cur + static_cast<u64>(i) * 4ULL,
             (asserts_ptr != nullptr) ? asserts_ptr[i] : 0u);
  }
  return tot;
}

u64 arr_serialize_cert_bytes(const ArrayTheoryEngine * at, const u32 * asserts_ptr,
                             u32 n_asserts, u8 * dst, u64 cap) {
  u32 n_lem = at->lemma_tail;
  u32 n_steps = n_asserts + n_lem;
  u32 sw = n_asserts * 5u + n_lem * 4u;
  u64 step_bytes = (static_cast<u64>(sw) * 4ULL + 7ULL) & (~7ULL);
  u64 tot = 64ULL + step_bytes;
  if (tot > cap) { return 0ULL; }
  for (u64 z = 0ULL; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  arr_wr32(dst, 0ULL, CPC_CERT_MAGIC);
  arr_wr32(dst, 4ULL, CPC_WIRE_VERSION);
  arr_wr32(dst, 28ULL, n_steps);
  arr_wr32(dst, 32ULL, sw);
  arr_wr32(dst, 40ULL, 65536u);
  u64 pos = 64ULL;
  for (u32 a = 0u; a < n_asserts; a = a + 1u) {
    arr_wr32(dst, pos, STEP_ASSUME);
    arr_wr32(dst, pos + 4ULL, (asserts_ptr != nullptr) ? asserts_ptr[a] : 0u);
    arr_wr32(dst, pos + 8ULL, 0u);
    arr_wr32(dst, pos + 12ULL, 1u);
    arr_wr32(dst, pos + 16ULL, a);
    pos = pos + 20ULL;
  }
  for (u32 l = 0u; l < n_lem; l = l + 1u) {
    arr_wr32(dst, pos, at->lemmas[l].step_op);
    arr_wr32(dst, pos + 4ULL, at->lemmas[l].concl_tid);
    arr_wr32(dst, pos + 8ULL, 0u);
    arr_wr32(dst, pos + 12ULL, 0u);
    pos = pos + 16ULL;
  }
  return tot;
}

} // namespace sundance
"

/-- Functions elaborated in `Sundance.Src.ArrayTheory`. -/
def array_theory_fns : List Fn :=
  array_dag_builders_fns ++ array_theory_state_fns ++ array_theory_prop_fns

/-- Closed standalone `LeanQbe.T.Module` linking `Egraph` + `ArrayTheory` (`0` externs). -/
def arrayTheoryModule : LeanQbe.T.Module :=
  { fns := egraph_fns ++ array_theory_fns, externs := [], exits := [] }

end -- @[expose] public section

#guard arrayTheoryModule.checkAcyclic == true
#guard arrayTheoryModule.externs.isEmpty
#guard arrayTheoryModule.exits.isEmpty
#guard (arrayTheoryModule.fns.map Fn.name).eraseDups.length == arrayTheoryModule.fns.length
#guard array_theory_fns.all (fun f => f.as.length <= 6)

public section

theorem array_theory_fns_wf : ∀ f ∈ array_theory_fns, f.Wf := fun f hf => by
  simp only [array_theory_fns, List.mem_append] at hf
  rcases hf with (h | h) | h
  · exact array_dag_builders_fns_wf f h
  · exact array_theory_state_fns_wf f h
  · exact array_theory_prop_fns_wf f h

theorem arrayTheoryModule_wf : ∀ f ∈ arrayTheoryModule.fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact egraph_fns_wf f h
  · exact array_theory_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src
