/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.Egraph
public import LeanQbe.T.Examples.Sundance.Src.ProofForest
public import LeanQbe.T.Examples.Sundance.Src.Ematch
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ProofForest
meta import LeanQbe.T.Examples.Sundance.Src.Ematch

/-!
# `Sundance.Src.DtQuant`: Monomorphized DT Axioms, 3-Color DFS Occurs-Check & Skolem/QI (`P1-3`)

Data-pure `C0++` Algebraic Datatype & Quantifier engine (`0` recursion, `0` heap maps):
- Monomorphized DT registry (`dt_load_prob_table`, `dt_register_sort`, `dt_register_ctor`) matching
  `PROB.DT` word layout, lazy constructor clash (`0x00D2`), injectivity (`0x00D1`), selector/tester
  collapse (`0x00D3`/`0x00D4`), and deferred tester splits (`0x00D0`).
- Iterative 3-color (`WHITE`/`GRAY`/`BLACK`) DFS occurs-check (`dt_occurs_check`) over canonical
  e-classes emitting witnessed `StepOp.dtCycle` (`0x00D6`) conflict lemmas via `ProofForest` LCA.
- Automatic single- and multi-trigger inference, topological capture-avoiding iterative substitution
  (`dag_subst_iterative`), eager/lazy Skolemization (`0x00C1`/`0x00C2`), and deferred QI queue
  (`0x00C0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_p1_3_dtq.hpp" "
#ifndef SUNDANCE_P1_3_DTQ_HPP
#define SUNDANCE_P1_3_DTQ_HPP

#include \"sundance_p1_3_egraph.hpp\"
#include \"sundance_p1_3_pf.hpp\"
#include \"sundance_p1_3_ematch.hpp\"

namespace sundance {

static constexpr u32 OC_WHITE = 0u;
static constexpr u32 OC_GRAY  = 1u;
static constexpr u32 OC_BLACK = 2u;

static constexpr u32 LEMMA_CONFLICT_LITS = 0u;
static constexpr u32 LEMMA_PROP_EQ       = 1u;
static constexpr u32 LEMMA_DT_SPLIT      = 2u;
static constexpr u32 LEMMA_QI_BODY       = 3u;

struct DtSortDesc {
  u32 sort_id;
  u32 first_ctor;
  u32 n_ctors;
  u32 is_recursive;
};

struct DtCtorDesc {
  u32 ctor_sym;
  u32 tester_sym;
  u32 dt_idx;
  u32 arity;
  u32 sel_off;
  u32 is_base;
};

struct DtTesterAsn {
  u32 term_eid;
  u32 ctor_idx;
  i32 tester_lit;
  u32 _pad;
};

struct OcEdge {
  u32 parent_eid;
  u32 child_eid;
  u32 child_root;
  i32 guard_lit;
  u32 next_edge;
  u32 _pad;
};

struct OcDfsFrame {
  u32 root;
  u32 cur_edge;
  u32 in_edge;
  u32 _pad;
};

struct QuantDesc {
  u32 quant_tid;
  i32 quant_lit;
  u32 is_exists;
  u32 n_vars;
  u32 vars_off;
  u32 sorts_off;
  u32 body_tid;
  u32 trig_first;
  u32 trig_cnt;
  u32 skolemized;
};

struct DeferredQiItem {
  u32 step_op;
  u32 quant_idx;
  i32 guard_lit;
  u32 body_inst_tid;
  u32 args_off;
  u32 n_args;
};

struct TheoryLemma {
  u32 kind;
  u32 step_op;
  u32 lits_off;
  u32 n_lits;
  u32 eq_lhs_eid;
  u32 eq_rhs_eid;
  u32 args_off;
  u32 n_args;
  u32 concl_tid;
  u32 cc_lhs_eid;
  u32 cc_rhs_eid;
  u32 needs_cc01;
};

struct DtQuantEngine {
  DagView * dag;
  DtSortDesc * dt_sorts;
  DtCtorDesc * dt_ctors;
  u32 * sel_syms;
  u32 * sel_sorts;
  DtTesterAsn * tester_asns;
  u32 * tester_level_marks;
  u32 * split_emitted;
  i32 * base_tester_lits;

  u32 * class_ctor_eid;
  u32 * class_ctor_idx;
  i32 * class_ctor_lit;

  u32 * oc_head;
  OcEdge * oc_edges;
  u32 * oc_color;
  OcDfsFrame * oc_stack;

  QuantDesc * quants;
  u32 * qvar_pool;
  u32 * subst_memo;
  u32 * infer_cands;
  u32 * infer_masks;
  u32 * subst_scratch;
  DeferredQiItem * qi_queue;
  u32 * qi_arg_pool;
  u8 * em_emitted;
  u64 * qi_dedup;

  TheoryLemma * lemmas;
  i32 * lemma_lits;
  u32 * lemma_args;

  u32 n_dt_sorts;
  u32 cap_dt_sorts;
  u32 n_dt_ctors;
  u32 cap_dt_ctors;
  u32 n_sels;
  u32 cap_sels;
  u32 n_tester_asns;
  u32 cap_tester_asns;
  u32 decision_level;
  u32 max_levels;
  u32 n_base_testers;
  u32 cap_base_testers;

  u32 cap_terms;
  u32 cap_oc_edges;

  u32 n_quants;
  u32 cap_quants;
  u32 n_qvar_pool;
  u32 cap_qvar_pool;
  u32 cap_dag_nodes;
  u32 em_consumed;
  u32 qi_head;
  u32 qi_tail;
  u32 cap_qi;
  u32 n_qi_args;
  u32 cap_qi_args;
  u32 n_qi_dedup;
  u32 cap_qi_dedup;

  u32 lemma_head;
  u32 lemma_tail;
  u32 cap_lemmas;
  u32 n_lemma_lits;
  u32 cap_lemma_lits;
  u32 n_lemma_args;
  u32 cap_lemma_args;

  u64 stat_dt_clashes;
  u64 stat_dt_injective;
  u64 stat_dt_cycles;
  u64 stat_dt_splits;
  u64 stat_qi_insts;
  u64 stat_skolems;
  u32 overflowed;
  u32 _pad_ov;
};

bool dtq_init(DtQuantEngine * dq, ArenaBump * ab, u32 cap_terms,
              u32 cap_dag_nodes, u32 max_levels);
void dtq_clear_lemmas(DtQuantEngine * dq);
bool dtq_push_level(DtQuantEngine * dq);
void dtq_backtrack(DtQuantEngine * dq, u32 target_lvl);

u32 dt_find_sort_idx(const DtQuantEngine * dq, u32 sort_id);
u32 dt_find_ctor_idx(const DtQuantEngine * dq, u32 sym_id);
u32 dt_eid_ctor_idx(const DtQuantEngine * dq, const Egraph * eg, u32 eid);
u32 dt_register_sort(DtQuantEngine * dq, u32 sort_id, bool is_recursive);
u32 dt_register_ctor(DtQuantEngine * dq, DagView * d, u32 dt_idx, u32 ctor_sym,
                     const u32 * sel_sym_ids, const u32 * sel_sort_ids, u32 arity);
bool dt_load_prob_table(DtQuantEngine * dq, DagView * d, const u32 * words, u32 n_words);
void dt_register_base_tester_lit(DtQuantEngine * dq, i32 lit);
bool dt_notify_tester(DtQuantEngine * dq, const Egraph * eg, ProofForest * pf,
                      u32 term_eid, u32 ctor_idx, i32 tester_lit);
bool dt_check_eclasses(DtQuantEngine * dq, const Egraph * eg, ProofForest * pf);
bool dt_occurs_check(DtQuantEngine * dq, const Egraph * eg, ProofForest * pf);

u32 dag_subst_iterative(DtQuantEngine * dq, DagView * d, u32 root_tid,
                        const u32 * var_syms, const u32 * repl_tids, u32 n_vars);
u32 quant_register(DtQuantEngine * dq, DagView * d, Egraph * eg, EmatchEngine * em,
                   u32 quant_tid, i32 quant_lit);
u32 quant_register_explicit(DtQuantEngine * dq, DagView * d, Egraph * eg, EmatchEngine * em,
                            i32 quant_lit, u32 is_exists, const u32 * var_syms,
                            const u32 * var_sorts, u32 n_vars, u32 body_tid);
u32 quant_enqueue_round(DtQuantEngine * dq, DagView * d, Egraph * eg, EmatchEngine * em,
                        const i32 * assignments, u32 max_var, bool allow_skolem);
u32 quant_pop_deferred_idx(DtQuantEngine * dq);
bool dtq_has_nested_quant(const DagView * d, u32 root_tid, u32 * stk, u32 cap);

static inline u64 extract_binder_var_packed(const DagView * d, u32 entry) {
  if (entry >= d->n_nodes) { return 0xFFFFFFFFFFFFFFFFULL; }
  NodeRec const & vn = d->nodes[entry];
  if (node_op(vn) != OP_SYM_REF || node_ar(vn) != AR_SYM_REF || vn.a1 != 0u) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u32 vsym = vn.a0;
  if (vsym >= d->n_syms) { return 0xFFFFFFFFFFFFFFFFULL; }
  SymRec const & sr = d->syms[vsym];
  if (sym_kind(sr) != SYM_VAR || sym_arity(sr) != 0u || sr.ret_sort != vn.sort_id) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  return (static_cast<u64>(sr.ret_sort) << 32ULL) | static_cast<u64>(vsym);
}

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) dt_core "
#include \"sundance_p1_3_dtq.hpp\"

namespace sundance {

bool dtq_init(DtQuantEngine * dq, ArenaBump * ab, u32 cap_terms,
              u32 cap_dag_nodes, u32 max_levels) {
  if (cap_terms < 16u) { cap_terms = 16u; }
  if (cap_dag_nodes < 32u) { cap_dag_nodes = 32u; }
  if (max_levels < 8u) { max_levels = 8u; }

  bool big = (cap_terms >= 256u);
  bool huge = (cap_terms >= 1024u);
  u32 cap_dts = huge ? 256u : (big ? 64u : 16u);
  u32 cap_ctors = huge ? 1024u : (big ? 256u : 64u);
  u32 cap_sels = huge ? 2048u : (big ? 512u : 128u);
  u32 cap_tasns = cap_terms * 4u;
  u32 cap_oc = cap_terms * 4u;
  u32 cap_qs = huge ? 2048u : (big ? 256u : 32u);
  u32 cap_qv = cap_qs * 8u;
  u32 cap_qi = big ? ((cap_terms * 2u > 1024u) ? (cap_terms * 2u) : 1024u) : 256u;
  if (cap_qi > 4096u) { cap_qi = 4096u; }
  u32 cap_lem = big ? ((cap_terms > 512u) ? cap_terms : 512u) : 128u;
  u32 cap_llits = cap_terms * 8u;
  u32 cap_largs = cap_terms * 4u;

  dq->dt_sorts = reinterpret_cast<DtSortDesc *>(
      ab->alloc_bytes(static_cast<u64>(cap_dts) * sizeof(DtSortDesc), 8ULL));
  dq->dt_ctors = reinterpret_cast<DtCtorDesc *>(
      ab->alloc_bytes(static_cast<u64>(cap_ctors) * sizeof(DtCtorDesc), 8ULL));
  dq->sel_syms = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_sels * 4ULL, 4ULL));
  dq->sel_sorts = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_sels * 4ULL, 4ULL));
  dq->tester_asns = reinterpret_cast<DtTesterAsn *>(
      ab->alloc_bytes(static_cast<u64>(cap_tasns) * sizeof(DtTesterAsn), 8ULL));
  dq->tester_level_marks = reinterpret_cast<u32 *>(ab->alloc_bytes((max_levels + 1u) * 4ULL, 4ULL));
  dq->split_emitted = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  dq->base_tester_lits = reinterpret_cast<i32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));

  dq->class_ctor_eid = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  dq->class_ctor_idx = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  dq->class_ctor_lit = reinterpret_cast<i32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));

  dq->oc_head = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  dq->oc_edges = reinterpret_cast<OcEdge *>(
      ab->alloc_bytes(static_cast<u64>(cap_oc) * sizeof(OcEdge), 8ULL));
  dq->oc_color = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  dq->oc_stack = reinterpret_cast<OcDfsFrame *>(
      ab->alloc_bytes(static_cast<u64>(cap_terms) * sizeof(OcDfsFrame), 8ULL));

  dq->quants = reinterpret_cast<QuantDesc *>(
      ab->alloc_bytes(static_cast<u64>(cap_qs) * sizeof(QuantDesc), 8ULL));
  dq->qvar_pool = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_qv * 4ULL, 4ULL));
  dq->subst_memo = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_nodes * 4ULL, 4ULL));
  dq->infer_cands = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_nodes * 4ULL, 4ULL));
  dq->infer_masks = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_nodes * 4ULL, 4ULL));
  dq->subst_scratch = reinterpret_cast<u32 *>(ab->alloc_bytes(400ULL * 4ULL, 4ULL));
  dq->qi_queue = reinterpret_cast<DeferredQiItem *>(
      ab->alloc_bytes(static_cast<u64>(cap_qi) * sizeof(DeferredQiItem), 8ULL));
  dq->qi_arg_pool = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_qi * 8ULL * 4ULL, 4ULL));
  dq->em_emitted = ab->alloc_bytes(cap_qi, 1ULL);
  dq->qi_dedup = reinterpret_cast<u64 *>(ab->alloc_bytes(cap_qi * 8ULL, 8ULL));

  dq->lemmas = reinterpret_cast<TheoryLemma *>(
      ab->alloc_bytes(static_cast<u64>(cap_lem) * sizeof(TheoryLemma), 8ULL));
  dq->lemma_lits = reinterpret_cast<i32 *>(ab->alloc_bytes(cap_llits * 4ULL, 4ULL));
  dq->lemma_args = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_largs * 4ULL, 4ULL));

  if (dq->dt_sorts == nullptr || dq->dt_ctors == nullptr || dq->sel_syms == nullptr ||
      dq->sel_sorts == nullptr || dq->tester_asns == nullptr ||
      dq->tester_level_marks == nullptr || dq->split_emitted == nullptr ||
      dq->base_tester_lits == nullptr || dq->class_ctor_eid == nullptr ||
      dq->class_ctor_idx == nullptr || dq->class_ctor_lit == nullptr ||
      dq->oc_head == nullptr || dq->oc_edges == nullptr || dq->oc_color == nullptr ||
      dq->oc_stack == nullptr || dq->quants == nullptr || dq->qvar_pool == nullptr ||
      dq->subst_memo == nullptr || dq->infer_cands == nullptr || dq->infer_masks == nullptr ||
      dq->subst_scratch == nullptr || dq->qi_dedup == nullptr ||
      dq->qi_queue == nullptr || dq->qi_arg_pool == nullptr || dq->em_emitted == nullptr ||
      dq->lemmas == nullptr || dq->lemma_lits == nullptr || dq->lemma_args == nullptr) {
    return false;
  }

  dq->dag = nullptr;
  dq->n_dt_sorts = 0u; dq->cap_dt_sorts = cap_dts;
  dq->n_dt_ctors = 0u; dq->cap_dt_ctors = cap_ctors;
  dq->n_sels = 0u; dq->cap_sels = cap_sels;
  dq->n_tester_asns = 0u; dq->cap_tester_asns = cap_tasns;
  dq->decision_level = 0u; dq->max_levels = max_levels;
  dq->n_base_testers = 0u; dq->cap_base_testers = cap_terms;
  dq->cap_terms = cap_terms; dq->cap_oc_edges = cap_oc;
  dq->n_quants = 0u; dq->cap_quants = cap_qs;
  dq->n_qvar_pool = 0u; dq->cap_qvar_pool = cap_qv;
  dq->cap_dag_nodes = cap_dag_nodes; dq->em_consumed = 0u;
  dq->qi_head = 0u; dq->qi_tail = 0u; dq->cap_qi = cap_qi;
  dq->n_qi_args = 0u; dq->cap_qi_args = cap_qi * 8u;
  dq->n_qi_dedup = 0u; dq->cap_qi_dedup = cap_qi;
  for (u32 i = 0u; i < cap_qi; i = i + 1u) { dq->em_emitted[i] = static_cast<u8>(0u); }
  dq->lemma_head = 0u; dq->lemma_tail = 0u; dq->cap_lemmas = cap_lem;
  dq->n_lemma_lits = 0u; dq->cap_lemma_lits = cap_llits;
  dq->n_lemma_args = 0u; dq->cap_lemma_args = cap_largs;
  dq->stat_dt_clashes = 0ULL; dq->stat_dt_injective = 0ULL;
  dq->stat_dt_cycles = 0ULL; dq->stat_dt_splits = 0ULL;
  dq->stat_qi_insts = 0ULL; dq->stat_skolems = 0ULL;
  dq->overflowed = 0u; dq->_pad_ov = 0u;
  return true;
}

void dtq_clear_lemmas(DtQuantEngine * dq) {
  dq->lemma_head = 0u; dq->lemma_tail = 0u;
  dq->n_lemma_lits = 0u; dq->n_lemma_args = 0u;
}

bool dtq_push_level(DtQuantEngine * dq) {
  if (dq->decision_level >= dq->max_levels) { dq->overflowed = 1u; return false; }
  dq->tester_level_marks[dq->decision_level] = dq->n_tester_asns;
  dq->decision_level = dq->decision_level + 1u;
  return true;
}

void dtq_backtrack(DtQuantEngine * dq, u32 target_lvl) {
  if (target_lvl >= dq->decision_level) { return; }
  dq->n_tester_asns = dq->tester_level_marks[target_lvl];
  dq->decision_level = target_lvl;
}

u32 dt_find_sort_idx(const DtQuantEngine * dq, u32 sort_id) {
  for (u32 i = 0u; i < dq->n_dt_sorts; i = i + 1u) {
    if (dq->dt_sorts[i].sort_id == sort_id) { return i; }
  }
  return CPC_NONE_ID;
}

u32 dt_find_ctor_idx(const DtQuantEngine * dq, u32 sym_id) {
  if (sym_id == CPC_NONE_ID) { return CPC_NONE_ID; }
  for (u32 i = 0u; i < dq->n_dt_ctors; i = i + 1u) {
    if (dq->dt_ctors[i].ctor_sym == sym_id) { return i; }
  }
  return CPC_NONE_ID;
}

u32 dt_eid_ctor_idx(const DtQuantEngine * dq, const Egraph * eg, u32 eid) {
  if (eid >= eg->n_terms) { return CPC_NONE_ID; }
  u32 sym = eg->node_sym[eid];
  if (sym == CPC_NONE_ID && dq->dag != nullptr) {
    u32 tid = eg->node_term[eid];
    if (tid < dq->dag->n_nodes) {
      NodeRec const & nd = dq->dag->nodes[tid];
      if (node_op(nd) == OP_SYM_REF && node_ar(nd) == AR_SYM_REF) {
        sym = nd.a0;
      }
    }
  }
  return dt_find_ctor_idx(dq, sym);
}

static inline void dt_refresh_recursiveness(DtQuantEngine * dq) {
  for (u32 c = 0u; c < dq->n_dt_ctors; c = c + 1u) {
    DtCtorDesc * cd = &dq->dt_ctors[c];
    u32 dt_sort = dq->dt_sorts[cd->dt_idx].sort_id;
    bool has_rec = false;
    for (u32 j = 0u; j < cd->arity; j = j + 1u) {
      u32 s = dq->sel_sorts[cd->sel_off + j];
      if (s == dt_sort || dt_find_sort_idx(dq, s) != CPC_NONE_ID) {
        has_rec = true;
        break;
      }
    }
    cd->is_base = has_rec ? 0u : 1u;
    if (has_rec) {
      dq->dt_sorts[cd->dt_idx].is_recursive = 1u;
    }
  }
}

u32 dt_register_sort(DtQuantEngine * dq, u32 sort_id, bool is_recursive) {
  u32 ex = dt_find_sort_idx(dq, sort_id);
  if (ex != CPC_NONE_ID) { return ex; }
  if (dq->n_dt_sorts >= dq->cap_dt_sorts) { dq->overflowed = 1u; return CPC_NONE_ID; }
  u32 idx = dq->n_dt_sorts;
  dq->dt_sorts[idx].sort_id = sort_id;
  dq->dt_sorts[idx].first_ctor = dq->n_dt_ctors;
  dq->dt_sorts[idx].n_ctors = 0u;
  dq->dt_sorts[idx].is_recursive = is_recursive ? 1u : 0u;
  dq->n_dt_sorts = idx + 1u;
  dt_refresh_recursiveness(dq);
  return idx;
}

u32 dt_register_ctor(DtQuantEngine * dq, DagView * d, u32 dt_idx, u32 ctor_sym,
                     const u32 * sel_sym_ids, const u32 * sel_sort_ids, u32 arity) {
  if (d != nullptr) { dq->dag = d; }
  if (dt_idx >= dq->n_dt_sorts || dq->n_dt_ctors >= dq->cap_dt_ctors ||
      arity > dq->cap_sels - dq->n_sels) {
    dq->overflowed = 1u;
    return CPC_NONE_ID;
  }
  u32 dt_sort = dq->dt_sorts[dt_idx].sort_id;
  dq->subst_memo[0u] = dt_sort;
  u32 t_sym = dag_add_sym(d, SYM_FUN, 1u, d->bool_sort, dq->subst_memo);
  if (t_sym == CPC_NONE_ID) { dq->overflowed = 1u; return CPC_NONE_ID; }

  u32 soff = dq->n_sels;
  bool has_rec = false;
  for (u32 j = 0u; j < arity; j = j + 1u) {
    dq->sel_syms[soff + j] = sel_sym_ids[j];
    dq->sel_sorts[soff + j] = sel_sort_ids[j];
    if (sel_sort_ids[j] == dt_sort || dt_find_sort_idx(dq, sel_sort_ids[j]) != CPC_NONE_ID) {
      has_rec = true;
    }
  }
  dq->n_sels = soff + arity;
  if (has_rec) {
    dq->dt_sorts[dt_idx].is_recursive = 1u;
  }

  u32 cidx = dq->n_dt_ctors;
  dq->dt_ctors[cidx].ctor_sym = ctor_sym;
  dq->dt_ctors[cidx].tester_sym = t_sym;
  dq->dt_ctors[cidx].dt_idx = dt_idx;
  dq->dt_ctors[cidx].arity = arity;
  dq->dt_ctors[cidx].sel_off = soff;
  dq->dt_ctors[cidx].is_base = has_rec ? 0u : 1u;
  dq->n_dt_ctors = cidx + 1u;
  dq->dt_sorts[dt_idx].n_ctors = dq->dt_sorts[dt_idx].n_ctors + 1u;
  dt_refresh_recursiveness(dq);
  return cidx;
}

bool dt_load_prob_table(DtQuantEngine * dq, DagView * d, const u32 * words, u32 n_words) {
  if (d != nullptr) { dq->dag = d; }
  u32 pos = 0u;
  while (pos < n_words) {
    if (pos + 2u > n_words) { return false; }
    u32 sort_id = words[pos];
    u32 n_ctors = words[pos + 1u];
    pos = pos + 2u;
    u32 dt_idx = dt_register_sort(dq, sort_id, false);
    if (dt_idx == CPC_NONE_ID) { return false; }
    for (u32 c = 0u; c < n_ctors; c = c + 1u) {
      if (pos + 2u > n_words) { return false; }
      u32 csym = words[pos];
      u32 n_sel = words[pos + 1u];
      pos = pos + 2u;
      if (pos + n_sel > n_words || n_sel > dq->cap_dag_nodes) { return false; }
      for (u32 s = 0u; s < n_sel; s = s + 1u) {
        u32 ssym = words[pos + s];
        dq->infer_cands[s] = (ssym < d->n_syms) ? d->syms[ssym].ret_sort : sort_id;
      }
      if (dt_register_ctor(dq, d, dt_idx, csym, words + pos,
                           dq->infer_cands, n_sel) == CPC_NONE_ID) {
        return false;
      }
      pos = pos + n_sel;
    }
  }
  return true;
}

void dt_register_base_tester_lit(DtQuantEngine * dq, i32 lit) {
  if (lit == 0) { return; }
  for (u32 i = 0u; i < dq->n_base_testers; i = i + 1u) {
    if (dq->base_tester_lits[i] == lit) { return; }
  }
  if (dq->n_base_testers < dq->cap_base_testers) {
    dq->base_tester_lits[dq->n_base_testers] = lit;
    dq->n_base_testers = dq->n_base_testers + 1u;
  } else {
    dq->overflowed = 1u;
  }
}

static inline u32 dtq_append_pf_neg_lits(DtQuantEngine * dq, const ProofForest * pf,
                                         u32 loff, u32 cur_len) {
  for (u32 k = 0u; k < pf->n_out_eqs; k = k + 1u) {
    i32 el = pf->out_eq_lit[k];
    if (el != 0) {
      bool dup = false;
      for (u32 i = 0u; i < cur_len; i = i + 1u) {
        if (dq->lemma_lits[loff + i] == -el) { dup = true; break; }
      }
      if (!dup) {
        if (loff + cur_len < dq->cap_lemma_lits) {
          dq->lemma_lits[loff + cur_len] = -el; cur_len = cur_len + 1u;
        } else {
          dq->overflowed = 1u;
        }
      }
    }
  }
  return cur_len;
}

static inline void dtq_emit_clash_lemma(DtQuantEngine * dq, const Egraph * eg, ProofForest * pf,
                                        u32 u_eid, u32 u_cidx, i32 u_lit,
                                        u32 v_eid, u32 v_cidx, i32 v_lit) {
  if (dq->lemma_tail >= dq->cap_lemmas || dq->n_lemma_args + 4u > dq->cap_lemma_args) {
    dq->overflowed = 1u; return;
  }
  if (!pf_explain_lca(pf, eg, u_eid, v_eid)) { return; }
  u32 loff = dq->n_lemma_lits; u32 n_lits = 0u;
  if (u_lit != 0) {
    if (loff + n_lits < dq->cap_lemma_lits) {
      dq->lemma_lits[loff + n_lits] = -u_lit; n_lits = n_lits + 1u;
    } else { dq->overflowed = 1u; }
  }
  if (v_lit != 0 && v_lit != u_lit) {
    if (loff + n_lits < dq->cap_lemma_lits) {
      dq->lemma_lits[loff + n_lits] = -v_lit; n_lits = n_lits + 1u;
    } else { dq->overflowed = 1u; }
  }
  n_lits = dtq_append_pf_neg_lits(dq, pf, loff, n_lits);
  dq->n_lemma_lits = loff + n_lits;
  u32 aoff = dq->n_lemma_args;
  dq->lemma_args[aoff] = u_eid; dq->lemma_args[aoff + 1u] = v_eid;
  dq->lemma_args[aoff + 2u] = u_cidx; dq->lemma_args[aoff + 3u] = v_cidx;
  dq->n_lemma_args = aoff + 4u;
  TheoryLemma * lem = &dq->lemmas[dq->lemma_tail];
  lem->kind = LEMMA_CONFLICT_LITS;
  lem->step_op = (u_cidx == v_cidx) ? STEP_DT_COLLAPSE_TEST : STEP_DT_CLASH;
  lem->lits_off = loff; lem->n_lits = n_lits;
  lem->eq_lhs_eid = CPC_NONE_ID; lem->eq_rhs_eid = CPC_NONE_ID;
  lem->args_off = aoff; lem->n_args = 4u; lem->concl_tid = CPC_NONE_ID;
  lem->cc_lhs_eid = u_eid; lem->cc_rhs_eid = v_eid;
  lem->needs_cc01 = (u_eid != v_eid) ? 1u : 0u;
  dq->lemma_tail = dq->lemma_tail + 1u; dq->stat_dt_clashes = dq->stat_dt_clashes + 1ULL;
}

bool dt_notify_tester(DtQuantEngine * dq, const Egraph * eg, ProofForest * pf,
                      u32 term_eid, u32 ctor_idx, i32 tester_lit) {
  if (term_eid >= eg->n_terms || ctor_idx >= dq->n_dt_ctors || tester_lit == 0) { return true; }
  bool is_pos = tester_lit > 0;
  u32 r = eg_find(eg, term_eid);
  for (u32 i = 0u; i < dq->n_tester_asns; i = i + 1u) {
    DtTesterAsn const & prev = dq->tester_asns[i];
    if (eg_find(eg, prev.term_eid) == r) {
      bool prev_pos = prev.tester_lit > 0;
      if ((is_pos && prev_pos && prev.ctor_idx != ctor_idx) ||
          (is_pos != prev_pos && prev.ctor_idx == ctor_idx)) {
        dtq_emit_clash_lemma(dq, eg, pf, term_eid, ctor_idx, tester_lit,
                             prev.term_eid, prev.ctor_idx, prev.tester_lit);
        return false;
      }
    }
  }
  u32 cur = r;
  u32 guard = 0u;
  while (guard <= eg->n_terms) {
    guard = guard + 1u;
    u32 cidx = dt_eid_ctor_idx(dq, eg, cur);
    if (cidx != CPC_NONE_ID &&
        ((is_pos && cidx != ctor_idx) || (!is_pos && cidx == ctor_idx))) {
      dtq_emit_clash_lemma(dq, eg, pf, term_eid, ctor_idx, tester_lit, cur, cidx, 0);
      return false;
    }
    cur = eg->class_next[cur];
    if (cur == r) { break; }
  }
  if (dq->n_tester_asns < dq->cap_tester_asns) {
    u32 idx = dq->n_tester_asns;
    dq->tester_asns[idx].term_eid = term_eid; dq->tester_asns[idx].ctor_idx = ctor_idx;
    dq->tester_asns[idx].tester_lit = tester_lit; dq->tester_asns[idx]._pad = 0u;
    dq->n_tester_asns = idx + 1u;
  } else {
    dq->overflowed = 1u;
  }
  return true;
}

bool dt_check_eclasses(DtQuantEngine * dq, const Egraph * eg, ProofForest * pf) {
  if (dq->n_dt_ctors == 0u || eg->n_terms == 0u) { return true; }
  for (u32 i = 0u; i < eg->n_terms; i = i + 1u) {
    dq->class_ctor_eid[i] = CPC_NONE_ID;
    dq->class_ctor_idx[i] = CPC_NONE_ID;
    dq->class_ctor_lit[i] = 0;
  }
  for (u32 i = 0u; i < dq->n_tester_asns; i = i + 1u) {
    DtTesterAsn const & ta = dq->tester_asns[i];
    if (ta.tester_lit <= 0) { continue; }
    u32 r = eg_find(eg, ta.term_eid);
    if (dq->class_ctor_eid[r] == CPC_NONE_ID) {
      dq->class_ctor_eid[r] = ta.term_eid;
      dq->class_ctor_idx[r] = ta.ctor_idx;
      dq->class_ctor_lit[r] = ta.tester_lit;
    } else if (dq->class_ctor_idx[r] != ta.ctor_idx) {
      dtq_emit_clash_lemma(dq, eg, pf, dq->class_ctor_eid[r], dq->class_ctor_idx[r],
                           dq->class_ctor_lit[r], ta.term_eid, ta.ctor_idx, ta.tester_lit);
      return false;
    }
  }
  for (u32 u = 0u; u < eg->n_terms; u = u + 1u) {
    u32 cidx = dt_eid_ctor_idx(dq, eg, u);
    if (cidx == CPC_NONE_ID) { continue; }
    u32 r = eg_find(eg, u);
    u32 prev_eid = dq->class_ctor_eid[r];
    if (prev_eid == CPC_NONE_ID) {
      dq->class_ctor_eid[r] = u;
      dq->class_ctor_idx[r] = cidx;
      dq->class_ctor_lit[r] = 0;
    } else if (dq->class_ctor_idx[r] != cidx) {
      dtq_emit_clash_lemma(dq, eg, pf, prev_eid, dq->class_ctor_idx[r],
                           dq->class_ctor_lit[r], u, cidx, 0);
      return false;
    } else if (dq->class_ctor_lit[r] == 0 && prev_eid != u) {
      u32 ar = eg->node_arity[u];
      if (eg->node_arity[prev_eid] == ar) {
        u32 uoff = eg->node_args_off[u];
        u32 poff = eg->node_args_off[prev_eid];
        for (u32 j = 0u; j < ar; j = j + 1u) {
          u32 au = eg->arg_pool[uoff + j];
          u32 ap = eg->arg_pool[poff + j];
          if (eg_find(eg, au) != eg_find(eg, ap)) {
            if (dq->lemma_tail >= dq->cap_lemmas) { dq->overflowed = 1u; break; }
            if (pf_explain_lca(pf, eg, prev_eid, u)) {
              u32 loff = dq->n_lemma_lits;
              u32 n_lits = dtq_append_pf_neg_lits(dq, pf, loff, 0u);
              dq->n_lemma_lits = loff + n_lits;
              TheoryLemma * lem = &dq->lemmas[dq->lemma_tail];
              lem->kind = LEMMA_PROP_EQ; lem->step_op = STEP_DT_INJECTIVE;
              lem->lits_off = loff; lem->n_lits = n_lits;
              lem->eq_lhs_eid = ap; lem->eq_rhs_eid = au;
              lem->args_off = 0u; lem->n_args = 0u; lem->concl_tid = CPC_NONE_ID;
              lem->cc_lhs_eid = prev_eid; lem->cc_rhs_eid = u; lem->needs_cc01 = 1u;
              dq->lemma_tail = dq->lemma_tail + 1u;
              dq->stat_dt_injective = dq->stat_dt_injective + 1ULL;
              return false;
            }
          }
        }
      }
    } else if (dq->class_ctor_lit[r] != 0) {
      dq->class_ctor_eid[r] = u;
      dq->class_ctor_lit[r] = 0;
    }
  }
  for (u32 i = 0u; i < dq->n_tester_asns; i = i + 1u) {
    DtTesterAsn const & ta = dq->tester_asns[i];
    if (ta.tester_lit >= 0) { continue; }
    u32 r = eg_find(eg, ta.term_eid);
    if (dq->class_ctor_eid[r] != CPC_NONE_ID && dq->class_ctor_idx[r] == ta.ctor_idx) {
      dtq_emit_clash_lemma(dq, eg, pf, ta.term_eid, ta.ctor_idx, ta.tester_lit,
                           dq->class_ctor_eid[r], dq->class_ctor_idx[r],
                           dq->class_ctor_lit[r]);
      return false;
    }
  }
  return true;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) dt_occurs_and_subst "
#include \"sundance_p1_3_dtq.hpp\"

namespace sundance {

static inline u32 oc_append_lit_unique(DtQuantEngine * dq, u32 loff, u32 len, i32 lit) {
  if (lit == 0) { return len; }
  for (u32 i = 0u; i < len; i = i + 1u) {
    if (dq->lemma_lits[loff + i] == lit) { return len; }
  }
  if (loff + len < dq->cap_lemma_lits) {
    dq->lemma_lits[loff + len] = lit;
    return len + 1u;
  }
  dq->overflowed = 1u;
  return len;
}

bool dt_occurs_check(DtQuantEngine * dq, const Egraph * eg, ProofForest * pf) {
  if (dq->n_dt_sorts == 0u || eg->n_terms == 0u) { return true; }
  for (u32 i = 0u; i < eg->n_terms; i = i + 1u) {
    dq->oc_head[i] = CPC_NONE_ID;
    dq->oc_color[i] = OC_WHITE;
  }
  u32 n_edges = 0u;
  for (u32 u = 0u; u < eg->n_terms; u = u + 1u) {
    u32 cidx = dt_eid_ctor_idx(dq, eg, u);
    if (cidx == CPC_NONE_ID) { continue; }
    DtCtorDesc const & cd = dq->dt_ctors[cidx];
    u32 ru = eg_find(eg, u);
    u32 ar = eg->node_arity[u];
    u32 aoff = eg->node_args_off[u];
    for (u32 j = 0u; j < ar && j < cd.arity; j = j + 1u) {
      if (dt_find_sort_idx(dq, dq->sel_sorts[cd.sel_off + j]) == CPC_NONE_ID) {
        continue;
      }
      u32 child = eg->arg_pool[aoff + j];
      u32 rc = eg_find(eg, child);
      if (n_edges < dq->cap_oc_edges) {
        dq->oc_edges[n_edges].parent_eid = u; dq->oc_edges[n_edges].child_eid = child;
        dq->oc_edges[n_edges].child_root = rc; dq->oc_edges[n_edges].guard_lit = 0;
        dq->oc_edges[n_edges].next_edge = dq->oc_head[ru]; dq->oc_edges[n_edges]._pad = 0u;
        dq->oc_head[ru] = n_edges; n_edges = n_edges + 1u;
      } else { dq->overflowed = 1u; }
    }
  }
  if (n_edges == 0u) { return true; }

  for (u32 start = 0u; start < eg->n_terms; start = start + 1u) {
    if (dq->oc_color[start] != OC_WHITE || dq->oc_head[start] == CPC_NONE_ID) {
      continue;
    }
    dq->oc_color[start] = OC_GRAY;
    dq->oc_stack[0u].root = start;
    dq->oc_stack[0u].cur_edge = dq->oc_head[start];
    dq->oc_stack[0u].in_edge = CPC_NONE_ID;
    dq->oc_stack[0u]._pad = 0u;
    u32 sp = 1u;

    while (sp > 0u) {
      u32 top_r = dq->oc_stack[sp - 1u].root;
      u32 ce = dq->oc_stack[sp - 1u].cur_edge;
      if (ce == CPC_NONE_ID) {
        dq->oc_color[top_r] = OC_BLACK;
        sp = sp - 1u;
        continue;
      }
      dq->oc_stack[sp - 1u].cur_edge = dq->oc_edges[ce].next_edge;
      u32 rc = dq->oc_edges[ce].child_root;
      if (dq->oc_color[rc] == OC_GRAY) {
        u32 cstart = 0u;
        for (u32 k = 0u; k < sp; k = k + 1u) {
          if (dq->oc_stack[k].root == rc) { cstart = k; break; }
        }
        u32 cyc_len = (sp - 1u - cstart) + 1u;
        if (dq->lemma_tail >= dq->cap_lemmas ||
            dq->n_lemma_args + cyc_len * 2u > dq->cap_lemma_args) {
          dq->overflowed = 1u; return false;
        }
        u32 loff = dq->n_lemma_lits;
        u32 n_lits = 0u;
        u32 aoff = dq->n_lemma_args;
        u32 first_cc_l = CPC_NONE_ID;
        u32 first_cc_r = CPC_NONE_ID;
        for (u32 m = 0u; m < cyc_len; m = m + 1u) {
          u32 e_cur = (m + 1u < cyc_len) ? dq->oc_stack[cstart + 1u + m].in_edge : ce;
          u32 e_nxt = (m == 0u)
                          ? ((cyc_len == 1u) ? ce : dq->oc_stack[cstart + 1u].in_edge)
                          : ((m + 2u < cyc_len) ? dq->oc_stack[cstart + 2u + m].in_edge : ce);
          if (m + 1u == cyc_len) {
            e_nxt = (cyc_len == 1u) ? ce : dq->oc_stack[cstart + 1u].in_edge;
          } else {
            e_nxt = (m + 2u < cyc_len) ? dq->oc_stack[cstart + 2u + m].in_edge : ce;
          }
          OcEdge const & ec = dq->oc_edges[e_cur];
          OcEdge const & en = dq->oc_edges[e_nxt];
          if (ec.guard_lit != 0) {
            n_lits = oc_append_lit_unique(dq, loff, n_lits, -ec.guard_lit);
          }
          dq->lemma_args[aoff + m * 2u] = ec.parent_eid;
          dq->lemma_args[aoff + m * 2u + 1u] = ec.child_eid;
          if (ec.child_eid != en.parent_eid) {
            if (!pf_explain_lca(pf, eg, ec.child_eid, en.parent_eid)) {
              return false;
            }
            if (first_cc_l == CPC_NONE_ID) {
              first_cc_l = ec.child_eid;
              first_cc_r = en.parent_eid;
            }
            for (u32 q = 0u; q < pf->n_out_eqs; q = q + 1u) {
              if (pf->out_eq_lit[q] != 0) {
                n_lits = oc_append_lit_unique(dq, loff, n_lits, -pf->out_eq_lit[q]);
              }
            }
          }
        }
        dq->n_lemma_lits = loff + n_lits;
        dq->n_lemma_args = aoff + cyc_len * 2u;

        TheoryLemma * lem = &dq->lemmas[dq->lemma_tail];
        lem->kind = LEMMA_CONFLICT_LITS;
        lem->step_op = STEP_DT_CYCLE;
        lem->lits_off = loff;
        lem->n_lits = n_lits;
        lem->eq_lhs_eid = CPC_NONE_ID;
        lem->eq_rhs_eid = CPC_NONE_ID;
        lem->args_off = aoff;
        lem->n_args = cyc_len * 2u;
        lem->concl_tid = CPC_NONE_ID;
        lem->cc_lhs_eid = first_cc_l;
        lem->cc_rhs_eid = first_cc_r;
        lem->needs_cc01 = (first_cc_l != CPC_NONE_ID) ? 1u : 0u;
        dq->lemma_tail = dq->lemma_tail + 1u;
        dq->stat_dt_cycles = dq->stat_dt_cycles + 1ULL;
        return false;
      }
      if (dq->oc_color[rc] == OC_WHITE && sp < dq->cap_terms) {
        dq->oc_color[rc] = OC_GRAY;
        dq->oc_stack[sp].root = rc;
        dq->oc_stack[sp].cur_edge = dq->oc_head[rc];
        dq->oc_stack[sp].in_edge = ce;
        dq->oc_stack[sp]._pad = 0u;
        sp = sp + 1u;
      }
    }
  }
  return true;
}

static inline u32 compute_free_var_masks(DtQuantEngine * dq, const DagView * d,
                                         u32 max_tid, const u32 * syms, u32 n_syms) {
  if (n_syms == 0u || n_syms > 30u || max_tid >= d->n_nodes || max_tid >= dq->cap_dag_nodes) {
    return 0u;
  }
  for (u32 u = 0u; u <= max_tid; u = u + 1u) {
    NodeRec const & nd = d->nodes[u];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    u32 mask = 0u;
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      for (u32 v = 0u; v < n_syms; v = v + 1u) {
        if (nd.a0 == syms[v]) { mask = mask | (1u << v); }
      }
    } else if ((op == OP_FORALL || op == OP_EXISTS) && ar == AR_POOLED &&
               nd.a1 >= 2u && nd.a0 + nd.a1 <= d->n_pool) {
      u32 m = nd.a1 - 1u;
      u32 sub_body = d->pool[nd.a0 + m];
      if (sub_body < u) {
        mask = dq->infer_masks[sub_body];
        for (u32 k = 0u; k < m; k = k + 1u) {
          u64 bpk = extract_binder_var_packed(d, d->pool[nd.a0 + k]);
          if (bpk != 0xFFFFFFFFFFFFFFFFULL) {
            u32 bs = static_cast<u32>(bpk & 0xFFFFFFFFULL);
            for (u32 v = 0u; v < n_syms; v = v + 1u) {
              if (syms[v] == bs) { mask = mask & (~(1u << v)); }
            }
          }
        }
      }
    } else if (ar == AR_INLINE1 && nd.a0 < u) {
      mask = dq->infer_masks[nd.a0];
    } else if (op == OP_DT_TESTER && ar == AR_INLINE2 && nd.a1 < u) {
      mask = dq->infer_masks[nd.a1];
    } else if (ar == AR_INLINE2 && nd.a0 < u && nd.a1 < u) {
      mask = dq->infer_masks[nd.a0] | dq->infer_masks[nd.a1];
    } else if (ar == AR_SYM_APP && nd.a1 > 1u && nd.a0 + nd.a1 <= d->n_pool) {
      for (u32 j = 1u; j < nd.a1; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (c < u) { mask = mask | dq->infer_masks[c]; }
      }
    } else if (ar == AR_POOLED && nd.a0 + nd.a1 <= d->n_pool) {
      for (u32 j = 0u; j < nd.a1; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (c < u) { mask = mask | dq->infer_masks[c]; }
      }
    }
    dq->infer_masks[u] = mask;
  }
  return dq->infer_masks[max_tid];
}

static inline u32 subst_nested_quant(DtQuantEngine * dq, DagView * d, u32 q_tid,
                                     const u32 * var_syms, const u32 * repl_tids, u32 n_vars) {
  NodeRec const & qnd = d->nodes[q_tid];
  u32 qop = node_op(qnd);
  if (node_ar(qnd) != AR_POOLED || qnd.a1 < 2u || qnd.a0 + qnd.a1 > d->n_pool) {
    return CPC_NONE_ID;
  }
  u32 m = qnd.a1 - 1u;
  if (m > 30u || n_vars > 30u) { return CPC_NONE_ID; }
  u32 inner_body = d->pool[qnd.a0 + m];
  if (inner_body >= q_tid || inner_body >= dq->cap_dag_nodes) { return CPC_NONE_ID; }

  u32 * b_syms     = dq->subst_scratch;
  u32 * b_nodes    = dq->subst_scratch + 32u;
  u32 * b_sorts    = dq->subst_scratch + 64u;
  u32 * act_vars   = dq->subst_scratch + 96u;
  u32 * act_repls  = dq->subst_scratch + 128u;
  u32 * comb_vars  = dq->subst_scratch + 160u;
  u32 * comb_repls = dq->subst_scratch + 224u;

  for (u32 k = 0u; k < m; k = k + 1u) {
    u32 b_tid = d->pool[qnd.a0 + k];
    if (b_tid >= q_tid) { return CPC_NONE_ID; }
    u64 bpk = extract_binder_var_packed(d, b_tid);
    if (bpk == 0xFFFFFFFFFFFFFFFFULL) { return CPC_NONE_ID; }
    b_syms[k] = static_cast<u32>(bpk & 0xFFFFFFFFULL);
    b_nodes[k] = b_tid;
    b_sorts[k] = static_cast<u32>(bpk >> 32ULL);
  }

  // 1. Filter out outer variables shadowed by this quantifier's binders,
  //    keeping the rightmost binding on duplicate outer binders (matches SmtExt.VarEnv.updateList).
  u32 n_act = 0u;
  for (u32 v = 0u; v < n_vars; v = v + 1u) {
    bool shadowed = false;
    for (u32 k = 0u; k < m; k = k + 1u) {
      if (var_syms[v] == b_syms[k]) { shadowed = true; break; }
    }
    if (!shadowed) {
      bool updated = false;
      for (u32 a = 0u; a < n_act; a = a + 1u) {
        if (act_vars[a] == var_syms[v]) {
          act_repls[a] = repl_tids[v];
          updated = true;
          break;
        }
      }
      if (!updated) {
        act_vars[n_act] = var_syms[v];
        act_repls[n_act] = repl_tids[v];
        n_act = n_act + 1u;
      }
    }
  }
  if (n_act == 0u) { return q_tid; }

  // 2. Check which non-shadowed outer variables occur free in inner_body.
  u32 free_mask = compute_free_var_masks(dq, d, inner_body, act_vars, n_act);
  if (free_mask == 0u) { return q_tid; }

  // 3. Detect inner binders that would capture free SYM_VARs of active replacement terms.
  u32 max_repl = 0u;
  for (u32 a = 0u; a < n_act; a = a + 1u) {
    if ((free_mask & (1u << a)) != 0u) {
      if (act_repls[a] >= d->n_nodes || act_repls[a] >= dq->cap_dag_nodes) {
        return CPC_NONE_ID;
      }
      if (act_repls[a] > max_repl) { max_repl = act_repls[a]; }
    }
  }
  compute_free_var_masks(dq, d, max_repl, b_syms, m);
  u32 capt_mask = 0u;
  for (u32 a = 0u; a < n_act; a = a + 1u) {
    if ((free_mask & (1u << a)) != 0u) {
      capt_mask = capt_mask | dq->infer_masks[act_repls[a]];
    }
  }

  // 4. Build combined substitution (active outer vars + alpha-renamed captured inner binders).
  u32 n_comb = 0u;
  for (u32 a = 0u; a < n_act; a = a + 1u) {
    if ((free_mask & (1u << a)) != 0u) {
      comb_vars[n_comb] = act_vars[a];
      comb_repls[n_comb] = act_repls[a];
      n_comb = n_comb + 1u;
    }
  }
  bool binders_changed = false;
  for (u32 k = 0u; k < m; k = k + 1u) {
    if ((capt_mask & (1u << k)) != 0u) {
      u32 fresh_sym = dag_add_sym(d, SYM_VAR, 0u, b_sorts[k], nullptr);
      if (fresh_sym == CPC_NONE_ID) { return CPC_NONE_ID; }
      u32 fresh_nd = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, fresh_sym, 0u, b_sorts[k]);
      if (fresh_nd == CPC_NONE_ID) { return CPC_NONE_ID; }
      b_nodes[k] = fresh_nd;
      comb_vars[n_comb] = b_syms[k];
      comb_repls[n_comb] = fresh_nd;
      n_comb = n_comb + 1u;
      binders_changed = true;
    }
  }

  // 5. Scoped topological pass 0 .. inner_body in dq->infer_masks (preserving dq->subst_memo!).
  for (u32 u = 0u; u <= inner_body; u = u + 1u) {
    NodeRec const & nd = d->nodes[u];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    u32 res = u;
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      for (u32 c = 0u; c < n_comb; c = c + 1u) {
        if (nd.a0 == comb_vars[c]) { res = comb_repls[c]; }
      }
    } else if (ar == AR_INLINE0 || ar == AR_LITERAL) {
      res = u;
    } else if (ar == AR_INLINE1) {
      u32 c0 = dq->infer_masks[nd.a0];
      if (c0 == CPC_NONE_ID) { return CPC_NONE_ID; }
      res = (c0 == nd.a0) ? u : dag_mk_node(d, op, AR_INLINE1, c0, nd.a1, nd.sort_id);
    } else if (op == OP_DT_TESTER && ar == AR_INLINE2) {
      u32 c1 = dq->infer_masks[nd.a1];
      if (c1 == CPC_NONE_ID) { return CPC_NONE_ID; }
      res = (c1 == nd.a1) ? u : dag_mk_node(d, op, AR_INLINE2, nd.a0, c1, nd.sort_id);
    } else if (ar == AR_INLINE2) {
      u32 c0 = dq->infer_masks[nd.a0];
      u32 c1 = dq->infer_masks[nd.a1];
      if (c0 == CPC_NONE_ID || c1 == CPC_NONE_ID) { return CPC_NONE_ID; }
      res = (c0 == nd.a0 && c1 == nd.a1)
                ? u
                : dag_mk_node(d, op, AR_INLINE2, c0, c1, nd.sort_id);
    } else if (op == OP_FORALL || op == OP_EXISTS) {
      // Fail closed if any unshadowed combined variable occurs inside a depth-3+ quantifier.
      if (ar != AR_POOLED || nd.a1 < 2u || nd.a0 + nd.a1 > d->n_pool) { return CPC_NONE_ID; }
      u32 sub_m = nd.a1 - 1u;
      u32 sub_body = d->pool[nd.a0 + sub_m];
      if (sub_body >= u) { return CPC_NONE_ID; }
      for (u32 c = 0u; c < n_comb; c = c + 1u) {
        bool sh = false;
        for (u32 k = 0u; k < sub_m; k = k + 1u) {
          u64 bpk = extract_binder_var_packed(d, d->pool[nd.a0 + k]);
          if (bpk == 0xFFFFFFFFFFFFFFFFULL) {
            return CPC_NONE_ID;
          }
          if (static_cast<u32>(bpk & 0xFFFFFFFFULL) == comb_vars[c]) { sh = true; break; }
        }
        if (!sh) {
          // Conservative scan: reject if comb_vars[c] appears in 0..sub_body.
          for (u32 w = 0u; w <= sub_body; w = w + 1u) {
            if (node_op(d->nodes[w]) == OP_SYM_REF &&
                node_ar(d->nodes[w]) == AR_SYM_REF &&
                d->nodes[w].a0 == comb_vars[c]) {
              return CPC_NONE_ID;
            }
          }
        }
      }
      res = u;
    } else if (ar == AR_SYM_APP && nd.a1 >= 1u) {
      u32 sym_id = d->pool[nd.a0];
      u32 n_args = nd.a1 - 1u;
      if (n_args > dq->cap_dag_nodes) { return CPC_NONE_ID; }
      bool ch = false;
      for (u32 j = 0u; j < n_args; j = j + 1u) {
        u32 orig_c = d->pool[nd.a0 + 1u + j];
        u32 sub_c = dq->infer_masks[orig_c];
        if (sub_c == CPC_NONE_ID) { return CPC_NONE_ID; }
        if (sub_c != orig_c) { ch = true; }
        dq->infer_cands[j] = sub_c;
      }
      res = ch ? dag_mk_sym_app(d, sym_id, dq->infer_cands, n_args, nd.sort_id) : u;
    } else if (ar == AR_POOLED) {
      u32 cnt = nd.a1;
      if (cnt > dq->cap_dag_nodes) { return CPC_NONE_ID; }
      bool ch = false;
      for (u32 j = 0u; j < cnt; j = j + 1u) {
        u32 orig_c = d->pool[nd.a0 + j];
        u32 sub_c = dq->infer_masks[orig_c];
        if (sub_c == CPC_NONE_ID) { return CPC_NONE_ID; }
        if (sub_c != orig_c) { ch = true; }
        dq->infer_cands[j] = sub_c;
      }
      if (!ch) {
        res = u;
      } else if (op == OP_OR) {
        res = dag_mk_or(d, dq->infer_cands, cnt);
      } else {
        if (cnt > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
        u32 poff = d->n_pool;
        for (u32 j = 0u; j < cnt; j = j + 1u) { d->pool[poff + j] = dq->infer_cands[j]; }
        d->n_pool = poff + cnt;
        res = dag_mk_node(d, op, AR_POOLED, poff, cnt, nd.sort_id);
      }
    }
    if (res == CPC_NONE_ID) { return CPC_NONE_ID; }
    dq->infer_masks[u] = res;
  }

  u32 new_body = dq->infer_masks[inner_body];
  if (!binders_changed && new_body == inner_body) { return q_tid; }
  if (m + 1u > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
  u32 q_poff = d->n_pool;
  for (u32 k = 0u; k < m; k = k + 1u) { d->pool[q_poff + k] = b_nodes[k]; }
  d->pool[q_poff + m] = new_body;
  d->n_pool = q_poff + m + 1u;
  return dag_mk_node(d, qop, AR_POOLED, q_poff, m + 1u, qnd.sort_id);
}

u32 dag_subst_iterative(DtQuantEngine * dq, DagView * d, u32 root_tid,
                        const u32 * var_syms, const u32 * repl_tids, u32 n_vars) {
  if (root_tid >= d->n_nodes || root_tid >= dq->cap_dag_nodes) { return CPC_NONE_ID; }
  for (u32 tid = 0u; tid <= root_tid; tid = tid + 1u) {
    NodeRec const & nd = d->nodes[tid];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      u32 mapped = tid;
      for (u32 v = 0u; v < n_vars; v = v + 1u) {
        if (nd.a0 == var_syms[v]) { mapped = repl_tids[v]; }
      }
      dq->subst_memo[tid] = mapped;
    } else if (ar == AR_INLINE0 || ar == AR_LITERAL) {
      dq->subst_memo[tid] = tid;
    } else if (ar == AR_INLINE1) {
      u32 c0 = dq->subst_memo[nd.a0];
      if (c0 == CPC_NONE_ID) { return CPC_NONE_ID; }
      dq->subst_memo[tid] = (c0 == nd.a0)
                                ? tid
                                : dag_mk_node(d, op, AR_INLINE1, c0, nd.a1, nd.sort_id);
    } else if (op == OP_DT_TESTER && ar == AR_INLINE2) {
      u32 c1 = dq->subst_memo[nd.a1];
      if (c1 == CPC_NONE_ID) { return CPC_NONE_ID; }
      dq->subst_memo[tid] = (c1 == nd.a1)
                                ? tid
                                : dag_mk_node(d, op, AR_INLINE2, nd.a0, c1, nd.sort_id);
    } else if (ar == AR_INLINE2) {
      u32 c0 = dq->subst_memo[nd.a0];
      u32 c1 = dq->subst_memo[nd.a1];
      if (c0 == CPC_NONE_ID || c1 == CPC_NONE_ID) { return CPC_NONE_ID; }
      dq->subst_memo[tid] = (c0 == nd.a0 && c1 == nd.a1)
                                ? tid
                                : dag_mk_node(d, op, AR_INLINE2, c0, c1, nd.sort_id);
    } else if (op == OP_FORALL || op == OP_EXISTS) {
      dq->subst_memo[tid] = subst_nested_quant(dq, d, tid, var_syms, repl_tids, n_vars);
    } else if (ar == AR_SYM_APP && nd.a1 >= 1u) {
      u32 sym_id = d->pool[nd.a0];
      u32 n_args = nd.a1 - 1u;
      bool changed = false;
      if (n_args > dq->cap_dag_nodes) { return CPC_NONE_ID; }
      for (u32 j = 0u; j < n_args; j = j + 1u) {
        u32 orig_c = d->pool[nd.a0 + 1u + j];
        u32 sub_c = dq->subst_memo[orig_c];
        if (sub_c == CPC_NONE_ID) { return CPC_NONE_ID; }
        if (sub_c != orig_c) { changed = true; }
        dq->infer_cands[j] = sub_c;
      }
      dq->subst_memo[tid] = changed
                                ? dag_mk_sym_app(d, sym_id, dq->infer_cands, n_args, nd.sort_id)
                                : tid;
    } else if (ar == AR_POOLED) {
      u32 cnt = nd.a1;
      if (cnt > dq->cap_dag_nodes) { return CPC_NONE_ID; }
      bool changed = false;
      for (u32 j = 0u; j < cnt; j = j + 1u) {
        u32 orig_c = d->pool[nd.a0 + j];
        u32 sub_c = dq->subst_memo[orig_c];
        if (sub_c == CPC_NONE_ID) { return CPC_NONE_ID; }
        if (sub_c != orig_c) { changed = true; }
        dq->infer_cands[j] = sub_c;
      }
      if (!changed) {
        dq->subst_memo[tid] = tid;
      } else if (op == OP_OR) {
        dq->subst_memo[tid] = dag_mk_or(d, dq->infer_cands, cnt);
      } else {
        if (cnt > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
        u32 poff = d->n_pool;
        for (u32 j = 0u; j < cnt; j = j + 1u) { d->pool[poff + j] = dq->infer_cands[j]; }
        d->n_pool = poff + cnt;
        dq->subst_memo[tid] = dag_mk_node(d, op, AR_POOLED, poff, cnt, nd.sort_id);
      }
    } else {
      dq->subst_memo[tid] = tid;
    }
    if (dq->subst_memo[tid] == CPC_NONE_ID) { return CPC_NONE_ID; }
  }
  return dq->subst_memo[root_tid];
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) dt_multitrigger "
#include \"sundance_p1_3_dtq.hpp\"

namespace sundance {

static inline bool dtq_record_em_subst(EmatchEngine * em, const Egraph * eg,
                                       u32 quant_id, u32 n_vars) {
  for (u32 v = 0u; v < n_vars; v = v + 1u) {
    if (em->cur_subst[v] == CPC_NONE_ID) { return false; }
  }
  u64 h = fx_mix64((static_cast<u64>(quant_id) << 32ULL) | static_cast<u64>(n_vars));
  for (u32 v = 0u; v < n_vars; v = v + 1u) {
    u32 r = eg_find(eg, em->cur_subst[v]);
    h = fx_mix64(h ^ (static_cast<u64>(r) + 0x9E3779B97F4A7C15ULL));
  }
  u32 slot = static_cast<u32>(h) & em->dedup_mask;
  for (u32 step = 0u; step < em->dedup_cap; step = step + 1u) {
    u32 midx = em->dedup_match_idx[slot];
    if (midx == CPC_NONE_ID) {
      if (em->n_matches >= em->cap_matches ||
          n_vars > em->cap_subst_words - em->n_subst_words) {
        return false;
      }
      u32 m = em->n_matches;
      u32 soff = em->n_subst_words;
      for (u32 v = 0u; v < n_vars; v = v + 1u) { em->subst_buf[soff + v] = em->cur_subst[v]; }
      em->n_subst_words = soff + n_vars;
      em->match_qids[m] = quant_id;
      em->match_offs[m] = soff;
      em->match_nvars[m] = n_vars;
      em->n_matches = m + 1u;
      em->dedup_hashes[slot] = h;
      em->dedup_match_idx[slot] = m;
      em->stat_matches = em->stat_matches + 1ULL;
      return true;
    }
    if (em->dedup_hashes[slot] == h && em->match_qids[midx] == quant_id &&
        em->match_nvars[midx] == n_vars) {
      u32 ex_off = em->match_offs[midx];
      bool same = true;
      for (u32 v = 0u; v < n_vars; v = v + 1u) {
        if (eg_find(eg, em->subst_buf[ex_off + v]) != eg_find(eg, em->cur_subst[v])) {
          same = false; break;
        }
      }
      if (same) { return false; }
    }
    slot = (slot + 1u) & em->dedup_mask;
  }
  return false;
}

u32 dtq_run_multitrigger(DtQuantEngine * dq, EmatchEngine * em, const Egraph * eg,
                         u32 trig_id, u32 max_new) {
  if (trig_id >= em->n_triggers || eg->n_terms == 0u) { return 0u; }
  MultiTrigger const & tr = em->triggers[trig_id];
  u32 n_vars = tr.n_vars;
  if (tr.n_pats == 0u || em->cap_tasks == 0u) { return 0u; }
  u32 max_fr = (em->cap_frames < dq->cap_dag_nodes) ? em->cap_frames : dq->cap_dag_nodes;
  u32 * saved_ridx = dq->infer_cands;

  for (u32 v = 0u; v < n_vars; v = v + 1u) { em->cur_subst[v] = CPC_NONE_ID; }
  u32 bind_top = 0u; u32 frame_top = 0u;
  em->task_stack[0u].pat_id = em->pat_pool[tr.pats_off];
  em->task_stack[0u].target_eid = CPC_NONE_ID;
  u32 task_top = 1u; u32 root_idx = 1u;
  u32 added = 0u; bool need_bt = false;
  u32 steps = 0u; u32 max_steps = (eg->n_terms + 4u) * (tr.n_pats + 4u) * 64u;
  if (max_steps > 65536u) { max_steps = 65536u; }

  while (steps < max_steps) {
    steps = steps + 1u;
    if (need_bt) {
      bool resumed = false;
      while (frame_top > 0u && !resumed) {
        MatchFrame * fr = &em->frame_stack[frame_top - 1u];
        while (bind_top > fr->saved_bind_top) {
          bind_top = bind_top - 1u;
          em->cur_subst[em->bind_trail[bind_top]] = CPC_NONE_ID;
        }
        task_top = fr->saved_task_top;
        root_idx = saved_ridx[frame_top - 1u];
        PatNode const & p = em->pats[fr->pat_id];
        u32 found_eid = CPC_NONE_ID;
        if (fr->target_root == CPC_NONE_ID) {
          while (fr->cur_cand < eg->n_terms) {
            u32 c = fr->cur_cand; fr->cur_cand = c + 1u;
            if (eg->node_arity[c] == p.arity && eg->node_sym[c] == p.sym_or_var) {
              found_eid = c; break;
            }
          }
        } else {
          u32 guard = 0u;
          while (guard <= eg->n_terms) {
            guard = guard + 1u;
            if (fr->started != 0u && fr->cur_cand == fr->start_cand) { break; }
            u32 c = fr->cur_cand; fr->started = 1u; fr->cur_cand = eg->class_next[c];
            if (eg->node_arity[c] == p.arity && eg->node_sym[c] == p.sym_or_var) {
              found_eid = c; break;
            }
          }
        }
        if (found_eid != CPC_NONE_ID && task_top + p.arity <= em->cap_tasks) {
          u32 poff = p.children_off; u32 aoff = eg->node_args_off[found_eid];
          for (u32 k = 0u; k < p.arity; k = k + 1u) {
            u32 j = p.arity - 1u - k;
            em->task_stack[task_top].pat_id = em->pat_pool[poff + j];
            em->task_stack[task_top].target_eid = eg->arg_pool[aoff + j];
            task_top = task_top + 1u;
          }
          resumed = true;
        } else {
          frame_top = frame_top - 1u;
        }
      }
      if (!resumed) { break; }
      need_bt = false;
    }
    if (task_top == 0u) {
      if (root_idx < tr.n_pats) {
        em->task_stack[0u].pat_id = em->pat_pool[tr.pats_off + root_idx];
        em->task_stack[0u].target_eid = CPC_NONE_ID;
        task_top = 1u; root_idx = root_idx + 1u;
        continue;
      }
      if (dtq_record_em_subst(em, eg, tr.quant_id, n_vars)) {
        added = added + 1u;
        if (max_new > 0u && added >= max_new) { break; }
      }
      need_bt = true;
      continue;
    }
    task_top = task_top - 1u;
    u32 pid = em->task_stack[task_top].pat_id;
    u32 teid = em->task_stack[task_top].target_eid;
    PatNode const & pat = em->pats[pid];
    if (pat.kind == PAT_VAR) {
      if (teid == CPC_NONE_ID || pat.sym_or_var >= n_vars) {
        need_bt = true;
      } else {
        u32 v = pat.sym_or_var; u32 prev = em->cur_subst[v];
        if (prev == CPC_NONE_ID) {
          em->cur_subst[v] = teid; em->bind_trail[bind_top] = v; bind_top = bind_top + 1u;
        } else if (eg_find(eg, prev) != eg_find(eg, teid)) {
          need_bt = true;
        }
      }
    } else if (pat.kind == PAT_GROUND) {
      if (teid != CPC_NONE_ID && eg_find(eg, pat.sym_or_var) != eg_find(eg, teid)) {
        need_bt = true;
      }
    } else if (frame_top >= max_fr) {
      need_bt = true;
    } else {
      u32 troot = (teid == CPC_NONE_ID) ? CPC_NONE_ID : eg_find(eg, teid);
      MatchFrame * nfr = &em->frame_stack[frame_top];
      nfr->saved_task_top = task_top; nfr->saved_bind_top = bind_top;
      nfr->pat_id = pid; nfr->target_root = troot;
      nfr->cur_cand = (troot == CPC_NONE_ID) ? 0u : troot;
      nfr->start_cand = (troot == CPC_NONE_ID) ? 0u : troot;
      nfr->started = 0u; nfr->_pad = 0u;
      saved_ridx[frame_top] = root_idx;
      frame_top = frame_top + 1u;
      need_bt = true;
    }
  }
  return added;
}

bool dtq_has_nested_quant(const DagView * d, u32 root_tid, u32 * stk, u32 cap) {
  if (d == nullptr || root_tid >= d->n_nodes || stk == nullptr) { return true; }
  u32 vis_words = (d->n_nodes + 31u) >> 5u;
  if (cap <= vis_words) { return true; }
  for (u32 i = 0u; i < vis_words; i = i + 1u) { stk[i] = 0u; }
  u32 * dfs = stk + vis_words;
  u32 dfs_cap = cap - vis_words;
  stk[root_tid >> 5u] |= (1u << (root_tid & 31u));
  dfs[0u] = root_tid; u32 sp = 1u; u32 guard = 0u;
  while (sp > 0u && guard <= d->n_nodes + 16u) {
    guard = guard + 1u; sp = sp - 1u; u32 u = dfs[sp];
    if (u >= d->n_nodes) { return true; }
    NodeRec const & nd = d->nodes[u]; u32 op = node_op(nd); u32 ar = node_ar(nd);
    if (op == OP_FORALL || op == OP_EXISTS || op == 0x00A2u) { return true; }
    if (ar == AR_INLINE1) {
      u32 c = nd.a0;
      if (c >= d->n_nodes) { return true; }
      if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
        if (sp >= dfs_cap) { return true; }
        stk[c >> 5u] |= (1u << (c & 31u));
        dfs[sp] = c; sp = sp + 1u;
      }
    } else if (op == OP_DT_TESTER && ar == AR_INLINE2) {
      u32 c = nd.a1;
      if (c >= d->n_nodes) { return true; }
      if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
        if (sp >= dfs_cap) { return true; }
        stk[c >> 5u] |= (1u << (c & 31u));
        dfs[sp] = c; sp = sp + 1u;
      }
    } else if (ar == AR_INLINE2) {
      u32 c0 = nd.a0; u32 c1 = nd.a1;
      if (c0 >= d->n_nodes || c1 >= d->n_nodes) { return true; }
      if ((stk[c0 >> 5u] & (1u << (c0 & 31u))) == 0u) {
        if (sp >= dfs_cap) { return true; }
        stk[c0 >> 5u] |= (1u << (c0 & 31u));
        dfs[sp] = c0; sp = sp + 1u;
      }
      if ((stk[c1 >> 5u] & (1u << (c1 & 31u))) == 0u) {
        if (sp >= dfs_cap) { return true; }
        stk[c1 >> 5u] |= (1u << (c1 & 31u));
        dfs[sp] = c1; sp = sp + 1u;
      }
    } else if (ar == AR_SYM_APP) {
      if (nd.a1 <= 1u || nd.a0 > d->n_pool || nd.a1 > d->n_pool - nd.a0) { return true; }
      for (u32 j = 1u; j < nd.a1; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (c >= d->n_nodes) { return true; }
        if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
          if (sp >= dfs_cap) { return true; }
          stk[c >> 5u] |= (1u << (c & 31u));
          dfs[sp] = c; sp = sp + 1u;
        }
      }
    } else if (ar == AR_POOLED) {
      if (nd.a0 > d->n_pool || nd.a1 > d->n_pool - nd.a0) { return true; }
      u32 lo = (op == 0x00A4u) ? 1u : 0u;
      for (u32 j = lo; j < nd.a1; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (c >= d->n_nodes) { return true; }
        if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
          if (sp >= dfs_cap) { return true; }
          stk[c >> 5u] |= (1u << (c & 31u));
          dfs[sp] = c; sp = sp + 1u;
        }
      }
    }
  }
  return sp > 0u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) dt_quant_inst "
#include \"sundance_p1_3_dtq.hpp\"

namespace sundance {

u32 dtq_run_multitrigger(DtQuantEngine * dq, EmatchEngine * em, const Egraph * eg,
                         u32 trig_id, u32 max_new);

static inline void quant_infer_triggers(DtQuantEngine * dq, const DagView * d,
                                        Egraph * eg, EmatchEngine * em, u32 qidx) {
  QuantDesc * q = &dq->quants[qidx];
  u32 n_vars = q->n_vars;
  if (n_vars == 0u || n_vars > 30u || q->body_tid >= dq->cap_dag_nodes) { return; }
  const u32 * vsyms = dq->qvar_pool + q->vars_off;
  u32 full_mask = (1u << n_vars) - 1u;

  for (u32 tid = 0u; tid <= q->body_tid; tid = tid + 1u) {
    NodeRec const & nd = d->nodes[tid];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    u32 mask = 0u;
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      for (u32 v = 0u; v < n_vars; v = v + 1u) {
        if (nd.a0 == vsyms[v]) { mask = 1u << v; break; }
      }
    } else if (op == OP_FORALL || op == OP_EXISTS) {
      if (ar == AR_POOLED && nd.a1 >= 2u && nd.a0 + nd.a1 <= d->n_pool) {
        u32 sub_m = nd.a1 - 1u;
        u32 sub_body = d->pool[nd.a0 + sub_m];
        if (sub_body < tid) {
          mask = dq->infer_masks[sub_body];
          for (u32 k = 0u; k < sub_m; k = k + 1u) {
            u64 bpk = extract_binder_var_packed(d, d->pool[nd.a0 + k]);
            if (bpk != 0xFFFFFFFFFFFFFFFFULL) {
              u32 bs = static_cast<u32>(bpk & 0xFFFFFFFFULL);
              for (u32 v = 0u; v < n_vars; v = v + 1u) {
                if (vsyms[v] == bs) { mask = mask & (~(1u << v)); }
              }
            }
          }
        }
      }
    } else if (ar == AR_INLINE1) {
      mask = dq->infer_masks[nd.a0];
    } else if (op == OP_DT_TESTER && ar == AR_INLINE2) {
      mask = dq->infer_masks[nd.a1];
    } else if (ar == AR_INLINE2) {
      mask = dq->infer_masks[nd.a0] | dq->infer_masks[nd.a1];
    } else if (ar == AR_SYM_APP && nd.a1 > 1u) {
      for (u32 j = 1u; j < nd.a1; j = j + 1u) {
        mask = mask | dq->infer_masks[d->pool[nd.a0 + j]];
      }
    } else if (ar == AR_POOLED) {
      for (u32 j = 0u; j < nd.a1; j = j + 1u) {
        mask = mask | dq->infer_masks[d->pool[nd.a0 + j]];
      }
    }
    dq->infer_masks[tid] = mask;
  }

  q->trig_first = em->n_triggers;
  q->trig_cnt = 0u;
  u32 n_cands = 0u;
  for (u32 tid = 0u; tid <= q->body_tid; tid = tid + 1u) {
    NodeRec const & nd = d->nodes[tid];
    if (node_op(nd) != OP_SYM_APP || node_ar(nd) != AR_SYM_APP || nd.a1 <= 1u) {
      continue;
    }
    u32 m = dq->infer_masks[tid];
    if (m == 0u) { continue; }
    if (m == full_mask) {
      bool child_full = false;
      for (u32 j = 1u; j < nd.a1; j = j + 1u) {
        u32 ctid = d->pool[nd.a0 + j];
        if (node_op(d->nodes[ctid]) == OP_SYM_APP && dq->infer_masks[ctid] == full_mask) {
          child_full = true;
          break;
        }
      }
      if (!child_full) {
        u32 pid = ematch_compile_dag_pat(em, d, eg, tid, vsyms, n_vars);
        if (pid != CPC_NONE_ID) {
          dq->subst_memo[0u] = pid;
          if (ematch_add_trigger(em, qidx, n_vars, dq->subst_memo, 1u) != CPC_NONE_ID) {
            q->trig_cnt = q->trig_cnt + 1u;
          }
        }
      }
    } else if (n_cands < dq->cap_dag_nodes) {
      dq->infer_cands[n_cands] = tid;
      n_cands = n_cands + 1u;
    }
  }

  if (q->trig_cnt == 0u && n_cands > 0u) {
    u32 covered = 0u;
    u32 n_picked = 0u;
    u32 * picked_pats = dq->subst_memo;
    while (covered != full_mask && n_picked < 8u) {
      u32 best_tid = CPC_NONE_ID;
      u32 best_gain = 0u;
      for (u32 i = 0u; i < n_cands; i = i + 1u) {
        u32 tid = dq->infer_cands[i];
        u32 gain_mask = dq->infer_masks[tid] & (~covered);
        u32 gain = (gain_mask == 0u) ? 0u : (32u - c0_clz32(gain_mask));
        if (gain > best_gain) {
          best_gain = gain;
          best_tid = tid;
        }
      }
      if (best_tid == CPC_NONE_ID) { break; }
      u32 pid = ematch_compile_dag_pat(em, d, eg, best_tid, vsyms, n_vars);
      if (pid == CPC_NONE_ID) { break; }
      picked_pats[n_picked] = pid;
      n_picked = n_picked + 1u;
      covered = covered | dq->infer_masks[best_tid];
    }
    if (covered == full_mask && n_picked > 0u) {
      if (ematch_add_trigger(em, qidx, n_vars, picked_pats, n_picked) != CPC_NONE_ID) {
        q->trig_cnt = 1u;
      }
    }
  }
}

u32 quant_register_explicit(DtQuantEngine * dq, DagView * d, Egraph * eg, EmatchEngine * em,
                            i32 quant_lit, u32 is_exists, const u32 * var_syms,
                            const u32 * var_sorts, u32 n_vars, u32 body_tid) {
  if (dq->n_quants >= dq->cap_quants || n_vars == 0u || n_vars > MAX_EMATCH_VARS ||
      n_vars * 2u > dq->cap_qvar_pool - dq->n_qvar_pool) {
    dq->overflowed = 1u;
    return CPC_NONE_ID;
  }
  u32 qidx = dq->n_quants;
  u32 voff = dq->n_qvar_pool;
  u32 soff = voff + n_vars;
  for (u32 i = 0u; i < n_vars; i = i + 1u) {
    dq->qvar_pool[voff + i] = var_syms[i];
    dq->qvar_pool[soff + i] = var_sorts[i];
  }
  dq->n_qvar_pool = voff + n_vars * 2u;

  QuantDesc * q = &dq->quants[qidx];
  q->quant_tid = body_tid;
  q->quant_lit = quant_lit;
  q->is_exists = is_exists;
  q->n_vars = n_vars;
  q->vars_off = voff;
  q->sorts_off = soff;
  q->body_tid = body_tid;
  q->trig_first = em->n_triggers;
  q->trig_cnt = 0u;
  q->skolemized = 0u;
  dq->n_quants = qidx + 1u;

  quant_infer_triggers(dq, d, eg, em, qidx);
  return qidx;
}

u32 quant_register(DtQuantEngine * dq, DagView * d, Egraph * eg, EmatchEngine * em,
                   u32 quant_tid, i32 quant_lit) {
  if (quant_tid >= d->n_nodes) { return CPC_NONE_ID; }
  NodeRec const & nd = d->nodes[quant_tid];
  u32 op = node_op(nd);
  if ((op != OP_FORALL && op != OP_EXISTS) || node_ar(nd) != AR_POOLED || nd.a1 < 2u ||
      nd.a0 + nd.a1 > d->n_pool) {
    return CPC_NONE_ID;
  }
  u32 n_vars = nd.a1 - 1u;
  if (n_vars > MAX_EMATCH_VARS || n_vars * 2u > dq->cap_dag_nodes) {
    dq->overflowed = 1u; return CPC_NONE_ID;
  }
  u32 body_tid = d->pool[nd.a0 + n_vars];
  if (body_tid >= quant_tid) { return CPC_NONE_ID; }
  u32 * vs = dq->infer_cands;
  u32 * ss = dq->infer_cands + n_vars;
  for (u32 i = 0u; i < n_vars; i = i + 1u) {
    u32 b_tid = d->pool[nd.a0 + i];
    if (b_tid >= quant_tid) { return CPC_NONE_ID; }
    u64 bpk = extract_binder_var_packed(d, b_tid);
    if (bpk == 0xFFFFFFFFFFFFFFFFULL) { return CPC_NONE_ID; }
    vs[i] = static_cast<u32>(bpk & 0xFFFFFFFFULL);
    ss[i] = static_cast<u32>(bpk >> 32ULL);
  }
  u32 qidx = quant_register_explicit(dq, d, eg, em, quant_lit,
                                     (op == OP_EXISTS) ? 1u : 0u, vs, ss, n_vars, body_tid);
  if (qidx != CPC_NONE_ID) {
    dq->quants[qidx].quant_tid = quant_tid;
  }
  return qidx;
}

u32 quant_enqueue_round(DtQuantEngine * dq, DagView * d, Egraph * eg, EmatchEngine * em,
                        const i32 * assignments, u32 max_var, bool allow_skolem) {
  if (dq->qi_head > 0u && dq->qi_head == dq->qi_tail) {
    dq->qi_head = 0u;
    dq->qi_tail = 0u;
    dq->n_qi_args = 0u;
  }
  u32 enqueued = 0u;
  for (u32 qi = 0u; qi < dq->n_quants; qi = qi + 1u) {
    QuantDesc * q = &dq->quants[qi];
    i32 qlit = q->quant_lit;
    if (qlit == 0) { continue; }
    u32 qvar = (qlit > 0) ? static_cast<u32>(qlit) : static_cast<u32>(-qlit);
    if (qvar > max_var || assignments[qvar] == 0) { continue; }
    bool var_true = assignments[qvar] > 0;
    bool lit_pos = qlit > 0;
    bool is_ex = q->is_exists != 0u;
    bool force_skolem = (var_true != lit_pos) ? (!is_ex) : is_ex;
    i32 active_lit = var_true ? static_cast<i32>(qvar) : -static_cast<i32>(qvar);

    if (force_skolem) {
      if (!allow_skolem) { dq->overflowed = 1u; continue; }
      if (q->skolemized != 0u) { continue; }
      if (dq->qi_tail >= dq->cap_qi || q->n_vars > dq->cap_qi_args - dq->n_qi_args) {
        if (enqueued == 0u) { dq->overflowed = 1u; }
        continue;
      }
      u32 aoff = dq->n_qi_args;
      u32 * sk_tids = dq->qi_arg_pool + aoff;
      bool ok = true;
      for (u32 v = 0u; v < q->n_vars; v = v + 1u) {
        u32 vsort = dq->qvar_pool[q->sorts_off + v];
        u32 sk_sym = dag_add_sym(d, SYM_FUN, 0u, vsort, nullptr);
        if (sk_sym == CPC_NONE_ID) { ok = false; break; }
        u32 sk_tid = dag_mk_sym_app(d, sk_sym, nullptr, 0u, vsort);
        if (sk_tid == CPC_NONE_ID || eg_import_dag_term(eg, d, sk_tid) == CPC_NONE_ID) {
          ok = false; break;
        }
        sk_tids[v] = sk_tid;
      }
      if (!ok) { dq->overflowed = 1u; continue; }
      u32 inst_tid = dag_subst_iterative(dq, d, q->body_tid,
                                         dq->qvar_pool + q->vars_off, sk_tids, q->n_vars);
      if (inst_tid == CPC_NONE_ID) { dq->overflowed = 1u; continue; }
      if (!is_ex) {
        inst_tid = dag_mk_node(d, OP_NOT, AR_INLINE1, inst_tid, 0u, d->bool_sort);
        if (inst_tid == CPC_NONE_ID) { dq->overflowed = 1u; continue; }
      }
      dq->n_qi_args = aoff + q->n_vars;
      DeferredQiItem * item = &dq->qi_queue[dq->qi_tail];
      item->step_op = STEP_SKOLEMIZE;
      item->quant_idx = qi;
      item->guard_lit = active_lit;
      item->body_inst_tid = inst_tid;
      item->args_off = aoff;
      item->n_args = q->n_vars;
      dq->qi_tail = dq->qi_tail + 1u;
      q->skolemized = 1u;
      dq->stat_skolems = dq->stat_skolems + 1ULL;
      enqueued = enqueued + 1u;
      continue;
    }

    for (u32 t = 0u; t < q->trig_cnt; t = t + 1u) {
      u32 tid = q->trig_first + t;
      if (tid < em->n_triggers && em->triggers[tid].n_pats >= 2u) {
        dtq_run_multitrigger(dq, em, eg, tid, 64u);
      } else {
        ematch_run_trigger(em, eg, tid, 64u);
      }
    }
    while (dq->em_consumed < em->n_matches && dq->em_consumed < dq->cap_qi &&
           dq->em_emitted[dq->em_consumed] != static_cast<u8>(0u)) {
      dq->em_consumed = dq->em_consumed + 1u;
    }
    for (u32 midx = dq->em_consumed; midx < em->n_matches; midx = midx + 1u) {
      if (midx < dq->cap_qi && dq->em_emitted[midx] != static_cast<u8>(0u)) {
        continue;
      }
      u32 mq = em->match_qids[midx];
      if (mq >= dq->n_quants) {
        if (midx < dq->cap_qi) { dq->em_emitted[midx] = static_cast<u8>(1u); }
        continue;
      }
      QuantDesc const & target_q = dq->quants[mq];
      i32 tqlit = target_q.quant_lit;
      if (tqlit == 0) {
        if (midx < dq->cap_qi) { dq->em_emitted[midx] = static_cast<u8>(1u); }
        continue;
      }
      u32 tqvar = (tqlit > 0) ? static_cast<u32>(tqlit) : static_cast<u32>(-tqlit);
      if (tqvar == 0u || tqvar > max_var || assignments[tqvar] == 0) {
        continue;
      }
      bool t_var_true = assignments[tqvar] > 0;
      bool t_lit_pos = tqlit > 0;
      bool t_is_ex = target_q.is_exists != 0u;
      bool t_force_skolem = (t_var_true != t_lit_pos) ? (!t_is_ex) : t_is_ex;
      if (t_force_skolem) {
        continue;
      }
      i32 t_active_lit = t_var_true ? static_cast<i32>(tqvar) : -static_cast<i32>(tqvar);
      u32 nv = em->match_nvars[midx];
      if (dq->qi_tail >= dq->cap_qi || nv > dq->cap_qi_args - dq->n_qi_args) {
        if (enqueued == 0u) { dq->overflowed = 1u; }
        break;
      }
      u32 moff = em->match_offs[midx];
      u32 aoff = dq->n_qi_args;
      u32 * arg_tids = dq->qi_arg_pool + aoff;
      bool valid_tids = true;
      for (u32 v = 0u; v < nv; v = v + 1u) {
        u32 meid = em->subst_buf[moff + v];
        u32 mtid = (meid < eg->n_terms) ? eg->node_term[meid] : CPC_NONE_ID;
        if (mtid == CPC_NONE_ID ||
            !dag_term_is_closed(d, mtid, dq->infer_cands, dq->cap_dag_nodes)) {
          valid_tids = false; break;
        }
        arg_tids[v] = mtid;
      }
      if (!valid_tids) {
        if (midx < dq->cap_qi) { dq->em_emitted[midx] = static_cast<u8>(1u); }
        continue;
      }
      u32 inst_tid = dag_subst_iterative(dq, d, target_q.body_tid,
                                         dq->qvar_pool + target_q.vars_off, arg_tids, nv);
      if (inst_tid == CPC_NONE_ID) {
        if (midx < dq->cap_qi) { dq->em_emitted[midx] = static_cast<u8>(1u); }
        continue;
      }
      if (target_q.is_exists != 0u) {
        inst_tid = dag_mk_node(d, OP_NOT, AR_INLINE1, inst_tid, 0u, d->bool_sort);
        if (inst_tid == CPC_NONE_ID) { continue; }
      }
      if (midx < dq->cap_qi) {
        dq->em_emitted[midx] = static_cast<u8>(1u);
      } else if (midx == dq->em_consumed) {
        dq->em_consumed = midx + 1u;
      }
      dq->n_qi_args = aoff + nv;
      DeferredQiItem * item = &dq->qi_queue[dq->qi_tail];
      item->step_op = STEP_INSTANTIATE;
      item->quant_idx = mq;
      item->guard_lit = t_active_lit;
      item->body_inst_tid = inst_tid;
      item->args_off = aoff;
      item->n_args = nv;
      dq->qi_tail = dq->qi_tail + 1u;
      dq->stat_qi_insts = dq->stat_qi_insts + 1ULL;
      enqueued = enqueued + 1u;
    }
    while (dq->em_consumed < em->n_matches && dq->em_consumed < dq->cap_qi &&
           dq->em_emitted[dq->em_consumed] != static_cast<u8>(0u)) {
      dq->em_consumed = dq->em_consumed + 1u;
    }

    bool qi_had_em = false;
    for (u32 m = 0u; m < em->n_matches; m = m + 1u) {
      if (em->match_qids[m] == qi) { qi_had_em = true; break; }
    }
    bool has_arith_var = false;
    for (u32 v = 0u; v < q->n_vars; v = v + 1u) {
      u32 vs = dq->qvar_pool[q->sorts_off + v];
      if (vs < d->n_sorts) {
        u32 vk = d->sorts[vs].kind;
        if (vk == SORT_INT || vk == SORT_REAL) { has_arith_var = true; }
      }
    }
    bool no_trig_or_arith_unmatched = (q->trig_cnt == 0u || (has_arith_var && !qi_had_em));
    bool need_fb = no_trig_or_arith_unmatched;
    for (u32 v = 0u; v < q->n_vars; v = v + 1u) {
      u32 vs = dq->qvar_pool[q->sorts_off + v];
      if (vs < d->n_sorts) {
        u32 vk = d->sorts[vs].kind;
        if (vk == SORT_BOOL) { need_fb = true; }
        else if (no_trig_or_arith_unmatched &&
                 (vk == SORT_INT || vk == SORT_REAL || vk == SORT_ARRAY)) {
          dq->overflowed = 1u;
        }
      }
    }
    if (need_fb && q->n_vars > 4u) { dq->overflowed = 1u; }
    if (need_fb && q->n_vars > 0u && q->n_vars <= 4u) {
      u32 nv = q->n_vars;
      u32 * cands = dq->subst_scratch + 288u;
      u32 * cnts = dq->subst_scratch + 352u;
      u32 * idx_vec = dq->subst_scratch + 360u;
      bool all_nonempty = true;
      for (u32 v = 0u; v < nv; v = v + 1u) {
        u32 vs = dq->qvar_pool[q->sorts_off + v];
        u32 cnt = 0u;
        if (vs == d->bool_sort) {
          if (d->false_term < d->n_nodes) { cands[v * 16u + cnt] = d->false_term; cnt += 1u; }
          if (d->true_term < d->n_nodes) { cands[v * 16u + cnt] = d->true_term; cnt += 1u; }
        }
        for (u32 e = 0u; e < eg->n_terms && cnt < 16u; e = e + 1u) {
          if (eg_find(eg, e) != e) { continue; }
          u32 etid = eg->node_term[e];
          if (etid < d->n_nodes && d->nodes[etid].sort_id == vs &&
              etid != d->false_term && etid != d->true_term &&
              dag_term_is_closed(d, etid, dq->infer_cands, dq->cap_dag_nodes)) {
            cands[v * 16u + cnt] = etid;
            cnt = cnt + 1u;
          }
        }
        if (cnt == 0u) { all_nonempty = false; dq->overflowed = 1u; break; }
        cnts[v] = cnt;
        idx_vec[v] = 0u;
      }
      u32 last_carry = 1u;
      for (u32 comb = 0u; all_nonempty && comb < 64u; comb = comb + 1u) {
        if (dq->qi_tail >= dq->cap_qi || nv > dq->cap_qi_args - dq->n_qi_args ||
            dq->n_qi_dedup >= dq->cap_qi_dedup) {
          if (dq->n_qi_dedup >= dq->cap_qi_dedup || enqueued == 0u) { dq->overflowed = 1u; }
          break;
        }
        u32 aoff = dq->n_qi_args;
        u32 * arg_tids = dq->qi_arg_pool + aoff;
        u64 h = fx_mix64(static_cast<u64>(qi) + 0x9E3779B97F4A7C15ULL);
        for (u32 v = 0u; v < nv; v = v + 1u) {
          u32 t_pick = cands[v * 16u + idx_vec[v]];
          arg_tids[v] = t_pick;
          h = fx_mix64(h ^ static_cast<u64>(t_pick + 1u));
        }
        bool seen = false;
        for (u32 k = 0u; k < dq->n_qi_dedup; k = k + 1u) {
          if (dq->qi_dedup[k] == h) { seen = true; break; }
        }
        if (!seen) {
          dq->qi_dedup[dq->n_qi_dedup] = h;
          dq->n_qi_dedup = dq->n_qi_dedup + 1u;
          u32 inst_tid = dag_subst_iterative(dq, d, q->body_tid,
                                             dq->qvar_pool + q->vars_off, arg_tids, nv);
          if (inst_tid != CPC_NONE_ID && q->is_exists != 0u) {
            inst_tid = dag_mk_node(d, OP_NOT, AR_INLINE1, inst_tid, 0u, d->bool_sort);
          }
          if (inst_tid != CPC_NONE_ID) {
            dq->n_qi_args = aoff + nv;
            DeferredQiItem * item = &dq->qi_queue[dq->qi_tail];
            item->step_op = STEP_INSTANTIATE;
            item->quant_idx = qi;
            item->guard_lit = active_lit;
            item->body_inst_tid = inst_tid;
            item->args_off = aoff;
            item->n_args = nv;
            dq->qi_tail = dq->qi_tail + 1u;
            dq->stat_qi_insts = dq->stat_qi_insts + 1ULL;
            enqueued = enqueued + 1u;
          }
        }
        u32 carry = 1u;
        for (u32 v = 0u; v < nv && carry != 0u; v = v + 1u) {
          idx_vec[v] = idx_vec[v] + 1u;
          if (idx_vec[v] < cnts[v]) { carry = 0u; } else { idx_vec[v] = 0u; }
        }
        last_carry = carry;
        if (carry != 0u) { break; }
      }
      if (all_nonempty && last_carry == 0u) { dq->overflowed = 1u; }
    }
  }
  return enqueued;
}

u32 quant_pop_deferred_idx(DtQuantEngine * dq) {
  if (dq->qi_head >= dq->qi_tail) { return CPC_NONE_ID; }
  u32 idx = dq->qi_head;
  dq->qi_head = idx + 1u;
  return idx;
}

} // namespace sundance
"

/-- Combined function list for `Sundance.Src.DtQuant`. -/
def dt_quant_fns : List Fn :=
  dt_core_fns ++ dt_occurs_and_subst_fns ++ dt_multitrigger_fns ++ dt_quant_inst_fns

theorem dt_quant_fns_wf : ∀ f ∈ dt_quant_fns, f.Wf := fun f hf => by
  simp only [dt_quant_fns, List.mem_append] at hf
  rcases hf with ((h | h) | h) | h
  · exact dt_core_fns_wf f h
  · exact dt_occurs_and_subst_fns_wf f h
  · exact dt_multitrigger_fns_wf f h
  · exact dt_quant_inst_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src
