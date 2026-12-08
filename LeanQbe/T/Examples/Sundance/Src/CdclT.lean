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
public import LeanQbe.T.Examples.Sundance.Src.DtQuant
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ProofForest
meta import LeanQbe.T.Examples.Sundance.Src.Ematch
meta import LeanQbe.T.Examples.Sundance.Src.DtQuant

/-!
# `Sundance.Src.CdclT`: CDCL(T) Theory-Propagator Coordinator & `CC01`/`eLRAT+` Emitter (`P1-3`)

Data-pure `C0++` CDCL(T) theory-propagator coordinator uniting `Egraph`, `ProofForest`, `Ematch`,
and `DtQuant` with `eLRAT+`/`CPCP` (`0x50435043`) + compact `CC01` (`0x31304343`) witness emission:
- Narrow IPASIR-UP callback surface (`notify_assignment`, `notify_new_decision_level`,
  `notify_backtrack`, `cb_decide` for recursive DT base-case testers, `cb_check_found_model`,
  `cb_has_external_clause`, `cb_add_external_clause_lit`).
- Iterative 1-UIP + `elevate`-safe dynamic-variable CDCL(T) solver loop (`sundance_cdclt_solve`)
  supporting runtime theory conflict clauses, lazy DT splits/injectivity/clash/cycle lemmas, and
  deferred Skolem/E-matching quantifier instantiations.
- Assembles closed `cdclTFullModule` (`0` externs, `0` exits, `checkAcyclic == true`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_p1_3_cdclt.hpp" "
#ifndef SUNDANCE_P1_3_CDCLT_HPP
#define SUNDANCE_P1_3_CDCLT_HPP

#include \"sundance_p1_3_dtq.hpp\"

namespace sundance {

static constexpr u32 ATOM_BOOL      = 0u;
static constexpr u32 ATOM_EQ        = 1u;
static constexpr u32 ATOM_DT_TESTER = 2u;
static constexpr u32 ATOM_QUANT     = 3u;
static constexpr u32 OP_XOR         = 0x000Bu;

struct AtomInfo {
  u32 kind;
  u32 lhs_eid;
  u32 rhs_or_ctor;
  u32 term_id;
};

_Static_assert(sizeof(AtomInfo) == 16, \"AtomInfo must be 16B\");

struct CdclTState {
  ArenaBump arena;
  DagView * dag;
  Egraph * eg;
  ProofForest * pf;
  EmatchEngine * em;
  DtQuantEngine * dq;

  AtomInfo * atoms;
  u32 * term_to_var;
  i32 * assignments;
  u8 * tseitin_done;
  i32 * tseitin_lits;

  i32 * ext_lits;
  u32 ext_read_pos;
  u32 ext_write_pos;
  u32 cap_ext_lits;

  u32 * step_words;
  u8 * aux_bytes;
  u32 * cc01_offs;
  u32 * cc01_lens;
  i32 * scratch_lits;
  u32 * scratch_tids;

  i32 * cdb_lits;
  u32 * cdb_offs;
  u32 * cdb_lens;
  i32 * sat_trail;
  u32 * sat_level_lim;
  u32 * var_level;
  u32 * var_reason;
  u8 * seen_var;
  i32 * learnt_buf;

  u32 n_vars;
  u32 cap_vars;
  u32 decision_level;
  u32 max_levels;

  u32 n_steps;
  u32 n_step_words;
  u32 cap_step_words;
  u32 n_aux_bytes;
  u32 cap_aux_bytes;
  u32 n_cc01_blobs;
  u32 cap_cc01_blobs;

  u32 n_clauses;
  u32 cap_clauses;
  u32 n_cdb_lits;
  u32 cap_cdb_lits;
  u32 trail_len;
  u32 trail_notified;
  u32 root_unsat;

  u64 stat_conflicts;
  u64 stat_decisions;
  u64 stat_propagations;
};

bool cdclt_init_state(CdclTState * st, u8 * buf, u64 cap,
                      u32 cap_terms, u32 cap_vars, u32 cap_clauses);
i32 cdclt_new_var(CdclTState * st, u32 kind, u32 lhs_eid, u32 rhs_or_ctor, u32 term_id);
i32 cdclt_mk_eq_lit_eids(CdclTState * st, u32 u_eid, u32 v_eid);
i32 cdclt_mk_dt_tester_lit_eid(CdclTState * st, u32 ctor_idx, u32 term_eid);
i32 cdclt_intern_formula_lit(CdclTState * st, u32 tid);
i32 cdclt_tseitin_encode(CdclTState * st, u32 root_tid);
void cdclt_emit_step(CdclTState * st, u32 opc, u32 concl_tid,
                     const u32 * args, u32 n_args);
u32 cdclt_emit_cc01_blob(CdclTState * st, bool mode_diseq, u32 lhs_eid, u32 rhs_eid);
void cdclt_queue_ext_clause(CdclTState * st, const i32 * lits, u32 n_lits);
void cdclt_record_uf_conflict(CdclTState * st);
void cdclt_flush_dt_lemmas(CdclTState * st);
bool cdclt_materialize_one_qi(CdclTState * st);
void cdclt_notify_assignment(CdclTState * st, i32 lit);
bool cdclt_notify_new_level(CdclTState * st);
void cdclt_notify_backtrack(CdclTState * st, u32 target_lvl);
i32 cdclt_cb_decide(const CdclTState * st);
bool cdclt_cb_check_found_model(CdclTState * st);

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_prop "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

bool cdclt_init_state(CdclTState * st, u8 * buf, u64 cap,
                      u32 cap_terms, u32 cap_vars, u32 cap_clauses) {
  if (cap_terms < 32u) { cap_terms = 32u; }
  if (cap_vars < 32u) { cap_vars = 32u; }
  if (cap_clauses < 64u) { cap_clauses = 64u; }
  u32 cap_dag = cap_terms * 4u;
  u32 max_lvls = cap_vars + 16u;

  st->arena.init(buf, cap);
  st->dag = reinterpret_cast<DagView *>(st->arena.alloc_bytes(sizeof(DagView), 8ULL));
  st->eg = reinterpret_cast<Egraph *>(st->arena.alloc_bytes(sizeof(Egraph), 8ULL));
  st->pf = reinterpret_cast<ProofForest *>(st->arena.alloc_bytes(sizeof(ProofForest), 8ULL));
  st->em = reinterpret_cast<EmatchEngine *>(st->arena.alloc_bytes(sizeof(EmatchEngine), 8ULL));
  st->dq = reinterpret_cast<DtQuantEngine *>(st->arena.alloc_bytes(sizeof(DtQuantEngine), 8ULL));
  if (st->dag == nullptr || st->eg == nullptr || st->pf == nullptr ||
      st->em == nullptr || st->dq == nullptr) {
    return false;
  }
  if (!dag_init(st->dag, &st->arena, 32u, cap_terms * 2u, cap_dag, cap_dag * 4u)) { return false; }
  if (!eg_init(st->eg, &st->arena, cap_terms, cap_dag, max_lvls)) { return false; }
  if (!pf_init(st->pf, &st->arena, cap_terms, max_lvls)) { return false; }
  if (!ematch_init(st->em, &st->arena, cap_terms * 2u, 64u, 256u, cap_dag)) { return false; }
  if (!dtq_init(st->dq, &st->arena, cap_terms, cap_dag, max_lvls)) { return false; }
  st->dq->dag = st->dag;

  u32 cap_ext = cap_clauses * 8u;
  u32 cap_steps_w = cap_clauses * 8u;
  u32 cap_aux = cap_terms * 256u;
  u32 cap_cc_blobs = cap_clauses;
  u32 cap_cdb_l = cap_clauses * 8u;

  st->atoms = reinterpret_cast<AtomInfo *>(
      st->arena.alloc_bytes(static_cast<u64>(cap_vars + 1u) * sizeof(AtomInfo), 8ULL));
  st->term_to_var = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_dag * 4ULL, 4ULL));
  st->assignments = reinterpret_cast<i32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 4ULL, 4ULL));
  st->tseitin_done = st->arena.alloc_bytes(cap_dag, 1ULL);
  st->tseitin_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(cap_dag * 4ULL, 4ULL));
  st->ext_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(cap_ext * 4ULL, 4ULL));
  st->step_words = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_steps_w * 4ULL, 4ULL));
  st->aux_bytes = st->arena.alloc_bytes(cap_aux, 8ULL);
  st->cc01_offs = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_cc_blobs * 4ULL, 4ULL));
  st->cc01_lens = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_cc_blobs * 4ULL, 4ULL));
  st->scratch_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes((cap_vars + 8u) * 4ULL, 4ULL));
  st->scratch_tids = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_vars + 8u) * 4ULL, 4ULL));

  st->cdb_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(cap_cdb_l * 4ULL, 4ULL));
  st->cdb_offs = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_clauses * 4ULL, 4ULL));
  st->cdb_lens = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_clauses * 4ULL, 4ULL));
  st->sat_trail = reinterpret_cast<i32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 4ULL, 4ULL));
  st->sat_level_lim = reinterpret_cast<u32 *>(st->arena.alloc_bytes((max_lvls + 1u) * 4ULL, 4ULL));
  st->var_level = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 4ULL, 4ULL));
  st->var_reason = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 4ULL, 4ULL));
  st->seen_var = st->arena.alloc_bytes(cap_vars + 1u, 1ULL);
  st->learnt_buf = reinterpret_cast<i32 *>(st->arena.alloc_bytes((cap_vars + 4u) * 4ULL, 4ULL));

  if (st->atoms == nullptr || st->term_to_var == nullptr || st->assignments == nullptr ||
      st->tseitin_done == nullptr || st->tseitin_lits == nullptr ||
      st->ext_lits == nullptr || st->step_words == nullptr || st->aux_bytes == nullptr ||
      st->cc01_offs == nullptr || st->cc01_lens == nullptr || st->scratch_lits == nullptr ||
      st->scratch_tids == nullptr || st->cdb_lits == nullptr || st->cdb_offs == nullptr ||
      st->cdb_lens == nullptr || st->sat_trail == nullptr || st->sat_level_lim == nullptr ||
      st->var_level == nullptr || st->var_reason == nullptr || st->seen_var == nullptr ||
      st->learnt_buf == nullptr) {
    return false;
  }

  st->n_vars = 0u;
  st->cap_vars = cap_vars;
  st->decision_level = 0u;
  st->max_levels = max_lvls;
  st->ext_read_pos = 0u;
  st->ext_write_pos = 0u;
  st->cap_ext_lits = cap_ext;
  st->n_steps = 0u;
  st->n_step_words = 0u;
  st->cap_step_words = cap_steps_w;
  st->n_aux_bytes = 0u;
  st->cap_aux_bytes = cap_aux;
  st->n_cc01_blobs = 0u;
  st->cap_cc01_blobs = cap_cc_blobs;
  st->n_clauses = 0u;
  st->cap_clauses = cap_clauses;
  st->n_cdb_lits = 0u;
  st->cap_cdb_lits = cap_cdb_l;
  st->trail_len = 0u;
  st->trail_notified = 0u;
  st->root_unsat = 0u;
  st->stat_conflicts = 0ULL;
  st->stat_decisions = 0ULL;
  st->stat_propagations = 0ULL;
  return true;
}

i32 cdclt_new_var(CdclTState * st, u32 kind, u32 lhs_eid, u32 rhs_or_ctor, u32 term_id) {
  if (term_id != CPC_NONE_ID && term_id < st->eg->cap_dag_terms) {
    u32 ex = st->term_to_var[term_id];
    if (ex != 0u) { return static_cast<i32>(ex); }
  }
  if (st->n_vars >= st->cap_vars) { return 0; }
  u32 v = st->n_vars + 1u;
  st->n_vars = v;
  st->atoms[v].kind = kind;
  st->atoms[v].lhs_eid = lhs_eid;
  st->atoms[v].rhs_or_ctor = rhs_or_ctor;
  st->atoms[v].term_id = term_id;
  st->assignments[v] = 0;
  st->var_level[v] = 0u;
  st->var_reason[v] = CPC_NONE_ID;
  if (term_id != CPC_NONE_ID && term_id < st->eg->cap_dag_terms) {
    st->term_to_var[term_id] = v;
  }
  return static_cast<i32>(v);
}

i32 cdclt_mk_eq_lit_eids(CdclTState * st, u32 u_eid, u32 v_eid) {
  if (u_eid >= st->eg->n_terms || v_eid >= st->eg->n_terms) { return 0; }
  u32 ut = st->eg->node_term[u_eid];
  u32 vt = st->eg->node_term[v_eid];
  if (ut > vt) {
    u32 tmp_t = ut; ut = vt; vt = tmp_t;
    u32 tmp_e = u_eid; u_eid = v_eid; v_eid = tmp_e;
  }
  u32 eq_tid = (ut != CPC_NONE_ID && vt != CPC_NONE_ID)
                   ? dag_mk_node(st->dag, OP_EQ, AR_INLINE2, ut, vt, st->dag->bool_sort)
                   : CPC_NONE_ID;
  if (eq_tid != CPC_NONE_ID && eq_tid < st->eg->cap_dag_terms && st->term_to_var[eq_tid] != 0u) {
    return static_cast<i32>(st->term_to_var[eq_tid]);
  }
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    if (st->atoms[v].kind == ATOM_EQ &&
        ((st->atoms[v].lhs_eid == u_eid && st->atoms[v].rhs_or_ctor == v_eid) ||
         (st->atoms[v].lhs_eid == v_eid && st->atoms[v].rhs_or_ctor == u_eid))) {
      return static_cast<i32>(v);
    }
  }
  return cdclt_new_var(st, ATOM_EQ, u_eid, v_eid, eq_tid);
}

i32 cdclt_mk_dt_tester_lit_eid(CdclTState * st, u32 ctor_idx, u32 term_eid) {
  if (ctor_idx >= st->dq->n_dt_ctors || term_eid >= st->eg->n_terms) { return 0; }
  u32 t_sym = st->dq->dt_ctors[ctor_idx].tester_sym;
  u32 t_tid = st->eg->node_term[term_eid];
  u32 app_tid = CPC_NONE_ID;
  if (t_tid != CPC_NONE_ID) {
    st->scratch_tids[0u] = t_tid;
    app_tid = dag_mk_sym_app(st->dag, t_sym, st->scratch_tids, 1u, st->dag->bool_sort);
  }
  i32 lit = cdclt_new_var(st, ATOM_DT_TESTER, term_eid, ctor_idx, app_tid);
  if (lit > 0 && st->dq->dt_ctors[ctor_idx].is_base != 0u) {
    u32 dt_idx = st->dq->dt_ctors[ctor_idx].dt_idx;
    if (st->dq->dt_sorts[dt_idx].is_recursive != 0u) {
      dt_register_base_tester_lit(st->dq, lit);
    }
  }
  return lit;
}

static inline void cdclt_queue_ext_unit(CdclTState * st, i32 lit) {
  if (lit == 0) {
    st->root_unsat = 1u;
    return;
  }
  if (2u > st->cap_ext_lits - st->ext_write_pos) { return; }
  u32 w = st->ext_write_pos;
  st->ext_lits[w] = lit;
  st->ext_lits[w + 1u] = 0;
  st->ext_write_pos = w + 2u;
}

i32 cdclt_intern_formula_lit(CdclTState * st, u32 tid) {
  i32 sign = 1;
  u32 cur = tid;
  u32 steps = 0u;
  while (cur < st->dag->n_nodes && steps < 64u) {
    NodeRec const & nd = st->dag->nodes[cur];
    if (node_op(nd) == OP_NOT && node_ar(nd) == AR_INLINE1) {
      sign = -sign;
      cur = nd.a0;
      steps = steps + 1u;
    } else {
      break;
    }
  }
  if (cur >= st->dag->n_nodes) { return 0; }
  if (cur < st->eg->cap_dag_terms && st->term_to_var[cur] != 0u) {
    return sign * static_cast<i32>(st->term_to_var[cur]);
  }
  NodeRec const & nd = st->dag->nodes[cur];
  u32 op = node_op(nd);
  u32 ar = node_ar(nd);
  if (op == OP_BOOL_TRUE && ar == AR_INLINE0) {
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, cur);
    if (v != 0) { cdclt_queue_ext_unit(st, v); }
    return sign * v;
  }
  if (op == OP_BOOL_FALSE && ar == AR_INLINE0) {
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, cur);
    if (v != 0) { cdclt_queue_ext_unit(st, -v); }
    return sign * v;
  }
  if (op == OP_EQ && ar == AR_INLINE2) {
    u32 le = eg_import_dag_term(st->eg, st->dag, nd.a0);
    u32 re = eg_import_dag_term(st->eg, st->dag, nd.a1);
    pf_sync_from_egraph(st->pf, st->eg);
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { return 0; }
    i32 v = cdclt_mk_eq_lit_eids(st, le, re);
    return sign * v;
  }
  if (op == OP_DISTINCT && ar == AR_INLINE2) {
    u32 le = eg_import_dag_term(st->eg, st->dag, nd.a0);
    u32 re = eg_import_dag_term(st->eg, st->dag, nd.a1);
    pf_sync_from_egraph(st->pf, st->eg);
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { return 0; }
    i32 v = cdclt_mk_eq_lit_eids(st, le, re);
    return -sign * v;
  }
  if (op == OP_SYM_APP && ar == AR_SYM_APP && nd.a1 == 2u) {
    u32 sym_id = st->dag->pool[nd.a0];
    for (u32 c = 0u; c < st->dq->n_dt_ctors; c = c + 1u) {
      if (st->dq->dt_ctors[c].tester_sym == sym_id) {
        u32 arg_tid = st->dag->pool[nd.a0 + 1u];
        u32 teid = eg_import_dag_term(st->eg, st->dag, arg_tid);
        pf_sync_from_egraph(st->pf, st->eg);
        if (teid == CPC_NONE_ID) { return 0; }
        return sign * cdclt_mk_dt_tester_lit_eid(st, c, teid);
      }
    }
  }
  if ((op == OP_SYM_APP || (op == OP_SYM_REF && ar == AR_SYM_REF)) &&
      nd.sort_id == st->dag->bool_sort) {
    u32 peid = eg_import_dag_term(st->eg, st->dag, cur);
    u32 teid = eg_import_dag_term(st->eg, st->dag, st->dag->true_term);
    pf_sync_from_egraph(st->pf, st->eg);
    if (peid != CPC_NONE_ID && teid != CPC_NONE_ID) {
      return sign * cdclt_mk_eq_lit_eids(st, peid, teid);
    }
  }
  return sign * cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, cur);
}

static inline u32 cdclt_clause_to_dag_or(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) { return st->dag->false_term; }
  u32 cnt = 0u;
  for (u32 i = 0u; i < n_lits && i < st->cap_vars; i = i + 1u) {
    i32 l = lits[i];
    u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    u32 tid = (v <= st->n_vars) ? st->atoms[v].term_id : CPC_NONE_ID;
    if (tid == CPC_NONE_ID) { return st->dag->false_term; }
    if (l < 0) {
      tid = dag_mk_node(st->dag, OP_NOT, AR_INLINE1, tid, 0u, st->dag->bool_sort);
      if (tid == CPC_NONE_ID) { return st->dag->false_term; }
    }
    st->scratch_tids[cnt] = tid;
    cnt = cnt + 1u;
  }
  u32 or_tid = dag_mk_or(st->dag, st->scratch_tids, cnt);
  return (or_tid == CPC_NONE_ID) ? st->dag->false_term : or_tid;
}

void cdclt_emit_step(CdclTState * st, u32 opc, u32 concl_tid,
                     const u32 * args, u32 n_args) {
  u32 need = 4u + n_args;
  if (need > st->cap_step_words - st->n_step_words) { return; }
  u32 off = st->n_step_words;
  st->step_words[off] = opc & 0xFFFFu;
  st->step_words[off + 1u] = concl_tid;
  st->step_words[off + 2u] = 0u;
  st->step_words[off + 3u] = n_args;
  for (u32 i = 0u; i < n_args; i = i + 1u) {
    st->step_words[off + 4u + i] = args[i];
  }
  st->n_step_words = off + need;
  st->n_steps = st->n_steps + 1u;
}

u32 cdclt_emit_cc01_blob(CdclTState * st, bool mode_diseq, u32 lhs_eid, u32 rhs_eid) {
  u32 aligned_off = (st->n_aux_bytes + 7u) & (~7u);
  if (aligned_off >= st->cap_aux_bytes || st->n_cc01_blobs >= st->cap_cc01_blobs) {
    return CPC_NONE_ID;
  }
  for (u32 b = st->n_aux_bytes; b < aligned_off; b = b + 1u) {
    st->aux_bytes[b] = static_cast<u8>(0u);
  }
  u32 rem_words = (st->cap_aux_bytes - aligned_off) >> 2u;
  u32 * dst_w = reinterpret_cast<u32 *>(st->aux_bytes + aligned_off);
  u32 n_words = pf_emit_cc01(st->pf, st->eg, mode_diseq, lhs_eid, rhs_eid, dst_w, rem_words);
  if (n_words == 0u) { return CPC_NONE_ID; }
  u32 byte_len = n_words * 4u;
  st->n_aux_bytes = aligned_off + byte_len;
  u32 bidx = st->n_cc01_blobs;
  st->cc01_offs[bidx] = aligned_off;
  st->cc01_lens[bidx] = byte_len;
  st->n_cc01_blobs = bidx + 1u;
  return bidx;
}

void cdclt_queue_ext_clause(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) {
    st->root_unsat = 1u;
  }
  if (n_lits + 1u > st->cap_ext_lits - st->ext_write_pos) { return; }
  u32 w = st->ext_write_pos;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    st->ext_lits[w + i] = lits[i];
  }
  st->ext_lits[w + n_lits] = 0;
  st->ext_write_pos = w + n_lits + 1u;
}

void cdclt_record_uf_conflict(CdclTState * st) {
  if (st->eg->has_conflict == 0u) { return; }
  u32 lhs = st->eg->conflict_lhs;
  u32 rhs = st->eg->conflict_rhs;
  i32 dlit = st->eg->conflict_diseq_lit;
  u32 bidx = cdclt_emit_cc01_blob(st, true, lhs, rhs);
  u32 clen = pf_extract_conflict_clause(st->pf, dlit, st->scratch_lits, st->cap_vars);
  u32 concl = cdclt_clause_to_dag_or(st, st->scratch_lits, clen);
  if (bidx != CPC_NONE_ID) {
    st->scratch_tids[0u] = st->cc01_offs[bidx];
    st->scratch_tids[1u] = st->cc01_lens[bidx];
    st->scratch_tids[2u] = 0u;
    st->scratch_tids[3u] = st->pf->n_cc_nodes;
    cdclt_emit_step(st, STEP_SUB_CC, concl, st->scratch_tids, 4u);
  }
  cdclt_queue_ext_clause(st, st->scratch_lits, clen);
  st->stat_conflicts = st->stat_conflicts + 1ULL;
}

void cdclt_flush_dt_lemmas(CdclTState * st) {
  DtQuantEngine * dq = st->dq;
  while (dq->lemma_head < dq->lemma_tail) {
    TheoryLemma const & lem = dq->lemmas[dq->lemma_head];
    dq->lemma_head = dq->lemma_head + 1u;
    if (lem.needs_cc01 != 0u && lem.cc_lhs_eid != CPC_NONE_ID &&
        lem.cc_lhs_eid != lem.cc_rhs_eid) {
      u32 bidx = cdclt_emit_cc01_blob(st, false, lem.cc_lhs_eid, lem.cc_rhs_eid);
      if (bidx != CPC_NONE_ID) {
        st->scratch_tids[0u] = st->cc01_offs[bidx];
        st->scratch_tids[1u] = st->cc01_lens[bidx];
        st->scratch_tids[2u] = 0u;
        st->scratch_tids[3u] = st->pf->n_cc_nodes;
        cdclt_emit_step(st, STEP_SUB_CC, st->dag->true_term, st->scratch_tids, 4u);
      }
    }
    u32 clen = 0u;
    for (u32 i = 0u; i < lem.n_lits && clen < st->cap_vars; i = i + 1u) {
      st->scratch_lits[clen] = dq->lemma_lits[lem.lits_off + i];
      clen = clen + 1u;
    }
    if (lem.kind == LEMMA_PROP_EQ) {
      i32 eq_lit = cdclt_mk_eq_lit_eids(st, lem.eq_lhs_eid, lem.eq_rhs_eid);
      if (eq_lit != 0 && clen < st->cap_vars) {
        st->scratch_lits[clen] = eq_lit;
        clen = clen + 1u;
      }
    } else {
      st->stat_conflicts = st->stat_conflicts + 1ULL;
    }
    u32 concl = cdclt_clause_to_dag_or(st, st->scratch_lits, clen);
    cdclt_emit_step(st, lem.step_op, concl, dq->lemma_args + lem.args_off, lem.n_args);
    cdclt_queue_ext_clause(st, st->scratch_lits, clen);
  }
  dtq_clear_lemmas(dq);
}

i32 cdclt_tseitin_encode(CdclTState * st, u32 root_tid) {
  if (root_tid >= st->dag->n_nodes || root_tid >= st->eg->cap_dag_terms) { return 0; }
  if (st->tseitin_done[root_tid] == static_cast<u8>(2u)) {
    return st->tseitin_lits[root_tid];
  }
  st->scratch_tids[0u] = root_tid;
  u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u;
    u32 u = st->scratch_tids[sp];
    if (st->tseitin_done[u] != static_cast<u8>(0u)) { continue; }
    st->tseitin_done[u] = static_cast<u8>(1u);
    NodeRec const & nd = st->dag->nodes[u];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    if (op == OP_NOT && ar == AR_INLINE1) {
      if (st->tseitin_done[nd.a0] == static_cast<u8>(0u) && sp < st->cap_vars) {
        st->scratch_tids[sp] = nd.a0;
        sp = sp + 1u;
      }
    } else if ((op == OP_AND || op == OP_OR || op == OP_IMPLIES || op == OP_XOR) &&
               ar == AR_INLINE2) {
      if (st->tseitin_done[nd.a0] == static_cast<u8>(0u) && sp < st->cap_vars) {
        st->scratch_tids[sp] = nd.a0;
        sp = sp + 1u;
      }
      if (st->tseitin_done[nd.a1] == static_cast<u8>(0u) && sp < st->cap_vars) {
        st->scratch_tids[sp] = nd.a1;
        sp = sp + 1u;
      }
    } else if (((op == OP_AND || op == OP_OR || op == OP_XOR) && ar == AR_POOLED) ||
               (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u &&
                nd.sort_id == st->dag->bool_sort)) {
      for (u32 j = 0u; j < nd.a1 && sp < st->cap_vars; j = j + 1u) {
        u32 c = st->dag->pool[nd.a0 + j];
        if (st->tseitin_done[c] == static_cast<u8>(0u)) {
          st->scratch_tids[sp] = c;
          sp = sp + 1u;
        }
      }
    }
  }

  for (u32 sub = 0u; sub <= root_tid; sub = sub + 1u) {
    if (st->tseitin_done[sub] != static_cast<u8>(1u)) { continue; }
    NodeRec const & nd = st->dag->nodes[sub];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    if (op == OP_NOT && ar == AR_INLINE1) {
      st->tseitin_lits[sub] = -st->tseitin_lits[nd.a0];
    } else if (op == OP_AND && ar == AR_INLINE2) {
      i32 la = st->tseitin_lits[nd.a0];
      i32 lb = st->tseitin_lits[nd.a1];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || la == 0 || lb == 0) { return 0; }
      st->scratch_lits[0u] = -g; st->scratch_lits[1u] = la;
      cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
      st->scratch_lits[0u] = -g; st->scratch_lits[1u] = lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
      st->scratch_lits[0u] = g; st->scratch_lits[1u] = -la; st->scratch_lits[2u] = -lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->tseitin_lits[sub] = g;
    } else if (op == OP_AND && ar == AR_POOLED) {
      if (nd.a1 == 0u) {
        i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
        if (g == 0) { return 0; }
        cdclt_queue_ext_unit(st, g);
        st->tseitin_lits[sub] = g;
      } else if (nd.a1 == 1u) {
        st->tseitin_lits[sub] = st->tseitin_lits[st->dag->pool[nd.a0]];
      } else {
        if (nd.a1 + 1u > st->cap_vars) { return 0; }
        i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
        if (g == 0) { return 0; }
        for (u32 j = 0u; j < nd.a1; j = j + 1u) {
          i32 lj = st->tseitin_lits[st->dag->pool[nd.a0 + j]];
          if (lj == 0) { return 0; }
          st->scratch_lits[0u] = -g; st->scratch_lits[1u] = lj;
          cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
        }
        st->scratch_lits[0u] = g;
        u32 clen = 1u;
        for (u32 j = 0u; j < nd.a1 && clen < st->cap_vars; j = j + 1u) {
          st->scratch_lits[clen] = -st->tseitin_lits[st->dag->pool[nd.a0 + j]];
          clen = clen + 1u;
        }
        cdclt_queue_ext_clause(st, st->scratch_lits, clen);
        st->tseitin_lits[sub] = g;
      }
    } else if ((op == OP_OR || op == OP_IMPLIES) && ar == AR_INLINE2) {
      i32 la = (op == OP_IMPLIES) ? -st->tseitin_lits[nd.a0] : st->tseitin_lits[nd.a0];
      i32 lb = st->tseitin_lits[nd.a1];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || la == 0 || lb == 0) { return 0; }
      st->scratch_lits[0u] = -g; st->scratch_lits[1u] = la; st->scratch_lits[2u] = lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = g; st->scratch_lits[1u] = -la;
      cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
      st->scratch_lits[0u] = g; st->scratch_lits[1u] = -lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
      st->tseitin_lits[sub] = g;
    } else if (op == OP_OR && ar == AR_POOLED) {
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0) { return 0; }
      st->scratch_lits[0u] = -g;
      u32 clen = 1u;
      for (u32 j = 0u; j < nd.a1 && clen < st->cap_vars; j = j + 1u) {
        st->scratch_lits[clen] = st->tseitin_lits[st->dag->pool[nd.a0 + j]];
        clen = clen + 1u;
      }
      cdclt_queue_ext_clause(st, st->scratch_lits, clen);
      for (u32 j = 0u; j < nd.a1; j = j + 1u) {
        i32 lj = st->tseitin_lits[st->dag->pool[nd.a0 + j]];
        st->scratch_lits[0u] = g; st->scratch_lits[1u] = -lj;
        cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
      }
      st->tseitin_lits[sub] = g;
    } else if (op == OP_XOR && ar == AR_INLINE2) {
      i32 la = st->tseitin_lits[nd.a0];
      i32 lb = st->tseitin_lits[nd.a1];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || la == 0 || lb == 0) { return 0; }
      st->scratch_lits[0u] = -g; st->scratch_lits[1u] = la;  st->scratch_lits[2u] = lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = -g; st->scratch_lits[1u] = -la; st->scratch_lits[2u] = -lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = g;  st->scratch_lits[1u] = -la; st->scratch_lits[2u] = lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = g;  st->scratch_lits[1u] = la;  st->scratch_lits[2u] = -lb;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->tseitin_lits[sub] = g;
    } else if (op == OP_XOR && ar == AR_POOLED) {
      if (nd.a1 == 0u) {
        i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
        if (g == 0) { return 0; }
        cdclt_queue_ext_unit(st, -g);
        st->tseitin_lits[sub] = g;
      } else if (nd.a1 == 1u) {
        st->tseitin_lits[sub] = st->tseitin_lits[st->dag->pool[nd.a0]];
      } else {
        i32 acc = st->tseitin_lits[st->dag->pool[nd.a0]];
        for (u32 j = 1u; j < nd.a1; j = j + 1u) {
          i32 lj = st->tseitin_lits[st->dag->pool[nd.a0 + j]];
          u32 gtid = (j + 1u == nd.a1) ? sub : CPC_NONE_ID;
          i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, gtid);
          if (g == 0 || acc == 0 || lj == 0) { return 0; }
          st->scratch_lits[0u] = -g; st->scratch_lits[1u] = acc;  st->scratch_lits[2u] = lj;
          cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
          st->scratch_lits[0u] = -g; st->scratch_lits[1u] = -acc; st->scratch_lits[2u] = -lj;
          cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
          st->scratch_lits[0u] = g;  st->scratch_lits[1u] = -acc; st->scratch_lits[2u] = lj;
          cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
          st->scratch_lits[0u] = g;  st->scratch_lits[1u] = acc;  st->scratch_lits[2u] = -lj;
          cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
          acc = g;
        }
        st->tseitin_lits[sub] = acc;
      }
    } else if (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u &&
               nd.sort_id == st->dag->bool_sort) {
      i32 lc = st->tseitin_lits[st->dag->pool[nd.a0]];
      i32 lt = st->tseitin_lits[st->dag->pool[nd.a0 + 1u]];
      i32 le = st->tseitin_lits[st->dag->pool[nd.a0 + 2u]];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || lc == 0 || lt == 0 || le == 0) { return 0; }
      st->scratch_lits[0u] = -lc; st->scratch_lits[1u] = -g; st->scratch_lits[2u] = lt;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = -lc; st->scratch_lits[1u] = g;  st->scratch_lits[2u] = -lt;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = lc;  st->scratch_lits[1u] = -g; st->scratch_lits[2u] = le;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = lc;  st->scratch_lits[1u] = g;  st->scratch_lits[2u] = -le;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = -g;  st->scratch_lits[1u] = lt; st->scratch_lits[2u] = le;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->scratch_lits[0u] = g;   st->scratch_lits[1u] = -lt; st->scratch_lits[2u] = -le;
      cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
      st->tseitin_lits[sub] = g;
    } else {
      st->tseitin_lits[sub] = cdclt_intern_formula_lit(st, sub);
    }
    st->tseitin_done[sub] = static_cast<u8>(2u);
  }
  return st->tseitin_lits[root_tid];
}

bool cdclt_materialize_one_qi(CdclTState * st) {
  u32 idx = quant_pop_deferred_idx(st->dq);
  if (idx == CPC_NONE_ID) { return false; }
  DeferredQiItem const & item = st->dq->qi_queue[idx];
  u32 btid = item.body_inst_tid;
  if (btid >= st->dag->n_nodes) { return false; }

  if (item.step_op == STEP_SKOLEMIZE) {
    for (u32 j = 0u; j < item.n_args; j = j + 1u) {
      u32 sk_tid = st->dq->qi_arg_pool[item.args_off + j];
      cdclt_emit_step(st, STEP_SKOLEM_INTRO, sk_tid,
                      st->dq->qi_arg_pool + item.args_off + j, 1u);
    }
  }

  i32 blit = cdclt_tseitin_encode(st, btid);
  if (blit == 0) { return false; }
  st->scratch_lits[0u] = -item.guard_lit;
  st->scratch_lits[1u] = blit;
  u32 concl = cdclt_clause_to_dag_or(st, st->scratch_lits, 2u);
  cdclt_emit_step(st, item.step_op, concl,
                  st->dq->qi_arg_pool + item.args_off, item.n_args);
  cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
  return true;
}

void cdclt_notify_assignment(CdclTState * st, i32 lit) {
  if (lit == 0) { return; }
  u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
  if (v > st->n_vars) { return; }
  i32 lvl_code = static_cast<i32>(st->decision_level + 1u);
  st->assignments[v] = (lit > 0) ? lvl_code : -lvl_code;
  if (st->ext_read_pos < st->ext_write_pos) { return; }

  AtomInfo const & at = st->atoms[v];
  if (at.kind == ATOM_EQ) {
    if (lit > 0) {
      if (!pf_assert_equal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit)) {
        cdclt_record_uf_conflict(st);
      }
    } else {
      if (!pf_assert_disequal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit)) {
        cdclt_record_uf_conflict(st);
      }
    }
  } else if (at.kind == ATOM_DT_TESTER) {
    if (!dt_notify_tester(st->dq, st->eg, st->pf, at.lhs_eid, at.rhs_or_ctor, lit)) {
      cdclt_flush_dt_lemmas(st);
    }
  }
}

bool cdclt_notify_new_level(CdclTState * st) {
  if (st->decision_level >= st->max_levels) { return false; }
  if (!eg_push_level(st->eg)) { return false; }
  if (!pf_push_level(st->pf, st->eg)) { return false; }
  if (!dtq_push_level(st->dq)) { return false; }
  st->decision_level = st->decision_level + 1u;
  st->stat_decisions = st->stat_decisions + 1ULL;
  return true;
}

void cdclt_notify_backtrack(CdclTState * st, u32 target_lvl) {
  if (target_lvl >= st->decision_level) { return; }
  i32 keep_lim = static_cast<i32>(target_lvl + 1u);
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    i32 a = st->assignments[v];
    i32 abs_a = (a >= 0) ? a : -a;
    if (abs_a > keep_lim) {
      st->assignments[v] = 0;
    }
  }
  dtq_backtrack(st->dq, target_lvl);
  pf_backtrack(st->pf, target_lvl);
  eg_backtrack(st->eg, target_lvl);
  st->decision_level = target_lvl;
}

i32 cdclt_cb_decide(const CdclTState * st) {
  for (u32 i = 0u; i < st->dq->n_base_testers; i = i + 1u) {
    i32 lit = st->dq->base_tester_lits[i];
    u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
    if (v > 0u && v <= st->n_vars && st->assignments[v] == 0) {
      return (lit > 0) ? lit : -lit;
    }
  }
  return 0;
}

static inline bool cdclt_check_dt_splits(CdclTState * st) {
  DtQuantEngine * dq = st->dq;
  if (dq->n_dt_sorts == 0u) { return false; }
  for (u32 eid = 0u; eid < st->eg->n_terms; eid = eid + 1u) {
    if (dq->split_emitted[eid] != 0u) { continue; }
    if (dt_eid_ctor_idx(dq, st->eg, eid) != CPC_NONE_ID) {
      dq->split_emitted[eid] = 1u;
      continue;
    }
    u32 tid = st->eg->node_term[eid];
    if (tid == CPC_NONE_ID || tid >= st->dag->n_nodes) { continue; }
    u32 dt_idx = dt_find_sort_idx(dq, st->dag->nodes[tid].sort_id);
    if (dt_idx == CPC_NONE_ID) { continue; }
    u32 r = eg_find(st->eg, eid);
    bool has_active_ctor = false;
    for (u32 k = 0u; k < dq->n_tester_asns; k = k + 1u) {
      if (dq->tester_asns[k].tester_lit > 0 &&
          eg_find(st->eg, dq->tester_asns[k].term_eid) == r) {
        has_active_ctor = true;
        break;
      }
    }
    if (!has_active_ctor) {
      u32 cur = r;
      u32 guard = 0u;
      while (guard <= st->eg->n_terms) {
        guard = guard + 1u;
        if (dt_eid_ctor_idx(dq, st->eg, cur) != CPC_NONE_ID) {
          has_active_ctor = true;
          break;
        }
        cur = st->eg->class_next[cur];
        if (cur == r) { break; }
      }
    }
    if (has_active_ctor) { continue; }

    DtSortDesc const & ds = dq->dt_sorts[dt_idx];
    if (ds.n_ctors == 0u || ds.n_ctors > st->cap_vars) { continue; }
    for (u32 c = 0u; c < ds.n_ctors; c = c + 1u) {
      st->scratch_lits[c] = cdclt_mk_dt_tester_lit_eid(st, ds.first_ctor + c, eid);
    }
    dq->split_emitted[eid] = 1u;
    dq->stat_dt_splits = dq->stat_dt_splits + 1ULL;
    u32 concl = cdclt_clause_to_dag_or(st, st->scratch_lits, ds.n_ctors);
    st->scratch_tids[0u] = tid;
    cdclt_emit_step(st, STEP_DT_SPLIT, concl, st->scratch_tids, 1u);
    cdclt_queue_ext_clause(st, st->scratch_lits, ds.n_ctors);
    return true;
  }
  return false;
}

bool cdclt_cb_check_found_model(CdclTState * st) {
  if (st->ext_read_pos < st->ext_write_pos || st->trail_notified < st->trail_len) {
    return false;
  }
  if (!dt_check_eclasses(st->dq, st->eg, st->pf)) {
    cdclt_flush_dt_lemmas(st);
    return false;
  }
  if (!dt_occurs_check(st->dq, st->eg, st->pf)) {
    cdclt_flush_dt_lemmas(st);
    return false;
  }
  if (cdclt_check_dt_splits(st)) {
    return false;
  }
  if (cdclt_materialize_one_qi(st)) {
    return false;
  }
  if (quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                          st->assignments, st->n_vars, true) > 0u) {
    if (cdclt_materialize_one_qi(st)) {
      return false;
    }
  }
  return true;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_solver "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static inline i32 sat_lit_val(const CdclTState * st, i32 lit) {
  u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
  i32 a = st->assignments[v];
  if (a == 0) { return 0; }
  bool v_true = a > 0;
  bool l_pos = lit > 0;
  return (v_true == l_pos) ? 1 : -1;
}

static inline void sat_assign_lit(CdclTState * st, i32 lit, u32 reason_cid) {
  u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
  i32 lvl_code = static_cast<i32>(st->decision_level + 1u);
  st->assignments[v] = (lit > 0) ? lvl_code : -lvl_code;
  st->var_level[v] = st->decision_level;
  st->var_reason[v] = reason_cid;
  st->sat_trail[st->trail_len] = lit;
  st->trail_len = st->trail_len + 1u;
  st->stat_propagations = st->stat_propagations + 1ULL;
}

static inline void sat_full_backtrack(CdclTState * st, u32 target_lvl) {
  if (target_lvl >= st->decision_level) { return; }
  u32 lim = st->sat_level_lim[target_lvl];
  while (st->trail_len > lim) {
    st->trail_len = st->trail_len - 1u;
    i32 lit = st->sat_trail[st->trail_len];
    u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
    st->assignments[v] = 0;
    st->var_level[v] = 0u;
    st->var_reason[v] = CPC_NONE_ID;
  }
  if (st->trail_notified > lim) {
    st->trail_notified = lim;
  }
  cdclt_notify_backtrack(st, target_lvl);
  while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
    i32 nlit = st->sat_trail[st->trail_notified];
    st->trail_notified = st->trail_notified + 1u;
    cdclt_notify_assignment(st, nlit);
  }
}

static inline u32 sat_append_cdb_clause(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) {
    st->root_unsat = 1u;
    return CPC_NONE_ID;
  }
  if (st->n_clauses >= st->cap_clauses || n_lits > st->cap_cdb_lits - st->n_cdb_lits) {
    return CPC_NONE_ID;
  }
  u32 cid = st->n_clauses;
  u32 off = st->n_cdb_lits;
  u32 w = 0u;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    i32 l = lits[i];
    if (l == 0) { continue; }
    bool dup = false;
    for (u32 j = 0u; j < w; j = j + 1u) {
      if (st->cdb_lits[off + j] == -l) {
        return CPC_NONE_ID;
      }
      if (st->cdb_lits[off + j] == l) { dup = true; break; }
    }
    if (!dup) {
      st->cdb_lits[off + w] = l;
      w = w + 1u;
    }
  }
  if (w == 0u) {
    st->root_unsat = 1u;
    return CPC_NONE_ID;
  }
  st->n_cdb_lits = off + w;
  st->cdb_offs[cid] = off;
  st->cdb_lens[cid] = w;
  st->n_clauses = cid + 1u;
  return cid;
}

static inline bool sat_analyze_conflict(CdclTState * st, u32 conflict_cid) {
  if (st->decision_level == 0u) { return false; }
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    st->seen_var[v] = static_cast<u8>(0u);
  }
  u32 learnt_len = 1u;
  u32 path_c = 0u;
  u32 cur_cid = conflict_cid;
  u32 t_idx = st->trail_len;
  i32 p_lit = 0;

  u32 guard = 0u;
  while (guard <= st->n_vars + 2u) {
    guard = guard + 1u;
    if (cur_cid != CPC_NONE_ID) {
      u32 off = st->cdb_offs[cur_cid];
      u32 len = st->cdb_lens[cur_cid];
      for (u32 j = 0u; j < len; j = j + 1u) {
        i32 qlit = st->cdb_lits[off + j];
        u32 qv = (qlit > 0) ? static_cast<u32>(qlit) : static_cast<u32>(-qlit);
        if (qlit == p_lit || st->seen_var[qv] != static_cast<u8>(0u)) {
          continue;
        }
        u32 qlvl = st->var_level[qv];
        if (qlvl == 0u) { continue; }
        st->seen_var[qv] = static_cast<u8>(1u);
        if (qlvl >= st->decision_level) {
          path_c = path_c + 1u;
        } else if (learnt_len <= st->cap_vars) {
          st->learnt_buf[learnt_len] = qlit;
          learnt_len = learnt_len + 1u;
        }
      }
    }
    while (t_idx > 0u) {
      t_idx = t_idx - 1u;
      i32 tl = st->sat_trail[t_idx];
      u32 tv = (tl > 0) ? static_cast<u32>(tl) : static_cast<u32>(-tl);
      if (st->seen_var[tv] != static_cast<u8>(0u) &&
          st->var_level[tv] == st->decision_level) {
        p_lit = tl;
        cur_cid = st->var_reason[tv];
        st->seen_var[tv] = static_cast<u8>(0u);
        path_c = path_c - 1u;
        break;
      }
    }
    if (path_c == 0u) { break; }
  }

  if (p_lit == 0) { return false; }
  st->learnt_buf[0u] = -p_lit;

  u32 bt_lvl = 0u;
  for (u32 i = 1u; i < learnt_len; i = i + 1u) {
    i32 l = st->learnt_buf[i];
    u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    if (st->var_level[v] > bt_lvl) {
      bt_lvl = st->var_level[v];
    }
  }

  u32 lcid = sat_append_cdb_clause(st, st->learnt_buf, learnt_len);
  sat_full_backtrack(st, bt_lvl);
  sat_assign_lit(st, -p_lit, lcid);
  return true;
}

static inline u32 sat_import_ext_clauses(CdclTState * st) {
  u32 conflict_cid = CPC_NONE_ID;
  while (st->ext_read_pos < st->ext_write_pos) {
    u32 start = st->ext_read_pos;
    u32 len = 0u;
    while (start + len < st->ext_write_pos && st->ext_lits[start + len] != 0) {
      len = len + 1u;
    }
    st->ext_read_pos = (start + len < st->ext_write_pos) ? (start + len + 1u) : st->ext_write_pos;
    if (len == 0u) {
      st->root_unsat = 1u;
      return CPC_NONE_ID;
    }
    u32 cid = sat_append_cdb_clause(st, st->ext_lits + start, len);
    if (st->root_unsat != 0u) { return CPC_NONE_ID; }
    if (cid == CPC_NONE_ID) { continue; }

    u32 off = st->cdb_offs[cid];
    u32 clen = st->cdb_lens[cid];
    bool is_sat = false;
    u32 n_unassigned = 0u;
    i32 unit_lit = 0;
    u32 max_false_lvl = 0u;
    u32 second_false_lvl = 0u;
    u32 cnt_at_max = 0u;

    for (u32 j = 0u; j < clen; j = j + 1u) {
      i32 l = st->cdb_lits[off + j];
      i32 val = sat_lit_val(st, l);
      if (val > 0) { is_sat = true; break; }
      if (val == 0) {
        n_unassigned = n_unassigned + 1u;
        unit_lit = l;
      } else {
        u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
        u32 lv = st->var_level[v];
        if (lv > max_false_lvl) {
          second_false_lvl = max_false_lvl;
          max_false_lvl = lv;
          cnt_at_max = 1u;
        } else if (lv == max_false_lvl) {
          cnt_at_max = cnt_at_max + 1u;
        } else if (lv > second_false_lvl) {
          second_false_lvl = lv;
        }
      }
    }
    if (is_sat) { continue; }
    if (n_unassigned == 0u) {
      if (max_false_lvl == 0u) {
        st->root_unsat = 1u;
        return CPC_NONE_ID;
      }
      if (st->decision_level > max_false_lvl) {
        sat_full_backtrack(st, max_false_lvl);
      }
      if (cnt_at_max == 1u) {
        i32 uip_neg = 0;
        for (u32 j = 0u; j < clen; j = j + 1u) {
          i32 l = st->cdb_lits[off + j];
          u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
          if (st->var_level[v] == max_false_lvl) { uip_neg = l; break; }
        }
        sat_full_backtrack(st, second_false_lvl);
        sat_assign_lit(st, uip_neg, cid);
      } else {
        conflict_cid = cid;
        break;
      }
    } else if (n_unassigned == 1u) {
      if (st->decision_level > max_false_lvl) {
        sat_full_backtrack(st, max_false_lvl);
      }
      sat_assign_lit(st, unit_lit, cid);
    }
  }
  if (st->ext_read_pos >= st->ext_write_pos) {
    st->ext_read_pos = 0u;
    st->ext_write_pos = 0u;
  }
  return conflict_cid;
}

static inline u64 cdclt_solve_loop(CdclTState * st, u32 max_iters) {
  if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
  if (max_iters == 0u) { max_iters = 100000u; }

  u32 iter = 0u;
  while (iter < max_iters) {
    iter = iter + 1u;
    if (st->root_unsat != 0u) { return SOLVE_UNSAT; }

    if (st->ext_read_pos < st->ext_write_pos) {
      u32 ext_conf = sat_import_ext_clauses(st);
      if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
      if (ext_conf != CPC_NONE_ID) {
        if (!sat_analyze_conflict(st, ext_conf)) { return SOLVE_UNSAT; }
        continue;
      }
    }

    u32 prop_conf = CPC_NONE_ID;
    bool did_unit = true;
    while (did_unit && prop_conf == CPC_NONE_ID) {
      did_unit = false;
      for (u32 cid = 0u; cid < st->n_clauses; cid = cid + 1u) {
        u32 off = st->cdb_offs[cid];
        u32 len = st->cdb_lens[cid];
        bool is_sat = false;
        u32 n_un = 0u;
        i32 ulit = 0;
        for (u32 j = 0u; j < len; j = j + 1u) {
          i32 l = st->cdb_lits[off + j];
          i32 val = sat_lit_val(st, l);
          if (val > 0) { is_sat = true; break; }
          if (val == 0) {
            n_un = n_un + 1u;
            ulit = l;
            if (n_un > 1u) { break; }
          }
        }
        if (is_sat) { continue; }
        if (n_un == 0u) {
          prop_conf = cid;
          break;
        }
        if (n_un == 1u) {
          sat_assign_lit(st, ulit, cid);
          did_unit = true;
        }
      }
    }

    if (prop_conf != CPC_NONE_ID) {
      st->stat_conflicts = st->stat_conflicts + 1ULL;
      if (!sat_analyze_conflict(st, prop_conf)) {
        return SOLVE_UNSAT;
      }
      continue;
    }

    while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
      i32 nlit = st->sat_trail[st->trail_notified];
      st->trail_notified = st->trail_notified + 1u;
      cdclt_notify_assignment(st, nlit);
    }
    if (st->ext_read_pos < st->ext_write_pos) {
      continue;
    }

    i32 dec_lit = cdclt_cb_decide(st);
    if (dec_lit == 0) {
      for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
        if (st->assignments[v] == 0) {
          dec_lit = static_cast<i32>(v);
          break;
        }
      }
    }

    if (dec_lit != 0) {
      st->sat_level_lim[st->decision_level] = st->trail_len;
      if (!cdclt_notify_new_level(st)) { return SOLVE_UNKNOWN; }
      sat_assign_lit(st, dec_lit, CPC_NONE_ID);
      continue;
    }

    if (cdclt_cb_check_found_model(st)) {
      return SOLVE_SAT;
    }
  }
  return SOLVE_UNKNOWN;
}

extern \"C\" u64 sundance_cdclt_init(u8 * arena_ptr, u64 arena_cap,
                                     u32 cap_terms, u32 cap_vars, u32 cap_clauses) {
  u64 base = reinterpret_cast<u64>(arena_ptr);
  u64 pad = (base == 0ULL) ? 16ULL : ((8ULL - (base & 7ULL)) & 7ULL);
  u64 st_sz = sizeof(CdclTState);
  if (arena_cap < pad + st_sz + 1024ULL) { return 0ULL; }
  u8 * st_bytes = reinterpret_cast<u8 *>(base + pad);
  for (u64 i = 0ULL; i < st_sz; i = i + 1ULL) {
    st_bytes[i] = static_cast<u8>(0u);
  }
  CdclTState * st = reinterpret_cast<CdclTState *>(st_bytes);
  u64 rem_base = base + pad + st_sz;
  u64 rem_cap = arena_cap - pad - st_sz;
  if (!cdclt_init_state(st, reinterpret_cast<u8 *>(rem_base), rem_cap,
                        cap_terms, cap_vars, cap_clauses)) {
    return 0ULL;
  }
  return reinterpret_cast<u64>(st);
}

extern \"C\" u32 sundance_cdclt_add_sort(u64 st_h, u32 kind, u32 a, u32 b) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_add_sort(st->dag, kind, a, b);
}

extern \"C\" u32 sundance_cdclt_add_sym(u64 st_h, u32 kind, u32 arity,
                                        u32 ret_sort, const u32 * arg_sorts) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_add_sym(st->dag, kind, arity, ret_sort, arg_sorts);
}

extern \"C\" u32 sundance_cdclt_mk_app(u64 st_h, u32 sym_id, const u32 * arg_tids,
                                       u32 arity, u32 sort_id) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 tid = dag_mk_sym_app(st->dag, sym_id, arg_tids, arity, sort_id);
  if (tid != CPC_NONE_ID) {
    eg_import_dag_term(st->eg, st->dag, tid);
    pf_sync_from_egraph(st->pf, st->eg);
  }
  return tid;
}

extern \"C\" u32 sundance_cdclt_mk_eq_term(u64 st_h, u32 lhs_tid, u32 rhs_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 a = (lhs_tid <= rhs_tid) ? lhs_tid : rhs_tid;
  u32 b = (lhs_tid <= rhs_tid) ? rhs_tid : lhs_tid;
  return dag_mk_node(st->dag, OP_EQ, AR_INLINE2, a, b, st->dag->bool_sort);
}

extern \"C\" u32 sundance_cdclt_mk_not_term(u64 st_h, u32 inner_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_mk_node(st->dag, OP_NOT, AR_INLINE1, inner_tid, 0u, st->dag->bool_sort);
}

extern \"C\" u32 sundance_cdclt_mk_or2_term(u64 st_h, u32 a_tid, u32 b_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_mk_node(st->dag, OP_OR, AR_INLINE2, a_tid, b_tid, st->dag->bool_sort);
}

extern \"C\" i32 sundance_cdclt_intern_lit(u64 st_h, u32 formula_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return cdclt_intern_formula_lit(st, formula_tid);
}

extern \"C\" i32 sundance_cdclt_tseitin_lit(u64 st_h, u32 formula_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return cdclt_tseitin_encode(st, formula_tid);
}

extern \"C\" u32 sundance_cdclt_mk_and2_term(u64 st_h, u32 a_tid, u32 b_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_mk_node(st->dag, OP_AND, AR_INLINE2, a_tid, b_tid, st->dag->bool_sort);
}

extern \"C\" i32 sundance_cdclt_new_bool_var(u64 st_h) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, CPC_NONE_ID);
}

extern \"C\" u32 sundance_cdclt_add_clause(u64 st_h, const i32 * lits, u32 n_lits) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return sat_append_cdb_clause(st, lits, n_lits);
}

extern \"C\" u32 sundance_cdclt_register_dt_sort(u64 st_h, u32 sort_id, u32 is_rec) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dt_register_sort(st->dq, sort_id, is_rec != 0u);
}

extern \"C\" u32 sundance_cdclt_register_dt_ctor(u64 st_h, u32 dt_idx_and_ar, u32 ctor_sym,
                                                 const u32 * sel_syms, const u32 * sel_sorts) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 dt_idx = dt_idx_and_ar & 0xFFFFu;
  u32 arity = dt_idx_and_ar >> 16u;
  return dt_register_ctor(st->dq, st->dag, dt_idx, ctor_sym, sel_syms, sel_sorts, arity);
}

extern \"C\" i32 sundance_cdclt_mk_dt_tester_lit(u64 st_h, u32 ctor_idx, u32 term_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 eid = eg_import_dag_term(st->eg, st->dag, term_tid);
  pf_sync_from_egraph(st->pf, st->eg);
  if (eid == CPC_NONE_ID) { return 0; }
  return cdclt_mk_dt_tester_lit_eid(st, ctor_idx, eid);
}

extern \"C\" u32 sundance_cdclt_register_quant(u64 st_h, i32 quant_lit, u32 flags_nvars,
                                               const u32 * var_syms, const u32 * var_sorts,
                                               u32 body_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 is_ex = flags_nvars & 0xFFu;
  u32 n_vars = flags_nvars >> 8u;
  return quant_register_explicit(st->dq, st->dag, st->eg, st->em,
                                 quant_lit, is_ex, var_syms, var_sorts, n_vars, body_tid);
}

extern \"C\" void sundance_cdclt_notify_assignment(u64 st_h, i32 lit) {
  cdclt_notify_assignment(reinterpret_cast<CdclTState *>(st_h), lit);
}

extern \"C\" u32 sundance_cdclt_new_level(u64 st_h) {
  return cdclt_notify_new_level(reinterpret_cast<CdclTState *>(st_h)) ? 1u : 0u;
}

extern \"C\" void sundance_cdclt_backtrack(u64 st_h, u32 target_lvl) {
  cdclt_notify_backtrack(reinterpret_cast<CdclTState *>(st_h), target_lvl);
}

extern \"C\" i32 sundance_cdclt_cb_decide(u64 st_h) {
  return cdclt_cb_decide(reinterpret_cast<const CdclTState *>(st_h));
}

extern \"C\" u32 sundance_cdclt_cb_check_model(u64 st_h) {
  return cdclt_cb_check_found_model(reinterpret_cast<CdclTState *>(st_h)) ? 1u : 0u;
}

extern \"C\" u32 sundance_cdclt_has_ext_clause(u64 st_h) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return (st->ext_read_pos < st->ext_write_pos) ? 1u : 0u;
}

extern \"C\" i32 sundance_cdclt_pop_ext_lit(u64 st_h) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  if (st->ext_read_pos >= st->ext_write_pos) { return 0; }
  i32 l = st->ext_lits[st->ext_read_pos];
  st->ext_read_pos = st->ext_read_pos + 1u;
  if (st->ext_read_pos >= st->ext_write_pos) {
    st->ext_read_pos = 0u;
    st->ext_write_pos = 0u;
  }
  return l;
}

extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  if (st == nullptr) { return SOLVE_UNKNOWN; }
  return cdclt_solve_loop(st, max_iters);
}

extern \"C\" u32 sundance_cdclt_num_steps(u64 st_h) {
  return reinterpret_cast<const CdclTState *>(st_h)->n_steps;
}

extern \"C\" u32 sundance_cdclt_num_cc01(u64 st_h) {
  return reinterpret_cast<const CdclTState *>(st_h)->n_cc01_blobs;
}

extern \"C\" u64 sundance_cdclt_cc01_ptr(u64 st_h, u32 idx) {
  const CdclTState * st = reinterpret_cast<const CdclTState *>(st_h);
  if (idx >= st->n_cc01_blobs) { return 0ULL; }
  return reinterpret_cast<u64>(st->aux_bytes + st->cc01_offs[idx]);
}

extern \"C\" u32 sundance_cdclt_cc01_len(u64 st_h, u32 idx) {
  const CdclTState * st = reinterpret_cast<const CdclTState *>(st_h);
  if (idx >= st->n_cc01_blobs) { return 0u; }
  return st->cc01_lens[idx];
}

extern \"C\" u32 sundance_cdclt_write_cpcp_cert(u64 st_h, u8 * out_buf, u32 out_cap) {
  const CdclTState * st = reinterpret_cast<const CdclTState *>(st_h);
  u32 step_bytes = st->n_step_words * 4u;
  u32 step_aligned = (step_bytes + 7u) & (~7u);
  u32 aux_aligned = (st->n_aux_bytes + 7u) & (~7u);
  u32 total = 64u + step_aligned + aux_aligned;
  if (out_buf == nullptr || total > out_cap) { return 0u; }
  for (u32 i = 0u; i < total; i = i + 1u) {
    out_buf[i] = static_cast<u8>(0u);
  }
  u32 * hdr = reinterpret_cast<u32 *>(out_buf);
  hdr[0u] = CPC_CERT_MAGIC;
  hdr[1u] = CPC_WIRE_VERSION;
  hdr[7u] = st->n_steps;
  hdr[8u] = st->n_step_words;
  hdr[9u] = st->max_levels;
  hdr[10u] = 4096u;
  hdr[11u] = st->n_aux_bytes;

  u32 * dst_steps = reinterpret_cast<u32 *>(out_buf + 64u);
  for (u32 i = 0u; i < st->n_step_words; i = i + 1u) {
    dst_steps[i] = st->step_words[i];
  }
  u8 * dst_aux = out_buf + 64u + step_aligned;
  for (u32 i = 0u; i < st->n_aux_bytes; i = i + 1u) {
    dst_aux[i] = st->aux_bytes[i];
  }
  return total;
}

} // namespace sundance
"

/-- Functions elaborated in `Sundance.Src.CdclT`. -/
def cdclt_fns : List Fn :=
  cdclt_prop_fns ++ cdclt_solver_fns

theorem cdclt_fns_wf : ∀ f ∈ cdclt_fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact cdclt_prop_fns_wf f h
  · exact cdclt_solver_fns_wf f h

/-- Complete topological function list across all 5 `P1-3` `C0++` modules. -/
def cdclTFullFns : List Fn :=
  egraph_fns ++ proof_forest_fns ++ ematch_fns ++ dt_quant_fns ++ cdclt_fns

/-- Closed acyclic `LeanQbe.T.Module` linking all 5 `P1-3` `C0++` modules (`0` externs). -/
def cdclTFullModule : LeanQbe.T.Module :=
  { fns := cdclTFullFns, externs := [], exits := [] }

theorem cdclTFull_fns_wf : ∀ f ∈ cdclTFullFns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h1234 | h5
  · rcases List.mem_append.mp h1234 with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact egraph_fns_wf f h1
        · exact proof_forest_fns_wf f h2
      · exact ematch_fns_wf f h3
    · exact dt_quant_fns_wf f h4
  · exact cdclt_fns_wf f h5

end

end LeanQbe.T.Examples.Sundance.Src
