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
static constexpr u32 ATOM_DISEQ     = 4u;
static constexpr u32 OP_XOR         = 0x000Bu;
static constexpr u32 UFMD_MAGIC_U32 = 0x444D4655u;
static constexpr u32 DTMD_MAGIC_U32 = 0x444D5444u;
static constexpr u32 SCPR_MAGIC_U32 = 0x52504353u;

struct AtomInfo { u32 kind; u32 lhs_eid; u32 rhs_or_ctor; u32 term_id; };
_Static_assert(sizeof(AtomInfo) == 16, \"AtomInfo must be 16B\");

struct CdclTState {
  ArenaBump arena;
  DagView * dag; Egraph * eg; ProofForest * pf; EmatchEngine * em; DtQuantEngine * dq;
  AtomInfo * atoms; u32 * term_to_var; i32 * assignments; u8 * tseitin_done; i32 * tseitin_lits;
  i32 * ext_lits; u32 ext_read_pos, ext_write_pos, cap_ext_lits;
  u32 * step_words; u8 * aux_bytes; u32 * cc01_offs, * cc01_lens;
  i32 * scratch_lits; u32 * scratch_tids;
  i32 * cdb_lits; u32 * cdb_offs, * cdb_lens; i32 * sat_trail; u32 * sat_level_lim;
  u32 * var_level, * var_reason; u8 * seen_var; i32 * learnt_buf;
  u32 n_vars, cap_vars, decision_level, max_levels;
  u32 n_steps, n_step_words, cap_step_words, n_aux_bytes, cap_aux_bytes;
  u32 n_cc01_blobs, cap_cc01_blobs, n_clauses, cap_clauses, n_cdb_lits, cap_cdb_lits;
  u32 trail_len, trail_notified, root_unsat;
  u64 stat_conflicts, stat_decisions, stat_propagations;
  u32 cpcp_mode, cpcp_failed, saw_top_false, orig_n_syms, orig_n_nodes;
  u32 n_prob_lits, n_prob_asserts, n_prob_dt, n_base_cl, cap_base_cl, n_base_lits, cap_base_lits;
  const u8 * annot_ptr; u64 annot_len;
  u64 * prob_lits; u32 * prob_asserts, * prob_dt, * not_alias_var, * var_fact_step;
  i32 * base_lits; u32 * base_offs, * base_lens;
  u32 u32_scr[16]; i32 i32_scr[16];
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

bool cdclt_cpcp_add_base_cl(CdclTState * st, const i32 * lits, u32 nl);
u32  cdclt_cpcp_mk_pooled_or(DagView * d, const u32 * lits, u32 n_lits);
i32  cdclt_cpcp_tseitin_encode(CdclTState * st, u32 root_tid);
void cdclt_cpcp_record_uf(CdclTState * st);
void cdclt_cpcp_flush_dt(CdclTState * st);
bool cdclt_cpcp_materialize_qi(CdclTState * st);
u32  cdclt_cpcp_dt_split_or(CdclTState * st, u32 n_ctors);
bool cdclt_cpcp_check_ext(CdclTState * st);
void cdclt_cpcp_attach_annots(CdclTState * st, u32 quant_tid, u32 qidx);
bool cdclt_load_prob_bytes(CdclTState * st, const u8 * prob_ptr, u64 prob_len,
                           const u8 * annot_ptr, u64 annot_len);
u64  cd_emit_unsat_cpcp(CdclTState * st, u8 * out_cert, u64 out_cap);

static inline void cdclt_queue_ext_unit(CdclTState * st, i32 lit) {
  if (lit == 0) { st->root_unsat = 1u; return; }
  if (2u > st->cap_ext_lits - st->ext_write_pos) { return; }
  u32 w = st->ext_write_pos;
  st->ext_lits[w] = lit; st->ext_lits[w + 1u] = 0; st->ext_write_pos = w + 2u;
}

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_base "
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

  st->n_vars = 0u; st->cap_vars = cap_vars; st->decision_level = 0u; st->max_levels = max_lvls;
  st->ext_read_pos = 0u; st->ext_write_pos = 0u; st->cap_ext_lits = cap_ext;
  st->n_steps = 0u; st->n_step_words = 0u; st->cap_step_words = cap_steps_w;
  st->n_aux_bytes = 0u; st->cap_aux_bytes = cap_aux;
  st->n_cc01_blobs = 0u; st->cap_cc01_blobs = cap_cc_blobs;
  st->n_clauses = 0u; st->cap_clauses = cap_clauses;
  st->n_cdb_lits = 0u; st->cap_cdb_lits = cap_cdb_l;
  st->trail_len = 0u; st->trail_notified = 0u; st->root_unsat = 0u;
  st->stat_conflicts = 0ULL; st->stat_decisions = 0ULL; st->stat_propagations = 0ULL;
  return true;
}

i32 cdclt_new_var(CdclTState * st, u32 kind, u32 lhs_eid, u32 rhs_or_ctor, u32 term_id) {
  if (term_id != CPC_NONE_ID && term_id < st->eg->cap_dag_terms) {
    u32 ex = st->term_to_var[term_id]; if (ex != 0u) { return static_cast<i32>(ex); }
  }
  if (st->n_vars >= st->cap_vars) { return 0; }
  u32 v = st->n_vars + 1u; st->n_vars = v;
  st->atoms[v].kind = kind; st->atoms[v].lhs_eid = lhs_eid;
  st->atoms[v].rhs_or_ctor = rhs_or_ctor; st->atoms[v].term_id = term_id;
  st->assignments[v] = 0; st->var_level[v] = 0u; st->var_reason[v] = CPC_NONE_ID;
  if (term_id != CPC_NONE_ID && term_id < st->eg->cap_dag_terms) { st->term_to_var[term_id] = v; }
  return static_cast<i32>(v);
}

i32 cdclt_mk_eq_lit_eids(CdclTState * st, u32 u_eid, u32 v_eid) {
  if (u_eid >= st->eg->n_terms || v_eid >= st->eg->n_terms) { return 0; }
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    if (st->atoms[v].kind == ATOM_EQ &&
        ((st->atoms[v].lhs_eid == u_eid && st->atoms[v].rhs_or_ctor == v_eid) ||
         (st->atoms[v].lhs_eid == v_eid && st->atoms[v].rhs_or_ctor == u_eid))) {
      return static_cast<i32>(v);
    }
  }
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
  return cdclt_new_var(st, ATOM_EQ, u_eid, v_eid, eq_tid);
}

i32 cdclt_mk_dt_tester_lit_eid(CdclTState * st, u32 ctor_idx, u32 term_eid) {
  if (ctor_idx >= st->dq->n_dt_ctors || term_eid >= st->eg->n_terms) { return 0; }
  u32 t_sym = st->dq->dt_ctors[ctor_idx].tester_sym;
  u32 t_tid = st->eg->node_term[term_eid];
  u32 app_tid = CPC_NONE_ID;
  if (t_tid != CPC_NONE_ID) {
    if (st->cpcp_mode != 0u) {
      app_tid = dag_mk_node(st->dag, OP_DT_TESTER, AR_INLINE1, t_tid,
                            st->dq->dt_ctors[ctor_idx].ctor_sym, st->dag->bool_sort);
    } else {
      st->scratch_tids[0u] = t_tid;
      app_tid = dag_mk_sym_app(st->dag, t_sym, st->scratch_tids, 1u, st->dag->bool_sort);
    }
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

void cdclt_cpcp_attach_annots(CdclTState * st, u32 quant_tid, u32 qidx) {
  if (st->annot_ptr == nullptr || st->annot_len < 16ULL || qidx >= st->dq->n_quants) { return; }
  const u8 * ap = st->annot_ptr;
  u32 n_pat = static_cast<u32>(ap[0]) | (static_cast<u32>(ap[1]) << 8u) |
              (static_cast<u32>(ap[2]) << 16u) | (static_cast<u32>(ap[3]) << 24u);
  u32 n_pp  = static_cast<u32>(ap[4]) | (static_cast<u32>(ap[5]) << 8u) |
              (static_cast<u32>(ap[6]) << 16u) | (static_cast<u32>(ap[7]) << 24u);
  u64 pp_base = 16ULL + static_cast<u64>(n_pat) * 16ULL;
  if (n_pat == 0u || pp_base + static_cast<u64>(n_pp) * 4ULL > st->annot_len) { return; }
  QuantDesc * q = &st->dq->quants[qidx];
  const u32 * vsyms = st->dq->qvar_pool + q->vars_off;
  u32 first_tr = st->em->n_triggers; u32 added_tr = 0u;
  for (u32 i = 0u; i < n_pat; i = i + 1u) {
    const u8 * er = ap + 16ULL + static_cast<u64>(i) * 16ULL;
    u32 pq = static_cast<u32>(er[0]) | (static_cast<u32>(er[1]) << 8u) |
             (static_cast<u32>(er[2]) << 16u) | (static_cast<u32>(er[3]) << 24u);
    u32 pb = static_cast<u32>(er[4]) | (static_cast<u32>(er[5]) << 8u) |
             (static_cast<u32>(er[6]) << 16u) | (static_cast<u32>(er[7]) << 24u);
    u32 np = static_cast<u32>(er[8]) | (static_cast<u32>(er[9]) << 8u) |
             (static_cast<u32>(er[10]) << 16u) | (static_cast<u32>(er[11]) << 24u);
    u32 po = static_cast<u32>(er[12]) | (static_cast<u32>(er[13]) << 8u) |
             (static_cast<u32>(er[14]) << 16u) | (static_cast<u32>(er[15]) << 24u);
    if ((pq != quant_tid && !(pq == CPC_NONE_ID && pb == q->body_tid)) ||
        np == 0u || np > 8u || po + np > n_pp) { continue; }
    bool ok = true;
    for (u32 j = 0u; j < np; j = j + 1u) {
      const u8 * pr = ap + pp_base + static_cast<u64>(po + j) * 4ULL;
      u32 ptid = static_cast<u32>(pr[0]) | (static_cast<u32>(pr[1]) << 8u) |
                 (static_cast<u32>(pr[2]) << 16u) | (static_cast<u32>(pr[3]) << 24u);
      u32 pid = ematch_compile_dag_pat(st->em, st->dag, st->eg, ptid, vsyms, q->n_vars);
      if (pid == CPC_NONE_ID) { ok = false; break; }
      st->u32_scr[j] = pid;
    }
    if (ok && ematch_add_trigger(st->em, qidx, q->n_vars, st->u32_scr, np) != CPC_NONE_ID) {
      added_tr = added_tr + 1u;
    }
  }
  if (added_tr > 0u) { q->trig_first = first_tr; q->trig_cnt = added_tr; }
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
  if (op == OP_DT_TESTER && ar == AR_INLINE1) {
    for (u32 c = 0u; c < st->dq->n_dt_ctors; c = c + 1u) {
      if (st->dq->dt_ctors[c].ctor_sym == nd.a1) {
        u32 teid = eg_import_dag_term(st->eg, st->dag, nd.a0);
        pf_sync_from_egraph(st->pf, st->eg);
        if (teid == CPC_NONE_ID) { return 0; }
        return sign * cdclt_mk_dt_tester_lit_eid(st, c, teid);
      }
    }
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
    if (st->cpcp_mode != 0u) {
      if (op == OP_SYM_APP) {
        eg_import_dag_term(st->eg, st->dag, cur);
        pf_sync_from_egraph(st->pf, st->eg);
      }
      return sign * cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, cur);
    }
    u32 peid = eg_import_dag_term(st->eg, st->dag, cur);
    u32 teid = eg_import_dag_term(st->eg, st->dag, st->dag->true_term);
    pf_sync_from_egraph(st->pf, st->eg);
    if (peid != CPC_NONE_ID && teid != CPC_NONE_ID) {
      return sign * cdclt_mk_eq_lit_eids(st, peid, teid);
    }
  }
  if ((op == OP_FORALL || op == OP_EXISTS) && ar == AR_POOLED && st->cpcp_mode != 0u) {
    i32 qv = cdclt_new_var(st, ATOM_QUANT, CPC_NONE_ID, 0u, cur);
    if (qv > 0) {
      u32 qidx = quant_register(st->dq, st->dag, st->eg, st->em, cur, qv);
      if (qidx != CPC_NONE_ID) { cdclt_cpcp_attach_annots(st, cur, qidx); }
    }
    return sign * qv;
  }
  return sign * cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, cur);
}

void cdclt_emit_step(CdclTState * st, u32 opc, u32 concl_tid,
                     const u32 * args, u32 n_args) {
  u32 need = 4u + n_args;
  if (need > st->cap_step_words - st->n_step_words) { return; }
  u32 off = st->n_step_words;
  st->step_words[off] = opc & 0xFFFFu; st->step_words[off + 1u] = concl_tid;
  st->step_words[off + 2u] = 0u;       st->step_words[off + 3u] = n_args;
  for (u32 i = 0u; i < n_args; i = i + 1u) { st->step_words[off + 4u + i] = args[i]; }
  st->n_step_words = off + need; st->n_steps = st->n_steps + 1u;
}

u32 cdclt_emit_cc01_blob(CdclTState * st, bool mode_diseq, u32 lhs_eid, u32 rhs_eid) {
  u32 aligned_off = (st->n_aux_bytes + 7u) & (~7u);
  if (aligned_off >= st->cap_aux_bytes || st->n_cc01_blobs >= st->cap_cc01_blobs) {
    return CPC_NONE_ID;
  }
  for (u32 b = st->n_aux_bytes; b < aligned_off; b = b + 1u) { st->aux_bytes[b] = 0u; }
  u32 rem_words = (st->cap_aux_bytes - aligned_off) >> 2u;
  u32 * dst_w = reinterpret_cast<u32 *>(st->aux_bytes + aligned_off);
  u32 n_words = pf_emit_cc01(st->pf, st->eg, mode_diseq, lhs_eid, rhs_eid, dst_w, rem_words);
  if (n_words == 0u) { return CPC_NONE_ID; }
  u32 byte_len = n_words * 4u; st->n_aux_bytes = aligned_off + byte_len;
  u32 bidx = st->n_cc01_blobs;
  st->cc01_offs[bidx] = aligned_off; st->cc01_lens[bidx] = byte_len;
  st->n_cc01_blobs = bidx + 1u;
  return bidx;
}

void cdclt_queue_ext_clause(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) { st->root_unsat = 1u; }
  if (n_lits + 1u > st->cap_ext_lits - st->ext_write_pos) { return; }
  u32 w = st->ext_write_pos;
  for (u32 i = 0u; i < n_lits; i = i + 1u) { st->ext_lits[w + i] = lits[i]; }
  st->ext_lits[w + n_lits] = 0; st->ext_write_pos = w + n_lits + 1u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_cpcp_core "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

bool cdclt_cpcp_add_base_cl(CdclTState * st, const i32 * lits, u32 nl) {
  if (st->n_base_cl >= st->cap_base_cl || nl > st->cap_base_lits - st->n_base_lits) {
    st->cpcp_failed = 1u; return false;
  }
  u32 off = st->n_base_lits;
  for (u32 i = 0u; i < nl; i = i + 1u) { st->base_lits[off + i] = lits[i]; }
  st->n_base_lits = off + nl;
  st->base_offs[st->n_base_cl] = off; st->base_lens[st->n_base_cl] = nl;
  st->n_base_cl = st->n_base_cl + 1u;
  return true;
}

u32 cdclt_cpcp_mk_pooled_or(DagView * d, const u32 * lits, u32 n_lits) {
  if (n_lits == 0u || n_lits > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
  u32 saved = d->n_pool;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    if (lits[i] >= d->n_nodes) { return CPC_NONE_ID; }
    d->pool[saved + i] = lits[i];
  }
  d->n_pool = saved + n_lits;
  u32 nid = dag_mk_node(d, OP_OR, AR_POOLED, saved, n_lits, d->bool_sort);
  if (nid == CPC_NONE_ID || nid + 1u != d->n_nodes) { d->n_pool = saved; }
  return nid;
}

static bool cdclt_cpcp_emit_cl(CdclTState * st, u32 opc, u32 concl, const i32 * lits, u32 nl) {
  if (concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  cdclt_emit_step(st, opc, concl, nullptr, 0u);
  cdclt_cpcp_add_base_cl(st, lits, nl);
  cdclt_queue_ext_clause(st, lits, nl);
  return true;
}
static bool cdclt_cpcp_cl2(CdclTState * st, u32 opc, u32 concl, i32 a, i32 b) {
  st->i32_scr[0] = a; st->i32_scr[1] = b;
  return cdclt_cpcp_emit_cl(st, opc, concl, st->i32_scr, 2u);
}
static bool cdclt_cpcp_cl3(CdclTState * st, u32 opc, u32 concl, i32 a, i32 b, i32 c) {
  st->i32_scr[0] = a; st->i32_scr[1] = b; st->i32_scr[2] = c;
  return cdclt_cpcp_emit_cl(st, opc, concl, st->i32_scr, 3u);
}
static u32 cdclt_mk_not(DagView * d, u32 t) {
  return dag_mk_node(d, OP_NOT, AR_INLINE1, t, 0u, d->bool_sort);
}
static u32 cdclt_mk_or2(DagView * d, u32 a, u32 b) {
  return dag_mk_node(d, OP_OR, AR_INLINE2, a, b, d->bool_sort);
}
static u32 cdclt_mk_or3(CdclTState * st, u32 a, u32 b, u32 c) {
  st->u32_scr[12] = a; st->u32_scr[13] = b; st->u32_scr[14] = c;
  return cdclt_cpcp_mk_pooled_or(st->dag, &st->u32_scr[12], 3u);
}

static i32 cdclt_cpcp_pos_lit(CdclTState * st, u32 tid) {
  i32 l = st->tseitin_lits[tid];
  if (l >= 0) { return l; }
  if (tid < st->eg->cap_dag_terms && st->not_alias_var[tid] != 0u) {
    return static_cast<i32>(st->not_alias_var[tid]);
  }
  DagView * d = st->dag;
  u32 inner = st->atoms[static_cast<u32>(-l)].term_id;
  u32 f1 = dag_mk_node(d, OP_IMPLIES, AR_INLINE2, inner, inner, d->bool_sort);
  u32 f2 = dag_mk_node(d, OP_IMPLIES, AR_INLINE2, tid, tid, d->bool_sort);
  u32 nf1 = cdclt_mk_not(d, f1); u32 nf2 = cdclt_mk_not(d, f2); u32 nnt = cdclt_mk_not(d, tid);
  if (st->n_vars + 3u > st->cap_vars || nf1 == CPC_NONE_ID || nf2 == CPC_NONE_ID ||
      nnt == CPC_NONE_ID) { st->cpcp_failed = 1u; return 0; }
  i32 vf1 = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, f1);
  i32 vf2 = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, f2);
  u32 vnt_u = st->n_vars + 1u; st->n_vars = vnt_u;
  st->atoms[vnt_u].kind = ATOM_BOOL; st->atoms[vnt_u].lhs_eid = CPC_NONE_ID;
  st->atoms[vnt_u].rhs_or_ctor = 0u; st->atoms[vnt_u].term_id = tid;
  st->assignments[vnt_u] = 0; st->var_level[vnt_u] = 0u; st->var_reason[vnt_u] = CPC_NONE_ID;
  if (tid < st->eg->cap_dag_terms) { st->not_alias_var[tid] = vnt_u; }
  i32 vnt = static_cast<i32>(vnt_u); i32 vin = -l;
  if (!cdclt_cpcp_cl2(st, 0x0045u, cdclt_mk_or2(d, f1, inner), vf1, vin) ||
      !cdclt_cpcp_cl2(st, 0x0046u, cdclt_mk_or2(d, f1, tid), vf1, -vin) ||
      !cdclt_cpcp_cl3(st, 0x0044u, cdclt_mk_or3(st, nf1, tid, inner), -vf1, vnt, vin) ||
      !cdclt_cpcp_cl2(st, 0x0045u, cdclt_mk_or2(d, f2, tid), vf2, vnt) ||
      !cdclt_cpcp_cl2(st, 0x0046u, cdclt_mk_or2(d, f2, nnt), vf2, -vnt) ||
      !cdclt_cpcp_cl3(st, 0x0044u, cdclt_mk_or3(st, nf2, nnt, tid), -vf2, -vnt, -vin)) {
    return 0;
  }
  return vnt;
}

static bool cdclt_cpcp_encode_gate(CdclTState * st, u32 sub) {
  DagView * d = st->dag; NodeRec const & nd = d->nodes[sub];
  u32 op = node_op(nd); u32 ar = node_ar(nd);
  if (op == OP_NOT && ar == AR_INLINE1) {
    i32 p = cdclt_cpcp_pos_lit(st, nd.a0);
    if (p == 0) { return false; }
    st->tseitin_lits[sub] = -p; return true;
  }
  if ((op == OP_AND || op == OP_OR) && (ar == AR_INLINE2 || ar == AR_POOLED)) {
    u32 nc = (ar == AR_INLINE2) ? 2u : nd.a1;
    if (nc == 1u && ar == AR_POOLED) {
      st->tseitin_lits[sub] = st->tseitin_lits[d->pool[nd.a0]]; return st->tseitin_lits[sub] != 0;
    }
    if (nc == 0u || nc + 2u > st->cap_vars) { st->cpcp_failed = 1u; return false; }
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
    u32 nf = cdclt_mk_not(d, sub); bool is_and = (op == OP_AND);
    if (v == 0 || nf == CPC_NONE_ID) { return false; }
    st->scratch_tids[0] = is_and ? sub : nf; st->scratch_lits[0] = is_and ? v : -v;
    for (u32 i = 0u; i < nc; i = i + 1u) {
      u32 ci = (ar == AR_INLINE2) ? ((i == 0u) ? nd.a0 : nd.a1) : d->pool[nd.a0 + i];
      i32 lci = st->tseitin_lits[ci]; i32 pci = (lci == 0) ? 0 : cdclt_cpcp_pos_lit(st, ci);
      u32 nci = cdclt_mk_not(d, ci);
      if (lci == 0 || pci == 0 || nci == CPC_NONE_ID) { return false; }
      if (is_and) {
        if (!cdclt_cpcp_cl2(st, 0x0040u, cdclt_mk_or2(d, nf, ci), -v, lci)) { return false; }
        st->scratch_tids[1u + i] = nci; st->scratch_lits[1u + i] = -pci;
      } else {
        if (!cdclt_cpcp_cl2(st, 0x0043u, cdclt_mk_or2(d, sub, nci), v, -pci)) { return false; }
        st->scratch_tids[1u + i] = ci; st->scratch_lits[1u + i] = lci;
      }
    }
    u32 big_or = cdclt_cpcp_mk_pooled_or(d, st->scratch_tids, nc + 1u);
    if (!cdclt_cpcp_emit_cl(st, is_and ? 0x0041u : 0x0042u, big_or, st->scratch_lits, nc + 1u)) {
      return false;
    }
    st->tseitin_lits[sub] = v; return true;
  }
  if (((op == OP_IMPLIES || op == OP_XOR) && ar == AR_INLINE2) ||
      (op == OP_EQ && ar == AR_INLINE2 && d->nodes[nd.a0].sort_id == d->bool_sort) ||
      (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u && nd.sort_id == d->bool_sort)) {
    u32 p = (op == OP_ITE) ? d->pool[nd.a0] : nd.a0;
    u32 q = (op == OP_ITE) ? d->pool[nd.a0 + 1u] : nd.a1;
    i32 lp = st->tseitin_lits[p]; i32 lq = st->tseitin_lits[q];
    i32 pp = cdclt_cpcp_pos_lit(st, p); i32 pq = cdclt_cpcp_pos_lit(st, q);
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
    u32 nf = cdclt_mk_not(d, sub); u32 np = cdclt_mk_not(d, p); u32 nq = cdclt_mk_not(d, q);
    if (lp == 0 || lq == 0 || pp == 0 || pq == 0 || v == 0 ||
        nf == CPC_NONE_ID || np == CPC_NONE_ID || nq == CPC_NONE_ID) { return false; }
    bool ok = false;
    if (op == OP_IMPLIES) {
      ok = cdclt_cpcp_cl3(st, 0x0044u, cdclt_mk_or3(st, nf, np, q), -v, -pp, lq) &&
           cdclt_cpcp_cl2(st, 0x0045u, cdclt_mk_or2(d, sub, p), v, lp) &&
           cdclt_cpcp_cl2(st, 0x0046u, cdclt_mk_or2(d, sub, nq), v, -pq);
    } else if (op == OP_EQ) {
      ok = cdclt_cpcp_cl3(st, 0x0047u, cdclt_mk_or3(st, nf, np, q), -v, -pp, lq) &&
           cdclt_cpcp_cl3(st, 0x0048u, cdclt_mk_or3(st, nf, p, nq), -v, lp, -pq) &&
           cdclt_cpcp_cl3(st, 0x0049u, cdclt_mk_or3(st, sub, p, q), v, lp, lq) &&
           cdclt_cpcp_cl3(st, 0x004Au, cdclt_mk_or3(st, sub, np, nq), v, -pp, -pq);
    } else if (op == OP_XOR) {
      ok = cdclt_cpcp_cl3(st, 0x004Bu, cdclt_mk_or3(st, nf, p, q), -v, lp, lq) &&
           cdclt_cpcp_cl3(st, 0x004Cu, cdclt_mk_or3(st, nf, np, nq), -v, -pp, -pq) &&
           cdclt_cpcp_cl3(st, 0x004Du, cdclt_mk_or3(st, sub, np, q), v, -pp, lq) &&
           cdclt_cpcp_cl3(st, 0x004Eu, cdclt_mk_or3(st, sub, p, nq), v, lp, -pq);
    } else {
      u32 e = d->pool[nd.a0 + 2u]; i32 le = st->tseitin_lits[e]; i32 pe = cdclt_cpcp_pos_lit(st, e);
      u32 ne = cdclt_mk_not(d, e);
      ok = (le != 0 && pe != 0 && ne != CPC_NONE_ID) &&
           cdclt_cpcp_cl3(st, 0x004Fu, cdclt_mk_or3(st, nf, np, q), -v, -pp, lq) &&
           cdclt_cpcp_cl3(st, 0x0050u, cdclt_mk_or3(st, nf, p, e), -v, lp, le) &&
           cdclt_cpcp_cl3(st, 0x0051u, cdclt_mk_or3(st, nf, q, e), -v, lq, le) &&
           cdclt_cpcp_cl3(st, 0x0052u, cdclt_mk_or3(st, sub, np, nq), v, -pp, -pq) &&
           cdclt_cpcp_cl3(st, 0x0053u, cdclt_mk_or3(st, sub, p, ne), v, lp, -pe) &&
           cdclt_cpcp_cl3(st, 0x0054u, cdclt_mk_or3(st, sub, nq, ne), v, -pq, -pe);
    }
    st->tseitin_lits[sub] = v; return ok;
  }
  if ((op == OP_EQ || op == OP_DISTINCT) && ar == AR_INLINE2) {
    u32 le = eg_import_dag_term(st->eg, d, nd.a0);
    u32 re = eg_import_dag_term(st->eg, d, nd.a1);
    pf_sync_from_egraph(st->pf, st->eg);
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { return false; }
    i32 v = cdclt_new_var(st, (op == OP_EQ) ? ATOM_EQ : ATOM_DISEQ, le, re, sub);
    st->tseitin_lits[sub] = v; return v != 0;
  }
  i32 al = cdclt_intern_formula_lit(st, sub);
  st->tseitin_lits[sub] = al; return al != 0;
}

i32 cdclt_cpcp_tseitin_encode(CdclTState * st, u32 root_tid) {
  DagView * d = st->dag;
  if (root_tid >= d->n_nodes || root_tid >= st->eg->cap_dag_terms) { return 0; }
  if (st->tseitin_done[root_tid] == static_cast<u8>(2u)) { return st->tseitin_lits[root_tid]; }
  st->scratch_tids[0] = root_tid; u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 u = st->scratch_tids[sp];
    if (st->tseitin_done[u] != static_cast<u8>(0u)) { continue; }
    st->tseitin_done[u] = static_cast<u8>(1u);
    NodeRec const & nd = d->nodes[u]; u32 op = node_op(nd); u32 ar = node_ar(nd);
    if (op == OP_NOT && ar == AR_INLINE1) {
      if (st->tseitin_done[nd.a0] == 0u && sp < st->cap_vars) {
        st->scratch_tids[sp] = nd.a0; sp = sp + 1u;
      }
    } else if (((op == OP_AND || op == OP_OR || op == OP_IMPLIES || op == OP_XOR) &&
                ar == AR_INLINE2) ||
               (op == OP_EQ && ar == AR_INLINE2 && d->nodes[nd.a0].sort_id == d->bool_sort)) {
      if (st->tseitin_done[nd.a0] == 0u && sp < st->cap_vars) {
        st->scratch_tids[sp] = nd.a0; sp = sp + 1u;
      }
      if (st->tseitin_done[nd.a1] == 0u && sp < st->cap_vars) {
        st->scratch_tids[sp] = nd.a1; sp = sp + 1u;
      }
    } else if (((op == OP_AND || op == OP_OR) && ar == AR_POOLED) ||
               (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u && nd.sort_id == d->bool_sort)) {
      for (u32 j = 0u; j < nd.a1 && sp < st->cap_vars; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (st->tseitin_done[c] == 0u) { st->scratch_tids[sp] = c; sp = sp + 1u; }
      }
    }
  }
  for (u32 sub = 0u; sub <= root_tid; sub = sub + 1u) {
    if (st->tseitin_done[sub] != static_cast<u8>(1u)) { continue; }
    if (!cdclt_cpcp_encode_gate(st, sub)) { st->cpcp_failed = 1u; return 0; }
    st->tseitin_done[sub] = static_cast<u8>(2u);
  }
  return st->tseitin_lits[root_tid];
}

static u32 cdclt_cpcp_lits_to_or(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) { return st->dag->false_term; }
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    i32 l = lits[i]; u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    u32 tid = (v <= st->n_vars) ? st->atoms[v].term_id : CPC_NONE_ID;
    if (tid == CPC_NONE_ID) { return CPC_NONE_ID; }
    if (l < 0) { tid = cdclt_mk_not(st->dag, tid); }
    if (tid == CPC_NONE_ID) { return CPC_NONE_ID; }
    st->scratch_tids[i] = tid;
  }
  return dag_mk_or(st->dag, st->scratch_tids, n_lits);
}

static bool cdclt_cpcp_emit_cc_step(CdclTState * st, bool mode_diseq,
                                    u32 lhs_eid, u32 rhs_eid, i32 tail_lit) {
  u32 cc_off = (st->n_aux_bytes + 7u) & (~7u);
  if (cc_off + 64u >= st->cap_aux_bytes) { st->cpcp_failed = 1u; return false; }
  for (u32 b = st->n_aux_bytes; b < cc_off; b = b + 1u) { st->aux_bytes[b] = 0u; }
  u32 * dst_w = reinterpret_cast<u32 *>(st->aux_bytes + cc_off);
  u32 nw = pf_emit_cc01(st->pf, st->eg, mode_diseq, lhs_eid, rhs_eid,
                        dst_w, (st->cap_aux_bytes - cc_off) >> 2u);
  if (nw == 0u) { st->cpcp_failed = 1u; return false; }
  u32 cc_len = nw * 4u; u32 n_cc = st->pf->n_cc_nodes;
  u32 map_off = (cc_off + cc_len + 7u) & (~7u);
  if (map_off + n_cc * 4u > st->cap_aux_bytes) { st->cpcp_failed = 1u; return false; }
  for (u32 b = cc_off + cc_len; b < map_off; b = b + 1u) { st->aux_bytes[b] = 0u; }
  u32 * map_w = reinterpret_cast<u32 *>(st->aux_bytes + map_off);
  for (u32 u = 0u; u < n_cc; u = u + 1u) {
    u32 tag = dst_w[6u + 4u * u]; u32 csym = dst_w[6u + 4u * u + 1u];
    u32 ca0 = dst_w[6u + 4u * u + 2u]; u32 ca1 = dst_w[6u + 4u * u + 3u];
    u32 tid = CPC_NONE_ID;
    if (tag == 0u && csym < st->eg->n_terms) {
      tid = st->eg->node_term[csym]; dst_w[6u + 4u * u + 1u] = tid;
    } else if (tag == 1u && ca0 < u && csym < st->orig_n_syms) {
      st->u32_scr[0] = map_w[ca0];
      tid = dag_mk_sym_app(st->dag, csym, st->u32_scr, 1u, st->dag->syms[csym].ret_sort);
    } else if (tag == 2u && ca0 < u && ca1 < u && csym < st->orig_n_syms) {
      st->u32_scr[0] = map_w[ca0]; st->u32_scr[1] = map_w[ca1];
      tid = dag_mk_sym_app(st->dag, csym, st->u32_scr, 2u, st->dag->syms[csym].ret_sort);
    }
    if (tid == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
    map_w[u] = tid;
  }
  st->n_aux_bytes = (map_off + n_cc * 4u + 7u) & (~7u);
  for (u32 b = map_off + n_cc * 4u; b < st->n_aux_bytes && b < st->cap_aux_bytes; b = b + 1u) {
    st->aux_bytes[b] = 0u;
  }
  u32 clen = 0u; u32 prem_id = CPC_NONE_ID;
  for (u32 k = 0u; k < st->pf->n_out_eqs; k = k + 1u) {
    i32 el = st->pf->out_eq_lit[k];
    if (el == 0) { continue; }
    bool dup = false;
    for (u32 j = 0u; j < clen; j = j + 1u) { if (st->scratch_lits[j] == -el) { dup = true; } }
    if (!dup && clen < st->cap_vars) { st->scratch_lits[clen] = -el; clen = clen + 1u; }
  }
  u32 concl_clen = clen;
  if (tail_lit != 0) {
    u32 tv = (tail_lit > 0) ? static_cast<u32>(tail_lit) : static_cast<u32>(-tail_lit);
    if (mode_diseq && st->atoms[tv].kind == ATOM_DISEQ) {
      prem_id = (st->var_fact_step != nullptr) ? st->var_fact_step[tv] : CPC_NONE_ID;
      if (prem_id == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
      st->scratch_lits[clen] = -tail_lit; clen = clen + 1u;
    } else {
      i32 cl = mode_diseq ? -tail_lit : tail_lit;
      st->scratch_lits[clen] = cl; clen = clen + 1u; concl_clen = clen;
    }
  }
  u32 concl = cdclt_cpcp_lits_to_or(st, st->scratch_lits, concl_clen);
  if (concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  if (concl == st->dag->false_term) { st->saw_top_false = 1u; }
  u32 np = (prem_id != CPC_NONE_ID) ? 1u : 0u;
  if (4u + np + 4u > st->cap_step_words - st->n_step_words) { st->cpcp_failed = 1u; return false; }
  u32 off = st->n_step_words;
  st->step_words[off] = STEP_SUB_CC; st->step_words[off + 1u] = concl;
  st->step_words[off + 2u] = np;     st->step_words[off + 3u] = 4u;
  if (np == 1u) { st->step_words[off + 4u] = prem_id; }
  st->step_words[off + 4u + np] = cc_off;  st->step_words[off + 5u + np] = cc_len;
  st->step_words[off + 6u + np] = map_off; st->step_words[off + 7u + np] = n_cc;
  st->n_step_words = off + 8u + np; st->n_steps = st->n_steps + 1u;
  cdclt_cpcp_add_base_cl(st, st->scratch_lits, clen);
  cdclt_queue_ext_clause(st, st->scratch_lits, clen);
  return true;
}

static i32 cdclt_mk_eq_ordered(CdclTState * st, u32 u_eid, u32 v_eid, u32 ut, u32 vt) {
  u32 eq_tid = dag_mk_node(st->dag, OP_EQ, AR_INLINE2, ut, vt, st->dag->bool_sort);
  if (eq_tid == CPC_NONE_ID) { return 0; }
  return cdclt_new_var(st, ATOM_EQ, u_eid, v_eid, eq_tid);
}

void cdclt_cpcp_record_uf(CdclTState * st) {
  if (st->eg->has_conflict == 0u) { return; }
  cdclt_cpcp_emit_cc_step(st, true, st->eg->conflict_lhs, st->eg->conflict_rhs,
                          st->eg->conflict_diseq_lit);
  st->stat_conflicts = st->stat_conflicts + 1ULL;
}

static void cdclt_cpcp_handle_dt_cycle(CdclTState * st, TheoryLemma const & lem) {
  u32 cyc_len = lem.n_args >> 1u;
  const u32 * la = st->dq->lemma_args + lem.args_off;
  if (cyc_len == 0u || cyc_len > 14u) { st->cpcp_failed = 1u; return; }
  u32 x_eid = la[(cyc_len - 1u) * 2u + 1u];
  u32 x_tid = st->eg->node_term[x_eid];
  st->u32_scr[0] = x_tid;
  u32 cur_tid = x_tid;
  for (u32 step = 0u; step < cyc_len; step = step + 1u) {
    u32 idx = (cyc_len - 1u) - step;
    u32 p_eid = la[idx * 2u]; u32 c_eid = la[idx * 2u + 1u];
    u32 p_tid = st->eg->node_term[p_eid]; u32 c_tid = st->eg->node_term[c_eid];
    if (cur_tid == c_tid) {
      cur_tid = p_tid;
    } else {
      NodeRec const & pn = st->dag->nodes[p_tid];
      u32 na = pn.a1 - 1u;
      if (node_op(pn) != OP_SYM_APP || na > 8u) { st->cpcp_failed = 1u; return; }
      u32 csym = st->dag->pool[pn.a0];
      for (u32 j = 0u; j < na; j = j + 1u) {
        u32 aj = st->dag->pool[pn.a0 + 1u + j];
        st->u32_scr[8u + j] = (aj == c_tid) ? cur_tid : aj;
      }
      cur_tid = dag_mk_sym_app(st->dag, csym, &st->u32_scr[8], na, pn.sort_id);
      if (cur_tid == CPC_NONE_ID) { st->cpcp_failed = 1u; return; }
    }
    st->u32_scr[1u + step] = cur_tid;
  }
  u32 y_eid = eg_import_dag_term(st->eg, st->dag, cur_tid);
  pf_sync_from_egraph(st->pf, st->eg);
  i32 eq_v = cdclt_mk_eq_ordered(st, x_eid, y_eid, x_tid, cur_tid);
  u32 neq_tid = (eq_v > 0) ? cdclt_mk_not(st->dag, st->atoms[static_cast<u32>(eq_v)].term_id)
                           : CPC_NONE_ID;
  if (y_eid == CPC_NONE_ID || eq_v <= 0 || neq_tid == CPC_NONE_ID) { st->cpcp_failed = 1u; return; }
  cdclt_emit_step(st, STEP_DT_CYCLE, neq_tid, st->u32_scr, cyc_len + 1u);
  st->i32_scr[0] = -eq_v;
  cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u);
  cdclt_queue_ext_clause(st, st->i32_scr, 1u);
  if (x_eid != y_eid && pf_explain_lca(st->pf, st->eg, x_eid, y_eid)) {
    cdclt_cpcp_emit_cc_step(st, false, x_eid, y_eid, eq_v);
  }
}

void cdclt_cpcp_flush_dt(CdclTState * st) {
  DtQuantEngine * dq = st->dq;
  while (dq->lemma_head < dq->lemma_tail) {
    TheoryLemma const & lem = dq->lemmas[dq->lemma_head];
    dq->lemma_head = dq->lemma_head + 1u;
    if (lem.step_op == STEP_DT_INJECTIVE) {
      u32 e1 = lem.cc_lhs_eid; u32 e2 = lem.cc_rhs_eid;
      i32 eq_top = cdclt_mk_eq_lit_eids(st, e1, e2);
      if (eq_top <= 0) { st->cpcp_failed = 1u; continue; }
      u32 eq_top_tid = st->atoms[static_cast<u32>(eq_top)].term_id;
      u32 t1 = st->dag->nodes[eq_top_tid].a0; u32 t2 = st->dag->nodes[eq_top_tid].a1;
      bool swapped = (t1 != st->eg->node_term[e1]);
      u32 a1_eid = swapped ? lem.eq_rhs_eid : lem.eq_lhs_eid;
      u32 a2_eid = swapped ? lem.eq_lhs_eid : lem.eq_rhs_eid;
      i32 eq_arg = cdclt_mk_eq_ordered(st, a1_eid, a2_eid,
                                       st->eg->node_term[a1_eid], st->eg->node_term[a2_eid]);
      u32 concl = (eq_arg > 0)
        ? cdclt_mk_or2(st->dag, cdclt_mk_not(st->dag, eq_top_tid),
                       st->atoms[static_cast<u32>(eq_arg)].term_id)
        : CPC_NONE_ID;
      cdclt_cpcp_cl2(st, STEP_DT_INJECTIVE, concl, -eq_top, eq_arg);
      if (e1 != e2 && pf_explain_lca(st->pf, st->eg, e1, e2)) {
        cdclt_cpcp_emit_cc_step(st, false, e1, e2, eq_top);
      }
    } else if (lem.step_op == STEP_DT_CYCLE) {
      cdclt_cpcp_handle_dt_cycle(st, lem);
    } else {
      const u32 * la = dq->lemma_args + lem.args_off;
      u32 u_eid = la[0]; u32 v_eid = la[1]; u32 u_c = la[2]; u32 v_c = la[3];
      u32 uc_real = dt_eid_ctor_idx(dq, st->eg, u_eid);
      u32 vc_real = dt_eid_ctor_idx(dq, st->eg, v_eid);
      if (uc_real != CPC_NONE_ID && vc_real != CPC_NONE_ID && uc_real != vc_real) {
        i32 eq_v = cdclt_mk_eq_lit_eids(st, u_eid, v_eid);
        u32 neq = (eq_v > 0) ? cdclt_mk_not(st->dag, st->atoms[static_cast<u32>(eq_v)].term_id)
                             : CPC_NONE_ID;
        st->i32_scr[0] = -eq_v;
        cdclt_cpcp_emit_cl(st, STEP_DT_CLASH, neq, st->i32_scr, 1u);
        if (u_eid != v_eid && pf_explain_lca(st->pf, st->eg, u_eid, v_eid)) {
          cdclt_cpcp_emit_cc_step(st, false, u_eid, v_eid, eq_v);
        }
      } else if ((uc_real != CPC_NONE_ID || vc_real != CPC_NONE_ID) && u_eid == v_eid) {
        u32 ceid = u_eid;
        u32 real_c = (uc_real != CPC_NONE_ID) ? uc_real : vc_real;
        u32 test_c = (u_c != real_c) ? u_c : v_c;
        i32 tlit = cdclt_mk_dt_tester_lit_eid(st, test_c, ceid);
        u32 ttid = (tlit > 0) ? st->atoms[static_cast<u32>(tlit)].term_id : CPC_NONE_ID;
        if (real_c == test_c) {
          st->i32_scr[0] = tlit;
          cdclt_cpcp_emit_cl(st, STEP_DT_COLLAPSE_TEST, ttid, st->i32_scr, 1u);
        } else {
          st->i32_scr[0] = -tlit;
          cdclt_cpcp_emit_cl(st, STEP_DT_COLLAPSE_TEST, cdclt_mk_not(st->dag, ttid),
                             st->i32_scr, 1u);
        }
      } else {
        st->cpcp_failed = 1u;
        u32 clen = 0u;
        for (u32 i = 0u; i < lem.n_lits && clen < st->cap_vars; i = i + 1u) {
          st->scratch_lits[clen] = dq->lemma_lits[lem.lits_off + i]; clen = clen + 1u;
        }
        cdclt_queue_ext_clause(st, st->scratch_lits, clen);
      }
    }
  }
  dtq_clear_lemmas(dq);
}

bool cdclt_cpcp_materialize_qi(CdclTState * st) {
  u32 idx = quant_pop_deferred_idx(st->dq);
  if (idx == CPC_NONE_ID) { return false; }
  DeferredQiItem const & item = st->dq->qi_queue[idx];
  QuantDesc const & q = st->dq->quants[item.quant_idx];
  if (item.step_op == STEP_SKOLEMIZE) {
    st->cpcp_failed = 1u;
    i32 blit = cdclt_cpcp_tseitin_encode(st, item.body_inst_tid);
    if (blit == 0) { return false; }
    st->i32_scr[0] = -item.guard_lit; st->i32_scr[1] = blit;
    cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    return true;
  }
  u32 qtid = q.quant_tid;
  if (item.n_args + 1u > 16u || qtid >= st->dag->n_nodes) { st->cpcp_failed = 1u; return false; }
  st->u32_scr[0] = qtid;
  for (u32 j = 0u; j < item.n_args; j = j + 1u) {
    st->u32_scr[1u + j] = st->dq->qi_arg_pool[item.args_off + j];
  }
  if (q.is_exists == 0u) {
    u32 inst_tid = item.body_inst_tid;
    i32 blit = cdclt_cpcp_tseitin_encode(st, inst_tid);
    i32 qpos = (q.quant_lit > 0) ? q.quant_lit : -q.quant_lit;
    u32 concl = cdclt_mk_or2(st->dag, cdclt_mk_not(st->dag, qtid), inst_tid);
    if (blit == 0 || concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
    cdclt_emit_step(st, STEP_INSTANTIATE, concl, st->u32_scr, item.n_args + 1u);
    st->i32_scr[0] = -qpos; st->i32_scr[1] = blit;
    cdclt_cpcp_add_base_cl(st, st->i32_scr, 2u);
    cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    return true;
  }
  NodeRec const & nnd = st->dag->nodes[item.body_inst_tid];
  u32 pos_inst = (node_op(nnd) == OP_NOT) ? nnd.a0 : item.body_inst_tid;
  i32 pblit = cdclt_cpcp_tseitin_encode(st, pos_inst);
  i32 ppos = (pblit == 0) ? 0 : cdclt_cpcp_pos_lit(st, pos_inst);
  i32 qpos = (q.quant_lit > 0) ? q.quant_lit : -q.quant_lit;
  u32 concl = cdclt_mk_or2(st->dag, cdclt_mk_not(st->dag, pos_inst), qtid);
  if (ppos == 0 || concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  cdclt_emit_step(st, STEP_SKOLEMIZE, concl, st->u32_scr, item.n_args + 1u);
  st->i32_scr[0] = -ppos; st->i32_scr[1] = qpos;
  cdclt_cpcp_add_base_cl(st, st->i32_scr, 2u);
  cdclt_queue_ext_clause(st, st->i32_scr, 2u);
  return true;
}

u32 cdclt_cpcp_dt_split_or(CdclTState * st, u32 n_ctors) {
  for (u32 c = 0u; c < n_ctors; c = c + 1u) {
    i32 l = st->scratch_lits[c];
    u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    st->scratch_tids[c] = st->atoms[v].term_id;
  }
  u32 concl = cdclt_cpcp_mk_pooled_or(st->dag, st->scratch_tids, n_ctors);
  cdclt_cpcp_add_base_cl(st, st->scratch_lits, n_ctors);
  return concl;
}

bool cdclt_cpcp_check_ext(CdclTState * st) {
  Egraph * eg = st->eg; DtQuantEngine * dq = st->dq; DagView * d = st->dag;
  for (u32 eid = 0u; eid < eg->n_terms; eid = eid + 1u) {
    if (eg->node_arity[eid] != 1u) { continue; }
    u32 ssym = eg->node_sym[eid];
    for (u32 c = 0u; c < dq->n_dt_ctors; c = c + 1u) {
      DtCtorDesc const & cd = dq->dt_ctors[c];
      for (u32 j = 0u; j < cd.arity; j = j + 1u) {
        if (dq->sel_syms[cd.sel_off + j] != ssym) { continue; }
        u32 arg_eid = eg->arg_pool[eg->node_args_off[eid]];
        u32 r = eg_find(eg, arg_eid); u32 cur = r; u32 guard = 0u;
        while (guard <= eg->n_terms) {
          guard = guard + 1u;
          if (dt_eid_ctor_idx(dq, eg, cur) == c && eg->node_arity[cur] == cd.arity) {
            u32 fld_eid = eg->arg_pool[eg->node_args_off[cur] + j];
            if (eg_find(eg, eid) != eg_find(eg, fld_eid)) {
              st->u32_scr[0] = eg->node_term[cur];
              u32 sel_c_tid = dag_mk_sym_app(d, ssym, st->u32_scr, 1u,
                                             dq->sel_sorts[cd.sel_off + j]);
              u32 sel_c_eid = (sel_c_tid != CPC_NONE_ID) ? eg_import_dag_term(eg, d, sel_c_tid)
                                                         : CPC_NONE_ID;
              pf_sync_from_egraph(st->pf, eg);
              i32 eq_v = (sel_c_eid != CPC_NONE_ID)
                           ? cdclt_mk_eq_ordered(st, sel_c_eid, fld_eid, sel_c_tid,
                                                 eg->node_term[fld_eid])
                           : 0;
              if (eq_v > 0) {
                st->i32_scr[0] = eq_v;
                cdclt_cpcp_emit_cl(st, STEP_DT_COLLAPSE_SEL,
                                   st->atoms[static_cast<u32>(eq_v)].term_id, st->i32_scr, 1u);
                return true;
              }
            }
          }
          cur = eg->class_next[cur]; if (cur == r) { break; }
        }
      }
    }
  }
  for (u32 v1 = 1u; v1 <= st->n_vars; v1 = v1 + 1u) {
    if (st->atoms[v1].kind != ATOM_BOOL || st->assignments[v1] == 0) { continue; }
    u32 t1 = st->atoms[v1].term_id;
    if (t1 >= eg->cap_dag_terms || eg->term_to_eid[t1] == CPC_NONE_ID) { continue; }
    u32 e1 = eg->term_to_eid[t1];
    for (u32 v2 = v1 + 1u; v2 <= st->n_vars; v2 = v2 + 1u) {
      if (st->atoms[v2].kind != ATOM_BOOL || st->assignments[v2] == 0) { continue; }
      if ((st->assignments[v1] > 0) == (st->assignments[v2] > 0)) { continue; }
      u32 t2 = st->atoms[v2].term_id;
      if (t2 >= eg->cap_dag_terms || eg->term_to_eid[t2] == CPC_NONE_ID) { continue; }
      u32 e2 = eg->term_to_eid[t2];
      if (e1 == e2 || eg_find(eg, e1) != eg_find(eg, e2)) { continue; }
      if (!pf_explain_lca(st->pf, eg, e1, e2)) { continue; }
      u32 eq_tid = dag_mk_node(d, OP_EQ, AR_INLINE2, t1, t2, d->bool_sort);
      i32 veq = (eq_tid != CPC_NONE_ID) ? cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, eq_tid) : 0;
      u32 neq = (veq > 0) ? cdclt_mk_not(d, eq_tid) : CPC_NONE_ID;
      u32 nt1 = cdclt_mk_not(d, t1); u32 nt2 = cdclt_mk_not(d, t2);
      if (veq <= 0 || neq == CPC_NONE_ID || nt1 == CPC_NONE_ID || nt2 == CPC_NONE_ID) { continue; }
      if (!cdclt_cpcp_emit_cc_step(st, false, e1, e2, veq)) { return true; }
      cdclt_cpcp_cl3(st, 0x0047u, cdclt_mk_or3(st, neq, nt1, t2),
                     -veq, -static_cast<i32>(v1), static_cast<i32>(v2));
      cdclt_cpcp_cl3(st, 0x0048u, cdclt_mk_or3(st, neq, t1, nt2),
                     -veq, static_cast<i32>(v1), -static_cast<i32>(v2));
      return true;
    }
  }
  return false;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_coord "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static inline u32 cdclt_clause_to_dag_or_c(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) { return st->dag->false_term; }
  u32 cnt = 0u;
  for (u32 i = 0u; i < n_lits && i < st->cap_vars; i = i + 1u) {
    i32 l = lits[i]; u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    u32 tid = (v <= st->n_vars) ? st->atoms[v].term_id : CPC_NONE_ID;
    if (tid == CPC_NONE_ID) { return st->dag->false_term; }
    if (l < 0) {
      tid = dag_mk_node(st->dag, OP_NOT, AR_INLINE1, tid, 0u, st->dag->bool_sort);
      if (tid == CPC_NONE_ID) { return st->dag->false_term; }
    }
    st->scratch_tids[cnt] = tid; cnt = cnt + 1u;
  }
  u32 or_tid = dag_mk_or(st->dag, st->scratch_tids, cnt);
  return (or_tid == CPC_NONE_ID) ? st->dag->false_term : or_tid;
}

void cdclt_record_uf_conflict(CdclTState * st) {
  if (st->eg->has_conflict == 0u) { return; }
  if (st->cpcp_mode != 0u) { cdclt_cpcp_record_uf(st); return; }
  u32 lhs = st->eg->conflict_lhs;
  u32 rhs = st->eg->conflict_rhs;
  i32 dlit = st->eg->conflict_diseq_lit;
  u32 bidx = cdclt_emit_cc01_blob(st, true, lhs, rhs);
  u32 clen = pf_extract_conflict_clause(st->pf, dlit, st->scratch_lits, st->cap_vars);
  u32 concl = cdclt_clause_to_dag_or_c(st, st->scratch_lits, clen);
  if (bidx != CPC_NONE_ID) {
    st->scratch_tids[0u] = st->cc01_offs[bidx]; st->scratch_tids[1u] = st->cc01_lens[bidx];
    st->scratch_tids[2u] = 0u; st->scratch_tids[3u] = st->pf->n_cc_nodes;
    cdclt_emit_step(st, STEP_SUB_CC, concl, st->scratch_tids, 4u);
  }
  cdclt_queue_ext_clause(st, st->scratch_lits, clen);
  st->stat_conflicts = st->stat_conflicts + 1ULL;
}
void cdclt_flush_dt_lemmas(CdclTState * st) {
  if (st->cpcp_mode != 0u) { cdclt_cpcp_flush_dt(st); return; }
  DtQuantEngine * dq = st->dq;
  while (dq->lemma_head < dq->lemma_tail) {
    TheoryLemma const & lem = dq->lemmas[dq->lemma_head];
    dq->lemma_head = dq->lemma_head + 1u;
    if (lem.needs_cc01 != 0u && lem.cc_lhs_eid != CPC_NONE_ID &&
        lem.cc_lhs_eid != lem.cc_rhs_eid) {
      u32 bidx = cdclt_emit_cc01_blob(st, false, lem.cc_lhs_eid, lem.cc_rhs_eid);
      if (bidx != CPC_NONE_ID) {
        st->scratch_tids[0u] = st->cc01_offs[bidx]; st->scratch_tids[1u] = st->cc01_lens[bidx];
        st->scratch_tids[2u] = 0u; st->scratch_tids[3u] = st->pf->n_cc_nodes;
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
    u32 concl = cdclt_clause_to_dag_or_c(st, st->scratch_lits, clen);
    cdclt_emit_step(st, lem.step_op, concl, dq->lemma_args + lem.args_off, lem.n_args);
    cdclt_queue_ext_clause(st, st->scratch_lits, clen);
  }
  dtq_clear_lemmas(dq);
}

static inline void cdclt_qcl2(CdclTState * st, i32 a, i32 b) {
  st->scratch_lits[0u] = a; st->scratch_lits[1u] = b;
  cdclt_queue_ext_clause(st, st->scratch_lits, 2u);
}
static inline void cdclt_qcl3(CdclTState * st, i32 a, i32 b, i32 c) {
  st->scratch_lits[0u] = a; st->scratch_lits[1u] = b; st->scratch_lits[2u] = c;
  cdclt_queue_ext_clause(st, st->scratch_lits, 3u);
}
static inline u32 cdclt_push_ts(CdclTState * st, u32 sp, u32 c) {
  if (st->tseitin_done[c] == 0u && sp < st->cap_vars) { st->scratch_tids[sp] = c; return sp + 1u; }
  return sp;
}
i32 cdclt_tseitin_encode(CdclTState * st, u32 root_tid) {
  if (st->cpcp_mode != 0u) { return cdclt_cpcp_tseitin_encode(st, root_tid); }
  if (root_tid >= st->dag->n_nodes || root_tid >= st->eg->cap_dag_terms) { return 0; }
  if (st->tseitin_done[root_tid] == static_cast<u8>(2u)) { return st->tseitin_lits[root_tid]; }
  st->scratch_tids[0u] = root_tid; u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 u = st->scratch_tids[sp];
    if (st->tseitin_done[u] != 0u) { continue; }
    st->tseitin_done[u] = 1u;
    NodeRec const & nd = st->dag->nodes[u]; u32 op = node_op(nd); u32 ar = node_ar(nd);
    if (op == OP_NOT && ar == AR_INLINE1) {
      sp = cdclt_push_ts(st, sp, nd.a0);
    } else if ((op == OP_AND || op == OP_OR || op == OP_IMPLIES || op == OP_XOR) &&
               ar == AR_INLINE2) {
      sp = cdclt_push_ts(st, cdclt_push_ts(st, sp, nd.a0), nd.a1);
    } else if (((op == OP_AND || op == OP_OR || op == OP_XOR) && ar == AR_POOLED) ||
               (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u &&
                nd.sort_id == st->dag->bool_sort)) {
      for (u32 j = 0u; j < nd.a1; j = j + 1u) {
        sp = cdclt_push_ts(st, sp, st->dag->pool[nd.a0 + j]);
      }
    }
  }
  for (u32 sub = 0u; sub <= root_tid; sub = sub + 1u) {
    if (st->tseitin_done[sub] != static_cast<u8>(1u)) { continue; }
    NodeRec const & nd = st->dag->nodes[sub]; u32 op = node_op(nd); u32 ar = node_ar(nd);
    if (op == OP_NOT && ar == AR_INLINE1) {
      st->tseitin_lits[sub] = -st->tseitin_lits[nd.a0];
    } else if (op == OP_AND && ar == AR_INLINE2) {
      i32 la = st->tseitin_lits[nd.a0]; i32 lb = st->tseitin_lits[nd.a1];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || la == 0 || lb == 0) { return 0; }
      cdclt_qcl2(st, -g, la); cdclt_qcl2(st, -g, lb); cdclt_qcl3(st, g, -la, -lb);
      st->tseitin_lits[sub] = g;
    } else if (op == OP_AND && ar == AR_POOLED) {
      if (nd.a1 == 0u) {
        i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
        if (g == 0) { return 0; }
        cdclt_queue_ext_unit(st, g); st->tseitin_lits[sub] = g;
      } else if (nd.a1 == 1u) {
        st->tseitin_lits[sub] = st->tseitin_lits[st->dag->pool[nd.a0]];
      } else {
        i32 g = (nd.a1 + 1u <= st->cap_vars)
                  ? cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub) : 0;
        if (g == 0) { return 0; }
        for (u32 j = 0u; j < nd.a1; j = j + 1u) {
          i32 lj = st->tseitin_lits[st->dag->pool[nd.a0 + j]]; if (lj == 0) { return 0; }
          cdclt_qcl2(st, -g, lj);
        }
        st->scratch_lits[0u] = g; u32 clen = 1u;
        for (u32 j = 0u; j < nd.a1 && clen < st->cap_vars; j = j + 1u) {
          st->scratch_lits[clen] = -st->tseitin_lits[st->dag->pool[nd.a0 + j]]; clen += 1u;
        }
        cdclt_queue_ext_clause(st, st->scratch_lits, clen); st->tseitin_lits[sub] = g;
      }
    } else if ((op == OP_OR || op == OP_IMPLIES) && ar == AR_INLINE2) {
      i32 la = (op == OP_IMPLIES) ? -st->tseitin_lits[nd.a0] : st->tseitin_lits[nd.a0];
      i32 lb = st->tseitin_lits[nd.a1];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || la == 0 || lb == 0) { return 0; }
      cdclt_qcl3(st, -g, la, lb); cdclt_qcl2(st, g, -la); cdclt_qcl2(st, g, -lb);
      st->tseitin_lits[sub] = g;
    } else if (op == OP_OR && ar == AR_POOLED) {
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub); if (g == 0) { return 0; }
      st->scratch_lits[0u] = -g; u32 clen = 1u;
      for (u32 j = 0u; j < nd.a1 && clen < st->cap_vars; j = j + 1u) {
        st->scratch_lits[clen] = st->tseitin_lits[st->dag->pool[nd.a0 + j]]; clen += 1u;
      }
      cdclt_queue_ext_clause(st, st->scratch_lits, clen);
      for (u32 j = 0u; j < nd.a1; j = j + 1u) {
        cdclt_qcl2(st, g, -st->tseitin_lits[st->dag->pool[nd.a0 + j]]);
      }
      st->tseitin_lits[sub] = g;
    } else if (op == OP_XOR && ar == AR_INLINE2) {
      i32 la = st->tseitin_lits[nd.a0]; i32 lb = st->tseitin_lits[nd.a1];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || la == 0 || lb == 0) { return 0; }
      cdclt_qcl3(st, -g, la, lb); cdclt_qcl3(st, -g, -la, -lb);
      cdclt_qcl3(st, g, -la, lb); cdclt_qcl3(st, g, la, -lb);
      st->tseitin_lits[sub] = g;
    } else if (op == OP_XOR && ar == AR_POOLED) {
      if (nd.a1 == 0u) {
        i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub); if (g == 0) { return 0; }
        cdclt_queue_ext_unit(st, -g); st->tseitin_lits[sub] = g;
      } else if (nd.a1 == 1u) {
        st->tseitin_lits[sub] = st->tseitin_lits[st->dag->pool[nd.a0]];
      } else {
        i32 acc = st->tseitin_lits[st->dag->pool[nd.a0]];
        for (u32 j = 1u; j < nd.a1; j = j + 1u) {
          i32 lj = st->tseitin_lits[st->dag->pool[nd.a0 + j]];
          u32 gtid = (j + 1u == nd.a1) ? sub : CPC_NONE_ID;
          i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, gtid);
          if (g == 0 || acc == 0 || lj == 0) { return 0; }
          cdclt_qcl3(st, -g, acc, lj); cdclt_qcl3(st, -g, -acc, -lj);
          cdclt_qcl3(st, g, -acc, lj); cdclt_qcl3(st, g, acc, -lj);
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
      cdclt_qcl3(st, -lc, -g, lt); cdclt_qcl3(st, -lc, g, -lt);
      cdclt_qcl3(st, lc, -g, le);  cdclt_qcl3(st, lc, g, -le);
      cdclt_qcl3(st, -g, lt, le);  cdclt_qcl3(st, g, -lt, -le);
      st->tseitin_lits[sub] = g;
    } else {
      st->tseitin_lits[sub] = cdclt_intern_formula_lit(st, sub);
    }
    st->tseitin_done[sub] = static_cast<u8>(2u);
  }
  return st->tseitin_lits[root_tid];
}

bool cdclt_materialize_one_qi(CdclTState * st) {
  if (st->cpcp_mode != 0u) { return cdclt_cpcp_materialize_qi(st); }
  u32 idx = quant_pop_deferred_idx(st->dq);
  if (idx == CPC_NONE_ID) { return false; }
  DeferredQiItem const & item = st->dq->qi_queue[idx];
  u32 btid = item.body_inst_tid;
  if (btid >= st->dag->n_nodes) { return false; }
  if (item.step_op == STEP_SKOLEMIZE) {
    for (u32 j = 0u; j < item.n_args; j = j + 1u) {
      u32 sk_tid = st->dq->qi_arg_pool[item.args_off + j];
      cdclt_emit_step(st, STEP_SKOLEM_INTRO, sk_tid, st->dq->qi_arg_pool + item.args_off + j, 1u);
    }
  }
  i32 blit = cdclt_tseitin_encode(st, btid);
  if (blit == 0) { return false; }
  st->scratch_lits[0u] = -item.guard_lit; st->scratch_lits[1u] = blit;
  u32 concl = cdclt_clause_to_dag_or_c(st, st->scratch_lits, 2u);
  cdclt_emit_step(st, item.step_op, concl, st->dq->qi_arg_pool + item.args_off, item.n_args);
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
    bool ok = (lit > 0) ? pf_assert_equal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit)
                        : pf_assert_disequal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit);
    if (!ok) { cdclt_record_uf_conflict(st); }
  } else if (at.kind == ATOM_DISEQ && lit > 0) {
    if (!pf_assert_disequal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit)) {
      cdclt_record_uf_conflict(st);
    }
  } else if (at.kind == ATOM_DT_TESTER) {
    if (!dt_notify_tester(st->dq, st->eg, st->pf, at.lhs_eid, at.rhs_or_ctor, lit)) {
      cdclt_flush_dt_lemmas(st);
    }
  }
}

bool cdclt_notify_new_level(CdclTState * st) {
  if (st->decision_level >= st->max_levels || !eg_push_level(st->eg) ||
      !pf_push_level(st->pf, st->eg) || !dtq_push_level(st->dq)) { return false; }
  st->decision_level += 1u; st->stat_decisions += 1ULL;
  return true;
}

void cdclt_notify_backtrack(CdclTState * st, u32 target_lvl) {
  if (target_lvl >= st->decision_level) { return; }
  i32 keep_lim = static_cast<i32>(target_lvl + 1u);
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    i32 a = st->assignments[v];
    if (((a >= 0) ? a : -a) > keep_lim) { st->assignments[v] = 0; }
  }
  dtq_backtrack(st->dq, target_lvl); pf_backtrack(st->pf, target_lvl);
  eg_backtrack(st->eg, target_lvl); st->decision_level = target_lvl;
}

i32 cdclt_cb_decide(const CdclTState * st) {
  for (u32 i = 0u; i < st->dq->n_base_testers; i = i + 1u) {
    i32 lit = st->dq->base_tester_lits[i];
    u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
    if (v > 0u && v <= st->n_vars && st->assignments[v] == 0) { return (lit > 0) ? lit : -lit; }
  }
  return 0;
}

static inline bool cdclt_check_dt_splits(CdclTState * st) {
  DtQuantEngine * dq = st->dq;
  if (dq->n_dt_sorts == 0u) { return false; }
  for (u32 eid = 0u; eid < st->eg->n_terms; eid = eid + 1u) {
    if (dq->split_emitted[eid] != 0u) { continue; }
    if (dt_eid_ctor_idx(dq, st->eg, eid) != CPC_NONE_ID) { dq->split_emitted[eid] = 1u; continue; }
    u32 tid = st->eg->node_term[eid];
    if (tid == CPC_NONE_ID || tid >= st->dag->n_nodes) { continue; }
    u32 dt_idx = dt_find_sort_idx(dq, st->dag->nodes[tid].sort_id);
    if (dt_idx == CPC_NONE_ID) { continue; }
    u32 r = eg_find(st->eg, eid); bool has_active = false;
    for (u32 k = 0u; k < dq->n_tester_asns; k = k + 1u) {
      if (dq->tester_asns[k].tester_lit > 0 && eg_find(st->eg, dq->tester_asns[k].term_eid) == r) {
        has_active = true; break;
      }
    }
    if (!has_active) {
      u32 cur = r; u32 guard = 0u;
      while (guard <= st->eg->n_terms) {
        guard = guard + 1u;
        if (dt_eid_ctor_idx(dq, st->eg, cur) != CPC_NONE_ID) { has_active = true; break; }
        cur = st->eg->class_next[cur]; if (cur == r) { break; }
      }
    }
    if (has_active) { continue; }
    DtSortDesc const & ds = dq->dt_sorts[dt_idx];
    if (ds.n_ctors == 0u || ds.n_ctors > st->cap_vars) { continue; }
    for (u32 c = 0u; c < ds.n_ctors; c = c + 1u) {
      st->scratch_lits[c] = cdclt_mk_dt_tester_lit_eid(st, ds.first_ctor + c, eid);
    }
    dq->split_emitted[eid] = 1u; dq->stat_dt_splits += 1ULL;
    u32 concl = (st->cpcp_mode != 0u) ? cdclt_cpcp_dt_split_or(st, ds.n_ctors)
                                      : cdclt_clause_to_dag_or_c(st, st->scratch_lits, ds.n_ctors);
    st->scratch_tids[0u] = tid;
    cdclt_emit_step(st, STEP_DT_SPLIT, concl, st->scratch_tids, 1u);
    cdclt_queue_ext_clause(st, st->scratch_lits, ds.n_ctors);
    return true;
  }
  return false;
}

bool cdclt_cb_check_found_model(CdclTState * st) {
  if (st->ext_read_pos < st->ext_write_pos || st->trail_notified < st->trail_len) { return false; }
  if (st->cpcp_mode != 0u && cdclt_cpcp_check_ext(st)) { return false; }
  if (!dt_check_eclasses(st->dq, st->eg, st->pf)) { cdclt_flush_dt_lemmas(st); return false; }
  if (!dt_occurs_check(st->dq, st->eg, st->pf)) { cdclt_flush_dt_lemmas(st); return false; }
  if (cdclt_check_dt_splits(st) || cdclt_materialize_one_qi(st)) { return false; }
  if (quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                          st->assignments, st->n_vars, true) > 0u) {
    if (cdclt_materialize_one_qi(st)) { return false; }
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
  i32 a = st->assignments[v]; if (a == 0) { return 0; }
  return ((a > 0) == (lit > 0)) ? 1 : -1;
}
static inline void sat_assign_lit(CdclTState * st, i32 lit, u32 reason_cid) {
  u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
  i32 lvl_code = static_cast<i32>(st->decision_level + 1u);
  st->assignments[v] = (lit > 0) ? lvl_code : -lvl_code;
  st->var_level[v] = st->decision_level; st->var_reason[v] = reason_cid;
  st->sat_trail[st->trail_len] = lit; st->trail_len += 1u; st->stat_propagations += 1ULL;
}
static inline void sat_full_backtrack(CdclTState * st, u32 target_lvl) {
  if (target_lvl >= st->decision_level) { return; }
  u32 lim = st->sat_level_lim[target_lvl];
  while (st->trail_len > lim) {
    st->trail_len = st->trail_len - 1u; i32 lit = st->sat_trail[st->trail_len];
    u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
    st->assignments[v] = 0; st->var_level[v] = 0u; st->var_reason[v] = CPC_NONE_ID;
  }
  if (st->trail_notified > lim) { st->trail_notified = lim; }
  cdclt_notify_backtrack(st, target_lvl);
  while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
    i32 nlit = st->sat_trail[st->trail_notified]; st->trail_notified += 1u;
    cdclt_notify_assignment(st, nlit);
  }
}
static inline u32 sat_append_cdb_clause(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
  if (st->n_clauses >= st->cap_clauses || n_lits > st->cap_cdb_lits - st->n_cdb_lits) {
    return CPC_NONE_ID;
  }
  u32 cid = st->n_clauses; u32 off = st->n_cdb_lits; u32 w = 0u;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    i32 l = lits[i]; if (l == 0) { continue; }
    bool dup = false;
    for (u32 j = 0u; j < w; j = j + 1u) {
      if (st->cdb_lits[off + j] == -l) { return CPC_NONE_ID; }
      if (st->cdb_lits[off + j] == l) { dup = true; break; }
    }
    if (!dup) { st->cdb_lits[off + w] = l; w = w + 1u; }
  }
  if (w == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
  st->n_cdb_lits = off + w; st->cdb_offs[cid] = off; st->cdb_lens[cid] = w;
  st->n_clauses = cid + 1u; return cid;
}
static inline bool sat_analyze_conflict(CdclTState * st, u32 conflict_cid) {
  if (st->decision_level == 0u) { return false; }
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) { st->seen_var[v] = 0u; }
  u32 learnt_len = 1u; u32 path_c = 0u; u32 cur_cid = conflict_cid;
  u32 t_idx = st->trail_len; i32 p_lit = 0; u32 guard = 0u;
  while (guard <= st->n_vars + 2u) {
    guard = guard + 1u;
    if (cur_cid != CPC_NONE_ID) {
      u32 off = st->cdb_offs[cur_cid]; u32 len = st->cdb_lens[cur_cid];
      for (u32 j = 0u; j < len; j = j + 1u) {
        i32 qlit = st->cdb_lits[off + j];
        u32 qv = (qlit > 0) ? static_cast<u32>(qlit) : static_cast<u32>(-qlit);
        if (qlit == p_lit || st->seen_var[qv] != 0u || st->var_level[qv] == 0u) { continue; }
        st->seen_var[qv] = 1u;
        if (st->var_level[qv] >= st->decision_level) { path_c = path_c + 1u; }
        else if (learnt_len <= st->cap_vars) {
          st->learnt_buf[learnt_len] = qlit; learnt_len = learnt_len + 1u;
        }
      }
    }
    while (t_idx > 0u) {
      t_idx = t_idx - 1u; i32 tl = st->sat_trail[t_idx];
      u32 tv = (tl > 0) ? static_cast<u32>(tl) : static_cast<u32>(-tl);
      if (st->seen_var[tv] != 0u && st->var_level[tv] == st->decision_level) {
        p_lit = tl; cur_cid = st->var_reason[tv]; st->seen_var[tv] = 0u; path_c -= 1u; break;
      }
    }
    if (path_c == 0u) { break; }
  }
  if (p_lit == 0) { return false; }
  st->learnt_buf[0u] = -p_lit; u32 bt_lvl = 0u;
  for (u32 i = 1u; i < learnt_len; i = i + 1u) {
    i32 l = st->learnt_buf[i]; u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    if (st->var_level[v] > bt_lvl) { bt_lvl = st->var_level[v]; }
  }
  u32 lcid = sat_append_cdb_clause(st, st->learnt_buf, learnt_len);
  sat_full_backtrack(st, bt_lvl); sat_assign_lit(st, -p_lit, lcid);
  return true;
}
static inline u32 sat_import_ext_clauses(CdclTState * st) {
  u32 conflict_cid = CPC_NONE_ID;
  while (st->ext_read_pos < st->ext_write_pos) {
    u32 start = st->ext_read_pos; u32 len = 0u;
    while (start + len < st->ext_write_pos && st->ext_lits[start + len] != 0) { len += 1u; }
    st->ext_read_pos = (start + len < st->ext_write_pos) ? (start + len + 1u) : st->ext_write_pos;
    if (len == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
    u32 cid = sat_append_cdb_clause(st, st->ext_lits + start, len);
    if (st->root_unsat != 0u) { return CPC_NONE_ID; }
    if (cid == CPC_NONE_ID) { continue; }
    u32 off = st->cdb_offs[cid]; u32 clen = st->cdb_lens[cid];
    bool is_sat = false; u32 n_un = 0u; i32 unit_lit = 0;
    u32 max_fl = 0u; u32 sec_fl = 0u; u32 cnt_max = 0u;
    for (u32 j = 0u; j < clen; j = j + 1u) {
      i32 l = st->cdb_lits[off + j]; i32 val = sat_lit_val(st, l);
      if (val > 0) { is_sat = true; break; }
      if (val == 0) { n_un += 1u; unit_lit = l; }
      else {
        u32 lv = st->var_level[(l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l)];
        if (lv > max_fl) { sec_fl = max_fl; max_fl = lv; cnt_max = 1u; }
        else if (lv == max_fl) { cnt_max += 1u; }
        else if (lv > sec_fl) { sec_fl = lv; }
      }
    }
    if (is_sat) { continue; }
    if (n_un == 0u) {
      if (max_fl == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
      if (st->decision_level > max_fl) { sat_full_backtrack(st, max_fl); }
      if (cnt_max == 1u) {
        i32 uip_neg = 0;
        for (u32 j = 0u; j < clen; j = j + 1u) {
          i32 l = st->cdb_lits[off + j];
          if (st->var_level[(l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l)] == max_fl) {
            uip_neg = l; break;
          }
        }
        sat_full_backtrack(st, sec_fl); sat_assign_lit(st, uip_neg, cid);
      } else { conflict_cid = cid; break; }
    } else if (n_un == 1u) {
      if (st->decision_level > max_fl) { sat_full_backtrack(st, max_fl); }
      sat_assign_lit(st, unit_lit, cid);
    }
  }
  if (st->ext_read_pos >= st->ext_write_pos) { st->ext_read_pos = 0u; st->ext_write_pos = 0u; }
  return conflict_cid;
}
static inline u64 cdclt_solve_loop(CdclTState * st, u32 max_iters) {
  if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
  if (max_iters == 0u) { max_iters = 100000u; }
  for (u32 iter = 0u; iter < max_iters; iter = iter + 1u) {
    if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
    if (st->ext_read_pos < st->ext_write_pos) {
      u32 ext_conf = sat_import_ext_clauses(st);
      if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
      if (ext_conf != CPC_NONE_ID) {
        if (!sat_analyze_conflict(st, ext_conf)) { return SOLVE_UNSAT; }
        continue;
      }
    }
    u32 prop_conf = CPC_NONE_ID; bool did_unit = true;
    while (did_unit && prop_conf == CPC_NONE_ID) {
      did_unit = false;
      for (u32 cid = 0u; cid < st->n_clauses; cid = cid + 1u) {
        u32 off = st->cdb_offs[cid]; u32 len = st->cdb_lens[cid];
        bool is_sat = false; u32 n_un = 0u; i32 ulit = 0;
        for (u32 j = 0u; j < len; j = j + 1u) {
          i32 l = st->cdb_lits[off + j]; i32 val = sat_lit_val(st, l);
          if (val > 0) { is_sat = true; break; }
          if (val == 0) { n_un += 1u; ulit = l; if (n_un > 1u) { break; } }
        }
        if (is_sat) { continue; }
        if (n_un == 0u) { prop_conf = cid; break; }
        if (n_un == 1u) { sat_assign_lit(st, ulit, cid); did_unit = true; }
      }
    }
    if (prop_conf != CPC_NONE_ID) {
      st->stat_conflicts += 1ULL;
      if (!sat_analyze_conflict(st, prop_conf)) { return SOLVE_UNSAT; }
      continue;
    }
    while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
      i32 nlit = st->sat_trail[st->trail_notified]; st->trail_notified += 1u;
      cdclt_notify_assignment(st, nlit);
    }
    if (st->ext_read_pos < st->ext_write_pos) { continue; }
    i32 dec_lit = cdclt_cb_decide(st);
    if (dec_lit == 0) {
      for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
        if (st->assignments[v] == 0) { dec_lit = static_cast<i32>(v); break; }
      }
    }
    if (dec_lit != 0) {
      st->sat_level_lim[st->decision_level] = st->trail_len;
      if (!cdclt_notify_new_level(st)) { return SOLVE_UNKNOWN; }
      sat_assign_lit(st, dec_lit, CPC_NONE_ID); continue;
    }
    if (cdclt_cb_check_found_model(st)) { return SOLVE_SAT; }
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
  for (u64 i = 0ULL; i < st_sz; i = i + 1ULL) { st_bytes[i] = 0u; }
  CdclTState * st = reinterpret_cast<CdclTState *>(st_bytes);
  if (!cdclt_init_state(st, reinterpret_cast<u8 *>(base + pad + st_sz),
                        arena_cap - pad - st_sz, cap_terms, cap_vars, cap_clauses)) {
    return 0ULL;
  }
  return reinterpret_cast<u64>(st);
}
extern \"C\" u32 sundance_cdclt_add_sort(u64 st_h, u32 kind, u32 a, u32 b) {
  return dag_add_sort(reinterpret_cast<CdclTState *>(st_h)->dag, kind, a, b);
}
extern \"C\" u32 sundance_cdclt_add_sym(u64 st_h, u32 kind, u32 arity,
                                        u32 ret_sort, const u32 * arg_sorts) {
  return dag_add_sym(reinterpret_cast<CdclTState *>(st_h)->dag, kind, arity, ret_sort, arg_sorts);
}
extern \"C\" u32 sundance_cdclt_mk_app(u64 st_h, u32 sym_id, const u32 * arg_tids,
                                       u32 arity, u32 sort_id) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 tid = dag_mk_sym_app(st->dag, sym_id, arg_tids, arity, sort_id);
  if (tid != CPC_NONE_ID) {
    eg_import_dag_term(st->eg, st->dag, tid); pf_sync_from_egraph(st->pf, st->eg);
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
  return cdclt_intern_formula_lit(reinterpret_cast<CdclTState *>(st_h), formula_tid);
}
extern \"C\" i32 sundance_cdclt_tseitin_lit(u64 st_h, u32 formula_tid) {
  return cdclt_tseitin_encode(reinterpret_cast<CdclTState *>(st_h), formula_tid);
}
extern \"C\" u32 sundance_cdclt_mk_and2_term(u64 st_h, u32 a_tid, u32 b_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_mk_node(st->dag, OP_AND, AR_INLINE2, a_tid, b_tid, st->dag->bool_sort);
}
extern \"C\" i32 sundance_cdclt_new_bool_var(u64 st_h) {
  return cdclt_new_var(reinterpret_cast<CdclTState *>(st_h), ATOM_BOOL, CPC_NONE_ID, 0u,
                       CPC_NONE_ID);
}
extern \"C\" u32 sundance_cdclt_add_clause(u64 st_h, const i32 * lits, u32 n_lits) {
  return sat_append_cdb_clause(reinterpret_cast<CdclTState *>(st_h), lits, n_lits);
}
extern \"C\" u32 sundance_cdclt_register_dt_sort(u64 st_h, u32 sort_id, u32 is_rec) {
  return dt_register_sort(reinterpret_cast<CdclTState *>(st_h)->dq, sort_id, is_rec != 0u);
}
extern \"C\" u32 sundance_cdclt_register_dt_ctor(u64 st_h, u32 dt_idx_and_ar, u32 ctor_sym,
                                                 const u32 * sel_syms, const u32 * sel_sorts) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dt_register_ctor(st->dq, st->dag, dt_idx_and_ar & 0xFFFFu, ctor_sym,
                          sel_syms, sel_sorts, dt_idx_and_ar >> 16u);
}
extern \"C\" i32 sundance_cdclt_mk_dt_tester_lit(u64 st_h, u32 ctor_idx, u32 term_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 eid = eg_import_dag_term(st->eg, st->dag, term_tid);
  pf_sync_from_egraph(st->pf, st->eg);
  return (eid == CPC_NONE_ID) ? 0 : cdclt_mk_dt_tester_lit_eid(st, ctor_idx, eid);
}
extern \"C\" u32 sundance_cdclt_register_quant(u64 st_h, i32 quant_lit, u32 flags_nvars,
                                               const u32 * var_syms, const u32 * var_sorts,
                                               u32 body_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return quant_register_explicit(st->dq, st->dag, st->eg, st->em, quant_lit,
                                 flags_nvars & 0xFFu, var_syms, var_sorts, flags_nvars >> 8u,
                                 body_tid);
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
  i32 l = st->ext_lits[st->ext_read_pos]; st->ext_read_pos += 1u;
  if (st->ext_read_pos >= st->ext_write_pos) { st->ext_read_pos = 0u; st->ext_write_pos = 0u; }
  return l;
}
extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return (st == nullptr) ? SOLVE_UNKNOWN : cdclt_solve_loop(st, max_iters);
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
  return (idx >= st->n_cc01_blobs) ? 0u : st->cc01_lens[idx];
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

cpp0_decl! (wf := true, prune_inline := true) cdclt_prob_load "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static inline u32 cd_rd32(const u8 * p, u64 off) {
  return static_cast<u32>(p[off]) | (static_cast<u32>(p[off + 1ULL]) << 8u) |
         (static_cast<u32>(p[off + 2ULL]) << 16u) | (static_cast<u32>(p[off + 3ULL]) << 24u);
}
static inline u64 cd_rd64(const u8 * p, u64 off) {
  return static_cast<u64>(cd_rd32(p, off)) | (static_cast<u64>(cd_rd32(p, off + 4ULL)) << 32ULL);
}
static inline u64 cd_align8(u64 x) { return (x + 7ULL) & (~7ULL); }

static u64 cd_dag_hash(const DagView * d, u32 a0, u32 a1, u32 op_ar, u32 sort_id) {
  u32 ar = op_ar >> 16u;
  u64 h = fx_mix64((static_cast<u64>(op_ar) << 32ULL) | static_cast<u64>(sort_id));
  if (ar == AR_POOLED || ar == AR_SYM_APP) {
    h = h ^ fx_mix64(static_cast<u64>(a1));
    for (u32 i = 0u; i < a1; i = i + 1u) { h = fx_mix64(h ^ static_cast<u64>(d->pool[a0 + i])); }
  } else {
    h = fx_mix64(h ^ ((static_cast<u64>(a0) << 32ULL) | static_cast<u64>(a1)));
  }
  return h;
}

static bool cd_is_supported_prob(const DagView * d, u32 orig_nn) {
  for (u32 s = 0u; s < d->n_sorts; s = s + 1u) {
    u32 k = d->sorts[s].kind;
    if (k == SORT_ARRAY || (k > SORT_USORT && k != SORT_DT)) { return false; }
  }
  for (u32 i = 0u; i < orig_nn; i = i + 1u) {
    NodeRec const & nd = d->nodes[i];
    u32 op = node_op(nd); u32 ar = node_ar(nd);
    if (op >= 0x0020u && op < 0x00A0u) { return false; }
    if (op == OP_ITE && nd.sort_id != d->bool_sort) { return false; }
    if (op == OP_DISTINCT && ar != AR_INLINE2) { return false; }
    if (op == OP_EQ && ar != AR_INLINE2) { return false; }
  }
  return true;
}

static void cd_import_ground_nodes(CdclTState * st, u32 orig_nn, u8 * has_var) {
  DagView * d = st->dag;
  for (u32 i = 0u; i < orig_nn; i = i + 1u) {
    NodeRec const & nd = d->nodes[i]; u32 op = node_op(nd); u32 ar = node_ar(nd);
    u8 hv = 0u;
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      if (nd.a0 < d->n_syms && sym_kind(d->syms[nd.a0]) == SYM_VAR) { hv = 1u; }
    } else if (op == OP_FORALL || op == OP_EXISTS) {
      hv = 1u;
    } else if (ar == AR_INLINE1 && nd.a0 < i) {
      hv = has_var[nd.a0];
    } else if (ar == AR_INLINE2 && nd.a0 < i && nd.a1 < i) {
      hv = has_var[nd.a0] | has_var[nd.a1];
    } else if (ar == AR_SYM_APP && nd.a1 > 1u) {
      for (u32 j = 1u; j < nd.a1; j = j + 1u) { hv = hv | has_var[d->pool[nd.a0 + j]]; }
    } else if (ar == AR_POOLED) {
      for (u32 j = 0u; j < nd.a1; j = j + 1u) { hv = hv | has_var[d->pool[nd.a0 + j]]; }
    }
    has_var[i] = hv;
    if (hv == 0u && ((op == OP_SYM_REF && nd.sort_id != d->bool_sort) || op == OP_SYM_APP)) {
      eg_import_dag_term(st->eg, d, i);
    }
  }
  pf_sync_from_egraph(st->pf, st->eg);
}

static bool cd_encode_prob_asserts(CdclTState * st) {
  DagView * d = st->dag;
  u32 * stk = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_vars * 8ULL, 4ULL));
  if (stk == nullptr) { return false; }
  for (u32 a = 0u; a < st->n_prob_asserts; a = a + 1u) {
    u32 root = st->prob_asserts[a];
    if (root >= st->orig_n_nodes) { return false; }
    st->u32_scr[0] = a;
    u32 root_step = st->n_steps;
    cdclt_emit_step(st, STEP_ASSUME, root, st->u32_scr, 1u);
    if (node_op(d->nodes[root]) == OP_BOOL_FALSE) {
      st->saw_top_false = 1u; st->root_unsat = 1u;
    }
    stk[0] = root; stk[1] = root_step; u32 sp = 1u;
    while (sp > 0u) {
      sp = sp - 1u; u32 cur = stk[sp * 2u]; u32 cur_step = stk[sp * 2u + 1u];
      NodeRec const & nd = d->nodes[cur];
      if (node_op(nd) == OP_AND && (node_ar(nd) == AR_INLINE2 || node_ar(nd) == AR_POOLED)) {
        u32 nc = (node_ar(nd) == AR_INLINE2) ? 2u : nd.a1;
        if (sp + nc > st->cap_vars) { return false; }
        for (u32 k = 0u; k < nc; k = k + 1u) {
          u32 ch = (node_ar(nd) == AR_INLINE2) ? ((k == 0u) ? nd.a0 : nd.a1) : d->pool[nd.a0 + k];
          st->u32_scr[0] = cur; st->u32_scr[1] = k;
          u32 cstep = st->n_steps;
          cdclt_emit_step(st, 0x0040u, ch, st->u32_scr, 2u);
          st->u32_scr[2u + (k % 12u)] = cstep;
          if (node_op(d->nodes[ch]) == OP_BOOL_FALSE) {
            st->saw_top_false = 1u; st->root_unsat = 1u;
          }
          stk[(sp + (nc - 1u - k)) * 2u] = ch;
          stk[(sp + (nc - 1u - k)) * 2u + 1u] = cstep;
        }
        sp = sp + nc;
      } else {
        i32 lit = cdclt_cpcp_tseitin_encode(st, cur);
        if (lit == 0) { return false; }
        if (lit > 0 && static_cast<u32>(lit) <= st->cap_vars && st->var_fact_step != nullptr) {
          st->var_fact_step[static_cast<u32>(lit)] = cur_step;
        }
        st->i32_scr[0] = lit;
        cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u);
        cdclt_queue_ext_clause(st, st->i32_scr, 1u);
      }
    }
  }
  return st->cpcp_failed == 0u;
}

bool cdclt_load_prob_bytes(CdclTState * st, const u8 * prob_ptr, u64 prob_len,
                           const u8 * annot_ptr, u64 annot_len) {
  if (st == nullptr || prob_ptr == nullptr || prob_len < 64ULL) { return false; }
  if (cd_rd32(prob_ptr, 0ULL) != 0x31435043u || cd_rd32(prob_ptr, 4ULL) != 1u) { return false; }
  u32 ns  = cd_rd32(prob_ptr, 8ULL);  u32 nsy = cd_rd32(prob_ptr, 12ULL);
  u32 nn  = cd_rd32(prob_ptr, 16ULL); u32 np  = cd_rd32(prob_ptr, 20ULL);
  u32 nl  = cd_rd32(prob_ptr, 24ULL); u32 na  = cd_rd32(prob_ptr, 28ULL);
  u32 nlm = cd_rd32(prob_ptr, 32ULL); u32 ndt = cd_rd32(prob_ptr, 36ULL);
  u64 off_sorts = 64ULL;
  u64 off_syms  = off_sorts + static_cast<u64>(ns) * 16ULL;
  u64 off_nodes = off_syms  + static_cast<u64>(nsy) * 16ULL;
  u64 off_pool  = off_nodes + static_cast<u64>(nn) * 16ULL;
  u64 off_lits  = off_pool  + cd_align8(static_cast<u64>(np) * 4ULL);
  u64 off_asrt  = off_lits  + static_cast<u64>(nl) * 8ULL;
  u64 off_lem   = off_asrt  + cd_align8(static_cast<u64>(na) * 4ULL);
  u64 off_dt    = off_lem   + cd_align8(static_cast<u64>(nlm) * 4ULL);
  u64 tot       = off_dt    + cd_align8(static_cast<u64>(ndt) * 4ULL);
  if (tot != prob_len || cd_rd32(prob_ptr, 40ULL) != static_cast<u32>(tot) || nlm != 0u) {
    return false;
  }
  DagView * d = st->dag;
  if (ns + 2u > d->cap_sorts || nsy + 64u > d->cap_syms ||
      nn + 32u > d->cap_nodes || np + 128u > d->cap_pool) { return false; }
  st->cpcp_mode = 1u; st->cpcp_failed = 0u; st->saw_top_false = 0u;
  st->annot_ptr = annot_ptr; st->annot_len = annot_len;
  st->cap_base_cl = st->cap_clauses; st->cap_base_lits = st->cap_cdb_lits;
  st->n_base_cl = 0u; st->n_base_lits = 0u;
  st->base_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(st->cap_base_lits * 4ULL, 4ULL));
  st->base_offs = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->base_lens = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->not_alias_var = reinterpret_cast<u32 *>(
    st->arena.alloc_bytes(st->eg->cap_dag_terms * 4ULL, 4ULL));
  st->var_fact_step = reinterpret_cast<u32 *>(
    st->arena.alloc_bytes((st->cap_vars + 2u) * 4ULL, 4ULL));
  st->prob_lits = reinterpret_cast<u64 *>(st->arena.alloc_bytes((nl + 1u) * 8ULL, 8ULL));
  st->prob_asserts = reinterpret_cast<u32 *>(st->arena.alloc_bytes((na + 1u) * 4ULL, 4ULL));
  st->prob_dt = reinterpret_cast<u32 *>(st->arena.alloc_bytes((ndt + 1u) * 4ULL, 4ULL));
  u8 * has_var = st->arena.alloc_bytes(nn + 2u, 1ULL);
  if (st->base_lits == nullptr || st->base_offs == nullptr || st->base_lens == nullptr ||
      st->not_alias_var == nullptr || st->var_fact_step == nullptr || st->prob_lits == nullptr ||
      st->prob_asserts == nullptr || st->prob_dt == nullptr || has_var == nullptr) {
    return false;
  }
  for (u32 v = 0u; v <= st->cap_vars + 1u; v = v + 1u) { st->var_fact_step[v] = CPC_NONE_ID; }
  for (u32 i = 0u; i <= d->hc_mask; i = i + 1u) { d->hc_slots[i] = CPC_NONE_ID; }
  u32 bsort = CPC_NONE_ID;
  for (u32 i = 0u; i < ns; i = i + 1u) {
    u64 ro = off_sorts + static_cast<u64>(i) * 16ULL;
    d->sorts[i].self = cd_rd32(prob_ptr, ro); d->sorts[i].kind = cd_rd32(prob_ptr, ro + 4ULL);
    d->sorts[i].a = cd_rd32(prob_ptr, ro + 8ULL); d->sorts[i].b = cd_rd32(prob_ptr, ro + 12ULL);
    if (d->sorts[i].kind == SORT_BOOL && bsort == CPC_NONE_ID) { bsort = i; }
  }
  d->n_sorts = ns;
  d->bool_sort = (bsort != CPC_NONE_ID) ? bsort : dag_add_sort(d, SORT_BOOL, 0u, 0u);
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    u64 ro = off_syms + static_cast<u64>(i) * 16ULL;
    d->syms[i].self = cd_rd32(prob_ptr, ro); d->syms[i].kind_arity = cd_rd32(prob_ptr, ro + 4ULL);
    d->syms[i].ret_sort = cd_rd32(prob_ptr, ro + 8ULL);
    d->syms[i].pool_off = cd_rd32(prob_ptr, ro + 12ULL);
  }
  d->n_syms = nsy; st->orig_n_syms = nsy;
  for (u32 i = 0u; i < np; i = i + 1u) { d->pool[i] = cd_rd32(prob_ptr, off_pool + i * 4ULL); }
  d->n_pool = np;
  for (u32 i = 0u; i < nn; i = i + 1u) {
    u64 ro = off_nodes + static_cast<u64>(i) * 16ULL;
    d->nodes[i].a0 = cd_rd32(prob_ptr, ro); d->nodes[i].a1 = cd_rd32(prob_ptr, ro + 4ULL);
    d->nodes[i].op_ar = cd_rd32(prob_ptr, ro + 8ULL);
    d->nodes[i].sort_id = cd_rd32(prob_ptr, ro + 12ULL);
    u32 sl = static_cast<u32>(cd_dag_hash(d, d->nodes[i].a0, d->nodes[i].a1,
                                          d->nodes[i].op_ar, d->nodes[i].sort_id)) & d->hc_mask;
    while (d->hc_slots[sl] != CPC_NONE_ID) { sl = (sl + 1u) & d->hc_mask; }
    d->hc_slots[sl] = i;
  }
  d->n_nodes = nn; st->orig_n_nodes = nn;
  d->true_term = dag_mk_node(d, OP_BOOL_TRUE, AR_INLINE0, 0u, 0u, d->bool_sort);
  d->false_term = dag_mk_node(d, OP_BOOL_FALSE, AR_INLINE0, 0u, 0u, d->bool_sort);
  if (d->true_term == CPC_NONE_ID || d->false_term == CPC_NONE_ID || !cd_is_supported_prob(d, nn)) {
    return false;
  }
  st->n_prob_lits = nl; st->n_prob_asserts = na; st->n_prob_dt = ndt;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    st->prob_lits[i] = cd_rd64(prob_ptr, off_lits + i * 8ULL);
  }
  for (u32 i = 0u; i < na; i = i + 1u) {
    st->prob_asserts[i] = cd_rd32(prob_ptr, off_asrt + i * 4ULL);
  }
  for (u32 i = 0u; i < ndt; i = i + 1u) { st->prob_dt[i] = cd_rd32(prob_ptr, off_dt + i * 4ULL); }
  if (ndt > 0u && !dt_load_prob_table(st->dq, d, st->prob_dt, ndt)) { return false; }
  cd_import_ground_nodes(st, nn, has_var);
  return cd_encode_prob_asserts(st);
}

extern \"C\" u32 sundance_cdclt_load_prob_bytes(u64 st_h, const u8 * prob_ptr, u64 prob_len,
                                                 const u8 * annot_ptr, u64 annot_len) {
  return cdclt_load_prob_bytes(reinterpret_cast<CdclTState *>(st_h),
                               prob_ptr, prob_len, annot_ptr, annot_len) ? 1u : 0u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_cpcp_lrat "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

struct CdLratSt {
  u32 mv, nc, next_cid, max_cl, pool_len, pool_cap, trail_len, dec_lvl, lrn_len, oom;
  u32 * cl_off, * cl_len, * var_lvl, * var_rsn;
  i32 * lit_pool, * trail, * learned;
  i8  * vals;
  u8  * seen, * res_d, * prf_out;
  u64 prf_pos, prf_cap;
};

static inline void cl_wr32(u8 * p, u64 off, u32 v) {
  p[off] = static_cast<u8>(v & 0xFFu);         p[off + 1ULL] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16u) & 0xFFu); p[off + 3ULL] = static_cast<u8>(v >> 24u);
}
static inline u32 cd_abs(i32 x) { return static_cast<u32>((x > 0) ? x : -x); }
static inline void cl_emit_b(CdLratSt * g, u8 b) {
  if (g->oom != 0u || g->prf_pos >= g->prf_cap) { g->oom = 1u; return; }
  g->prf_out[g->prf_pos] = b; g->prf_pos = g->prf_pos + 1ULL;
}
static inline void cl_emit_leb(CdLratSt * g, u64 v) {
  while (v >= 128ULL) { cl_emit_b(g, static_cast<u8>((v & 127ULL) | 128ULL)); v = v >> 7ULL; }
  cl_emit_b(g, static_cast<u8>(v));
}
static inline void cl_emit_lit(CdLratSt * g, i32 l) {
  if (l > 0) { cl_emit_leb(g, static_cast<u64>(static_cast<u32>(l)) << 1ULL); }
  else { cl_emit_leb(g, (static_cast<u64>(static_cast<u32>(-l)) << 1ULL) | 1ULL); }
}
static inline i8 cl_val(const CdLratSt * g, i32 l) {
  i8 v = g->vals[cd_abs(l)]; return (l > 0) ? v : static_cast<i8>(-v);
}
static inline void cl_assign(CdLratSt * g, i32 l, u32 lvl, u32 rsn) {
  u32 v = cd_abs(l); g->vals[v] = (l > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
  g->var_lvl[v] = lvl; g->var_rsn[v] = rsn;
  g->trail[g->trail_len] = l; g->trail_len = g->trail_len + 1u;
}

static u32 cl_bcp(CdLratSt * g) {
  while (true) {
    bool prop = false;
    for (u32 cid = 1u; cid < g->next_cid; cid = cid + 1u) {
      u32 off = g->cl_off[cid]; u32 len = g->cl_len[cid];
      bool sat = false; u32 open_c = 0u; i32 open_l = 0;
      for (u32 k = 0u; k < len; k = k + 1u) {
        i32 l = g->lit_pool[off + k]; i8 lv = cl_val(g, l);
        if (lv > static_cast<i8>(0)) { sat = true; break; }
        if (lv == static_cast<i8>(0)) { open_c = open_c + 1u; open_l = l; }
      }
      if (sat) { continue; }
      if (open_c == 0u) { return cid; }
      if (open_c == 1u) { cl_assign(g, open_l, g->dec_lvl, cid); prop = true; }
    }
    if (!prop) { return 0u; }
  }
}

static bool cl_analyze(CdLratSt * g, u32 confl_cid) {
  for (u32 v = 1u; v <= g->mv; v = v + 1u) { g->seen[v] = 0u; g->res_d[v] = 0u; }
  u32 coff = g->cl_off[confl_cid]; u32 clen = g->cl_len[confl_cid];
  if (g->dec_lvl == 0u) {
    for (u32 k = 0u; k < clen; k = k + 1u) { g->seen[cd_abs(g->lit_pool[coff + k])] = 1u; }
    u32 ti = g->trail_len;
    while (ti > 0u) {
      ti = ti - 1u; u32 v = cd_abs(g->trail[ti]); u32 rsn = g->var_rsn[v];
      if (g->seen[v] != 0u && rsn != 0u) {
        u32 ro = g->cl_off[rsn]; u32 rl = g->cl_len[rsn];
        for (u32 j = 0u; j < rl; j = j + 1u) { g->seen[cd_abs(g->lit_pool[ro + j])] = 1u; }
      }
    }
    cl_emit_b(g, 97u); cl_emit_leb(g, static_cast<u64>(g->next_cid) << 1ULL); cl_emit_b(g, 0u);
    for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
      u32 v = cd_abs(g->trail[t]);
      if (g->seen[v] != 0u && g->var_rsn[v] != 0u) {
        cl_emit_leb(g, static_cast<u64>(g->var_rsn[v]) << 1ULL);
      }
    }
    cl_emit_leb(g, static_cast<u64>(confl_cid) << 1ULL); cl_emit_b(g, 0u);
    g->next_cid = g->next_cid + 1u;
    return g->oom == 0u;
  }
  u32 open_d = 0u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 v = cd_abs(g->lit_pool[coff + k]);
    if (g->seen[v] == 0u) { g->seen[v] = 1u; if (g->var_lvl[v] == g->dec_lvl) { open_d += 1u; } }
  }
  i32 uip = 0; u32 ti = g->trail_len;
  while (ti > 0u) {
    ti = ti - 1u; i32 tl = g->trail[ti]; u32 v = cd_abs(tl);
    if (g->seen[v] == 0u || g->var_lvl[v] != g->dec_lvl) { continue; }
    if (open_d <= 1u) { uip = tl; break; }
    g->res_d[v] = 1u; open_d = open_d - 1u; u32 rsn = g->var_rsn[v];
    if (rsn != 0u) {
      u32 ro = g->cl_off[rsn]; u32 rl = g->cl_len[rsn];
      for (u32 j = 0u; j < rl; j = j + 1u) {
        u32 qv = cd_abs(g->lit_pool[ro + j]);
        if (g->seen[qv] == 0u) {
          g->seen[qv] = 1u; if (g->var_lvl[qv] == g->dec_lvl) { open_d = open_d + 1u; }
        }
      }
    }
  }
  if (uip == 0) { return false; }
  u32 zt = g->trail_len;
  while (zt > 0u) {
    zt = zt - 1u; u32 v = cd_abs(g->trail[zt]);
    if (g->var_lvl[v] == 0u && g->seen[v] != 0u && g->var_rsn[v] != 0u) {
      u32 ro = g->cl_off[g->var_rsn[v]]; u32 rl = g->cl_len[g->var_rsn[v]];
      for (u32 j = 0u; j < rl; j = j + 1u) {
        u32 qv = cd_abs(g->lit_pool[ro + j]);
        if (g->var_lvl[qv] == 0u) { g->seen[qv] = 1u; }
      }
    }
  }
  g->learned[0] = -uip; g->lrn_len = 1u; u32 bt = 0u;
  for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
    i32 tl = g->trail[t]; u32 v = cd_abs(tl); u32 lv = g->var_lvl[v];
    if (g->seen[v] != 0u && lv > 0u && lv < g->dec_lvl) {
      g->learned[g->lrn_len] = -tl; g->lrn_len = g->lrn_len + 1u;
      if (lv > bt) { bt = lv; }
    }
  }
  if (g->next_cid >= g->max_cl || g->pool_len + g->lrn_len > g->pool_cap) { return false; }
  u32 ncid = g->next_cid; g->next_cid = ncid + 1u;
  cl_emit_b(g, 97u); cl_emit_leb(g, static_cast<u64>(ncid) << 1ULL);
  for (u32 j = 0u; j < g->lrn_len; j = j + 1u) { cl_emit_lit(g, g->learned[j]); }
  cl_emit_b(g, 0u);
  for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
    u32 v = cd_abs(g->trail[t]); u32 rsn = g->var_rsn[v];
    if (rsn != 0u && ((g->var_lvl[v] == 0u && g->seen[v] != 0u) ||
                      (g->var_lvl[v] == g->dec_lvl && g->res_d[v] != 0u))) {
      cl_emit_leb(g, static_cast<u64>(rsn) << 1ULL);
    }
  }
  cl_emit_leb(g, static_cast<u64>(confl_cid) << 1ULL); cl_emit_b(g, 0u);
  if (g->oom != 0u) { return false; }
  g->cl_off[ncid] = g->pool_len; g->cl_len[ncid] = g->lrn_len;
  for (u32 j = 0u; j < g->lrn_len; j = j + 1u) { g->lit_pool[g->pool_len + j] = g->learned[j]; }
  g->pool_len = g->pool_len + g->lrn_len;
  while (g->trail_len > 0u) {
    u32 tv = cd_abs(g->trail[g->trail_len - 1u]);
    if (g->var_lvl[tv] <= bt) { break; }
    g->vals[tv] = static_cast<i8>(0); g->var_lvl[tv] = 0u; g->var_rsn[tv] = 0u;
    g->trail_len = g->trail_len - 1u;
  }
  g->dec_lvl = bt; cl_assign(g, -uip, bt, ncid);
  return true;
}

static u64 cd_put_dec(u8 * dst, u64 cap, u64 pos, u32 val) {
  if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u32 div = 1u;
  while (val / 10u >= div) { div = div * 10u; }
  while (div > 0u) {
    u32 d = val / div;
    if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
    dst[pos] = static_cast<u8>(48u + d); pos = pos + 1ULL; val = val - d * div; div = div / 10u;
  }
  return pos;
}

static u64 cd_write_dimacs(const CdclTState * st, u8 * dst, u64 cap) {
  if (cap < 16ULL) { return 0ULL; }
  dst[0] = 112u; dst[1] = 32u; dst[2] = 99u; dst[3] = 110u; dst[4] = 102u; dst[5] = 32u;
  u64 pos = cd_put_dec(dst, cap, 6ULL, st->n_vars);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 32u; pos = cd_put_dec(dst, cap, pos + 1ULL, st->n_base_cl);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 10u; pos = pos + 1ULL;
  for (u32 ci = 0u; ci < st->n_base_cl; ci = ci + 1u) {
    u32 off = st->base_offs[ci]; u32 len = st->base_lens[ci];
    for (u32 j = 0u; j < len; j = j + 1u) {
      i32 l = st->base_lits[off + j];
      if (l < 0) { if (pos >= cap) { return 0ULL; } dst[pos] = 45u; pos = pos + 1ULL; l = -l; }
      pos = cd_put_dec(dst, cap, pos, static_cast<u32>(l));
      if (pos + 1ULL >= cap) { return 0ULL; }
      dst[pos] = 32u; pos = pos + 1ULL;
    }
    if (pos + 2ULL > cap) { return 0ULL; }
    dst[pos] = 48u; dst[pos + 1ULL] = 10u; pos = pos + 2ULL;
  }
  return pos;
}

static u64 cd_format_lrat_cpcp(CdclTState * st, const CdLratSt * g, u8 * out_cert, u64 out_cap) {
  u32 mv = st->n_vars;
  u64 lm_off = (static_cast<u64>(st->n_aux_bytes) + 7ULL) & (~7ULL);
  u64 dm_off = (lm_off + static_cast<u64>(mv) * 8ULL + 7ULL) & (~7ULL);
  u32 n_prior = st->n_steps;
  u32 final_sw = st->n_step_words + 4u + n_prior + 6u;
  u64 c_ax = (64ULL + static_cast<u64>(final_sw) * 4ULL + 7ULL) & (~7ULL);
  if (c_ax + dm_off + 32ULL >= out_cap) { return 0ULL; }
  u64 dm_len = cd_write_dimacs(st, out_cert + c_ax + dm_off, out_cap - (c_ax + dm_off));
  if (dm_len == 0ULL) { return 0ULL; }
  u64 lr_off = (dm_off + dm_len + 7ULL) & (~7ULL);
  u64 aux_tot = (lr_off + g->prf_pos + 7ULL) & (~7ULL);
  u64 c_tot = (c_ax + aux_tot + 7ULL) & (~7ULL);
  if (c_tot > out_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < c_ax + dm_off; z = z + 1ULL) { out_cert[z] = 0u; }
  for (u64 z = c_ax + dm_off + dm_len; z < c_tot; z = z + 1ULL) { out_cert[z] = 0u; }
  cl_wr32(out_cert, 0ULL, CPC_CERT_MAGIC); cl_wr32(out_cert, 4ULL, CPC_WIRE_VERSION);
  cl_wr32(out_cert, 28ULL, n_prior + 1u);  cl_wr32(out_cert, 32ULL, final_sw);
  cl_wr32(out_cert, 40ULL, 65536u);        cl_wr32(out_cert, 44ULL, static_cast<u32>(aux_tot));
  for (u32 i = 0u; i < st->n_step_words; i = i + 1u) {
    cl_wr32(out_cert, 64ULL + i * 4ULL, st->step_words[i]);
  }
  u64 ls = 64ULL + static_cast<u64>(st->n_step_words) * 4ULL;
  cl_wr32(out_cert, ls, STEP_SUB_LRAT); cl_wr32(out_cert, ls + 4ULL, st->dag->false_term);
  cl_wr32(out_cert, ls + 8ULL, n_prior); cl_wr32(out_cert, ls + 12ULL, 6u);
  for (u32 p = 0u; p < n_prior; p = p + 1u) { cl_wr32(out_cert, ls + 16ULL + p * 4ULL, p); }
  u64 la = ls + 16ULL + static_cast<u64>(n_prior) * 4ULL;
  cl_wr32(out_cert, la, static_cast<u32>(lm_off));      cl_wr32(out_cert, la + 4ULL, mv);
  cl_wr32(out_cert, la + 8ULL, static_cast<u32>(dm_off));
  cl_wr32(out_cert, la + 12ULL, static_cast<u32>(dm_len));
  cl_wr32(out_cert, la + 16ULL, static_cast<u32>(lr_off));
  cl_wr32(out_cert, la + 20ULL, static_cast<u32>(g->prf_pos));
  for (u32 b = 0u; b < st->n_aux_bytes; b = b + 1u) { out_cert[c_ax + b] = st->aux_bytes[b]; }
  for (u32 v = 1u; v <= mv; v = v + 1u) {
    u64 lo = c_ax + lm_off + static_cast<u64>(v - 1u) * 8ULL;
    u32 mt = (st->atoms[v].term_id < st->dag->n_nodes) ? st->atoms[v].term_id : st->dag->false_term;
    cl_wr32(out_cert, lo, v); cl_wr32(out_cert, lo + 4ULL, mt);
  }
  for (u64 b = 0ULL; b < g->prf_pos; b = b + 1ULL) { out_cert[c_ax + lr_off + b] = g->prf_out[b]; }
  st->n_steps = n_prior + 1u;
  return c_tot;
}

u64 cd_emit_unsat_cpcp(CdclTState * st, u8 * out_cert, u64 out_cap) {
  if (st->cpcp_failed != 0u) { return 0ULL; }
  if (st->saw_top_false != 0u) {
    u64 c_ax = (64ULL + static_cast<u64>(st->n_step_words) * 4ULL + 7ULL) & (~7ULL);
    u64 c_tot = (c_ax + static_cast<u64>(st->n_aux_bytes) + 7ULL) & (~7ULL);
    if (c_tot > out_cap) { return 0ULL; }
    for (u64 z = 0ULL; z < c_tot; z = z + 1ULL) { out_cert[z] = 0u; }
    cl_wr32(out_cert, 0ULL, CPC_CERT_MAGIC); cl_wr32(out_cert, 4ULL, CPC_WIRE_VERSION);
    cl_wr32(out_cert, 28ULL, st->n_steps);   cl_wr32(out_cert, 32ULL, st->n_step_words);
    cl_wr32(out_cert, 40ULL, 65536u);        cl_wr32(out_cert, 44ULL, st->n_aux_bytes);
    for (u32 i = 0u; i < st->n_step_words; i = i + 1u) {
      cl_wr32(out_cert, 64ULL + i * 4ULL, st->step_words[i]);
    }
    for (u32 b = 0u; b < st->n_aux_bytes; b = b + 1u) { out_cert[c_ax + b] = st->aux_bytes[b]; }
    return c_tot;
  }
  u32 mv = st->n_vars; u32 max_cl = st->n_base_cl * 8u + 1024u;
  if (st->n_base_cl == 0u) { return 0ULL; }
  u32 pool_cap = st->n_base_lits * 8u + 8192u;
  u64 prf_cap = static_cast<u64>(pool_cap) * 4ULL + 4096ULL;
  CdLratSt * g = reinterpret_cast<CdLratSt *>(st->arena.alloc_bytes(sizeof(CdLratSt), 8ULL));
  if (g == nullptr) { return 0ULL; }
  g->vals     = reinterpret_cast<i8 *>(st->arena.alloc_bytes(mv + 2u, 1ULL));
  g->seen     = st->arena.alloc_bytes(mv + 2u, 1ULL);
  g->res_d    = st->arena.alloc_bytes(mv + 2u, 1ULL);
  g->var_lvl  = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->var_rsn  = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->trail    = reinterpret_cast<i32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->learned  = reinterpret_cast<i32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->cl_off   = reinterpret_cast<u32 *>(st->arena.alloc_bytes(max_cl * 4ULL, 4ULL));
  g->cl_len   = reinterpret_cast<u32 *>(st->arena.alloc_bytes(max_cl * 4ULL, 4ULL));
  g->lit_pool = reinterpret_cast<i32 *>(st->arena.alloc_bytes(pool_cap * 4ULL, 4ULL));
  g->prf_out  = st->arena.alloc_bytes(prf_cap, 1ULL);
  if (g->vals == nullptr || g->seen == nullptr || g->res_d == nullptr || g->var_lvl == nullptr ||
      g->var_rsn == nullptr || g->trail == nullptr || g->learned == nullptr ||
      g->cl_off == nullptr || g->cl_len == nullptr || g->lit_pool == nullptr ||
      g->prf_out == nullptr) { return 0ULL; }
  g->mv = mv; g->nc = st->n_base_cl; g->next_cid = st->n_base_cl + 1u;
  g->max_cl = max_cl; g->pool_cap = pool_cap; g->prf_cap = prf_cap;
  g->pool_len = 0u; g->trail_len = 0u; g->dec_lvl = 0u; g->prf_pos = 0ULL; g->oom = 0u;
  for (u32 ci = 0u; ci < st->n_base_cl; ci = ci + 1u) {
    u32 cid = ci + 1u; u32 len = st->base_lens[ci]; u32 off = st->base_offs[ci];
    g->cl_off[cid] = g->pool_len; g->cl_len[cid] = len;
    for (u32 k = 0u; k < len; k = k + 1u) { g->lit_pool[g->pool_len + k] = st->base_lits[off + k]; }
    g->pool_len = g->pool_len + len;
  }
  bool solved = false;
  for (u32 step = 0u; step < 262144u; step = step + 1u) {
    u32 confl = cl_bcp(g);
    if (confl != 0u) {
      bool lvl0 = (g->dec_lvl == 0u);
      if (!cl_analyze(g, confl)) { break; }
      if (lvl0) { solved = true; break; }
    } else {
      u32 pick = 0u;
      for (u32 v = 1u; v <= mv; v = v + 1u) {
        if (g->vals[v] == static_cast<i8>(0)) { pick = v; break; }
      }
      if (pick == 0u) { break; }
      g->dec_lvl = g->dec_lvl + 1u; cl_assign(g, static_cast<i32>(pick), g->dec_lvl, 0u);
    }
  }
  if (!solved || g->prf_pos == 0ULL) { return 0ULL; }
  return cd_format_lrat_cpcp(st, g, out_cert, out_cap);
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_cpcp_out "
#include \"sundance_p1_3_cdclt.hpp\"

extern \"C\" u64 sundance_cdclt_init(u8 * arena_ptr, u64 arena_cap,
                                     u32 cap_terms, u32 cap_vars, u32 cap_clauses);
extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters);

namespace sundance {

static inline void cd_wr32(u8 * p, u64 off, u32 v) {
  p[off] = static_cast<u8>(v & 0xFFu);         p[off + 1ULL] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16u) & 0xFFu); p[off + 3ULL] = static_cast<u8>(v >> 24u);
}
static inline void cd_wr64(u8 * p, u64 off, u64 v) {
  cd_wr32(p, off, static_cast<u32>(v & 0xFFFFFFFFULL));
  cd_wr32(p, off + 4ULL, static_cast<u32>(v >> 32ULL));
}

static u64 cd_serialize_out_prob(const CdclTState * st, u8 * dst, u64 cap) {
  const DagView * d = st->dag;
  u32 ns = d->n_sorts; u32 nsy = st->orig_n_syms; u32 nn = d->n_nodes; u32 np = d->n_pool;
  u32 nl = st->n_prob_lits; u32 na = st->n_prob_asserts; u32 ndt = st->n_prob_dt;
  u64 p_bytes = (static_cast<u64>(np) * 4ULL + 7ULL) & (~7ULL);
  u64 a_bytes = (static_cast<u64>(na) * 4ULL + 7ULL) & (~7ULL);
  u64 d_bytes = (static_cast<u64>(ndt) * 4ULL + 7ULL) & (~7ULL);
  u64 tot = 64ULL + static_cast<u64>(ns) * 16ULL + static_cast<u64>(nsy) * 16ULL +
            static_cast<u64>(nn) * 16ULL + p_bytes + static_cast<u64>(nl) * 8ULL +
            a_bytes + d_bytes;
  if (tot > cap) { return 0ULL; }
  for (u64 z = 0ULL; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  cd_wr32(dst, 0ULL, 0x31435043u); cd_wr32(dst, 4ULL, 1u);
  cd_wr32(dst, 8ULL, ns);  cd_wr32(dst, 12ULL, nsy); cd_wr32(dst, 16ULL, nn);
  cd_wr32(dst, 20ULL, np); cd_wr32(dst, 24ULL, nl);  cd_wr32(dst, 28ULL, na);
  cd_wr32(dst, 36ULL, ndt); cd_wr32(dst, 40ULL, static_cast<u32>(tot));
  u64 cur = 64ULL;
  for (u32 i = 0u; i < ns; i = i + 1u) {
    cd_wr32(dst, cur, d->sorts[i].self); cd_wr32(dst, cur + 4ULL, d->sorts[i].kind);
    cd_wr32(dst, cur + 8ULL, d->sorts[i].a); cd_wr32(dst, cur + 12ULL, d->sorts[i].b);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    cd_wr32(dst, cur, d->syms[i].self); cd_wr32(dst, cur + 4ULL, d->syms[i].kind_arity);
    cd_wr32(dst, cur + 8ULL, d->syms[i].ret_sort); cd_wr32(dst, cur + 12ULL, d->syms[i].pool_off);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    cd_wr32(dst, cur, d->nodes[i].a0); cd_wr32(dst, cur + 4ULL, d->nodes[i].a1);
    cd_wr32(dst, cur + 8ULL, d->nodes[i].op_ar); cd_wr32(dst, cur + 12ULL, d->nodes[i].sort_id);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < np; i = i + 1u) { cd_wr32(dst, cur + i * 4ULL, d->pool[i]); }
  cur = cur + p_bytes;
  for (u32 i = 0u; i < nl; i = i + 1u) { cd_wr64(dst, cur + i * 8ULL, st->prob_lits[i]); }
  cur = cur + static_cast<u64>(nl) * 8ULL;
  for (u32 i = 0u; i < na; i = i + 1u) { cd_wr32(dst, cur + i * 4ULL, st->prob_asserts[i]); }
  cur = cur + a_bytes;
  for (u32 i = 0u; i < ndt; i = i + 1u) { cd_wr32(dst, cur + i * 4ULL, st->prob_dt[i]); }
  return tot;
}

static u64 cd_emit_uf_dt_model(CdclTState * st, u8 * dst, u64 cap) {
  if (cap < 32ULL) { return 0ULL; }
  const DagView * d = st->dag; const Egraph * eg = st->eg;
  u32 magic = (st->dq->n_dt_sorts > 0u) ? DTMD_MAGIC_U32 : UFMD_MAGIC_U32;
  u64 pos = 16ULL; u32 n_ent = 0u;
  if (magic == DTMD_MAGIC_U32) {
    u32 n_cls = 0u;
    for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
      if (eg_find(eg, e) == e) { n_cls = n_cls + 1u; }
    }
    if (pos + 8ULL + static_cast<u64>(n_cls) * 16ULL > cap) { return 0ULL; }
    cd_wr32(dst, pos, n_cls); cd_wr32(dst, pos + 4ULL, 0u); pos = pos + 8ULL;
    for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
      if (eg_find(eg, e) != e) { continue; }
      u32 csym = CPC_NONE_ID; u32 c_eid = e; u32 cur = e; u32 g = 0u;
      while (g <= eg->n_terms) {
        g = g + 1u; u32 ci = dt_eid_ctor_idx(st->dq, eg, cur);
        if (ci != CPC_NONE_ID) { csym = st->dq->dt_ctors[ci].ctor_sym; c_eid = cur; break; }
        cur = eg->class_next[cur]; if (cur == e) { break; }
      }
      u32 tid = eg->node_term[e]; u32 sid = (tid < d->n_nodes) ? d->nodes[tid].sort_id : 0u;
      u32 car = (csym != CPC_NONE_ID) ? eg->node_arity[c_eid] : 0u;
      if (pos + 16ULL + static_cast<u64>(car) * 4ULL > cap) { return 0ULL; }
      cd_wr32(dst, pos, e); cd_wr32(dst, pos + 4ULL, sid);
      cd_wr32(dst, pos + 8ULL, csym); cd_wr32(dst, pos + 12ULL, car); pos = pos + 16ULL;
      for (u32 j = 0u; j < car; j = j + 1u) {
        u32 ae = eg_find(eg, eg->arg_pool[eg->node_args_off[c_eid] + j]);
        cd_wr32(dst, pos, ae); pos = pos + 4ULL;
      }
    }
    u64 ap = (pos + 7ULL) & (~7ULL);
    for (u64 z = pos; z < ap && z < cap; z = z + 1ULL) { dst[z] = 0u; }
    pos = ap;
  }
  for (u32 s = 0u; s < st->orig_n_syms; s = s + 1u) {
    SymRec const & sy = d->syms[s];
    if (sym_kind(sy) != SYM_FUN) { continue; }
    u32 ar = sym_arity(sy);
    if (ar == 0u) {
      if (pos + 16ULL > cap) { return 0ULL; }
      if (sy.ret_sort == d->bool_sort) {
        u32 bval = 0u;
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            u32 v = (t < eg->cap_dag_terms) ? st->term_to_var[t] : 0u;
            if (v > 0u && st->assignments[v] > 0) { bval = 1u; }
            break;
          }
        }
        cd_wr32(dst, pos, s); cd_wr32(dst, pos + 4ULL, 0u);
        cd_wr32(dst, pos + 8ULL, bval); cd_wr32(dst, pos + 12ULL, 0u);
      } else {
        u32 rep = 0u;
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            if (t < eg->cap_dag_terms && eg->term_to_eid[t] != CPC_NONE_ID) {
              rep = eg_find(eg, eg->term_to_eid[t]);
            }
            break;
          }
        }
        cd_wr32(dst, pos, s); cd_wr32(dst, pos + 4ULL, 1u);
        cd_wr32(dst, pos + 8ULL, rep); cd_wr32(dst, pos + 12ULL, sy.ret_sort);
      }
      pos = pos + 16ULL; n_ent = n_ent + 1u;
    } else {
      u32 nrows = 0u;
      for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
        if (eg->node_sym[e] == s && eg->node_arity[e] == ar) { nrows = nrows + 1u; }
      }
      u64 rbytes = static_cast<u64>(nrows) * static_cast<u64>(ar + 1u) * 4ULL;
      u64 abytes = (rbytes + 7ULL) & (~7ULL);
      if (pos + 16ULL + abytes > cap) { return 0ULL; }
      cd_wr32(dst, pos, s); cd_wr32(dst, pos + 4ULL, 2u);
      cd_wr32(dst, pos + 8ULL, ar | (nrows << 16u)); cd_wr32(dst, pos + 12ULL, sy.ret_sort);
      pos = pos + 16ULL; u64 rstart = pos;
      for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
        if (eg->node_sym[e] != s || eg->node_arity[e] != ar) { continue; }
        for (u32 j = 0u; j < ar; j = j + 1u) {
          cd_wr32(dst, pos, eg_find(eg, eg->arg_pool[eg->node_args_off[e] + j])); pos = pos + 4ULL;
        }
        u32 res = eg_find(eg, e);
        if (sy.ret_sort == d->bool_sort) {
          u32 et = eg->node_term[e];
          u32 bv = (et < eg->cap_dag_terms) ? st->term_to_var[et] : 0u;
          res = (bv > 0u && st->assignments[bv] > 0) ? 1u : 0u;
        }
        cd_wr32(dst, pos, res); pos = pos + 4ULL;
      }
      for (u64 z = pos; z < rstart + abytes; z = z + 1ULL) { dst[z] = 0u; }
      pos = rstart + abytes; n_ent = n_ent + 1u;
    }
  }
  u64 tot = (pos + 7ULL) & (~7ULL);
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  cd_wr32(dst, 0ULL, magic); cd_wr32(dst, 4ULL, 1u);
  cd_wr32(dst, 8ULL, n_ent); cd_wr32(dst, 12ULL, static_cast<u32>(tot));
  return tot;
}

static u64 cd_solve_prob_annot_core(const u8 * prob_ptr, u64 prob_len_and_it,
                                    const u8 * annot_ptr, u64 annot_len,
                                    u8 * out_ptr, u64 out_and_work_h) {
  if (prob_ptr == nullptr || out_ptr == nullptr || out_and_work_h == 0ULL) { return SOLVE_UNKNOWN; }
  u64 prob_len = prob_len_and_it & 0xFFFFFFFFULL;
  u32 max_it = static_cast<u32>(prob_len_and_it >> 32ULL);
  u64 * wh = reinterpret_cast<u64 *>(out_and_work_h);
  u64 out_cap = wh[0]; u8 * work_ptr = reinterpret_cast<u8 *>(wh[1]); u64 work_cap = wh[2];
  if (out_cap < 128ULL || work_ptr == nullptr || work_cap < 262144ULL) { return SOLVE_UNKNOWN; }
  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { out_ptr[i] = 0u; }
  u32 nn_est = (prob_len >= 64ULL) ? (static_cast<u32>(prob_ptr[16]) |
    (static_cast<u32>(prob_ptr[17]) << 8u) | (static_cast<u32>(prob_ptr[18]) << 16u)) : 128u;
  u32 cap_t = nn_est + 256u; if (cap_t < 256u) { cap_t = 256u; }
  u32 cap_v = cap_t * 4u; u32 cap_c = cap_v * 4u;
  u64 st_h = sundance_cdclt_init(work_ptr, work_cap, cap_t, cap_v, cap_c);
  if (st_h == 0ULL) { return SOLVE_UNKNOWN; }
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  if (!cdclt_load_prob_bytes(st, prob_ptr, prob_len, annot_ptr, annot_len)) {
    return SOLVE_UNKNOWN;
  }
  u64 v = sundance_cdclt_solve(st_h, max_it);
  if (v != SOLVE_SAT && v != SOLVE_UNSAT) { return SOLVE_UNKNOWN; }
  u64 plen = cd_serialize_out_prob(st, out_ptr + 32ULL, out_cap - 32ULL);
  if (plen == 0ULL) { return SOLVE_UNKNOWN; }
  u64 pay_off = (32ULL + plen + 7ULL) & (~7ULL);
  if (pay_off >= out_cap) { return SOLVE_UNKNOWN; }
  for (u64 z = 32ULL + plen; z < pay_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  u64 pay_len = (v == SOLVE_SAT)
                  ? cd_emit_uf_dt_model(st, out_ptr + pay_off, out_cap - pay_off)
                  : cd_emit_unsat_cpcp(st, out_ptr + pay_off, out_cap - pay_off);
  if (pay_len == 0ULL) { return SOLVE_UNKNOWN; }
  cd_wr32(out_ptr, 0ULL,  SCPR_MAGIC_U32);
  cd_wr32(out_ptr, 4ULL,  static_cast<u32>(v));
  cd_wr32(out_ptr, 8ULL,  32u);
  cd_wr32(out_ptr, 12ULL, static_cast<u32>(plen));
  cd_wr32(out_ptr, 16ULL, static_cast<u32>(pay_off));
  cd_wr32(out_ptr, 20ULL, static_cast<u32>(pay_len));
  cd_wr32(out_ptr, 24ULL, (v == SOLVE_UNSAT) ? st->n_steps : 0u);
  cd_wr32(out_ptr, 28ULL, (v == SOLVE_UNSAT) ? 1u : 0u);
  return v;
}

extern \"C\" u64 sundance_cdclt_solve_prob_bytes(const u8 * prob_ptr, u64 prob_len_and_it,
                                                 u8 * out_ptr, u64 out_cap,
                                                 u8 * work_ptr, u64 work_cap) {
  if (work_ptr == nullptr || work_cap < 262144ULL + 32ULL) { return SOLVE_UNKNOWN; }
  u64 waddr = (reinterpret_cast<u64>(work_ptr) + 7ULL) & (~7ULL);
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  u64 * hdr3 = reinterpret_cast<u64 *>(waddr);
  hdr3[0] = out_cap; hdr3[1] = waddr + 32ULL; hdr3[2] = work_cap - pad - 32ULL;
  return cd_solve_prob_annot_core(prob_ptr, prob_len_and_it, nullptr, 0ULL, out_ptr, waddr);
}

extern \"C\" u64 sundance_cdclt_solve_fe_bytes(const u8 * fe_ptr, u64 fe_len_and_it,
                                               u8 * out_ptr, u64 out_cap,
                                               u8 * work_ptr, u64 work_cap) {
  u64 fe_len = fe_len_and_it & 0xFFFFFFFFULL;
  u64 it_hi = fe_len_and_it & 0xFFFFFFFF00000000ULL;
  if (fe_ptr == nullptr || fe_len < 104ULL || work_ptr == nullptr ||
      work_cap < 262144ULL + 32ULL) { return SOLVE_UNKNOWN; }
  u32 ok = static_cast<u32>(fe_ptr[0]) | (static_cast<u32>(fe_ptr[1]) << 8u);
  u32 poff = static_cast<u32>(fe_ptr[48]) | (static_cast<u32>(fe_ptr[49]) << 8u) |
             (static_cast<u32>(fe_ptr[50]) << 16u) | (static_cast<u32>(fe_ptr[51]) << 24u);
  u32 plen = static_cast<u32>(fe_ptr[52]) | (static_cast<u32>(fe_ptr[53]) << 8u) |
             (static_cast<u32>(fe_ptr[54]) << 16u) | (static_cast<u32>(fe_ptr[55]) << 24u);
  u32 aoff = static_cast<u32>(fe_ptr[100]) | (static_cast<u32>(fe_ptr[101]) << 8u) |
             (static_cast<u32>(fe_ptr[102]) << 16u) | (static_cast<u32>(fe_ptr[103]) << 24u);
  if (ok != 1u || static_cast<u64>(poff) + static_cast<u64>(plen) > fe_len) {
    return SOLVE_UNKNOWN;
  }
  const u8 * aptr = (aoff > 0u && static_cast<u64>(aoff) < fe_len) ? (fe_ptr + aoff) : nullptr;
  u64 alen = (aptr != nullptr) ? (fe_len - static_cast<u64>(aoff)) : 0ULL;
  u64 waddr = (reinterpret_cast<u64>(work_ptr) + 7ULL) & (~7ULL);
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  u64 * hdr3 = reinterpret_cast<u64 *>(waddr);
  hdr3[0] = out_cap; hdr3[1] = waddr + 32ULL; hdr3[2] = work_cap - pad - 32ULL;
  return cd_solve_prob_annot_core(fe_ptr + poff, static_cast<u64>(plen) | it_hi,
                                  aptr, alen, out_ptr, waddr);
}

} // namespace sundance
"

/-- Functions elaborated in `Sundance.Src.CdclT`. -/
def cdclt_fns : List Fn :=
  cdclt_base_fns ++ cdclt_cpcp_core_fns ++ cdclt_coord_fns ++
  cdclt_solver_fns ++ cdclt_prob_load_fns ++ cdclt_cpcp_lrat_fns ++ cdclt_cpcp_out_fns

/-- Complete topological function list across all 5 `P1-3` `C0++` modules. -/
def cdclTFullFns : List Fn :=
  egraph_fns ++ proof_forest_fns ++ ematch_fns ++ dt_quant_fns ++ cdclt_fns

/-- Closed acyclic `LeanQbe.T.Module` linking all 5 `P1-3` `C0++` modules (`0` externs). -/
def cdclTFullModule : LeanQbe.T.Module :=
  { fns := cdclTFullFns, externs := [], exits := [] }

end

#guard cdclTFullModule.checkAcyclic == true
#guard cdclTFullModule.externs.isEmpty
#guard cdclTFullModule.exits.isEmpty
#guard (cdclTFullFns.map Fn.name).eraseDups.length == cdclTFullFns.length
#guard cdclt_fns.all (fun f => f.as.length <= 6)

public section

theorem cdclt_fns_wf : ∀ f ∈ cdclt_fns, f.Wf := fun f hf => by
  simp only [cdclt_fns, List.mem_append] at hf
  rcases hf with (((((h | h) | h) | h) | h) | h) | h
  · exact cdclt_base_fns_wf f h
  · exact cdclt_cpcp_core_fns_wf f h
  · exact cdclt_coord_fns_wf f h
  · exact cdclt_solver_fns_wf f h
  · exact cdclt_prob_load_fns_wf f h
  · exact cdclt_cpcp_lrat_fns_wf f h
  · exact cdclt_cpcp_out_fns_wf f h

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
