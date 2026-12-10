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
public import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ProofForest
meta import LeanQbe.T.Examples.Sundance.Src.Ematch
meta import LeanQbe.T.Examples.Sundance.Src.DtQuant
meta import LeanQbe.T.Examples.Sundance.Src.ArrayTheory

/-!
# `Sundance.Src.CdclTBase`: CDCL(T) State, `CPCP`/`CC01` Core & Theory Callbacks (`CdclT` Part 1)

Shared `sundance_p1_3_cdclt.hpp` state header, state/literal interning (`cdclt_base`),
`CPCP` Tseitin + UF/DT/QI step emitters (`cdclt_cpcp_core`), and IPASIR-UP theory-propagator
callbacks (`cdclt_coord`).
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
#include \"sundance_p1_3_array.hpp\"

namespace sundance {

static constexpr u32 ATOM_BOOL      = 0u;
static constexpr u32 ATOM_EQ        = 1u;
static constexpr u32 ATOM_DT_TESTER = 2u;
static constexpr u32 ATOM_QUANT     = 3u;
static constexpr u32 ATOM_DISEQ     = 4u;
static constexpr u32 OP_INT_NEG     = 0x0005u;
static constexpr u32 OP_XOR         = 0x000Bu;
static constexpr u32 STEP_SUB_LFK   = 0x0084u;
static constexpr u64 LFK1_MAGIC_U64 = 0x314B464CULL;
static constexpr u32 UFMD_MAGIC_U32 = 0x444D4655u;
static constexpr u32 DTMD_MAGIC_U32 = 0x444D5444u;
static constexpr u32 SCPR_MAGIC_U32 = 0x52504353u;

struct AtomInfo { u32 kind; u32 lhs_eid; u32 rhs_or_ctor; u32 term_id; };
_Static_assert(sizeof(AtomInfo) == 16, \"AtomInfo must be 16B\");

struct CdclTState {
  ArenaBump arena;
  DagView * dag; Egraph * eg; ProofForest * pf; EmatchEngine * em;
  DtQuantEngine * dq; ArrayTheoryEngine * at;
  AtomInfo * atoms; u32 * term_to_var; i32 * assignments; u8 * tseitin_done; i32 * tseitin_lits;
  i32 * ext_lits; u32 ext_read_pos, ext_write_pos, cap_ext_lits;
  u32 * step_words; u8 * aux_bytes; u32 * cc01_offs, * cc01_lens;
  i32 * scratch_lits; u32 * scratch_tids;
  i32 * cdb_lits; u32 * cdb_offs, * cdb_lens; i32 * sat_trail; u32 * sat_level_lim;
  u32 * var_level, * var_reason; u8 * seen_var; i32 * learnt_buf;
  u32 * w_head, * w_next, * var_act; i8 * saved_phase;
  u32 n_vars, cap_vars, decision_level, max_levels;
  u32 n_steps, n_step_words, cap_step_words, n_aux_bytes, cap_aux_bytes;
  u32 n_cc01_blobs, cap_cc01_blobs, n_clauses, cap_clauses, n_cdb_lits, cap_cdb_lits;
  u32 trail_len, trail_notified, root_unsat;
  u32 qhead, act_inc, restart_lim, confl_since_rst, theory_incomplete;
  u64 stat_conflicts, stat_decisions, stat_propagations;
  u32 cpcp_mode, cpcp_failed, saw_top_false, top_false_steps, top_false_words;
  u32 orig_n_syms, orig_n_nodes;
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
void cdclt_flush_arr_lemmas(CdclTState * st);
bool cdclt_materialize_one_qi(CdclTState * st);
void cdclt_notify_assignment(CdclTState * st, i32 lit);
bool cdclt_notify_new_level(CdclTState * st);
void cdclt_notify_backtrack(CdclTState * st, u32 target_lvl);
i32 cdclt_cb_decide(const CdclTState * st);
bool cdclt_cb_check_found_model(CdclTState * st);

bool cdclt_cpcp_add_base_cl(CdclTState * st, const i32 * lits, u32 nl);
u32  cdclt_cpcp_mk_pooled_or(DagView * d, const u32 * lits, u32 n_lits);
i32  cdclt_cpcp_pos_lit(CdclTState * st, u32 tid);
i32  cdclt_cpcp_tseitin_encode(CdclTState * st, u32 root_tid);
void cdclt_cpcp_record_uf(CdclTState * st);
void cdclt_cpcp_flush_dt(CdclTState * st);
void cdclt_cpcp_flush_arr(CdclTState * st);
bool cdclt_cpcp_materialize_qi(CdclTState * st);
u32  cdclt_cpcp_dt_split_or(CdclTState * st, u32 n_ctors);
bool cdclt_cpcp_check_ext(CdclTState * st);
void cdclt_cpcp_attach_annots(CdclTState * st, u32 quant_tid, u32 qidx);
bool cdclt_load_prob_bytes(CdclTState * st, const u8 * prob_ptr, u64 prob_len,
                           const u8 * annot_ptr, u64 annot_len);
u64  cd_emit_unsat_cpcp(CdclTState * st, u8 * out_cert, u64 out_cap);

static inline void cdclt_queue_ext_unit(CdclTState * st, i32 lit) {
  if (lit == 0) { st->root_unsat = 1u; return; }
  if (2u > st->cap_ext_lits - st->ext_write_pos) { st->theory_incomplete = 1u; return; }
  u32 w = st->ext_write_pos;
  st->ext_lits[w] = lit; st->ext_lits[w + 1u] = 0; st->ext_write_pos = w + 2u;
}

static inline u32 cdclt_mk_not(DagView * d, u32 t) {
  return dag_mk_node(d, OP_NOT, AR_INLINE1, t, 0u, d->bool_sort);
}
static inline u32 cdclt_mk_or2(DagView * d, u32 a, u32 b) {
  return dag_mk_node(d, OP_OR, AR_INLINE2, a, b, d->bool_sort);
}
static inline u32 cdclt_mk_or3(CdclTState * st, u32 a, u32 b, u32 c) {
  st->u32_scr[12] = a; st->u32_scr[13] = b; st->u32_scr[14] = c;
  return cdclt_cpcp_mk_pooled_or(st->dag, &st->u32_scr[12], 3u);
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
  st->at = reinterpret_cast<ArrayTheoryEngine *>(
      st->arena.alloc_bytes(sizeof(ArrayTheoryEngine), 8ULL));
  if (st->dag == nullptr || st->eg == nullptr || st->pf == nullptr ||
      st->em == nullptr || st->dq == nullptr || st->at == nullptr) {
    return false;
  }
  if (!dag_init(st->dag, &st->arena, 32u, cap_terms * 2u, cap_dag, cap_dag * 4u)) { return false; }
  if (!eg_init(st->eg, &st->arena, cap_terms, cap_dag, max_lvls)) { return false; }
  if (!pf_init(st->pf, &st->arena, cap_terms, max_lvls)) { return false; }
  u32 cap_trigs = (cap_terms >= 256u) ? 512u : 64u;
  u32 cap_em = (cap_terms >= 256u)
                 ? ((cap_terms * 2u > 1024u) ? ((cap_terms * 2u > 4096u) ? 4096u : cap_terms * 2u)
                                             : 1024u)
                 : 256u;
  if (!ematch_init(st->em, &st->arena, cap_terms * 2u, cap_trigs, cap_em, cap_dag)) {
    return false;
  }
  if (!dtq_init(st->dq, &st->arena, cap_terms, cap_dag, max_lvls)) { return false; }
  st->dq->dag = st->dag;
  if (!arr_init(st->at, &st->arena, st->dag, cap_terms, max_lvls)) { return false; }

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
  st->w_head = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 8ULL, 4ULL));
  st->w_next = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_clauses * 8ULL, 4ULL));
  st->var_act = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 4ULL, 4ULL));
  st->saved_phase = reinterpret_cast<i8 *>(st->arena.alloc_bytes(cap_vars + 1u, 1ULL));

  if (st->atoms == nullptr || st->term_to_var == nullptr || st->assignments == nullptr ||
      st->tseitin_done == nullptr || st->tseitin_lits == nullptr ||
      st->ext_lits == nullptr || st->step_words == nullptr || st->aux_bytes == nullptr ||
      st->cc01_offs == nullptr || st->cc01_lens == nullptr || st->scratch_lits == nullptr ||
      st->scratch_tids == nullptr || st->cdb_lits == nullptr || st->cdb_offs == nullptr ||
      st->cdb_lens == nullptr || st->sat_trail == nullptr || st->sat_level_lim == nullptr ||
      st->var_level == nullptr || st->var_reason == nullptr || st->seen_var == nullptr ||
      st->learnt_buf == nullptr || st->w_head == nullptr || st->w_next == nullptr ||
      st->var_act == nullptr || st->saved_phase == nullptr) {
    return false;
  }

  for (u32 i = 0u; i < (cap_vars + 1u) * 2u; i = i + 1u) { st->w_head[i] = CPC_NONE_ID; }
  for (u32 i = 0u; i <= cap_vars; i = i + 1u) {
    st->var_act[i] = 0u; st->saved_phase[i] = static_cast<i8>(0);
  }
  st->n_vars = 0u; st->cap_vars = cap_vars; st->decision_level = 0u; st->max_levels = max_lvls;
  st->ext_read_pos = 0u; st->ext_write_pos = 0u; st->cap_ext_lits = cap_ext;
  st->n_steps = 0u; st->n_step_words = 0u; st->cap_step_words = cap_steps_w;
  st->n_aux_bytes = 0u; st->cap_aux_bytes = cap_aux;
  st->n_cc01_blobs = 0u; st->cap_cc01_blobs = cap_cc_blobs;
  st->n_clauses = 0u; st->cap_clauses = cap_clauses;
  st->n_cdb_lits = 0u; st->cap_cdb_lits = cap_cdb_l;
  st->trail_len = 0u; st->trail_notified = 0u; st->root_unsat = 0u;
  st->qhead = 0u; st->act_inc = 1024u; st->restart_lim = 128u;
  st->confl_since_rst = 0u; st->theory_incomplete = 0u;
  st->stat_conflicts = 0ULL; st->stat_decisions = 0ULL; st->stat_propagations = 0ULL;
  return true;
}

i32 cdclt_new_var(CdclTState * st, u32 kind, u32 lhs_eid, u32 rhs_or_ctor, u32 term_id) {
  if (term_id != CPC_NONE_ID && term_id < st->eg->cap_dag_terms) {
    u32 ex = st->term_to_var[term_id]; if (ex != 0u) { return static_cast<i32>(ex); }
  }
  if (st->n_vars >= st->cap_vars) { st->theory_incomplete = 1u; return 0; }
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
      app_tid = dag_mk_node(st->dag, OP_DT_TESTER, AR_INLINE2,
                            st->dq->dt_ctors[ctor_idx].ctor_sym, t_tid, st->dag->bool_sort);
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
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { st->theory_incomplete = 1u; return 0; }
    i32 v = cdclt_mk_eq_lit_eids(st, le, re);
    return sign * v;
  }
  if (op == OP_DISTINCT && ar == AR_INLINE2) {
    u32 le = eg_import_dag_term(st->eg, st->dag, nd.a0);
    u32 re = eg_import_dag_term(st->eg, st->dag, nd.a1);
    pf_sync_from_egraph(st->pf, st->eg);
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { st->theory_incomplete = 1u; return 0; }
    i32 v = cdclt_mk_eq_lit_eids(st, le, re);
    return -sign * v;
  }
  if (op == OP_DT_TESTER && ar == AR_INLINE2) {
    for (u32 c = 0u; c < st->dq->n_dt_ctors; c = c + 1u) {
      if (st->dq->dt_ctors[c].ctor_sym == nd.a0) {
        u32 teid = eg_import_dag_term(st->eg, st->dag, nd.a1);
        pf_sync_from_egraph(st->pf, st->eg);
        if (teid == CPC_NONE_ID) { st->theory_incomplete = 1u; return 0; }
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
        if (teid == CPC_NONE_ID) { st->theory_incomplete = 1u; return 0; }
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
      else { st->theory_incomplete = 1u; }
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
  if (n_lits + 1u > st->cap_ext_lits - st->ext_write_pos) {
    st->theory_incomplete = 1u;
    return;
  }
  u32 w = st->ext_write_pos;
  for (u32 i = 0u; i < n_lits; i = i + 1u) { st->ext_lits[w + i] = lits[i]; }
  st->ext_lits[w + n_lits] = 0; st->ext_write_pos = w + n_lits + 1u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_cpcp_tseitin "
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
  if (n_lits == 2u) { return cdclt_mk_or2(d, lits[0], lits[1]); }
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

i32 cdclt_cpcp_pos_lit(CdclTState * st, u32 tid) {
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
      nnt == CPC_NONE_ID) { st->cpcp_failed = 1u; st->theory_incomplete = 1u; return 0; }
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
  if (op == OP_DISTINCT && ar == AR_POOLED && nd.a1 >= 2u && nd.a1 <= 32u) {
    u32 k = nd.a1; u32 npairs = (k * (k - 1u)) >> 1u;
    if (npairs + 1u > st->cap_vars) { st->theory_incomplete = 1u; return false; }
    i32 gv = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
    if (gv == 0) { return false; }
    st->cpcp_failed = 1u;
    st->scratch_lits[0u] = gv; u32 bw = 1u;
    for (u32 i = 0u; i < k; i = i + 1u) {
      u32 ei = eg_import_dag_term(st->eg, d, d->pool[nd.a0 + i]);
      if (ei == CPC_NONE_ID) { st->theory_incomplete = 1u; return false; }
      for (u32 j = i + 1u; j < k; j = j + 1u) {
        u32 ej = eg_import_dag_term(st->eg, d, d->pool[nd.a0 + j]);
        pf_sync_from_egraph(st->pf, st->eg);
        if (ej == CPC_NONE_ID) { st->theory_incomplete = 1u; return false; }
        i32 eql = cdclt_mk_eq_lit_eids(st, ei, ej);
        if (eql == 0) { st->theory_incomplete = 1u; return false; }
        st->i32_scr[0] = -gv; st->i32_scr[1] = -eql;
        cdclt_queue_ext_clause(st, st->i32_scr, 2u);
        st->scratch_lits[bw] = eql; bw = bw + 1u;
      }
    }
    cdclt_queue_ext_clause(st, st->scratch_lits, bw);
    st->tseitin_lits[sub] = gv; return true;
  }
  i32 al = cdclt_intern_formula_lit(st, sub);
  st->tseitin_lits[sub] = al; return al != 0;
}

i32 cdclt_cpcp_tseitin_encode(CdclTState * st, u32 root_tid) {
  DagView * d = st->dag;
  if (root_tid >= d->n_nodes || root_tid >= st->eg->cap_dag_terms) {
    st->theory_incomplete = 1u; return 0;
  }
  if (st->tseitin_done[root_tid] == static_cast<u8>(2u)) { return st->tseitin_lits[root_tid]; }
  st->scratch_tids[0] = root_tid; u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 u = st->scratch_tids[sp];
    if (st->tseitin_done[u] != static_cast<u8>(0u)) { continue; }
    st->tseitin_done[u] = static_cast<u8>(1u);
    NodeRec const & nd = d->nodes[u]; u32 op = node_op(nd); u32 ar = node_ar(nd);
    if (op == OP_NOT && ar == AR_INLINE1) {
      if (st->tseitin_done[nd.a0] == 0u) {
        if (sp < st->cap_vars) { st->scratch_tids[sp] = nd.a0; sp = sp + 1u; }
        else { st->theory_incomplete = 1u; }
      }
    } else if (((op == OP_AND || op == OP_OR || op == OP_IMPLIES || op == OP_XOR) &&
                ar == AR_INLINE2) ||
               (op == OP_EQ && ar == AR_INLINE2 && d->nodes[nd.a0].sort_id == d->bool_sort)) {
      if (st->tseitin_done[nd.a0] == 0u) {
        if (sp < st->cap_vars) { st->scratch_tids[sp] = nd.a0; sp = sp + 1u; }
        else { st->theory_incomplete = 1u; }
      }
      if (st->tseitin_done[nd.a1] == 0u) {
        if (sp < st->cap_vars) { st->scratch_tids[sp] = nd.a1; sp = sp + 1u; }
        else { st->theory_incomplete = 1u; }
      }
    } else if (((op == OP_AND || op == OP_OR) && ar == AR_POOLED) ||
               (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u && nd.sort_id == d->bool_sort)) {
      for (u32 j = 0u; j < nd.a1; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (st->tseitin_done[c] == 0u) {
          if (sp < st->cap_vars) { st->scratch_tids[sp] = c; sp = sp + 1u; }
          else { st->theory_incomplete = 1u; }
        }
      }
    }
  }
  for (u32 sub = 0u; sub <= root_tid; sub = sub + 1u) {
    if (st->tseitin_done[sub] != static_cast<u8>(1u)) { continue; }
    if (!cdclt_cpcp_encode_gate(st, sub)) {
      st->cpcp_failed = 1u; st->theory_incomplete = 1u; return 0;
    }
    st->tseitin_done[sub] = static_cast<u8>(2u);
  }
  return st->tseitin_lits[root_tid];
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_cpcp_theory "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static bool cdclt_th_emit_cl(CdclTState * st, u32 opc, u32 concl, const i32 * lits, u32 nl) {
  if (concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  cdclt_emit_step(st, opc, concl, nullptr, 0u);
  cdclt_cpcp_add_base_cl(st, lits, nl);
  cdclt_queue_ext_clause(st, lits, nl);
  return true;
}
static bool cdclt_th_cl2(CdclTState * st, u32 opc, u32 concl, i32 a, i32 b) {
  st->i32_scr[0] = a; st->i32_scr[1] = b;
  return cdclt_th_emit_cl(st, opc, concl, st->i32_scr, 2u);
}
static bool cdclt_th_cl3(CdclTState * st, u32 opc, u32 concl, i32 a, i32 b, i32 c) {
  st->i32_scr[0] = a; st->i32_scr[1] = b; st->i32_scr[2] = c;
  return cdclt_th_emit_cl(st, opc, concl, st->i32_scr, 3u);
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
    i32 el = st->pf->out_eq_lit[k]; if (el == 0) { continue; }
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
      st->scratch_lits[clen] = mode_diseq ? -tail_lit : tail_lit;
      clen = clen + 1u; concl_clen = clen;
    }
  }
  u32 concl = cdclt_cpcp_lits_to_or(st, st->scratch_lits, concl_clen);
  if (concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  u32 np = (prem_id != CPC_NONE_ID) ? 1u : 0u;
  if (4u + np + 4u > st->cap_step_words - st->n_step_words) { st->cpcp_failed = 1u; return false; }
  u32 off = st->n_step_words;
  st->step_words[off] = STEP_SUB_CC; st->step_words[off + 1u] = concl;
  st->step_words[off + 2u] = np;     st->step_words[off + 3u] = 4u;
  if (np == 1u) { st->step_words[off + 4u] = prem_id; }
  st->step_words[off + 4u + np] = cc_off;  st->step_words[off + 5u + np] = cc_len;
  st->step_words[off + 6u + np] = map_off; st->step_words[off + 7u + np] = n_cc;
  st->n_step_words = off + 8u + np; st->n_steps = st->n_steps + 1u;
  if (concl == st->dag->false_term && st->saw_top_false == 0u) {
    st->saw_top_false = 1u;
    st->top_false_steps = st->n_steps; st->top_false_words = st->n_step_words;
  }
  cdclt_cpcp_add_base_cl(st, st->scratch_lits, clen);
  cdclt_queue_ext_clause(st, st->scratch_lits, clen); return true;
}

static i32 cdclt_mk_eq_ordered(CdclTState * st, u32 u_eid, u32 v_eid, u32 ut, u32 vt) {
  u32 eq_tid = dag_mk_node(st->dag, OP_EQ, AR_INLINE2, ut, vt, st->dag->bool_sort);
  return (eq_tid == CPC_NONE_ID) ? 0 : cdclt_new_var(st, ATOM_EQ, u_eid, v_eid, eq_tid);
}

static constexpr i64 CDCLT_BAD_I64 = 0x7FFFFFFFFFFFFFFFLL;

static i64 cdclt_read_int_i64(const CdclTState * st, u32 tid) {
  const DagView * d = st->dag;
  if (tid >= d->n_nodes) { return CDCLT_BAD_I64; }
  NodeRec const & nd = d->nodes[tid]; u32 op = node_op(nd);
  if (nd.sort_id >= d->n_sorts || d->sorts[nd.sort_id].kind != SORT_INT) { return CDCLT_BAD_I64; }
  if ((op != OP_INT_POS && op != OP_INT_NEG) || node_ar(nd) != AR_LITERAL) { return CDCLT_BAD_I64; }
  if (nd.a1 == 0u) { return (op == OP_INT_NEG) ? CDCLT_BAD_I64 : 0LL; }
  if (nd.a1 != 1u || st->prob_lits == nullptr || nd.a0 >= st->n_prob_lits) { return CDCLT_BAD_I64; }
  u64 limb = st->prob_lits[nd.a0];
  if (limb >= 0x0008000000000000ULL) { return CDCLT_BAD_I64; }
  return (op == OP_INT_NEG) ? -static_cast<i64>(limb) : static_cast<i64>(limb);
}

static void cdclt_wr_u64_le(u8 * p, u64 off, u64 v) {
  for (u64 b = 0ULL; b < 8ULL; b = b + 1ULL) {
    p[off + b] = static_cast<u8>((v >> (b * 8ULL)) & 0xFFULL);
  }
}
static bool cdclt_emit_int_const_neq_lfk(CdclTState * st, u32 eq_tid, i32 eq_v) {
  const DagView * d = st->dag;
  if (eq_v <= 0 || eq_tid >= d->n_nodes) { return false; }
  i64 ca = cdclt_read_int_i64(st, d->nodes[eq_tid].a0);
  i64 cb = cdclt_read_int_i64(st, d->nodes[eq_tid].a1);
  if (ca == CDCLT_BAD_I64 || cb == CDCLT_BAD_I64 || ca == cb) { return false; }
  i64 diff = ca - cb; u64 abs_d = static_cast<u64>((diff > 0LL) ? diff : -diff);
  u32 neq_tid = cdclt_mk_not(st->dag, eq_tid); u32 lp_off = (st->n_aux_bytes + 7u) & (~7u);
  if (neq_tid == CPC_NONE_ID || lp_off + 104u > st->cap_aux_bytes) { return false; }
  for (u32 b = st->n_aux_bytes; b < lp_off + 104u; b = b + 1u) { st->aux_bytes[b] = 0u; }
  u8 * p = st->aux_bytes + lp_off;
  cdclt_wr_u64_le(p, 0ULL,  LFK1_MAGIC_U64 | (1ULL << 32ULL));
  cdclt_wr_u64_le(p, 8ULL,  2ULL | (2ULL << 32ULL));
  cdclt_wr_u64_le(p, 16ULL, 2ULL | (1ULL << 8ULL)); cdclt_wr_u64_le(p, 24ULL, 0ULL);
  cdclt_wr_u64_le(p, 32ULL, static_cast<u64>(diff));
  cdclt_wr_u64_le(p, 40ULL, 1ULL | (1ULL << 8ULL)); cdclt_wr_u64_le(p, 48ULL, 0ULL);
  cdclt_wr_u64_le(p, 56ULL, 0xFFFFFFFFFFFFFFFFULL);
  cdclt_wr_u64_le(p, 64ULL, 2ULL | (1ULL << 32ULL)); cdclt_wr_u64_le(p, 72ULL, 0ULL);
  cdclt_wr_u64_le(p, 80ULL, (diff > 0LL) ? 1ULL : 0xFFFFFFFFFFFFFFFFULL);
  cdclt_wr_u64_le(p, 88ULL, abs_d); st->n_aux_bytes = lp_off + 104u;
  st->u32_scr[0] = lp_off; st->u32_scr[1] = 64u;
  st->u32_scr[2] = lp_off + 64u; st->u32_scr[3] = 32u;
  cdclt_emit_step(st, STEP_SUB_LFK, neq_tid, st->u32_scr, 4u);
  st->i32_scr[0] = -eq_v;
  cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u); cdclt_queue_ext_clause(st, st->i32_scr, 1u);
  return true;
}

void cdclt_cpcp_record_uf(CdclTState * st) {
  if (st->eg->has_conflict == 0u) { return; }
  if (st->eg->conflict_diseq_lit == 0) {
    u32 cu = st->eg->conflict_lhs; u32 cv = st->eg->conflict_rhs;
    u32 tu = (cu < st->eg->n_terms) ? st->eg->node_term[cu] : CPC_NONE_ID;
    u32 tv = (cv < st->eg->n_terms) ? st->eg->node_term[cv] : CPC_NONE_ID;
    if (tu < st->dag->n_nodes && tv < st->dag->n_nodes) {
      if (st->dag->nodes[tu].sort_id == st->dag->bool_sort) {
        u32 eq_tid = dag_mk_node(st->dag, OP_EQ, AR_INLINE2, tu, tv, st->dag->bool_sort);
        i32 veq = (eq_tid != CPC_NONE_ID) ? cdclt_cpcp_tseitin_encode(st, eq_tid) : 0;
        if (veq > 0 && cdclt_cpcp_emit_cc_step(st, false, cu, cv, veq)) {
          st->stat_conflicts = st->stat_conflicts + 1ULL;
          return;
        }
      } else {
        i32 eq_v = cdclt_mk_eq_ordered(st, cu, cv, tu, tv);
        u32 eq_tid = (eq_v > 0) ? st->atoms[static_cast<u32>(eq_v)].term_id : CPC_NONE_ID;
        if (cdclt_emit_int_const_neq_lfk(st, eq_tid, eq_v) &&
            cdclt_cpcp_emit_cc_step(st, false, cu, cv, eq_v)) {
          st->stat_conflicts = st->stat_conflicts + 1ULL;
          return;
        }
      }
    }
    st->cpcp_failed = 1u;
  }
  if (!cdclt_cpcp_emit_cc_step(st, true, st->eg->conflict_lhs, st->eg->conflict_rhs,
                               st->eg->conflict_diseq_lit)) {
    if (st->eg->conflict_diseq_lit != 0) {
      u32 clen = pf_extract_conflict_clause(st->pf, st->eg->conflict_diseq_lit,
                                            st->scratch_lits, st->cap_vars);
      if (clen > 0u) { cdclt_queue_ext_clause(st, st->scratch_lits, clen); }
    }
  }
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
      if (node_op(pn) != OP_SYM_APP || na > 8u || na > st->cap_vars) {
        st->cpcp_failed = 1u; return;
      }
      u32 csym = st->dag->pool[pn.a0];
      for (u32 j = 0u; j < na; j = j + 1u) {
        u32 aj = st->dag->pool[pn.a0 + 1u + j];
        st->scratch_tids[j] = (aj == c_tid) ? cur_tid : aj;
      }
      cur_tid = dag_mk_sym_app(st->dag, csym, st->scratch_tids, na, pn.sort_id);
      if (cur_tid == CPC_NONE_ID) { st->cpcp_failed = 1u; return; }
    }
    eg_import_dag_term(st->eg, st->dag, cur_tid);
    pf_sync_from_egraph(st->pf, st->eg);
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
      cdclt_th_cl2(st, STEP_DT_INJECTIVE, concl, -eq_top, eq_arg);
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
        cdclt_th_emit_cl(st, STEP_DT_CLASH, neq, st->i32_scr, 1u);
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
          cdclt_th_emit_cl(st, STEP_DT_COLLAPSE_TEST, ttid, st->i32_scr, 1u);
        } else {
          st->i32_scr[0] = -tlit;
          cdclt_th_emit_cl(st, STEP_DT_COLLAPSE_TEST, cdclt_mk_not(st->dag, ttid),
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

void cdclt_cpcp_flush_arr(CdclTState * st) {
  ArrayTheoryEngine * at = st->at;
  if (at == nullptr) { return; }
  while (at->lemma_head < at->lemma_tail) {
    u32 idx = arr_pop_lemma_idx(at);
    ArrLemma const & lem = at->lemmas[idx];
    if (lem.n_lits == 0u || lem.n_lits > st->cap_vars) { st->theory_incomplete = 1u; continue; }
    bool ok = true;
    for (u32 k = 0u; k < lem.n_lits; k = k + 1u) {
      u32 ltid = at->lemma_lits[lem.lits_off + k];
      i32 slit = cdclt_cpcp_tseitin_encode(st, ltid);
      if (slit == 0) { ok = false; break; }
      st->scratch_lits[k] = slit;
    }
    if (!ok) { st->cpcp_failed = 1u; st->theory_incomplete = 1u; continue; }
    cdclt_emit_step(st, lem.step_op, lem.concl_tid, nullptr, 0u);
    cdclt_cpcp_add_base_cl(st, st->scratch_lits, lem.n_lits);
    cdclt_queue_ext_clause(st, st->scratch_lits, lem.n_lits);
  }
  arr_clear_lemmas(at);
}

bool cdclt_cpcp_materialize_qi(CdclTState * st) {
  u32 idx = quant_pop_deferred_idx(st->dq);
  if (idx == CPC_NONE_ID) { return false; }
  DeferredQiItem const & item = st->dq->qi_queue[idx];
  QuantDesc const & q = st->dq->quants[item.quant_idx];
  bool nested_q = dtq_has_nested_quant(st->dag, q.body_tid, st->scratch_tids, st->cap_vars);
  for (u32 j = 0u; j < item.n_args && !nested_q; j = j + 1u) {
    nested_q = dtq_has_nested_quant(st->dag, st->dq->qi_arg_pool[item.args_off + j],
                                    st->scratch_tids, st->cap_vars);
  }
  if (item.step_op == STEP_SKOLEMIZE || nested_q) {
    st->cpcp_failed = 1u;
    i32 blit = cdclt_cpcp_tseitin_encode(st, item.body_inst_tid);
    if (blit == 0) { st->theory_incomplete = 1u; return false; }
    i32 glit = (item.step_op == STEP_SKOLEMIZE)
                 ? item.guard_lit : ((q.quant_lit > 0) ? q.quant_lit : -q.quant_lit);
    st->i32_scr[0] = -glit; st->i32_scr[1] = blit;
    cdclt_queue_ext_clause(st, st->i32_scr, 2u); return true;
  }
  u32 qtid = q.quant_tid;
  if (item.n_args + 1u > 16u || qtid >= st->dag->n_nodes) {
    st->cpcp_failed = 1u; st->theory_incomplete = 1u; return false;
  }
  if (q.is_exists == 0u) {
    u32 inst_tid = item.body_inst_tid; i32 blit = cdclt_cpcp_tseitin_encode(st, inst_tid);
    i32 qpos = (q.quant_lit > 0) ? q.quant_lit : -q.quant_lit;
    u32 concl = cdclt_mk_or2(st->dag, cdclt_mk_not(st->dag, qtid), inst_tid);
    if (blit == 0 || concl == CPC_NONE_ID) {
      st->cpcp_failed = 1u; st->theory_incomplete = 1u; return false;
    }
    st->u32_scr[0] = qtid;
    for (u32 j = 0u; j < item.n_args; j = j + 1u) {
      st->u32_scr[1u + j] = st->dq->qi_arg_pool[item.args_off + j];
    }
    cdclt_emit_step(st, STEP_INSTANTIATE, concl, st->u32_scr, item.n_args + 1u);
    st->i32_scr[0] = -qpos; st->i32_scr[1] = blit;
    cdclt_cpcp_add_base_cl(st, st->i32_scr, 2u); cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    return true;
  }
  NodeRec const & nnd = st->dag->nodes[item.body_inst_tid];
  u32 pos_inst = (node_op(nnd) == OP_NOT) ? nnd.a0 : item.body_inst_tid;
  i32 pblit = cdclt_cpcp_tseitin_encode(st, pos_inst);
  i32 ppos = (pblit == 0) ? 0 : cdclt_cpcp_pos_lit(st, pos_inst);
  i32 qpos = (q.quant_lit > 0) ? q.quant_lit : -q.quant_lit;
  u32 concl = cdclt_mk_or2(st->dag, cdclt_mk_not(st->dag, pos_inst), qtid);
  if (ppos == 0 || concl == CPC_NONE_ID) {
    st->cpcp_failed = 1u; st->theory_incomplete = 1u; return false;
  }
  st->u32_scr[0] = qtid;
  for (u32 j = 0u; j < item.n_args; j = j + 1u) {
    st->u32_scr[1u + j] = st->dq->qi_arg_pool[item.args_off + j];
  }
  cdclt_emit_step(st, STEP_SKOLEMIZE, concl, st->u32_scr, item.n_args + 1u);
  st->i32_scr[0] = -ppos; st->i32_scr[1] = qpos;
  cdclt_cpcp_add_base_cl(st, st->i32_scr, 2u); cdclt_queue_ext_clause(st, st->i32_scr, 2u);
  return true;
}

u32 cdclt_cpcp_dt_split_or(CdclTState * st, u32 n_ctors) {
  for (u32 c = 0u; c < n_ctors; c = c + 1u) {
    i32 l = st->scratch_lits[c];
    u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    st->scratch_tids[c] = st->atoms[v].term_id;
  }
  u32 concl = (n_ctors == 1u) ? st->scratch_tids[0]
                              : cdclt_cpcp_mk_pooled_or(st->dag, st->scratch_tids, n_ctors);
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
                cdclt_th_emit_cl(st, STEP_DT_COLLAPSE_SEL,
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
      if (!cdclt_cpcp_emit_cc_step(st, false, e1, e2, veq)) {
        i32 d1 = (st->assignments[v1] > 0) ? -static_cast<i32>(v1) : static_cast<i32>(v1);
        i32 d2 = (st->assignments[v2] > 0) ? -static_cast<i32>(v2) : static_cast<i32>(v2);
        u32 clen = pf_extract_conflict_clause(st->pf, -d1, st->scratch_lits, st->cap_vars);
        if (clen < st->cap_vars) { st->scratch_lits[clen] = d2; clen = clen + 1u; }
        else { st->theory_incomplete = 1u; }
        cdclt_queue_ext_clause(st, st->scratch_lits, clen); return true;
      }
      cdclt_th_cl3(st, 0x0047u, cdclt_mk_or3(st, neq, nt1, t2),
                   -veq, -static_cast<i32>(v1), static_cast<i32>(v2));
      cdclt_th_cl3(st, 0x0048u, cdclt_mk_or3(st, neq, t1, nt2),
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
  if (st->cpcp_mode != 0u) {
    u32 before_ext = st->ext_write_pos;
    cdclt_cpcp_record_uf(st);
    if (st->ext_write_pos == before_ext) {
      st->theory_incomplete = 1u; eg_clear_conflict(st->eg);
    }
    return;
  }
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
  if (st->tseitin_done[c] == 0u) {
    if (sp < st->cap_vars) { st->scratch_tids[sp] = c; return sp + 1u; }
    st->theory_incomplete = 1u;
  }
  return sp;
}
i32 cdclt_tseitin_encode(CdclTState * st, u32 root_tid) {
  if (st->cpcp_mode != 0u) { return cdclt_cpcp_tseitin_encode(st, root_tid); }
  if (root_tid >= st->dag->n_nodes || root_tid >= st->eg->cap_dag_terms) {
    st->theory_incomplete = 1u; return 0;
  }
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

void cdclt_flush_arr_lemmas(CdclTState * st) {
  if (st->cpcp_mode != 0u) { cdclt_cpcp_flush_arr(st); return; }
  ArrayTheoryEngine * at = st->at;
  if (at == nullptr) { return; }
  while (at->lemma_head < at->lemma_tail) {
    u32 idx = arr_pop_lemma_idx(at);
    ArrLemma const & lem = at->lemmas[idx];
    if (lem.n_lits == 0u || lem.n_lits > st->cap_vars) { st->theory_incomplete = 1u; continue; }
    bool ok = true;
    for (u32 k = 0u; k < lem.n_lits; k = k + 1u) {
      i32 slit = cdclt_tseitin_encode(st, at->lemma_lits[lem.lits_off + k]);
      if (slit == 0) { ok = false; break; }
      st->scratch_lits[k] = slit;
    }
    if (!ok) { st->theory_incomplete = 1u; continue; }
    cdclt_emit_step(st, lem.step_op, lem.concl_tid, nullptr, 0u);
    cdclt_queue_ext_clause(st, st->scratch_lits, lem.n_lits);
  }
  arr_clear_lemmas(at);
}

bool cdclt_materialize_one_qi(CdclTState * st) {
  if (st->cpcp_mode != 0u) { return cdclt_cpcp_materialize_qi(st); }
  u32 idx = quant_pop_deferred_idx(st->dq);
  if (idx == CPC_NONE_ID) { return false; }
  DeferredQiItem const & item = st->dq->qi_queue[idx];
  u32 btid = item.body_inst_tid;
  if (btid >= st->dag->n_nodes) { st->theory_incomplete = 1u; return false; }
  if (item.step_op == STEP_SKOLEMIZE) {
    for (u32 j = 0u; j < item.n_args; j = j + 1u) {
      u32 sk_tid = st->dq->qi_arg_pool[item.args_off + j];
      cdclt_emit_step(st, STEP_SKOLEM_INTRO, sk_tid, st->dq->qi_arg_pool + item.args_off + j, 1u);
    }
  }
  i32 blit = cdclt_tseitin_encode(st, btid);
  if (blit == 0) { st->theory_incomplete = 1u; return false; }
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
    else if (lit < 0 && st->at != nullptr &&
             at.lhs_eid < st->eg->n_terms && at.rhs_or_ctor < st->eg->n_terms) {
      u32 lt = st->eg->node_term[at.lhs_eid]; u32 rt = st->eg->node_term[at.rhs_or_ctor];
      if (arr_is_array_term(st->dag, lt)) {
        arr_notify_diseq(st->at, st->eg, lt, rt, lit);
        pf_sync_from_egraph(st->pf, st->eg);
      }
    }
  } else if (at.kind == ATOM_DISEQ && lit > 0) {
    if (!pf_assert_disequal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit)) {
      cdclt_record_uf_conflict(st);
    } else if (st->at != nullptr &&
               at.lhs_eid < st->eg->n_terms && at.rhs_or_ctor < st->eg->n_terms) {
      u32 lt = st->eg->node_term[at.lhs_eid]; u32 rt = st->eg->node_term[at.rhs_or_ctor];
      if (arr_is_array_term(st->dag, lt)) {
        arr_notify_diseq(st->at, st->eg, lt, rt, lit);
        pf_sync_from_egraph(st->pf, st->eg);
      }
    }
  } else if (at.kind == ATOM_DT_TESTER) {
    if (!dt_notify_tester(st->dq, st->eg, st->pf, at.lhs_eid, at.rhs_or_ctor, lit)) {
      cdclt_flush_dt_lemmas(st);
    }
  }
}

bool cdclt_notify_new_level(CdclTState * st) {
  if (st->decision_level >= st->max_levels || !eg_push_level(st->eg) ||
      !pf_push_level(st->pf, st->eg) || !dtq_push_level(st->dq) ||
      (st->at != nullptr && !arr_push_level(st->at))) { return false; }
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
  u32 saved_nt = st->eg->n_terms;
  if (st->at != nullptr) { arr_backtrack(st->at, target_lvl); }
  dtq_backtrack(st->dq, target_lvl); pf_backtrack(st->pf, target_lvl);
  eg_backtrack(st->eg, target_lvl); st->decision_level = target_lvl;
  for (u32 e = st->eg->n_terms; e < saved_nt; e = e + 1u) {
    u32 tid = st->eg->node_term[e];
    if (tid != CPC_NONE_ID) { eg_import_dag_term(st->eg, st->dag, tid); }
  }
  pf_sync_from_egraph(st->pf, st->eg);
  if (st->eg->has_conflict != 0u) { cdclt_record_uf_conflict(st); }
}

i32 cdclt_cb_decide(const CdclTState * st) {
  for (u32 i = 0u; i < st->dq->n_base_testers; i = i + 1u) {
    i32 lit = st->dq->base_tester_lits[i];
    u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
    if (v > 0u && v <= st->n_vars && st->assignments[v] == 0) { return (lit > 0) ? lit : -lit; }
  }
  return 0;
}

static inline bool cdclt_check_dt_cons_eq(CdclTState * st) {
  DtQuantEngine * dq = st->dq; Egraph * eg = st->eg; DagView * d = st->dag;
  if (dq->n_dt_ctors == 0u || dq->n_tester_asns == 0u) { return false; }
  bool emitted = false;
  for (u32 k = 0u; k < dq->n_tester_asns; k = k + 1u) {
    DtTesterAsn const & ta = dq->tester_asns[k];
    if (ta.tester_lit <= 0 || ta.term_eid >= eg->n_terms || ta.ctor_idx >= dq->n_dt_ctors) {
      continue;
    }
    u32 r = eg_find(eg, ta.term_eid);
    bool has_ctor = false;
    u32 cur = r; u32 guard = 0u;
    while (guard <= eg->n_terms) {
      guard = guard + 1u;
      if (dt_eid_ctor_idx(dq, eg, cur) != CPC_NONE_ID) { has_ctor = true; break; }
      cur = eg->class_next[cur]; if (cur == r) { break; }
    }
    if (has_ctor) { continue; }
    DtCtorDesc const & cd = dq->dt_ctors[ta.ctor_idx];
    u32 x_tid = eg->node_term[ta.term_eid];
    if (x_tid == CPC_NONE_ID || x_tid >= d->n_nodes || cd.arity > 8u) {
      st->theory_incomplete = 1u; continue;
    }
    u32 dt_sort = dq->dt_sorts[cd.dt_idx].sort_id;
    u32 c_tid = CPC_NONE_ID;
    if (cd.arity == 0u) {
      c_tid = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, cd.ctor_sym, 0u, dt_sort);
    } else {
      bool sel_ok = true;
      for (u32 j = 0u; j < cd.arity; j = j + 1u) {
        st->u32_scr[0u] = x_tid;
        u32 stid = dag_mk_sym_app(d, dq->sel_syms[cd.sel_off + j], &st->u32_scr[0u], 1u,
                                  dq->sel_sorts[cd.sel_off + j]);
        if (stid == CPC_NONE_ID) { sel_ok = false; break; }
        st->u32_scr[8u + j] = stid;
      }
      if (sel_ok) {
        c_tid = dag_mk_sym_app(d, cd.ctor_sym, &st->u32_scr[8u], cd.arity, dt_sort);
      }
    }
    if (c_tid == CPC_NONE_ID) { st->theory_incomplete = 1u; continue; }
    u32 c_eid = eg_import_dag_term(eg, d, c_tid);
    pf_sync_from_egraph(st->pf, eg);
    if (c_eid == CPC_NONE_ID) { st->theory_incomplete = 1u; continue; }
    i32 eq_lit = cdclt_mk_eq_lit_eids(st, ta.term_eid, c_eid);
    if (eq_lit <= 0) { st->theory_incomplete = 1u; continue; }
    st->cpcp_failed = 1u;
    st->i32_scr[0u] = -ta.tester_lit; st->i32_scr[1u] = eq_lit;
    u32 prev_w = st->ext_write_pos;
    cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    if (st->ext_write_pos > prev_w) { emitted = true; } else { st->theory_incomplete = 1u; }
  }
  return emitted;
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
      if (eg_find(st->eg, dq->tester_asns[k].term_eid) == r &&
          dq->tester_asns[k].tester_lit > 0) {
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
    if (ds.n_ctors == 0u || ds.n_ctors > st->cap_vars) { st->theory_incomplete = 1u; continue; }
    bool split_ok = true;
    for (u32 c = 0u; c < ds.n_ctors; c = c + 1u) {
      st->scratch_lits[c] = cdclt_mk_dt_tester_lit_eid(st, ds.first_ctor + c, eid);
      if (st->scratch_lits[c] == 0) { split_ok = false; }
    }
    if (!split_ok) { st->theory_incomplete = 1u; continue; }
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
  if (st->at != nullptr && arr_propagate_all(st->at, st->eg) > 0u) {
    pf_sync_from_egraph(st->pf, st->eg);
    cdclt_flush_arr_lemmas(st);
    return false;
  }
  if (!dt_check_eclasses(st->dq, st->eg, st->pf)) { cdclt_flush_dt_lemmas(st); return false; }
  if (!dt_occurs_check(st->dq, st->eg, st->pf)) { cdclt_flush_dt_lemmas(st); return false; }
  if (cdclt_check_dt_cons_eq(st) || cdclt_check_dt_splits(st) || cdclt_materialize_one_qi(st)) {
    return false;
  }
  if (quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                          st->assignments, st->n_vars, st->cpcp_mode == 0u) > 0u) {
    if (cdclt_materialize_one_qi(st)) { return false; }
  }
  if ((st->at != nullptr && st->at->overflowed != 0u) || st->dq->overflowed != 0u) {
    st->theory_incomplete = 1u;
  }
  return true;
}

} // namespace sundance
"

end

end LeanQbe.T.Examples.Sundance.Src
