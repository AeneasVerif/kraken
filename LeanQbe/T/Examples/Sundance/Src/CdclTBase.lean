/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.CdclCore
public import LeanQbe.T.Examples.Sundance.Src.Egraph
public import LeanQbe.T.Examples.Sundance.Src.ProofForest
public import LeanQbe.T.Examples.Sundance.Src.Ematch
public import LeanQbe.T.Examples.Sundance.Src.DtQuant
public import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
public import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Examples.Sundance.Src.CdclCore
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ProofForest
meta import LeanQbe.T.Examples.Sundance.Src.Ematch
meta import LeanQbe.T.Examples.Sundance.Src.DtQuant
meta import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
/-! # `Sundance.Src.CdclTBase`: CDCL(T) State, `CPCP`/`CC01` Core & Theory Callbacks -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Sundance.Src
open LeanQbe.T LeanQbe.T.Frontend.C0.Cpp LeanQbe.T.Examples.Sundance.Src.CdclCore
@[expose] public section
cpp0_header! "sundance_p1_3_cdclt.hpp" "
#ifndef SUNDANCE_P1_3_CDCLT_HPP
#define SUNDANCE_P1_3_CDCLT_HPP
#include \"sundance_cdcl_core.hpp\"
#include \"sundance_p1_3_dtq.hpp\"
#include \"sundance_p1_3_array.hpp\"
#include \"sundance_p1_5_farkas.hpp\"
namespace sundance {

constexpr u32 ATOM_BOOL = 0u; constexpr u32 ATOM_EQ = 1u; constexpr u32 ATOM_DT_TESTER = 2u;
constexpr u32 ATOM_QUANT = 3u; constexpr u32 ATOM_DISEQ = 4u; constexpr u32 ATOM_ARITH = 5u;
constexpr u32 OP_INT_NEG = 0x0005u; constexpr u32 OP_XOR = 0x000Bu;
constexpr u32 OP_REAL_LIT = 0x003Eu; constexpr u32 OP_PURIFY = 0x0090u;
constexpr u32 STEP_SUB_LFK = 0x0084u; constexpr u32 STEP_SUB_LIA = 0x0087u;
constexpr u32 STEP_SUB_ART = 0x0088u; constexpr u64 LFK1_MAGIC_U64 = 0x314B464CULL;
constexpr u32 LRMD_MAGIC_U32 = 0x444D524Cu; constexpr u32 UFMD_MAGIC_U32 = 0x444D4655u;
constexpr u32 DTMD_MAGIC_U32 = 0x444D5444u; constexpr u32 SCPR_MAGIC_U32 = 0x52504353u;
struct AtomInfo { u32 kind; u32 lhs_eid; u32 rhs_or_ctor; u32 term_id; };
struct DistClique { u32 tid; i32 gv; u32 eids_off; u32 k; };
struct CdAffTerm { BigRat c; u32 var; u32 pad; };
struct CdAffForm { BigRat c; u32 off; u32 len; };
struct CdDivCache { u32 num_tid; u32 q_var; u32 r_var; u32 pad; BigRat d; };
_Static_assert(sizeof(AtomInfo) == 16, \"AtomInfo must be 16B\");
_Static_assert(sizeof(DistClique) == 16, \"DistClique must be 16B\");
_Static_assert(sizeof(CdAffTerm) == 24 && sizeof(CdAffForm) == 24, \"CdAff must be 24B\");
struct CdclTState {
  ArenaBump arena;
  DagView * dag; Egraph * eg; ProofForest * pf; EmatchEngine * em;
  DtQuantEngine * dq; ArrayTheoryEngine * at;
  AtomInfo * atoms; u32 * term_to_var; i32 * assignments; u8 * tseitin_done; i32 * tseitin_lits;
  i32 * ext_lits; u32 ext_read_pos, ext_write_pos, cap_ext_lits;
  u32 * step_words; u8 * aux_bytes; u32 * cc01_offs, * cc01_lens;
  i32 * scratch_lits; u32 * scratch_tids; u32 cap_scratch_tids;
  ::sundance::cdcl::CdclCoreCtx sat;
  i32 * sat_trail;
  u32 n_vars, cap_vars, decision_level, max_levels;
  u32 n_steps, n_step_words, cap_step_words, n_aux_bytes, cap_aux_bytes;
  u32 n_cc01_blobs, cap_cc01_blobs;
  u32 trail_len, trail_notified, root_unsat;
  u32 restart_lim, confl_since_rst, rst_cnt, theory_incomplete;
  u64 stat_conflicts, stat_decisions, stat_propagations;
  u32 cpcp_mode, cpcp_failed, cpcp_unprovable, saw_top_false, top_false_steps, top_false_words;
  u32 orig_n_syms, orig_n_nodes, orig_n_prob_asserts, lira_eg_scrub;
  u32 n_prob_lits, n_prob_dt, n_base_cl, cap_base_cl, n_base_lits, cap_base_lits;
  u8 * annot_ptr; u64 annot_len;
  u64 * prob_lits; u32 * prob_asserts, * prob_dt, * not_alias_var, * var_fact_step;
  i32 * base_lits; u32 * base_offs, * base_lens, * base_step;
  u8 * ite_lifted, * step_concl_done;
  DistClique * dist_cliques; u32 n_dist_cliques, cap_dist_cliques;
  u32 * dist_eids; u32 n_dist_eids, cap_dist_eids;
  u32 * dist_rep_stamp, * dist_rep_arg; u32 dist_stamp;
  u64 * dist_pair_keys; u32 n_dist_pairs, cap_dist_pairs;
  u64 lira_ctx, raw_wit_cap; BiPool * bi_pool;
  u32 int_sort, real_sort, logic_id, lira_dirty, last_non_cc_aux, cap_prob_lits;
  u32 n_aff_terms, cap_aff_terms, acc_len, cap_acc_terms, n_lvars, cap_lvars;
  u32 cap_hyp_scr, cap_limb_scr, n_divs, cap_divs, n_rats, cap_rats, has_non_arith_th;
  u32 lira_bound_vars, raw_wit_mode, has_nl_purified, cap_lin_stk, cap_lira_conf, cap_ts_stk;
  u8 * aff_ready, * lvar_is_int, * eq_trich_done, * raw_wit_ptr;
  CdAffForm * aff; CdAffTerm * aff_terms, * acc_terms; CdDivCache * divs;
  u32 * tid_to_lvar, * to_int_lvar, * sym_to_lvar, * var_pos_hyp, * var_neg_hyp;
  u32 * hyp_v_scr, * rat_eids, * lin_stk, * ts_stk; i64 * hyp_i_scr; i32 * lira_conf_lits;
  u64 * hyp_b_scr, * limb_scr, * rat_nums, * rat_dens;
  BigRat acc_c, br_zero, br_one, br_neg1, br_s[8];
  u64 lira_u64_scr[4]; u32 u32_scr[16]; i32 i32_scr[16];
};
bool cdclt_init_state(CdclTState * st, u8 * buf, u64 cap,
                      u32 cap_terms, u32 cap_vars, u32 cap_clauses);
bool cdclt_ensure_aux(CdclTState * st, u32 need_end);
bool cdclt_ensure_steps(CdclTState * st, u32 need_more);
bool cdclt_ensure_ext(CdclTState * st, u32 need_more);
bool cdclt_ensure_dag(CdclTState * st, u32 add_nodes, u32 add_pool);
bool cdclt_ensure_vars(CdclTState * st, u32 add_vars);
i32 cdclt_new_var(CdclTState * st, u32 kind, u32 lhs_eid, u32 rhs_or_ctor, u32 term_id);
i32 cdclt_mk_eq_lit_eids(CdclTState * st, u32 u_eid, u32 v_eid);
i32 cdclt_mk_dt_tester_lit_eid(CdclTState * st, u32 ctor_idx, u32 term_eid);
i32 cdclt_intern_formula_lit(CdclTState * st, u32 tid);
i32 cdclt_tseitin_encode(CdclTState * st, u32 root_tid);
void cdclt_emit_step(CdclTState * st, u32 opc, u32 concl_tid,
                     const u32 * args, u32 n_args);
bool cdclt_emit_step_full(CdclTState * st, u32 opc, u32 concl_tid,
                          u32 n_prem, const u32 * prems_args, u32 n_arg);
u32 cdclt_emit_cc01_blob(CdclTState * st, bool mode_diseq, u32 lhs_eid, u32 rhs_eid);
void cdclt_queue_ext_clause(CdclTState * st, const i32 * lits, u32 n_lits);
void cdclt_record_uf_conflict(CdclTState * st);
void cdclt_flush_dt_lemmas(CdclTState * st);
void cdclt_flush_arr_lemmas(CdclTState * st);
bool cdclt_materialize_one_qi(CdclTState * st);
void cdclt_notify_assignment(CdclTState * st, i32 lit);
bool cdclt_notify_new_level(CdclTState * st);
void cdclt_backtrack_theories(CdclTState * st, u32 target_lvl);
void cdclt_notify_backtrack(CdclTState * st, u32 target_lvl);
i32 cdclt_cb_decide(const CdclTState * st);
bool cdclt_cb_check_found_model(CdclTState * st);
bool cdclt_cpcp_add_base_cl(CdclTState * st, const i32 * lits, u32 nl);
bool cdclt_cpcp_emit_bool_const(CdclTState * st, u32 tid, i32 unit_lit, bool is_true);
u32  cdclt_cpcp_mk_pooled_or(DagView * d, const u32 * lits, u32 n_lits);
i32  cdclt_cpcp_pos_lit(CdclTState * st, u32 tid);
i32  cdclt_cpcp_tseitin_encode(CdclTState * st, u32 root_tid);
void cdclt_cpcp_record_uf(CdclTState * st);
bool cdclt_cpcp_emit_cc_step(CdclTState * st, bool mode_diseq,
                             u32 lhs_eid, u32 rhs_eid, i32 tail_lit);
bool cdclt_check_dist_cliques(CdclTState * st, bool check_neg);
void cdclt_cpcp_flush_dt(CdclTState * st);
void cdclt_cpcp_flush_arr(CdclTState * st);
bool cdclt_cpcp_materialize_qi(CdclTState * st);
u32  cdclt_cpcp_dt_split_or(CdclTState * st, u32 n_ctors);
bool cdclt_cpcp_check_ext(CdclTState * st);
void cdclt_cpcp_attach_annots(CdclTState * st, u32 quant_tid, u32 qidx);
bool cdclt_load_prob_bytes(CdclTState * st, const u8 * prob_ptr, u64 prob_len,
                           const u8 * annot_ptr, u64 annot_len);
u64  cd_emit_unsat_cpcp(CdclTState * st, u8 * out_cert, u64 out_cap);
bool cdclt_lira_init_tables(CdclTState * st, u32 cap_dag, u32 cap_vars, u32 cap_syms);
bool cdclt_linearize_one(CdclTState * st, u32 sub);
i32  cdclt_encode_arith_atom(CdclTState * st, u32 sub);
bool cdclt_sync_arith_eq_vars(CdclTState * st);
bool cdclt_lira_emit_const_neq(CdclTState * st, u32 eq_tid, i32 eq_v);
void cdclt_lira_capture_eg_wit(CdclTState * st);
bool cdclt_cpcp_emit_refl_cc(CdclTState * st, u32 u_tid, u32 eq_tid, i32 pos_lit);
void cdclt_record_lira_conflict(CdclTState * st);
bool cdclt_lira_check_model(CdclTState * st);
u64  cdclt_lira_emit_model_rats(CdclTState * st, u8 * dst, u64 cap, u64 pos);
u32  cdclt_lira_term_val_eid(CdclTState * st, u32 tid);
u64  cdclt_emit_lrmd_model(CdclTState * st, u8 * dst, u64 cap);
static inline bool cdclt_is_arith_sort(const CdclTState * st, u32 sid) {
  return sid < st->dag->n_sorts &&
         (st->dag->sorts[sid].kind == SORT_INT || st->dag->sorts[sid].kind == SORT_REAL);
}
static inline void cdclt_wr_u32_le(u8 * p, u64 off, u32 v) {
  p[off] = static_cast<u8>(v & 0xFFu); p[off + 1ULL] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16u) & 0xFFu); p[off + 3ULL] = static_cast<u8>(v >> 24u);
}
static inline void cdclt_queue_ext_unit(CdclTState * st, i32 lit) {
  if (lit == 0) { st->root_unsat = 1u; return; }
  if (!cdclt_ensure_ext(st, 2u)) { st->theory_incomplete = 1u; return; }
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
static inline i32 cdclt_mk_eq_ordered(CdclTState * st, u32 u_eid, u32 v_eid, u32 ut, u32 vt) {
  if (!cdclt_ensure_dag(st, 4u, 4u)) { return 0; }
  u32 eq_tid = dag_mk_node(st->dag, OP_EQ, AR_INLINE2, ut, vt, st->dag->bool_sort);
  if (eq_tid == CPC_NONE_ID) { return 0; }
  if (eq_tid < st->eg->cap_dag_terms && st->term_to_var[eq_tid] != 0u) {
    return static_cast<i32>(st->term_to_var[eq_tid]);
  }
  return cdclt_new_var(st, ATOM_EQ, u_eid, v_eid, eq_tid);
}
static inline bool cdclt_cpcp_emit_cl(CdclTState * st, u32 opc, u32 concl,
                                      const i32 * lits, u32 nl) {
  if (st->cpcp_unprovable == 0u) {
    if (concl == CPC_NONE_ID) { st->cpcp_unprovable = 1u; }
    else { cdclt_emit_step(st, opc, concl, nullptr, 0u); cdclt_cpcp_add_base_cl(st, lits, nl); }
  }
  cdclt_queue_ext_clause(st, lits, nl);
  return true;
}
static inline bool cdclt_cpcp_cl2(CdclTState * st, u32 opc, u32 concl, i32 a, i32 b) {
  st->i32_scr[0] = a; st->i32_scr[1] = b;
  return cdclt_cpcp_emit_cl(st, opc, concl, st->i32_scr, 2u);
}
static inline bool cdclt_cpcp_cl3(CdclTState * st, u32 opc, u32 concl, i32 a, i32 b, i32 c) {
  st->i32_scr[0] = a; st->i32_scr[1] = b; st->i32_scr[2] = c;
  return cdclt_cpcp_emit_cl(st, opc, concl, st->i32_scr, 3u);
}
} // namespace sundance
#endif
"
cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_base_a "
#include \"sundance_p1_3_cdclt.hpp\"
namespace sundance {
bool cdclt_ensure_aux(CdclTState * st, u32 need_end) {
  if (need_end <= st->cap_aux_bytes) { return true; }
  u32 ncap = (st->cap_aux_bytes < 4096u) ? 4096u : st->cap_aux_bytes;
  while (ncap < need_end && ncap < 0x40000000u) { ncap = ncap << 1u; }
  if (ncap < need_end) { return false; }
  u64 rsv = (st->arena.cap >= 16777216ULL)
              ? ((st->dq != nullptr && st->dq->n_quants > 0u)
                   ? 2097152ULL : ((st->arena.cap * 3ULL) >> 3ULL)) : 64ULL;
  if (st->arena.used + rsv >= st->arena.cap) { st->cpcp_unprovable = 1u; return false; }
  u64 free_cap = st->arena.cap - st->arena.used - rsv;
  if (st->aux_bytes != nullptr &&
      reinterpret_cast<u64>(st->aux_bytes) + static_cast<u64>(st->cap_aux_bytes) ==
          st->arena.base + st->arena.used) {
    u64 avail_tot = static_cast<u64>(st->cap_aux_bytes) + free_cap;
    if (static_cast<u64>(ncap) > avail_tot) {
      if (avail_tot < static_cast<u64>(need_end) || avail_tot >= 0x80000000ULL) { return false; }
      ncap = static_cast<u32>(avail_tot & ~7ULL);
      if (ncap < need_end) { return false; }
    }
    u64 grow = static_cast<u64>(ncap - st->cap_aux_bytes);
    for (u64 z = 0ULL; z < grow; z = z + 1ULL) { st->aux_bytes[st->cap_aux_bytes + z] = 0u; }
    st->arena.used = st->arena.used + grow;
    st->cap_aux_bytes = ncap;
    return true;
  }
  if (static_cast<u64>(ncap) > free_cap) {
    u64 rem = free_cap & ~7ULL;
    if (rem < static_cast<u64>(need_end) || rem >= 0x80000000ULL) { return false; }
    ncap = static_cast<u32>(rem);
  }
  u8 * nb = st->arena.alloc_bytes(ncap, 8ULL);
  if (nb == nullptr) { return false; }
  for (u32 i = 0u; i < st->n_aux_bytes; i = i + 1u) { nb[i] = st->aux_bytes[i]; }
  st->aux_bytes = nb; st->cap_aux_bytes = ncap;
  return true;
}
bool cdclt_ensure_steps(CdclTState * st, u32 need_more) {
  if (need_more <= st->cap_step_words - st->n_step_words) { return true; }
  u32 want = st->n_step_words + need_more;
  u32 ncap = (st->cap_step_words < 1024u) ? 1024u : st->cap_step_words;
  while (ncap < want && ncap < 0x40000000u) { ncap = ncap << 1u; }
  if (ncap < want) { return false; }
  u64 rsv = (st->arena.cap >= 16777216ULL)
              ? ((st->dq != nullptr && st->dq->n_quants > 0u)
                   ? 2097152ULL : ((st->arena.cap * 3ULL) >> 3ULL)) : 0ULL;
  if (st->arena.used + static_cast<u64>(ncap) * 4ULL + rsv > st->arena.cap) { return false; }
  u32 * nw = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
  if (nw == nullptr) { return false; }
  for (u32 i = 0u; i < st->n_step_words; i = i + 1u) { nw[i] = st->step_words[i]; }
  st->step_words = nw; st->cap_step_words = ncap;
  return true;
}
bool cdclt_ensure_ext(CdclTState * st, u32 need_more) {
  if (need_more <= st->cap_ext_lits - st->ext_write_pos) { return true; }
  u32 active = st->ext_write_pos - st->ext_read_pos;
  if (st->ext_read_pos > 0u && active + need_more <= st->cap_ext_lits) {
    for (u32 i = 0u; i < active; i = i + 1u) {
      st->ext_lits[i] = st->ext_lits[st->ext_read_pos + i];
    }
    st->ext_read_pos = 0u; st->ext_write_pos = active;
    return true;
  }
  u32 want = active + need_more;
  u32 ncap = (st->cap_ext_lits < 1024u) ? 1024u : st->cap_ext_lits;
  while (ncap < want && ncap < 0x40000000u) { ncap = ncap << 1u; }
  if (ncap < want) { return false; }
  i32 * nl = reinterpret_cast<i32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
  if (nl == nullptr) { return false; }
  for (u32 i = 0u; i < active; i = i + 1u) { nl[i] = st->ext_lits[st->ext_read_pos + i]; }
  st->ext_lits = nl; st->cap_ext_lits = ncap;
  st->ext_read_pos = 0u; st->ext_write_pos = active;
  return true;
}
bool cdclt_init_state(CdclTState * st, u8 * buf, u64 cap,
                      u32 cap_terms, u32 cap_vars, u32 cap_clauses) {
  if (cap_terms < 32u) { cap_terms = 32u; }
  if (cap_vars < 32u) { cap_vars = 32u; }
  if (cap_clauses < 64u) { cap_clauses = 64u; }
  u32 vd = (cap >= 67108864ULL) ? (cap_vars * 2u) : (cap_vars + (cap_vars >> 1u));
  u32 td = (cap >= 67108864ULL) ? (cap_terms * 4u) : (cap_terms * 3u);
  u32 cap_dag = (vd > td) ? vd : td;
  if (cap >= 67108864ULL && cap_dag < 65536u) { cap_dag = 65536u; }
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
      st->em == nullptr || st->dq == nullptr || st->at == nullptr) { return false; }
  u32 cap_pool = (cap_dag > 131072u) ? (cap_dag * 2u) : (cap_dag * 4u);
  if (!dag_init(st->dag, &st->arena, 32u, cap_terms * 2u, cap_dag, cap_pool) ||
      !eg_init(st->eg, &st->arena, cap_terms, cap_dag, max_lvls) ||
      !pf_init(st->pf, &st->arena, cap_terms, max_lvls)) { return false; }
  u32 cap_th = (cap_terms <= 512u) ? cap_terms : 64u;
  if (!ematch_init(st->em, &st->arena, cap_th * 2u, (cap_th >= 256u) ? 512u : 64u,
                   (cap_th >= 256u) ? 1024u : 256u, cap_dag) ||
      !dtq_init(st->dq, &st->arena, cap_th, cap_dag, max_lvls)) { return false; }
  st->dq->dag = st->dag;
  if (!arr_init(st->at, &st->arena, st->dag, cap_th, max_lvls)) { return false; }
  u32 cap_ext = (cap_clauses > 16384u) ? 65536u : (cap_clauses * 4u);
  u32 cap_steps_w = cap_ext, cap_aux = (cap_terms > 256u) ? 65536u : (cap_terms * 256u);
  u32 cap_cc_blobs = (cap_clauses > 1024u) ? 1024u : cap_clauses;
  u32 cap_scr_t = ((cap_dag > cap_vars) ? cap_dag : cap_vars) + 16u;
  st->atoms = reinterpret_cast<AtomInfo *>(
      st->arena.alloc_bytes(static_cast<u64>(cap_vars + 1u) * sizeof(AtomInfo), 8ULL));
  st->term_to_var = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_dag * 4ULL, 4ULL));
  st->assignments = reinterpret_cast<i32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 4ULL, 4ULL));
  st->tseitin_done = st->arena.alloc_bytes(cap_dag, 1ULL);
  st->tseitin_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(cap_dag * 4ULL, 4ULL));
  st->ite_lifted = st->arena.alloc_bytes(cap_dag, 1ULL);
  st->step_concl_done = st->arena.alloc_bytes(cap_dag, 1ULL);
  st->ext_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(cap_ext * 4ULL, 4ULL));
  st->step_words = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_steps_w * 4ULL, 4ULL));
  st->aux_bytes = st->arena.alloc_bytes(cap_aux, 8ULL);
  st->cc01_offs = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_cc_blobs * 4ULL, 4ULL));
  st->cc01_lens = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_cc_blobs * 4ULL, 4ULL));
  st->scratch_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes((cap_vars + 16u) * 4ULL, 4ULL));
  st->scratch_tids = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_scr_t * 4ULL, 4ULL));
  st->cap_scratch_tids = cap_scr_t;
  st->sat_trail = reinterpret_cast<i32 *>(st->arena.alloc_bytes((cap_vars + 1u) * 4ULL, 4ULL));
  st->dist_rep_stamp = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_terms * 4ULL, 4ULL));
  st->dist_rep_arg = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_terms * 4ULL, 4ULL));
  if (st->atoms == nullptr || st->term_to_var == nullptr || st->assignments == nullptr ||
      st->tseitin_done == nullptr || st->tseitin_lits == nullptr || st->ite_lifted == nullptr ||
      st->step_concl_done == nullptr || st->ext_lits == nullptr || st->step_words == nullptr ||
      st->aux_bytes == nullptr || st->cc01_offs == nullptr || st->cc01_lens == nullptr ||
      st->scratch_lits == nullptr || st->scratch_tids == nullptr || st->sat_trail == nullptr ||
      st->dist_rep_stamp == nullptr || st->dist_rep_arg == nullptr) {
    return false;
  }
  if (!::sundance::cdcl::cdcl_core_init_arena(
          &st->sat, st->arena.base, st->arena.cap, &st->arena.used, cap_vars, cap_clauses)) {
    return false;
  }
  st->sat.ext_assign = st->assignments;
  st->sat.ext_trail = st->sat_trail;
  st->n_vars = 0u; st->cap_vars = cap_vars; st->decision_level = 0u; st->max_levels = max_lvls;
  st->ext_read_pos = 0u; st->ext_write_pos = 0u; st->cap_ext_lits = cap_ext;
  st->n_steps = 0u; st->n_step_words = 0u; st->cap_step_words = cap_steps_w;
  st->n_aux_bytes = 0u; st->cap_aux_bytes = cap_aux;
  st->n_cc01_blobs = 0u; st->cap_cc01_blobs = cap_cc_blobs;
  st->trail_len = 0u; st->trail_notified = 0u; st->root_unsat = 0u;
  st->restart_lim = 64u; st->confl_since_rst = 0u; st->rst_cnt = 1u; st->theory_incomplete = 0u;
  st->stat_conflicts = 0ULL; st->stat_decisions = 0ULL; st->stat_propagations = 0ULL;
  st->dist_cliques = nullptr; st->n_dist_cliques = 0u; st->cap_dist_cliques = 0u;
  st->dist_eids = nullptr; st->n_dist_eids = 0u; st->cap_dist_eids = 0u;
  st->dist_stamp = 1u;
  st->dist_pair_keys = nullptr; st->n_dist_pairs = 0u; st->cap_dist_pairs = 0u;
  st->cpcp_unprovable = 0u; st->lira_eg_scrub = 0u;
  return true;
}
} // namespace sundance
"
cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_base_grow "
#include \"sundance_p1_3_cdclt.hpp\"
namespace sundance {
static u64 cdclt_rehash_node(const DagView * d, NodeRec const & nr) {
  u32 ar = nr.op_ar >> 16u;
  u64 h = fx_mix64((static_cast<u64>(nr.op_ar) << 32ULL) | static_cast<u64>(nr.sort_id));
  if (ar == AR_POOLED || ar == AR_SYM_APP) {
    h = h ^ fx_mix64(static_cast<u64>(nr.a1));
    for (u32 i = 0u; i < nr.a1; i = i + 1u) {
      h = fx_mix64(h ^ static_cast<u64>(d->pool[nr.a0 + i]));
    }
  } else {
    h = fx_mix64(h ^ ((static_cast<u64>(nr.a0) << 32ULL) | static_cast<u64>(nr.a1)));
  }
  return h;
}
bool cdclt_ensure_dag(CdclTState * st, u32 add_nodes, u32 add_pool) {
  DagView * d = st->dag;
  if (add_pool > d->cap_pool - d->n_pool) {
    u32 want_p = d->n_pool + add_pool;
    u32 ncp = (d->cap_pool < 256u) ? 256u : d->cap_pool;
    while (ncp < want_p && ncp < 0x40000000u) { ncp = ncp << 1u; }
    if (ncp < want_p) { return false; }
    u32 * np = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncp) * 4ULL, 4ULL));
    if (np == nullptr) { return false; }
    for (u32 i = 0u; i < d->n_pool; i = i + 1u) { np[i] = d->pool[i]; }
    d->pool = np; d->cap_pool = ncp;
  }
  if (add_nodes > d->cap_nodes - d->n_nodes) {
    u64 sv_used = st->arena.used;
    u32 old_c = d->cap_nodes, want_n = d->n_nodes + add_nodes;
    u32 ncn = (old_c < 256u) ? 256u : old_c;
    if (old_c >= 8192u && sv_used * 2ULL >= st->arena.cap) {
      ncn = old_c + (old_c >> 2u) + (old_c >> 3u) + add_nodes + 1024u;
    } else { while (ncn < want_n && ncn < 0x20000000u) { ncn = ncn << 1u; } }
    if (ncn < want_n) { return false; }
    u32 nhc = next_pow2_u32(ncn + (ncn >> 1u));
    NodeRec * nn = reinterpret_cast<NodeRec *>(
        st->arena.alloc_bytes(static_cast<u64>(ncn) * sizeof(NodeRec), 8ULL));
    u32 * nhs = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(nhc) * 4ULL, 4ULL));
    u32 * nte = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncn) * 4ULL, 4ULL));
    u32 * nis = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncn) * 8ULL, 4ULL));
    u32 * ntv = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncn) * 4ULL, 4ULL));
    u8  * ntd = st->arena.alloc_bytes(ncn, 1ULL);
    i32 * ntl = reinterpret_cast<i32 *>(st->arena.alloc_bytes(static_cast<u64>(ncn) * 4ULL, 4ULL));
    u8  * nil = st->arena.alloc_bytes(ncn, 1ULL);
    u8  * nsc = st->arena.alloc_bytes(ncn, 1ULL);
    u32 * nna = (st->not_alias_var != nullptr)
                  ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    bool gs = (ncn + 16u > st->cap_scratch_tids);
    u32 * ns = gs ? reinterpret_cast<u32 *>(st->arena.alloc_bytes((ncn + 16u) * 4ULL, 4ULL))
                  : nullptr;
    bool gq = (st->dq != nullptr && ncn > st->dq->cap_dag_nodes);
    u32 * nsm = gq ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    u32 * nic = gq ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    u32 * nim = gq ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    bool ge = (st->em != nullptr && ncn > st->em->cap_dag_nodes);
    u32 * ncs = ge ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 8ULL, 4ULL)) : nullptr;
    u32 * ndp = ge ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    u32 * ndv = ge ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    bool gl = (st->lira_ctx != 0ULL && st->aff_ready != nullptr);
    u8 * nar = gl ? st->arena.alloc_bytes(ncn, 1ULL) : nullptr;
    CdAffForm * naf = gl ? reinterpret_cast<CdAffForm *>(
        st->arena.alloc_bytes(static_cast<u64>(ncn) * sizeof(CdAffForm), 8ULL)) : nullptr;
    u32 * nlv = gl ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    u32 * nti = gl ? reinterpret_cast<u32 *>(st->arena.alloc_bytes(ncn * 4ULL, 4ULL)) : nullptr;
    if (nn == nullptr || nhs == nullptr || nte == nullptr || nis == nullptr || ntv == nullptr ||
        ntd == nullptr || ntl == nullptr || nil == nullptr || nsc == nullptr ||
        (st->not_alias_var != nullptr && nna == nullptr) || (gs && ns == nullptr) ||
        (gq && (nsm == nullptr || nic == nullptr || nim == nullptr)) ||
        (ge && (ncs == nullptr || ndp == nullptr || ndv == nullptr)) ||
        (gl && (nar == nullptr || naf == nullptr || nlv == nullptr || nti == nullptr))) {
      st->arena.used = sv_used; return false;
    }
    if (gs) {
      for (u32 i = 0u; i < st->cap_scratch_tids; i = i + 1u) { ns[i] = st->scratch_tids[i]; }
      st->scratch_tids = ns; st->cap_scratch_tids = ncn + 16u;
    }
    for (u32 i = 0u; i < nhc; i = i + 1u) { nhs[i] = CPC_NONE_ID; }
    u32 nmask = nhc - 1u;
    for (u32 i = 0u; i < d->n_nodes; i = i + 1u) {
      nn[i].a0 = d->nodes[i].a0; nn[i].a1 = d->nodes[i].a1;
      nn[i].op_ar = d->nodes[i].op_ar; nn[i].sort_id = d->nodes[i].sort_id;
      u32 sl = static_cast<u32>(cdclt_rehash_node(d, nn[i])) & nmask;
      while (nhs[sl] != CPC_NONE_ID) { sl = (sl + 1u) & nmask; }
      nhs[sl] = i;
    }
    u32 old_eg = st->eg->cap_dag_terms;
    for (u32 i = 0u; i < ncn; i = i + 1u) {
      nte[i] = (i < old_eg) ? st->eg->term_to_eid[i] : CPC_NONE_ID;
    }
    for (u32 i = 0u; i < old_eg; i = i + 1u) {
      ntv[i] = st->term_to_var[i]; ntd[i] = st->tseitin_done[i];
      ntl[i] = st->tseitin_lits[i]; nil[i] = st->ite_lifted[i]; nsc[i] = st->step_concl_done[i];
      if (nna != nullptr) { nna[i] = st->not_alias_var[i]; }
    }
    if (gq) {
      st->dq->subst_memo = nsm; st->dq->infer_cands = nic; st->dq->infer_masks = nim;
      st->dq->cap_dag_nodes = ncn;
    }
    if (ge) {
      st->em->compile_stack = ncs; st->em->dag_to_pat = ndp; st->em->dag_has_var = ndv;
      st->em->cap_dag_nodes = ncn;
    }
    if (gl) {
      for (u32 i = 0u; i < ncn; i = i + 1u) {
        nar[i] = (i < old_eg) ? st->aff_ready[i] : 0u;
        if (i < old_eg) {
          naf[i].c = st->aff[i].c; naf[i].off = st->aff[i].off; naf[i].len = st->aff[i].len;
        }
        nlv[i] = (i < old_eg) ? st->tid_to_lvar[i] : CPC_NONE_ID;
        nti[i] = (i < old_eg) ? st->to_int_lvar[i] : CPC_NONE_ID;
      }
      st->aff_ready = nar; st->aff = naf; st->tid_to_lvar = nlv; st->to_int_lvar = nti;
    }
    d->nodes = nn; d->hc_slots = nhs; d->cap_nodes = ncn; d->hc_mask = nmask;
    st->eg->term_to_eid = nte; st->eg->import_stack = nis; st->eg->cap_dag_terms = ncn;
    st->term_to_var = ntv; st->tseitin_done = ntd; st->tseitin_lits = ntl;
    st->ite_lifted = nil; st->step_concl_done = nsc;
    if (nna != nullptr) { st->not_alias_var = nna; }
  }
  return true;
}
bool cdclt_ensure_vars(CdclTState * st, u32 add_vars) {
  if (add_vars <= st->cap_vars - st->n_vars) { return true; }
  u64 sv_used = st->arena.used;
  u32 old_v = st->cap_vars, want_v = st->n_vars + add_vars;
  u32 ncv = (old_v < 64u) ? 64u : old_v;
  while (ncv < want_v && ncv < 0x20000000u) { ncv = ncv << 1u; }
  if (ncv < want_v) { return false; }
  u32 nml = ncv + 16u;
  AtomInfo * nat = reinterpret_cast<AtomInfo *>(
      st->arena.alloc_bytes(static_cast<u64>(ncv + 1u) * sizeof(AtomInfo), 8ULL));
  i32 * nas = reinterpret_cast<i32 *>(st->arena.alloc_bytes((ncv + 1u) * 4ULL, 4ULL));
  i32 * ntr = reinterpret_cast<i32 *>(st->arena.alloc_bytes((ncv + 1u) * 4ULL, 4ULL));
  i32 * nsl = reinterpret_cast<i32 *>(st->arena.alloc_bytes((ncv + 16u) * 4ULL, 4ULL));
  u32 * nvfs = (st->var_fact_step == nullptr) ? nullptr
                 : reinterpret_cast<u32 *>(st->arena.alloc_bytes((ncv + 2u) * 4ULL, 4ULL));
  u32 * negl = reinterpret_cast<u32 *>(st->arena.alloc_bytes((nml + 1u) * 4ULL, 4ULL));
  u32 * npfl = reinterpret_cast<u32 *>(st->arena.alloc_bytes((nml + 1u) * 4ULL, 4ULL));
  u32 * npfs = reinterpret_cast<u32 *>(st->arena.alloc_bytes((nml + 1u) * 4ULL, 4ULL));
  u32 * ndql = reinterpret_cast<u32 *>(st->arena.alloc_bytes((nml + 1u) * 4ULL, 4ULL));
  u32 * narl = (st->at == nullptr) ? nullptr
                 : reinterpret_cast<u32 *>(st->arena.alloc_bytes((nml + 1u) * 4ULL, 4ULL));
  bool gl = (st->lira_ctx != 0ULL && st->var_pos_hyp != nullptr);
  u32 * nph = gl ? reinterpret_cast<u32 *>(st->arena.alloc_bytes((ncv + 2u) * 4ULL, 4ULL))
                 : nullptr;
  u32 * nnh = gl ? reinterpret_cast<u32 *>(st->arena.alloc_bytes((ncv + 2u) * 4ULL, 4ULL))
                 : nullptr;
  u8 * ntd = gl ? st->arena.alloc_bytes(ncv + 2u, 1ULL) : nullptr;
  bool gs = (ncv + 16u > st->cap_scratch_tids);
  u32 * ns = gs ? reinterpret_cast<u32 *>(st->arena.alloc_bytes((ncv + 16u) * 4ULL, 4ULL))
                : nullptr;
  if (nat == nullptr || nas == nullptr || ntr == nullptr || nsl == nullptr ||
      negl == nullptr || npfl == nullptr || npfs == nullptr || ndql == nullptr ||
      (st->var_fact_step != nullptr && nvfs == nullptr) || (st->at != nullptr && narl == nullptr) ||
      (gl && (nph == nullptr || nnh == nullptr || ntd == nullptr)) || (gs && ns == nullptr) ||
      !::sundance::cdcl::cdcl_core_grow_vars(&st->sat, ncv, nas, ntr)) {
    st->arena.used = sv_used; return false;
  }
  for (u32 i = 0u; i <= old_v; i = i + 1u) {
    nat[i].kind = st->atoms[i].kind; nat[i].lhs_eid = st->atoms[i].lhs_eid;
    nat[i].rhs_or_ctor = st->atoms[i].rhs_or_ctor; nat[i].term_id = st->atoms[i].term_id;
    nas[i] = st->assignments[i]; nsl[i] = st->scratch_lits[i];
  }
  for (u32 i = 0u; i < st->trail_len; i = i + 1u) { ntr[i] = st->sat_trail[i]; }
  for (u32 i = 0u; i <= st->max_levels; i = i + 1u) {
    negl[i] = st->eg->level_marks[i];
    npfl[i] = st->pf->level_marks[i]; npfs[i] = st->pf->level_synced[i];
    ndql[i] = st->dq->tester_level_marks[i];
    if (narl != nullptr) { narl[i] = st->at->diseq_level_marks[i]; }
  }
  if (nvfs != nullptr) {
    for (u32 i = 0u; i <= old_v + 1u; i = i + 1u) { nvfs[i] = st->var_fact_step[i]; }
    for (u32 i = old_v + 2u; i <= ncv + 1u; i = i + 1u) { nvfs[i] = CPC_NONE_ID; }
    st->var_fact_step = nvfs;
  }
  if (gl) {
    for (u32 i = 0u; i <= ncv + 1u; i = i + 1u) {
      nph[i] = (i <= old_v + 1u) ? st->var_pos_hyp[i] : CPC_NONE_ID;
      nnh[i] = (i <= old_v + 1u) ? st->var_neg_hyp[i] : CPC_NONE_ID;
      ntd[i] = (i <= old_v + 1u) ? st->eq_trich_done[i] : 0u;
    }
    st->var_pos_hyp = nph; st->var_neg_hyp = nnh; st->eq_trich_done = ntd;
  }
  if (gs) {
    for (u32 i = 0u; i < st->cap_scratch_tids; i = i + 1u) { ns[i] = st->scratch_tids[i]; }
    st->scratch_tids = ns; st->cap_scratch_tids = ncv + 16u;
  }
  st->atoms = nat; st->assignments = nas; st->sat_trail = ntr; st->scratch_lits = nsl;
  st->cap_vars = ncv; st->max_levels = nml;
  st->eg->level_marks = negl; st->eg->max_levels = nml;
  st->pf->level_marks = npfl; st->pf->level_synced = npfs; st->pf->max_levels = nml;
  st->dq->tester_level_marks = ndql; st->dq->max_levels = nml;
  if (narl != nullptr) { st->at->diseq_level_marks = narl; st->at->max_levels = nml; }
  return true;
}
} // namespace sundance
"
cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_base_b "
#include \"sundance_p1_3_cdclt.hpp\"
namespace sundance {
i32 cdclt_new_var(CdclTState * st, u32 kind, u32 lhs_eid, u32 rhs_or_ctor, u32 term_id) {
  if (term_id != CPC_NONE_ID && term_id < st->eg->cap_dag_terms) {
    u32 ex = st->term_to_var[term_id]; if (ex != 0u) { return static_cast<i32>(ex); }
  }
  if (st->n_vars >= st->cap_vars && !cdclt_ensure_vars(st, 1u)) {
    st->theory_incomplete = 1u; return 0;
  }
  u32 v = st->n_vars + 1u; st->n_vars = v;
  st->atoms[v].kind = kind; st->atoms[v].lhs_eid = lhs_eid;
  st->atoms[v].rhs_or_ctor = rhs_or_ctor; st->atoms[v].term_id = term_id;
  st->assignments[v] = 0;
  if (term_id != CPC_NONE_ID && term_id < st->eg->cap_dag_terms) { st->term_to_var[term_id] = v; }
  ::sundance::cdcl::cdcl_core_register_var(st->sat, v, static_cast<i8>(1));
  return static_cast<i32>(v);
}
static inline u32 cdclt_find_bin_eq_node(const DagView * d, u32 a0, u32 a1) {
  u32 op_ar = OP_EQ | (AR_INLINE2 << 16u);
  u64 h = fx_mix64((static_cast<u64>(op_ar) << 32ULL) | static_cast<u64>(d->bool_sort));
  h = fx_mix64(h ^ ((static_cast<u64>(a0) << 32ULL) | static_cast<u64>(a1)));
  u32 sl = static_cast<u32>(h) & d->hc_mask;
  for (u32 guard = 0u; guard <= d->hc_mask; guard = guard + 1u) {
    u32 nid = d->hc_slots[sl];
    if (nid == CPC_NONE_ID) { return CPC_NONE_ID; }
    NodeRec const & nr = d->nodes[nid];
    if (nr.op_ar == op_ar && nr.a0 == a0 && nr.a1 == a1 && nr.sort_id == d->bool_sort) {
      return nid;
    }
    sl = (sl + 1u) & d->hc_mask;
  }
  return CPC_NONE_ID;
}
i32 cdclt_mk_eq_lit_eids(CdclTState * st, u32 u_eid, u32 v_eid) {
  if (u_eid >= st->eg->n_terms || v_eid >= st->eg->n_terms) { return 0; }
  u32 ut = st->eg->node_term[u_eid], vt = st->eg->node_term[v_eid];
  if (ut != CPC_NONE_ID && vt != CPC_NONE_ID) {
    u32 t1 = cdclt_find_bin_eq_node(st->dag, ut, vt);
    if (t1 != CPC_NONE_ID && t1 < st->eg->cap_dag_terms && st->term_to_var[t1] != 0u) {
      return static_cast<i32>(st->term_to_var[t1]);
    }
    if (ut != vt) {
      u32 t2 = cdclt_find_bin_eq_node(st->dag, vt, ut);
      if (t2 != CPC_NONE_ID && t2 < st->eg->cap_dag_terms && st->term_to_var[t2] != 0u) {
        return static_cast<i32>(st->term_to_var[t2]);
      }
    }
    if (ut > vt) {
      u32 tmp_t = ut; ut = vt; vt = tmp_t; u32 tmp_e = u_eid; u_eid = v_eid; v_eid = tmp_e;
    }
    if (!cdclt_ensure_dag(st, 4u, 4u)) { st->theory_incomplete = 1u; return 0; }
    u32 eq_tid = dag_mk_node(st->dag, OP_EQ, AR_INLINE2, ut, vt, st->dag->bool_sort);
    if (eq_tid != CPC_NONE_ID && eq_tid < st->eg->cap_dag_terms && st->term_to_var[eq_tid] != 0u) {
      return static_cast<i32>(st->term_to_var[eq_tid]);
    }
    return cdclt_new_var(st, ATOM_EQ, u_eid, v_eid, eq_tid);
  }
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    if (st->atoms[v].kind == ATOM_EQ &&
        ((st->atoms[v].lhs_eid == u_eid && st->atoms[v].rhs_or_ctor == v_eid) ||
          (st->atoms[v].lhs_eid == v_eid && st->atoms[v].rhs_or_ctor == u_eid))) {
      return static_cast<i32>(v);
    }
  }
  return cdclt_new_var(st, ATOM_EQ, u_eid, v_eid, CPC_NONE_ID);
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
bool cdclt_emit_step_full(CdclTState * st, u32 opc, u32 concl_tid,
                          u32 n_prem, const u32 * prems_args, u32 n_arg) {
  if (st->cpcp_unprovable != 0u) { return false; }
  u32 need = 4u + n_prem + n_arg;
  if (!cdclt_ensure_steps(st, need)) { st->cpcp_unprovable = 1u; return false; }
  u32 off = st->n_step_words;
  st->step_words[off] = opc & 0xFFFFu; st->step_words[off + 1u] = concl_tid;
  st->step_words[off + 2u] = n_prem;   st->step_words[off + 3u] = n_arg;
  for (u32 i = 0u; i < n_prem + n_arg; i = i + 1u) { st->step_words[off + 4u + i] = prems_args[i]; }
  st->n_step_words = off + need; st->n_steps = st->n_steps + 1u;
  return true;
}
void cdclt_emit_step(CdclTState * st, u32 opc, u32 concl_tid,
                     const u32 * args, u32 n_args) {
  cdclt_emit_step_full(st, opc, concl_tid, 0u, args, n_args);
}
u32 cdclt_emit_cc01_blob(CdclTState * st, bool mode_diseq, u32 lhs_eid, u32 rhs_eid) {
  if (st->n_cc01_blobs >= st->cap_cc01_blobs) {
    u32 ncap = (st->cap_cc01_blobs < 64u) ? 64u : (st->cap_cc01_blobs * 2u);
    u32 * no = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    u32 * nl = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    if (no == nullptr || nl == nullptr) { return CPC_NONE_ID; }
    for (u32 i = 0u; i < st->n_cc01_blobs; i = i + 1u) {
      no[i] = st->cc01_offs[i]; nl[i] = st->cc01_lens[i];
    }
    st->cc01_offs = no; st->cc01_lens = nl; st->cap_cc01_blobs = ncap;
  }
  u32 aligned_off = (st->n_aux_bytes + 7u) & (~7u);
  u32 max_w = 16u + st->pf->cap_cc_nodes * 4u + st->pf->cap_out_eqs * 2u;
  if (!cdclt_ensure_aux(st, aligned_off + max_w * 4u)) {
    if (!cdclt_ensure_aux(st, aligned_off + 4096u)) { return CPC_NONE_ID; }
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
  if (!cdclt_ensure_ext(st, n_lits + 1u)) {
    st->theory_incomplete = 1u;
    return;
  }
  u32 w = st->ext_write_pos;
  for (u32 i = 0u; i < n_lits; i = i + 1u) { st->ext_lits[w + i] = lits[i]; }
  st->ext_lits[w + n_lits] = 0; st->ext_write_pos = w + n_lits + 1u;
}
bool cdclt_cpcp_add_base_cl(CdclTState * st, const i32 * lits, u32 nl) {
  if (st->cpcp_unprovable != 0u) { return false; }
  u64 rsv = (st->arena.cap >= 16777216ULL)
              ? ((st->dq != nullptr && st->dq->n_quants > 0u)
                   ? 2097152ULL : ((st->arena.cap * 3ULL) >> 3ULL)) : 0ULL;
  if (st->n_base_cl >= st->cap_base_cl) {
    u32 ncap = (st->cap_base_cl < 256u) ? 256u : (st->cap_base_cl * 2u);
    if (st->arena.used + static_cast<u64>(ncap) * 12ULL + rsv > st->arena.cap) {
      st->cpcp_unprovable = 1u; return false;
    }
    u32 * no = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    u32 * nln = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    u32 * nst = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    if (no == nullptr || nln == nullptr || nst == nullptr) {
      st->cpcp_unprovable = 1u; return false;
    }
    for (u32 i = 0u; i < st->n_base_cl; i = i + 1u) {
      no[i] = st->base_offs[i]; nln[i] = st->base_lens[i]; nst[i] = st->base_step[i];
    }
    st->base_offs = no; st->base_lens = nln; st->base_step = nst; st->cap_base_cl = ncap;
  }
  if (nl > st->cap_base_lits - st->n_base_lits) {
    u32 want = st->n_base_lits + nl;
    u32 ncap = (st->cap_base_lits < 1024u) ? 1024u : st->cap_base_lits;
    while (ncap < want && ncap < 0x40000000u) { ncap = ncap << 1u; }
    if (ncap < want || st->arena.used + static_cast<u64>(ncap) * 4ULL + rsv > st->arena.cap) {
      st->cpcp_unprovable = 1u; return false;
    }
    i32 * nb = reinterpret_cast<i32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    if (nb == nullptr) { st->cpcp_unprovable = 1u; return false; }
    for (u32 i = 0u; i < st->n_base_lits; i = i + 1u) { nb[i] = st->base_lits[i]; }
    st->base_lits = nb; st->cap_base_lits = ncap;
  }
  u32 off = st->n_base_lits;
  for (u32 i = 0u; i < nl; i = i + 1u) { st->base_lits[off + i] = lits[i]; }
  st->n_base_lits = off + nl;
  st->base_offs[st->n_base_cl] = off; st->base_lens[st->n_base_cl] = nl;
  st->base_step[st->n_base_cl] = (st->n_steps > 0u) ? (st->n_steps - 1u) : 0u;
  st->n_base_cl = st->n_base_cl + 1u;
  return true;
}
bool cdclt_cpcp_emit_bool_const(CdclTState * st, u32 tid, i32 unit_lit, bool is_true) {
  if (!cdclt_ensure_dag(st, 4u, 4u)) { st->cpcp_failed = 1u; return false; }
  u32 concl = is_true ? tid : cdclt_mk_not(st->dag, tid);
  if (concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  if (concl < st->eg->cap_dag_terms && (st->step_concl_done[concl] & 1u) != 0u) {
    if ((st->step_concl_done[concl] & 2u) == 0u) {
      st->i32_scr[0] = unit_lit; cdclt_queue_ext_clause(st, st->i32_scr, 1u);
      st->step_concl_done[concl] = st->step_concl_done[concl] | 2u;
    }
    return st->cpcp_failed == 0u;
  }
  u32 n_bn = is_true ? 2u : 3u; u32 root = is_true ? 1u : 2u;
  u32 prog_off = (st->n_aux_bytes + 7u) & (~7u); u32 prog_len = (8u + n_bn * 5u) * 4u;
  u32 tail_off = (prog_off + prog_len + 7u) & (~7u);
  u32 n_tmap = ((tid > concl) ? tid : concl) + 1u;
  if (st->cpcp_unprovable != 0u || n_tmap > 0x04000000u) {
    st->cpcp_unprovable = 1u; cdclt_queue_ext_unit(st, unit_lit);
    if (concl < st->eg->cap_dag_terms) { st->step_concl_done[concl] = 3u; }
    return true;
  }
  u32 end_off = (tail_off + 16u + n_tmap * 4u + 7u) & (~7u);
  if (end_off < tail_off || !cdclt_ensure_aux(st, end_off)) {
    st->cpcp_unprovable = 1u; cdclt_queue_ext_unit(st, unit_lit);
    if (concl < st->eg->cap_dag_terms) { st->step_concl_done[concl] = 3u; }
    return true;
  }
  for (u32 z = st->n_aux_bytes; z < end_off; z = z + 1u) { st->aux_bytes[z] = 0u; }
  u8 * pp = st->aux_bytes + prog_off; u8 * tp = st->aux_bytes + tail_off;
  cdclt_wr_u32_le(pp, 0ULL,  0x31505642u); cdclt_wr_u32_le(pp, 4ULL,  1u);
  cdclt_wr_u32_le(pp, 12ULL, n_bn);        cdclt_wr_u32_le(pp, 20ULL, root);
  cdclt_wr_u32_le(pp, 32ULL, 25u); cdclt_wr_u32_le(pp, 36ULL, 1u);
  cdclt_wr_u32_le(pp, 40ULL, is_true ? 1u : 0u);
  cdclt_wr_u32_le(pp, 52ULL, 26u); cdclt_wr_u32_le(pp, 56ULL, 1u);
  if (!is_true) {
    cdclt_wr_u32_le(pp, 72ULL, 26u); cdclt_wr_u32_le(pp, 76ULL, 1u); cdclt_wr_u32_le(pp, 80ULL, 1u);
  }
  cdclt_wr_u32_le(tp, 4ULL, n_tmap);
  for (u32 i = 0u; i < n_tmap; i = i + 1u) {
    cdclt_wr_u32_le(tp, 16ULL + static_cast<u64>(i) * 4ULL, CPC_NONE_ID);
  }
  cdclt_wr_u32_le(tp, 16ULL + static_cast<u64>(tid) * 4ULL, 0u);
  if (!is_true) { cdclt_wr_u32_le(tp, 16ULL + static_cast<u64>(concl) * 4ULL, 1u); }
  st->n_aux_bytes = end_off; st->last_non_cc_aux = end_off;
  st->u32_scr[0] = prog_off; st->u32_scr[1] = prog_len;
  cdclt_emit_step(st, STEP_SUB_ART, concl, st->u32_scr, 2u);
  st->i32_scr[0] = unit_lit;
  cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u);
  cdclt_queue_ext_clause(st, st->i32_scr, 1u);
  if (concl < st->eg->cap_dag_terms) { st->step_concl_done[concl] = 3u; }
  return true;
}
i32 cdclt_intern_formula_lit(CdclTState * st, u32 tid) {
  i32 sign = 1;
  u32 cur = tid;
  u32 steps = 0u;
  while (cur < st->dag->n_nodes && steps < 64u) {
    NodeRec const & nd = st->dag->nodes[cur];
    if (node_op(nd) == OP_NOT && node_ar(nd) == AR_INLINE1) {
      sign = -sign; cur = nd.a0; steps = steps + 1u;
    } else { break; }
  }
  if (cur >= st->dag->n_nodes) { return 0; }
  if (cur < st->eg->cap_dag_terms && st->term_to_var[cur] != 0u) {
    return sign * static_cast<i32>(st->term_to_var[cur]);
  }
  NodeRec const & nd = st->dag->nodes[cur];
  u32 op = node_op(nd); u32 ar = node_ar(nd);
  if ((op == OP_BOOL_TRUE || op == OP_BOOL_FALSE) && ar == AR_INLINE0) {
    if (!cdclt_ensure_dag(st, 4u, 4u)) { st->theory_incomplete = 1u; return 0; }
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, cur);
    if (v != 0) {
      i32 ulit = (op == OP_BOOL_TRUE) ? v : -v;
      if (st->cpcp_mode != 0u) {
        cdclt_cpcp_emit_bool_const(st, cur, ulit, op == OP_BOOL_TRUE);
      } else {
        cdclt_queue_ext_unit(st, ulit);
      }
    }
    return sign * v;
  }
  if ((op == OP_EQ || op == OP_DISTINCT) && ar == AR_INLINE2) {
    u32 le = eg_import_dag_term(st->eg, st->dag, nd.a0);
    u32 re = eg_import_dag_term(st->eg, st->dag, nd.a1);
    pf_sync_from_egraph(st->pf, st->eg);
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { st->theory_incomplete = 1u; return 0; }
    i32 v = cdclt_mk_eq_lit_eids(st, le, re);
    return ((op == OP_DISTINCT) ? -sign : sign) * v;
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
        u32 teid = eg_import_dag_term(st->eg, st->dag, st->dag->pool[nd.a0 + 1u]);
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
        eg_import_dag_term(st->eg, st->dag, cur); pf_sync_from_egraph(st->pf, st->eg);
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
} // namespace sundance
"
cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_cpcp_tseitin "
#include \"sundance_p1_3_cdclt.hpp\"
namespace sundance {
u32 cdclt_cpcp_mk_pooled_or(DagView * d, const u32 * lits, u32 n_lits) {
  if (n_lits == 1u) { return (lits[0] < d->n_nodes) ? lits[0] : CPC_NONE_ID; }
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
i32 cdclt_cpcp_pos_lit(CdclTState * st, u32 tid) {
  i32 l = st->tseitin_lits[tid];
  if (l >= 0 || st->cpcp_unprovable != 0u) { return l; }
  if (tid < st->eg->cap_dag_terms && st->not_alias_var[tid] != 0u) {
    return static_cast<i32>(st->not_alias_var[tid]);
  }
  if (!cdclt_ensure_dag(st, 16u, 16u) || !cdclt_ensure_vars(st, 4u)) {
    st->cpcp_unprovable = 1u; return l;
  }
  DagView * d = st->dag;
  u32 inner = st->atoms[static_cast<u32>(-l)].term_id;
  u32 f1 = dag_mk_node(d, OP_IMPLIES, AR_INLINE2, inner, inner, d->bool_sort);
  u32 f2 = dag_mk_node(d, OP_IMPLIES, AR_INLINE2, tid, tid, d->bool_sort);
  u32 nf1 = cdclt_mk_not(d, f1); u32 nf2 = cdclt_mk_not(d, f2); u32 nnt = cdclt_mk_not(d, tid);
  if (nf1 == CPC_NONE_ID || nf2 == CPC_NONE_ID || nnt == CPC_NONE_ID) {
    st->cpcp_failed = 1u; st->theory_incomplete = 1u; return 0;
  }
  i32 vf1 = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, f1);
  i32 vf2 = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, f2);
  u32 vnt_u = st->n_vars + 1u; st->n_vars = vnt_u;
  st->atoms[vnt_u].kind = ATOM_BOOL; st->atoms[vnt_u].lhs_eid = CPC_NONE_ID;
  st->atoms[vnt_u].rhs_or_ctor = 0u; st->atoms[vnt_u].term_id = tid;
  st->assignments[vnt_u] = 0;
  ::sundance::cdcl::cdcl_core_register_var(st->sat, vnt_u, static_cast<i8>(1));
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
static bool cdclt_register_dist_clique(CdclTState * st, u32 sub, i32 gv) {
  DagView * d = st->dag; NodeRec const & nd = d->nodes[sub]; u32 k = nd.a1;
  if (st->n_dist_cliques >= st->cap_dist_cliques) {
    u32 ncap = (st->cap_dist_cliques < 64u) ? 64u : (st->cap_dist_cliques * 2u);
    DistClique * nc = reinterpret_cast<DistClique *>(
        st->arena.alloc_bytes(static_cast<u64>(ncap) * sizeof(DistClique), 8ULL));
    if (nc == nullptr) { st->theory_incomplete = 1u; return false; }
    for (u32 i = 0u; i < st->n_dist_cliques; i = i + 1u) {
      nc[i].tid = st->dist_cliques[i].tid; nc[i].gv = st->dist_cliques[i].gv;
      nc[i].eids_off = st->dist_cliques[i].eids_off; nc[i].k = st->dist_cliques[i].k;
    }
    st->dist_cliques = nc; st->cap_dist_cliques = ncap;
  }
  if (k > st->cap_dist_eids - st->n_dist_eids) {
    u32 want = st->n_dist_eids + k;
    u32 ncap = (st->cap_dist_eids < 512u) ? 512u : st->cap_dist_eids;
    while (ncap < want && ncap < 0x20000000u) { ncap = ncap << 1u; }
    if (ncap < want) { st->theory_incomplete = 1u; return false; }
    u32 * ne = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    if (ne == nullptr) { st->theory_incomplete = 1u; return false; }
    for (u32 i = 0u; i < st->n_dist_eids; i = i + 1u) { ne[i] = st->dist_eids[i]; }
    st->dist_eids = ne; st->cap_dist_eids = ncap;
  }
  u32 eoff = st->n_dist_eids;
  for (u32 j = 0u; j < k; j = j + 1u) {
    u32 ej = eg_import_dag_term(st->eg, d, d->pool[nd.a0 + j]);
    if (ej == CPC_NONE_ID) { st->theory_incomplete = 1u; return false; }
    st->dist_eids[eoff + j] = ej;
  }
  pf_sync_from_egraph(st->pf, st->eg);
  u32 cidx = st->n_dist_cliques;
  st->dist_cliques[cidx].tid = sub; st->dist_cliques[cidx].gv = gv;
  st->dist_cliques[cidx].eids_off = eoff; st->dist_cliques[cidx].k = k;
  st->n_dist_eids = eoff + k; st->n_dist_cliques = cidx + 1u;
  return true;
}
static bool cdclt_cpcp_emit_dist2_pos(CdclTState * st, u32 dist_tid, i32 vd, i32 veq) {
  if (!cdclt_ensure_dag(st, 8u, 8u)) { st->cpcp_failed = 1u; return false; }
  DagView * d = st->dag;
  u32 a_tid = d->nodes[dist_tid].a0; u32 b_tid = d->nodes[dist_tid].a1;
  u32 eq_tid = st->atoms[static_cast<u32>(veq)].term_id;
  u32 concl = cdclt_mk_or2(d, dist_tid, eq_tid);
  if (concl == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  if (concl < st->eg->cap_dag_terms && (st->step_concl_done[concl] & 1u) != 0u) {
    if ((st->step_concl_done[concl] & 2u) == 0u) {
      st->i32_scr[0] = vd; st->i32_scr[1] = veq; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
      st->step_concl_done[concl] = st->step_concl_done[concl] | 2u;
    }
    return st->cpcp_failed == 0u;
  }
  bool same = (a_tid == b_tid); u32 n_cc = same ? 1u : 2u; u32 neq = same ? 0u : 1u;
  u32 cc_off = (st->n_aux_bytes + 7u) & (~7u); u32 cc_len = (6u + 4u * n_cc + 2u * neq) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & (~7u);
  if (!cdclt_ensure_aux(st, end_off)) { st->cpcp_failed = 1u; return false; }
  for (u32 z = st->n_aux_bytes; z < end_off; z = z + 1u) { st->aux_bytes[z] = 0u; }
  u8 * cp = st->aux_bytes + cc_off; u8 * mp = st->aux_bytes + map_off;
  cdclt_wr_u32_le(cp, 0ULL,  0x31304343u); cdclt_wr_u32_le(cp, 4ULL,  n_cc);
  cdclt_wr_u32_le(cp, 8ULL,  neq);         cdclt_wr_u32_le(cp, 20ULL, same ? 0u : 1u);
  cdclt_wr_u32_le(cp, 28ULL, a_tid);       cdclt_wr_u32_le(mp, 0ULL,  a_tid);
  if (!same) {
    cdclt_wr_u32_le(cp, 44ULL, b_tid); cdclt_wr_u32_le(mp, 4ULL, b_tid);
    cdclt_wr_u32_le(cp, 60ULL, 1u);
  }
  st->n_aux_bytes = end_off; st->u32_scr[0] = cc_off; st->u32_scr[1] = cc_len;
  st->u32_scr[2] = map_off; st->u32_scr[3] = n_cc;
  if (!cdclt_emit_step_full(st, STEP_SUB_CC, concl, 0u, st->u32_scr, 4u)) { return false; }
  st->i32_scr[0] = vd; st->i32_scr[1] = veq;
  if (!cdclt_cpcp_add_base_cl(st, st->i32_scr, 2u)) { return false; }
  cdclt_queue_ext_clause(st, st->i32_scr, 2u);
  if (concl < st->eg->cap_dag_terms) { st->step_concl_done[concl] = 3u; }
  return st->cpcp_failed == 0u;
}
static bool cdclt_cpcp_emit_dist2_neg(CdclTState * st, u32 dist_tid, i32 vd, i32 veq) {
  if (!cdclt_ensure_dag(st, 16u, 16u) || !cdclt_ensure_vars(st, 2u)) {
    st->cpcp_failed = 1u; return false;
  }
  DagView * d = st->dag;
  u32 a_tid = d->nodes[dist_tid].a0; u32 b_tid = d->nodes[dist_tid].a1;
  u32 eq_tid = st->atoms[static_cast<u32>(veq)].term_id;
  u32 neq_tid = cdclt_mk_not(d, eq_tid); u32 ndist_tid = cdclt_mk_not(d, dist_tid);
  if (neq_tid == CPC_NONE_ID || ndist_tid == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  u32 imp_tid = dag_mk_node(d, OP_IMPLIES, AR_INLINE2, dist_tid, neq_tid, d->bool_sort);
  u32 nimp_tid = (imp_tid != CPC_NONE_ID) ? cdclt_mk_not(d, imp_tid) : CPC_NONE_ID;
  u32 cl_tid = (nimp_tid != CPC_NONE_ID) ? cdclt_mk_or3(st, nimp_tid, ndist_tid, neq_tid)
                                         : CPC_NONE_ID;
  if (cl_tid == CPC_NONE_ID) { st->cpcp_failed = 1u; return false; }
  if (cl_tid < st->eg->cap_dag_terms && (st->step_concl_done[cl_tid] & 1u) != 0u) {
    if ((st->step_concl_done[cl_tid] & 2u) == 0u) {
      st->i32_scr[0] = -vd; st->i32_scr[1] = -veq; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
      st->step_concl_done[cl_tid] = st->step_concl_done[cl_tid] | 2u;
    }
    return st->cpcp_failed == 0u;
  }
  i32 v_imp = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, imp_tid);
  if (v_imp <= 0 || !cdclt_ensure_steps(st, 22u)) { st->cpcp_failed = 1u; return false; }
  bool same = (a_tid == b_tid); u32 n_cc = same ? 1u : 2u; u32 neq = same ? 0u : 1u;
  u32 cc_off = (st->n_aux_bytes + 7u) & (~7u); u32 cc_len = (6u + 4u * n_cc + 2u * neq + 2u) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & (~7u);
  if (!cdclt_ensure_aux(st, end_off)) { st->cpcp_failed = 1u; return false; }
  for (u32 z = st->n_aux_bytes; z < end_off; z = z + 1u) { st->aux_bytes[z] = 0u; }
  u8 * cp = st->aux_bytes + cc_off; u8 * mp = st->aux_bytes + map_off;
  cdclt_wr_u32_le(cp, 0ULL,  0x31304343u); cdclt_wr_u32_le(cp, 4ULL,  n_cc);
  cdclt_wr_u32_le(cp, 8ULL,  neq);         cdclt_wr_u32_le(cp, 12ULL, 1u);
  cdclt_wr_u32_le(cp, 28ULL, a_tid);       cdclt_wr_u32_le(mp, 0ULL,  a_tid);
  if (!same) {
    cdclt_wr_u32_le(cp, 44ULL, b_tid); cdclt_wr_u32_le(mp, 4ULL, b_tid);
    cdclt_wr_u32_le(cp, 60ULL, 1u);    cdclt_wr_u32_le(cp, 68ULL, 1u);
  }
  st->n_aux_bytes = end_off; u32 s0 = st->n_steps;
  if (!cdclt_emit_step_full(st, STEP_PUSH, dist_tid, 0u, nullptr, 0u)) { return false; }
  u32 s1 = st->n_steps;
  st->u32_scr[0] = s0; st->u32_scr[1] = cc_off; st->u32_scr[2] = cc_len;
  st->u32_scr[3] = map_off; st->u32_scr[4] = n_cc;
  if (!cdclt_emit_step_full(st, STEP_SUB_CC, neq_tid, 1u, st->u32_scr, 4u)) { return false; }
  st->u32_scr[0] = s1;
  if (!cdclt_emit_step_full(st, STEP_POP, imp_tid, 1u, st->u32_scr, 0u)) { return false; }
  st->i32_scr[0] = v_imp;
  if (!cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u)) { return false; }
  if (!cdclt_emit_step_full(st, 0x0044u, cl_tid, 0u, nullptr, 0u)) { return false; }
  st->i32_scr[0] = -v_imp; st->i32_scr[1] = -vd; st->i32_scr[2] = -veq;
  if (!cdclt_cpcp_add_base_cl(st, st->i32_scr, 3u)) { return false; }
  st->i32_scr[0] = v_imp; cdclt_queue_ext_clause(st, st->i32_scr, 1u);
  st->i32_scr[0] = -vd; st->i32_scr[1] = -veq; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
  if (cl_tid < st->eg->cap_dag_terms) { st->step_concl_done[cl_tid] = 3u; }
  return st->cpcp_failed == 0u;
}
static bool cdclt_cpcp_lift_ite(CdclTState * st, u32 sub) {
  if (!cdclt_ensure_dag(st, 16u, 16u)) { return false; }
  DagView * d = st->dag; u32 po = d->nodes[sub].a0;
  i32 pc = cdclt_cpcp_pos_lit(st, d->pool[po]);
  u32 eu = eg_import_dag_term(st->eg, d, sub);
  u32 et = eg_import_dag_term(st->eg, d, d->pool[po + 1u]);
  u32 ee = eg_import_dag_term(st->eg, d, d->pool[po + 2u]);
  pf_sync_from_egraph(st->pf, st->eg);
  if (pc == 0 || eu == CPC_NONE_ID || et == CPC_NONE_ID || ee == CPC_NONE_ID) { return false; }
  i32 eqt = cdclt_mk_eq_lit_eids(st, eu, et); i32 eqe = cdclt_mk_eq_lit_eids(st, eu, ee);
  if (eqt <= 0 || eqe <= 0) { return false; }
  st->i32_scr[0] = -pc; st->i32_scr[1] = eqt; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
  st->i32_scr[0] = pc; st->i32_scr[1] = eqe; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
  return true;
}
static bool cdclt_cpcp_encode_gate(CdclTState * st, u32 sub) {
  u32 nd_a0 = st->dag->nodes[sub].a0, nd_a1 = st->dag->nodes[sub].a1;
  u32 nd_oa = st->dag->nodes[sub].op_ar, nd_sid = st->dag->nodes[sub].sort_id;
  u32 op = nd_oa & 0xFFFFu, ar = nd_oa >> 16u;
  bool unp = (st->cpcp_unprovable != 0u);
  u32 nc_est = (ar == AR_POOLED) ? nd_a1 : ((ar == AR_INLINE2) ? 2u : 1u);
  u32 need_nd = unp ? 8u : ((nc_est < 65536u) ? (nc_est * 4u + 32u) : 64u);
  if (!cdclt_ensure_dag(st, need_nd, unp ? 16u : (need_nd * 2u)) ||
      !cdclt_ensure_vars(st, (nc_est < 65536u) ? (nc_est + 8u) : 16u)) { return false; }
  DagView * d = st->dag;
  if (op == OP_NOT && ar == AR_INLINE1) {
    i32 p = cdclt_cpcp_pos_lit(st, nd_a0);
    if (p == 0) { return false; }
    st->tseitin_lits[sub] = -p; return true;
  }
  if ((op == OP_AND || op == OP_OR) && (ar == AR_INLINE2 || ar == AR_POOLED)) {
    u32 nc = (ar == AR_INLINE2) ? 2u : nd_a1;
    if (nc == 1u && ar == AR_POOLED) {
      st->tseitin_lits[sub] = st->tseitin_lits[d->pool[nd_a0]]; return st->tseitin_lits[sub] != 0;
    }
    if (nc == 0u || nc + 2u > st->cap_vars) { st->cpcp_failed = 1u; return false; }
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
    u32 nf = unp ? 0u : cdclt_mk_not(d, sub); bool is_and = (op == OP_AND);
    if (v == 0 || nf == CPC_NONE_ID) { return false; }
    st->scratch_tids[0] = is_and ? sub : nf; st->scratch_lits[0] = is_and ? v : -v;
    for (u32 i = 0u; i < nc; i = i + 1u) {
      u32 ci = (ar == AR_INLINE2) ? ((i == 0u) ? nd_a0 : nd_a1) : d->pool[nd_a0 + i];
      i32 lci = st->tseitin_lits[ci]; i32 pci = (lci == 0) ? 0 : cdclt_cpcp_pos_lit(st, ci);
      u32 nci = unp ? 0u : cdclt_mk_not(d, ci);
      if (lci == 0 || pci == 0 || nci == CPC_NONE_ID) { return false; }
      if (is_and) {
        if (!cdclt_cpcp_cl2(st, 0x0040u, unp ? 0u : cdclt_mk_or2(d, nf, ci), -v, lci)) return false;
        st->scratch_tids[1u + i] = nci; st->scratch_lits[1u + i] = -pci;
      } else {
        if (!cdclt_cpcp_cl2(st, 0x0043u, unp ? 0u : cdclt_mk_or2(d, sub, nci), v, -pci))
          return false;
        st->scratch_tids[1u + i] = ci; st->scratch_lits[1u + i] = lci;
      }
    }
    u32 big_or = unp ? 0u : cdclt_cpcp_mk_pooled_or(d, st->scratch_tids, nc + 1u);
    if (!cdclt_cpcp_emit_cl(st, is_and ? 0x0041u : 0x0042u, big_or, st->scratch_lits, nc + 1u)) {
      return false;
    }
    st->tseitin_lits[sub] = v; return true;
  }
  if (((op == OP_IMPLIES || op == OP_XOR) && ar == AR_INLINE2) ||
      (op == OP_EQ && ar == AR_INLINE2 && d->nodes[nd_a0].sort_id == d->bool_sort) ||
      (op == OP_ITE && ar == AR_POOLED && nd_a1 == 3u && nd_sid == d->bool_sort)) {
    u32 p = (op == OP_ITE) ? d->pool[nd_a0] : nd_a0;
    u32 q = (op == OP_ITE) ? d->pool[nd_a0 + 1u] : nd_a1;
    i32 lp = st->tseitin_lits[p], lq = st->tseitin_lits[q];
    i32 pp = cdclt_cpcp_pos_lit(st, p), pq = cdclt_cpcp_pos_lit(st, q);
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
    u32 nf = unp ? 0u : cdclt_mk_not(d, sub), np = unp ? 0u : cdclt_mk_not(d, p);
    u32 nq = unp ? 0u : cdclt_mk_not(d, q);
    if (lp == 0 || lq == 0 || pp == 0 || pq == 0 || v == 0 ||
        nf == CPC_NONE_ID || np == CPC_NONE_ID || nq == CPC_NONE_ID) { return false; }
    bool ok = false;
    if (op == OP_IMPLIES) {
      ok = cdclt_cpcp_cl3(st, 0x0044u, unp ? 0u : cdclt_mk_or3(st, nf, np, q), -v, -pp, lq) &&
           cdclt_cpcp_cl2(st, 0x0045u, unp ? 0u : cdclt_mk_or2(d, sub, p), v, lp) &&
           cdclt_cpcp_cl2(st, 0x0046u, unp ? 0u : cdclt_mk_or2(d, sub, nq), v, -pq);
    } else if (op == OP_EQ) {
      ok = cdclt_cpcp_cl3(st, 0x0047u, unp ? 0u : cdclt_mk_or3(st, nf, np, q), -v, -pp, lq) &&
           cdclt_cpcp_cl3(st, 0x0048u, unp ? 0u : cdclt_mk_or3(st, nf, p, nq), -v, lp, -pq) &&
           cdclt_cpcp_cl3(st, 0x0049u, unp ? 0u : cdclt_mk_or3(st, sub, p, q), v, lp, lq) &&
           cdclt_cpcp_cl3(st, 0x004Au, unp ? 0u : cdclt_mk_or3(st, sub, np, nq), v, -pp, -pq);
    } else if (op == OP_XOR) {
      ok = cdclt_cpcp_cl3(st, 0x004Bu, unp ? 0u : cdclt_mk_or3(st, nf, p, q), -v, lp, lq) &&
           cdclt_cpcp_cl3(st, 0x004Cu, unp ? 0u : cdclt_mk_or3(st, nf, np, nq), -v, -pp, -pq) &&
           cdclt_cpcp_cl3(st, 0x004Du, unp ? 0u : cdclt_mk_or3(st, sub, np, q), v, -pp, lq) &&
           cdclt_cpcp_cl3(st, 0x004Eu, unp ? 0u : cdclt_mk_or3(st, sub, p, nq), v, lp, -pq);
    } else {
      u32 e = d->pool[nd_a0 + 2u]; i32 le = st->tseitin_lits[e], pe = cdclt_cpcp_pos_lit(st, e);
      u32 ne = unp ? 0u : cdclt_mk_not(d, e);
      ok = (le != 0 && pe != 0 && ne != CPC_NONE_ID) &&
           cdclt_cpcp_cl3(st, 0x004Fu, unp ? 0u : cdclt_mk_or3(st, nf, np, q), -v, -pp, lq) &&
           cdclt_cpcp_cl3(st, 0x0050u, unp ? 0u : cdclt_mk_or3(st, nf, p, e), -v, lp, le) &&
           cdclt_cpcp_cl3(st, 0x0051u, unp ? 0u : cdclt_mk_or3(st, nf, q, e), -v, lq, le) &&
           cdclt_cpcp_cl3(st, 0x0052u, unp ? 0u : cdclt_mk_or3(st, sub, np, nq), v, -pp, -pq) &&
           cdclt_cpcp_cl3(st, 0x0053u, unp ? 0u : cdclt_mk_or3(st, sub, p, ne), v, lp, -pe) &&
           cdclt_cpcp_cl3(st, 0x0054u, unp ? 0u : cdclt_mk_or3(st, sub, nq, ne), v, -pq, -pe);
    }
    st->tseitin_lits[sub] = v; return ok;
  }
  if (op == OP_EQ && ar == AR_INLINE2) {
    u32 le = eg_import_dag_term(st->eg, d, nd_a0);
    u32 re = eg_import_dag_term(st->eg, d, nd_a1);
    pf_sync_from_egraph(st->pf, st->eg);
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { return false; }
    i32 v = cdclt_new_var(st, ATOM_EQ, le, re, sub);
    if (v <= 0) { return false; }
    if (nd_a0 == nd_a1 && !cdclt_cpcp_emit_refl_cc(st, nd_a0, sub, v)) { return false; }
    st->tseitin_lits[sub] = v; return true;
  }
  if (st->lira_ctx != 0ULL &&
      ((op >= 0x0029u && op <= 0x002Cu) || (op >= 0x003Au && op <= 0x003Du) ||
       op == 0x0032u || (op == OP_EQ && ar == AR_POOLED))) {
    i32 av = cdclt_encode_arith_atom(st, sub);
    st->tseitin_lits[sub] = av; return av != 0;
  }
  if (op == OP_DISTINCT && ar == AR_INLINE2) {
    u32 le = eg_import_dag_term(st->eg, d, nd_a0); u32 re = eg_import_dag_term(st->eg, d, nd_a1);
    pf_sync_from_egraph(st->pf, st->eg);
    if (le == CPC_NONE_ID || re == CPC_NONE_ID) { return false; }
    i32 vd = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
    i32 veq = cdclt_mk_eq_lit_eids(st, le, re);
    if (vd <= 0 || veq <= 0) { return false; }
    u32 eq_tid = st->atoms[static_cast<u32>(veq)].term_id;
    if (eq_tid == CPC_NONE_ID || eq_tid >= d->n_nodes ||
        !((d->nodes[eq_tid].a0 == nd_a0 && d->nodes[eq_tid].a1 == nd_a1) ||
          (d->nodes[eq_tid].a0 == nd_a1 && d->nodes[eq_tid].a1 == nd_a0))) {
      veq = cdclt_mk_eq_ordered(st, le, re, nd_a0, nd_a1);
      if (veq <= 0) { return false; }
    }
    if (!cdclt_cpcp_emit_dist2_pos(st, sub, vd, veq) ||
        !cdclt_cpcp_emit_dist2_neg(st, sub, vd, veq)) { return false; }
    st->tseitin_lits[sub] = vd; return true;
  }
  if (op == OP_DISTINCT && ar == AR_POOLED && nd_a1 >= 2u && nd_a1 <= 512u) {
    i32 gv = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
    if (gv <= 0 || !cdclt_register_dist_clique(st, sub, gv)) { return false; }
    st->tseitin_lits[sub] = gv; return true;
  }
  i32 al = cdclt_intern_formula_lit(st, sub);
  st->tseitin_lits[sub] = al; return al != 0;
}
static bool cd_ensure_ts_stk(CdclTState * st, u32 need) {
  if (need <= st->cap_ts_stk) { return true; }
  u32 nc = (st->cap_ts_stk < 2048u) ? 2048u : st->cap_ts_stk;
  while (nc < need && nc < 0x20000000u) { nc = nc << 1u; }
  if (nc < need) { return false; }
  u32 * ns = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 4ULL, 4ULL));
  if (ns == nullptr) { return false; }
  for (u32 i = 0u; i < st->cap_ts_stk; i = i + 1u) { ns[i] = st->ts_stk[i]; }
  st->ts_stk = ns; st->cap_ts_stk = nc; return true;
}
static inline u32 cdclt_push_cpcp_vis(CdclTState * st, u32 sp, u32 c) {
  DagView * d = st->dag;
  if (c >= d->n_nodes || c >= st->eg->cap_dag_terms) { return sp; }
  bool is_b = (d->nodes[c].sort_id == d->bool_sort);
  if ((is_b && st->tseitin_done[c] == 0u) || (!is_b && st->ite_lifted[c] == 0u)) {
    st->ts_stk[sp] = c << 1u; return sp + 1u;
  }
  return sp;
}
static void cd_drain_ext_lvl0(CdclTState * st) {
  if (st->decision_level != 0u || st->ext_write_pos < 16384u || st->root_unsat != 0u) { return; }
  u32 rp = st->ext_read_pos, wp = st->ext_write_pos;
  st->ext_read_pos = 0u; st->ext_write_pos = 0u;
  if (!::sundance::cdcl::cdcl_core_prepare_ext_batch(st->sat, st->ext_lits, rp, wp)) {
    st->theory_incomplete = 1u; return;
  }
  if (st->sat.unsat != 0u) { st->root_unsat = 1u; return; }
  u32 cr = ::sundance::cdcl::cdcl_core_commit_ext_batch(st->sat);
  if (st->sat.oom != 0u) { st->theory_incomplete = 1u; }
  else if (st->sat.unsat != 0u ||
           (cr != 0u && !::sundance::cdcl::cdcl_core_analyze_uip(st->sat, cr))) {
    if (st->sat.oom != 0u) { st->theory_incomplete = 1u; } else { st->root_unsat = 1u; }
  }
  st->trail_len = st->sat.trail_len;
}
i32 cdclt_cpcp_tseitin_encode(CdclTState * st, u32 root_tid) {
  DagView * d = st->dag;
  if (root_tid >= d->n_nodes || root_tid >= st->eg->cap_dag_terms) {
    st->theory_incomplete = 1u; return 0;
  }
  if (st->tseitin_done[root_tid] == static_cast<u8>(2u)) { return st->tseitin_lits[root_tid]; }
  if (!cd_ensure_ts_stk(st, 2048u)) { st->theory_incomplete = 1u; return 0; }
  st->ts_stk[0] = root_tid << 1u; u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 item = st->ts_stk[sp], u = item >> 1u;
    bool is_b = (d->nodes[u].sort_id == d->bool_sort);
    if ((item & 1u) == 0u) {
      if (is_b) {
        if (st->tseitin_done[u] != 0u) { continue; }
        st->tseitin_done[u] = 1u;
      } else {
        if (st->ite_lifted[u] != 0u) { continue; }
        st->ite_lifted[u] = 1u;
      }
      u32 op = node_op(d->nodes[u]), ar = node_ar(d->nodes[u]);
      u32 add = (ar == AR_POOLED || ar == AR_SYM_APP) ? d->nodes[u].a1 : 2u;
      if (!cd_ensure_ts_stk(st, sp + add + 2u)) { st->theory_incomplete = 1u; return 0; }
      st->ts_stk[sp] = (u << 1u) | 1u; sp += 1u;
      if (is_b && (op == OP_FORALL || op == OP_EXISTS)) { continue; }
      NodeRec const & nd = d->nodes[u];
      if (ar == AR_INLINE1) { sp = cdclt_push_cpcp_vis(st, sp, nd.a0); }
      else if (op == OP_DT_TESTER && ar == AR_INLINE2) { sp = cdclt_push_cpcp_vis(st, sp, nd.a1); }
      else if (ar == AR_INLINE2) {
        sp = cdclt_push_cpcp_vis(st, cdclt_push_cpcp_vis(st, sp, nd.a1), nd.a0);
      } else if (ar == AR_POOLED || (op == OP_SYM_APP && ar == AR_SYM_APP)) {
        u32 j0 = (ar == AR_POOLED) ? 0u : 1u;
        for (u32 j = nd.a1; j > j0; j = j - 1u) {
          sp = cdclt_push_cpcp_vis(st, sp, d->pool[nd.a0 + j - 1u]);
        }
      }
    } else if (is_b) {
      if (st->tseitin_done[u] == static_cast<u8>(2u)) { continue; }
      if (!cdclt_cpcp_encode_gate(st, u)) {
        st->cpcp_failed = 1u; st->theory_incomplete = 1u; return 0;
      }
      st->tseitin_done[u] = static_cast<u8>(2u);
      cd_drain_ext_lvl0(st);
    } else if (st->ite_lifted[u] != static_cast<u8>(2u)) {
      NodeRec const & snd = d->nodes[u];
      if (st->lira_ctx != 0ULL && cdclt_is_arith_sort(st, snd.sort_id) &&
          !cdclt_linearize_one(st, u)) {
        st->cpcp_failed = 1u; st->theory_incomplete = 1u; return 0;
      }
      if (node_op(snd) == OP_ITE && node_ar(snd) == AR_POOLED && snd.a1 == 3u &&
          !cdclt_cpcp_lift_ite(st, u)) {
        st->cpcp_failed = 1u; st->theory_incomplete = 1u; return 0;
      }
      st->ite_lifted[u] = static_cast<u8>(2u);
    }
  }
  if (st->lira_ctx != 0ULL && !cdclt_sync_arith_eq_vars(st)) {
    st->cpcp_failed = 1u; st->theory_incomplete = 1u; return 0;
  }
  return st->tseitin_lits[root_tid];
}
} // namespace sundance
"
cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_cpcp_theory_a "
#include \"sundance_p1_3_cdclt.hpp\"
namespace sundance {
static u32 cdclt_cpcp_lits_to_or(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) { return st->dag->false_term; }
  if (!cdclt_ensure_dag(st, n_lits + 8u, n_lits + 8u)) { return CPC_NONE_ID; }
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    i32 l = lits[i]; u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
    u32 tid = (v <= st->n_vars) ? st->atoms[v].term_id : CPC_NONE_ID;
    if (tid == CPC_NONE_ID) { return CPC_NONE_ID; }
    if (l < 0) { tid = cdclt_mk_not(st->dag, tid); }
    if (tid == CPC_NONE_ID) { return CPC_NONE_ID; }
    st->scratch_tids[i] = tid;
  }
  return cdclt_cpcp_mk_pooled_or(st->dag, st->scratch_tids, n_lits);
}
static bool cdclt_cpcp_emit_cc_raw(CdclTState * st, bool mode_diseq,
                                   u32 lhs_eid, u32 rhs_eid, i32 tail_lit) {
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
    if (mode_diseq && st->atoms[tv].kind == ATOM_DISEQ && tail_lit > 0) {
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
  if (prem_id == CPC_NONE_ID && concl < st->eg->cap_dag_terms &&
      (st->step_concl_done[concl] & 4u) != 0u) {
    cdclt_queue_ext_clause(st, st->scratch_lits, clen);
    return true;
  }
  u32 cc_off = (st->n_aux_bytes + 7u) & (~7u);
  u32 est_w = 16u + st->eg->n_terms * 6u;
  if (!cdclt_ensure_aux(st, cc_off + est_w * 4u) && !cdclt_ensure_aux(st, cc_off + 4096u)) {
    st->cpcp_failed = 1u; return false;
  }
  for (u32 b = st->n_aux_bytes; b < cc_off; b = b + 1u) { st->aux_bytes[b] = 0u; }
  u32 * dst_w = reinterpret_cast<u32 *>(st->aux_bytes + cc_off);
  u32 nw = pf_emit_cc01(st->pf, st->eg, mode_diseq, lhs_eid, rhs_eid,
                        dst_w, (st->cap_aux_bytes - cc_off) >> 2u);
  if (nw == 0u) {
    u32 max_w = 16u + st->pf->n_cc_nodes * 4u + st->pf->n_out_eqs * 2u + 8u;
    if (!cdclt_ensure_aux(st, cc_off + max_w * 4u)) { st->cpcp_failed = 1u; return false; }
    dst_w = reinterpret_cast<u32 *>(st->aux_bytes + cc_off);
    nw = pf_emit_cc01(st->pf, st->eg, mode_diseq, lhs_eid, rhs_eid,
                      dst_w, (st->cap_aux_bytes - cc_off) >> 2u);
    if (nw == 0u) { st->cpcp_failed = 1u; return false; }
  }
  u32 cc_len = nw * 4u; u32 n_cc = st->pf->n_cc_nodes;
  st->n_aux_bytes = cc_off + cc_len;
  u32 map_off = (cc_off + cc_len + 7u) & (~7u);
  u32 end_off = (map_off + n_cc * 4u + 7u) & (~7u);
  if (!cdclt_ensure_aux(st, end_off) || !cdclt_ensure_dag(st, n_cc + 8u, n_cc * 4u + 8u)) {
    st->cpcp_failed = 1u; return false;
  }
  dst_w = reinterpret_cast<u32 *>(st->aux_bytes + cc_off);
  for (u32 b = cc_off + cc_len; b < end_off; b = b + 1u) { st->aux_bytes[b] = 0u; }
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
  st->n_aux_bytes = end_off;
  u32 np = (prem_id != CPC_NONE_ID) ? 1u : 0u;
  if (!cdclt_ensure_steps(st, 8u + np)) { st->cpcp_failed = 1u; return false; }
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
  if (!cdclt_cpcp_add_base_cl(st, st->scratch_lits, clen)) { return false; }
  cdclt_queue_ext_clause(st, st->scratch_lits, clen);
  if (prem_id == CPC_NONE_ID && concl < st->eg->cap_dag_terms) {
    st->step_concl_done[concl] = st->step_concl_done[concl] | 7u;
  }
  return true;
}
bool cdclt_cpcp_emit_cc_step(CdclTState * st, bool mode_diseq,
                             u32 lhs_eid, u32 rhs_eid, i32 tail_lit) {
  if (!pf_explain_lca(st->pf, st->eg, lhs_eid, rhs_eid)) { st->cpcp_failed = 1u; return false; }
  u32 full_stamp = st->pf->explain_id; bool has_hi = false;
  for (u32 u = 0u; u < st->eg->n_terms; u = u + 1u) {
    if (st->pf->edge_seen[u] == full_stamp &&
        st->pf->edges[u].reason_kind == PF_REASON_CONG && st->eg->node_arity[u] > 2u) {
      has_hi = true; break;
    }
  }
  if (!has_hi && st->cpcp_unprovable == 0u &&
      cdclt_cpcp_emit_cc_raw(st, mode_diseq, lhs_eid, rhs_eid, tail_lit)) { return true; }
  u32 dlen = 0u;
  for (u32 k = 0u; k < st->pf->n_out_eqs; k = k + 1u) {
    i32 el = st->pf->out_eq_lit[k]; if (el == 0) { continue; }
    bool dup = false;
    for (u32 j = 0u; j < dlen; j = j + 1u) { if (st->scratch_lits[j] == -el) { dup = true; } }
    if (!dup && dlen < st->cap_vars) { st->scratch_lits[dlen] = -el; dlen = dlen + 1u; }
  }
  if (tail_lit != 0 && dlen < st->cap_vars) {
    st->scratch_lits[dlen] = mode_diseq ? -tail_lit : tail_lit; dlen = dlen + 1u;
  }
  st->cpcp_unprovable = 1u; cdclt_queue_ext_clause(st, st->scratch_lits, dlen);
  return true;
}
} // namespace sundance
"
cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_cpcp_theory_b "
#include \"sundance_p1_3_cdclt.hpp\"
namespace sundance {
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
  if (neq_tid == CPC_NONE_ID || !cdclt_ensure_aux(st, lp_off + 104u)) { return false; }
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
  st->last_non_cc_aux = lp_off + 104u;
  st->u32_scr[0] = lp_off; st->u32_scr[1] = 64u;
  st->u32_scr[2] = lp_off + 64u; st->u32_scr[3] = 32u;
  cdclt_emit_step(st, STEP_SUB_LFK, neq_tid, st->u32_scr, 4u);
  st->i32_scr[0] = -eq_v;
  cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u); cdclt_queue_ext_clause(st, st->i32_scr, 1u);
  return st->cpcp_failed == 0u;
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
        if ((cdclt_emit_int_const_neq_lfk(st, eq_tid, eq_v) ||
             cdclt_lira_emit_const_neq(st, eq_tid, eq_v)) &&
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
    st->cpcp_unprovable = 1u;
    pf_explain_lca(st->pf, st->eg, st->eg->conflict_lhs, st->eg->conflict_rhs);
    u32 clen = pf_extract_conflict_clause(st->pf, st->eg->conflict_diseq_lit,
                                          st->scratch_lits, st->cap_vars);
    if (clen > 0u) { cdclt_queue_ext_clause(st, st->scratch_lits, clen); }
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
      if (node_op(pn) != OP_SYM_APP || na > 64u || na > st->cap_scratch_tids) {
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
      u32 t1 = st->dag->nodes[eq_top_tid].a0;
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
    if (st->cpcp_unprovable == 0u) { st->theory_incomplete = 1u; return false; }
    i32 blit = cdclt_cpcp_tseitin_encode(st, item.body_inst_tid);
    if (blit == 0) { st->theory_incomplete = 1u; return false; }
    if (st->at != nullptr) {
      arr_import_dag(st->at, st->eg); pf_sync_from_egraph(st->pf, st->eg);
      if (arr_num_pending_lemmas(st->at) > 0u) { cdclt_cpcp_flush_arr(st); }
    }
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
    if (st->at != nullptr) {
      arr_import_dag(st->at, st->eg); pf_sync_from_egraph(st->pf, st->eg);
      if (arr_num_pending_lemmas(st->at) > 0u) { cdclt_cpcp_flush_arr(st); }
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
  if (st->at != nullptr) {
    arr_import_dag(st->at, st->eg); pf_sync_from_egraph(st->pf, st->eg);
    if (arr_num_pending_lemmas(st->at) > 0u) { cdclt_cpcp_flush_arr(st); }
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
  if (cdclt_cpcp_add_base_cl(st, st->scratch_lits, n_ctors) && st->n_base_cl > 0u) {
    st->base_step[st->n_base_cl - 1u] = st->n_steps;
  }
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
  u32 etr = (d->true_term < eg->cap_dag_terms) ? eg->term_to_eid[d->true_term] : CPC_NONE_ID;
  u32 efa = (d->false_term < eg->cap_dag_terms) ? eg->term_to_eid[d->false_term] : CPC_NONE_ID;
  for (u32 eid = 0u; eid < eg->n_terms; eid = eid + 1u) {
    u32 t = eg->node_term[eid];
    if (t >= d->n_nodes || d->nodes[t].sort_id != d->bool_sort ||
        t == d->true_term || t == d->false_term || etr == CPC_NONE_ID || efa == CPC_NONE_ID) {
      continue;
    }
    i32 vtr = cdclt_intern_formula_lit(st, d->true_term);
    i32 vfa = cdclt_intern_formula_lit(st, d->false_term);
    i32 vtf = cdclt_mk_eq_ordered(st, etr, efa, d->true_term, d->false_term);
    if (vtr <= 0 || vfa <= 0 || vtf <= 0) { st->theory_incomplete = 1u; return false; }
    if (st->assignments[static_cast<u32>(vtf)] == 0) {
      if (!cdclt_ensure_dag(st, 16u, 16u)) { st->theory_incomplete = 1u; return false; }
      u32 eq_tf = st->atoms[static_cast<u32>(vtf)].term_id;
      cdclt_cpcp_cl3(st, 0x0047u,
                     cdclt_mk_or3(st, cdclt_mk_not(d, eq_tf), cdclt_mk_not(d, d->true_term),
                                  d->false_term),
                     -vtf, -vtr, vfa);
      return true;
    }
    i32 lt = cdclt_cpcp_tseitin_encode(st, t);
    if (lt == 0) { st->cpcp_failed = 1u; st->theory_incomplete = 1u; return false; }
    u32 ltv = (lt > 0) ? static_cast<u32>(lt) : static_cast<u32>(-lt);
    if (st->assignments[ltv] == 0) { return true; }
    bool t_val = ((st->assignments[ltv] > 0) == (lt > 0));
    u32 targ_tid = t_val ? d->true_term : d->false_term;
    u32 targ_eid = t_val ? etr : efa;
    i32 vtarg = t_val ? vtr : vfa;
    if (eg_find(eg, eid) == eg_find(eg, targ_eid)) { continue; }
    i32 pt = cdclt_cpcp_pos_lit(st, t);
    i32 veq = cdclt_mk_eq_ordered(st, eid, targ_eid, t, targ_tid);
    if (pt == 0 || veq <= 0) { st->cpcp_failed = 1u; st->theory_incomplete = 1u; return false; }
    u32 eq_tid = st->atoms[static_cast<u32>(veq)].term_id;
    if (eq_tid < eg->cap_dag_terms && (st->step_concl_done[eq_tid] & 8u) != 0u) { continue; }
    bool unp = (st->cpcp_unprovable != 0u);
    if (!unp && !cdclt_ensure_dag(st, 24u, 24u)) { st->cpcp_unprovable = 1u; unp = true; }
    u32 neq = unp ? 0u : cdclt_mk_not(d, eq_tid);
    u32 nt = unp ? 0u : cdclt_mk_not(d, t);
    u32 ntarg = unp ? 0u : cdclt_mk_not(d, targ_tid);
    if (neq == CPC_NONE_ID || nt == CPC_NONE_ID || ntarg == CPC_NONE_ID) {
      st->cpcp_unprovable = 1u; unp = true;
    }
    if (eq_tid < eg->cap_dag_terms) { st->step_concl_done[eq_tid] |= 8u; }
    cdclt_cpcp_cl3(st, 0x0047u, unp ? 0u : cdclt_mk_or3(st, neq, nt, targ_tid), -veq, -pt, vtarg);
    cdclt_cpcp_cl3(st, 0x0048u, unp ? 0u : cdclt_mk_or3(st, neq, t, ntarg), -veq, lt, -vtarg);
    cdclt_cpcp_cl3(st, 0x0049u, unp ? 0u : cdclt_mk_or3(st, eq_tid, t, targ_tid), veq, lt, vtarg);
    cdclt_cpcp_cl3(st, 0x004Au, unp ? 0u : cdclt_mk_or3(st, eq_tid, nt, ntarg), veq, -pt, -vtarg);
    return true;
  }
  return false;
}
} // namespace sundance
"
cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_coord_a "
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
    if (st->ext_write_pos == before_ext) { st->theory_incomplete = 1u; }
    eg_clear_conflict(st->eg);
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
  eg_clear_conflict(st->eg);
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
    if (sp < st->cap_scratch_tids) { st->scratch_tids[sp] = c; return sp + 1u; }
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
    if (op == OP_NOT && ar == AR_INLINE1) { sp = cdclt_push_ts(st, sp, nd.a0); }
    else if ((op == OP_AND || op == OP_OR || op == OP_IMPLIES || op == OP_XOR) &&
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
    if (op == OP_NOT && ar == AR_INLINE1) { st->tseitin_lits[sub] = -st->tseitin_lits[nd.a0]; }
    else if ((op == OP_AND || op == OP_OR || op == OP_IMPLIES || op == OP_XOR) &&
             ar == AR_INLINE2) {
      i32 la = (op == OP_IMPLIES) ? -st->tseitin_lits[nd.a0] : st->tseitin_lits[nd.a0];
      i32 lb = st->tseitin_lits[nd.a1];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || la == 0 || lb == 0) { return 0; }
      if (op == OP_AND) {
        cdclt_qcl2(st, -g, la); cdclt_qcl2(st, -g, lb); cdclt_qcl3(st, g, -la, -lb);
      } else if (op == OP_XOR) {
        cdclt_qcl3(st, -g, la, lb); cdclt_qcl3(st, -g, -la, -lb);
        cdclt_qcl3(st, g, -la, lb); cdclt_qcl3(st, g, la, -lb);
      } else { cdclt_qcl3(st, -g, la, lb); cdclt_qcl2(st, g, -la); cdclt_qcl2(st, g, -lb); }
      st->tseitin_lits[sub] = g;
    } else if ((op == OP_AND || op == OP_OR) && ar == AR_POOLED) {
      bool is_and = (op == OP_AND);
      if (nd.a1 == 0u && is_and) {
        i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
        if (g == 0) { return 0; }
        cdclt_queue_ext_unit(st, g); st->tseitin_lits[sub] = g;
      } else if (nd.a1 == 1u && is_and) {
        st->tseitin_lits[sub] = st->tseitin_lits[st->dag->pool[nd.a0]];
      } else {
        i32 g = (nd.a1 + 1u <= st->cap_vars)
                  ? cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub) : 0;
        if (g == 0) { return 0; }
        st->scratch_lits[0u] = is_and ? g : -g; u32 clen = 1u;
        for (u32 j = 0u; j < nd.a1 && clen < st->cap_vars; j = j + 1u) {
          i32 lj = st->tseitin_lits[st->dag->pool[nd.a0 + j]]; if (lj == 0) { return 0; }
          cdclt_qcl2(st, is_and ? -g : g, is_and ? lj : -lj);
          st->scratch_lits[clen] = is_and ? -lj : lj; clen += 1u;
        }
        cdclt_queue_ext_clause(st, st->scratch_lits, clen); st->tseitin_lits[sub] = g;
      }
    } else if (op == OP_XOR && ar == AR_POOLED) {
      if (nd.a1 == 0u) {
        i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub); if (g == 0) { return 0; }
        cdclt_queue_ext_unit(st, -g); st->tseitin_lits[sub] = g;
      } else if (nd.a1 == 1u) { st->tseitin_lits[sub] = st->tseitin_lits[st->dag->pool[nd.a0]]; }
      else {
        i32 acc = st->tseitin_lits[st->dag->pool[nd.a0]];
        for (u32 j = 1u; j < nd.a1; j = j + 1u) {
          i32 lj = st->tseitin_lits[st->dag->pool[nd.a0 + j]];
          u32 gtid = (j + 1u == nd.a1) ? sub : CPC_NONE_ID;
          i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, gtid);
          if (g == 0 || acc == 0 || lj == 0) { return 0; }
          cdclt_qcl3(st, -g, acc, lj); cdclt_qcl3(st, -g, -acc, -lj);
          cdclt_qcl3(st, g, -acc, lj); cdclt_qcl3(st, g, acc, -lj); acc = g;
        }
        st->tseitin_lits[sub] = acc;
      }
    } else if (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u && nd.sort_id == st->dag->bool_sort) {
      i32 lc = st->tseitin_lits[st->dag->pool[nd.a0]];
      i32 lt = st->tseitin_lits[st->dag->pool[nd.a0 + 1u]];
      i32 le = st->tseitin_lits[st->dag->pool[nd.a0 + 2u]];
      i32 g = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
      if (g == 0 || lc == 0 || lt == 0 || le == 0) { return 0; }
      cdclt_qcl3(st, -lc, -g, lt); cdclt_qcl3(st, -lc, g, -lt);
      cdclt_qcl3(st, lc, -g, le);  cdclt_qcl3(st, lc, g, -le);
      cdclt_qcl3(st, -g, lt, le);  cdclt_qcl3(st, g, -lt, -le); st->tseitin_lits[sub] = g;
    } else { st->tseitin_lits[sub] = cdclt_intern_formula_lit(st, sub); }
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
} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_coord_b "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static bool cdclt_dist_pair_insert(CdclTState * st, u64 key) {
  if (st->cap_dist_pairs == 0u || (st->n_dist_pairs + 1u) * 4u >= st->cap_dist_pairs * 3u) {
    u32 ncap = (st->cap_dist_pairs < 1024u) ? 1024u : (st->cap_dist_pairs * 2u);
    u64 * nk = reinterpret_cast<u64 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 8ULL, 8ULL));
    if (nk == nullptr) { return true; }
    u32 nmask = ncap - 1u;
    for (u32 i = 0u; i < st->cap_dist_pairs; i = i + 1u) {
      u64 ok = st->dist_pair_keys[i];
      if (ok != 0ULL) {
        u32 sl = static_cast<u32>(fx_mix64(ok)) & nmask;
        while (nk[sl] != 0ULL) { sl = (sl + 1u) & nmask; }
        nk[sl] = ok;
      }
    }
    st->dist_pair_keys = nk; st->cap_dist_pairs = ncap;
  }
  u32 mask = st->cap_dist_pairs - 1u;
  u32 sl = static_cast<u32>(fx_mix64(key)) & mask;
  while (st->dist_pair_keys[sl] != 0ULL) {
    if (st->dist_pair_keys[sl] == key) { return false; }
    sl = (sl + 1u) & mask;
  }
  st->dist_pair_keys[sl] = key;
  st->n_dist_pairs = st->n_dist_pairs + 1u;
  return true;
}

bool cdclt_check_dist_cliques(CdclTState * st, bool check_neg) {
  if (st->n_dist_cliques == 0u) { return false; }
  bool emitted = false;
  for (u32 c = 0u; c < st->n_dist_cliques; c = c + 1u) {
    DistClique const & dc = st->dist_cliques[c];
    u32 gv_u = (dc.gv > 0) ? static_cast<u32>(dc.gv) : static_cast<u32>(-dc.gv);
    i32 asn = st->assignments[gv_u];
    if (asn == 0) { continue; }
    bool gv_true = ((asn > 0) == (dc.gv > 0));
    if (!gv_true && !check_neg) { continue; }
    st->dist_stamp = st->dist_stamp + 1u;
    if (st->dist_stamp == 0u) {
      for (u32 z = 0u; z < st->eg->cap_terms; z = z + 1u) { st->dist_rep_stamp[z] = 0u; }
      st->dist_stamp = 1u;
    }
    u32 stmp = st->dist_stamp;
    u32 hit_i = CPC_NONE_ID; u32 hit_j = CPC_NONE_ID;
    for (u32 j = 0u; j < dc.k; j = j + 1u) {
      u32 ej = st->dist_eids[dc.eids_off + j];
      u32 r = eg_find(st->eg, ej);
      if (st->dist_rep_stamp[r] == stmp) {
        hit_i = st->dist_rep_arg[r]; hit_j = j; break;
      }
      st->dist_rep_stamp[r] = stmp; st->dist_rep_arg[r] = j;
    }
    if (gv_true) {
      if (hit_i == CPC_NONE_ID) { continue; }
      u32 ei = st->dist_eids[dc.eids_off + hit_i];
      u32 ej = st->dist_eids[dc.eids_off + hit_j];
      i32 eql = cdclt_mk_eq_lit_eids(st, ei, ej);
      if (eql <= 0) { st->theory_incomplete = 1u; return true; }
      u64 pk = (static_cast<u64>(c + 1u) << 32ULL) | (hit_i << 16u) | hit_j;
      if (cdclt_dist_pair_insert(st, pk)) {
        st->i32_scr[0] = -dc.gv; st->i32_scr[1] = -eql;
        if (st->cpcp_mode != 0u) { st->cpcp_unprovable = 1u; }
        cdclt_queue_ext_clause(st, st->i32_scr, 2u);
        emitted = true;
      }
      if (st->assignments[static_cast<u32>(eql)] <= 0) {
        if (st->cpcp_mode != 0u) {
          if (cdclt_cpcp_emit_cc_step(st, false, ei, ej, eql)) { emitted = true; }
        } else if (st->assignments[static_cast<u32>(eql)] < 0) {
          st->eg->has_conflict = 1u; st->eg->conflict_lhs = ei;
          st->eg->conflict_rhs = ej; st->eg->conflict_diseq_lit = -eql;
          cdclt_record_uf_conflict(st); emitted = true;
        }
      }
      if (emitted) { return true; }
    } else if (hit_i == CPC_NONE_ID) {
      u32 npairs = (dc.k * (dc.k - 1u)) >> 1u;
      if (dc.k > 128u || !cdclt_ensure_vars(st, npairs + 4u) ||
          !cdclt_ensure_dag(st, npairs + 8u, npairs * 2u + 8u)) {
        st->theory_incomplete = 1u; return false;
      }
      u64 nk = (static_cast<u64>(c + 1u) << 32ULL) | 0xFFFFFFFFULL;
      if (!cdclt_dist_pair_insert(st, nk)) { continue; }
      st->scratch_lits[0] = dc.gv; u32 bw = 1u;
      for (u32 i = 0u; i < dc.k; i = i + 1u) {
        u32 ei = st->dist_eids[dc.eids_off + i];
        for (u32 j = i + 1u; j < dc.k; j = j + 1u) {
          i32 eql = cdclt_mk_eq_lit_eids(st, ei, st->dist_eids[dc.eids_off + j]);
          if (eql <= 0) { st->theory_incomplete = 1u; return false; }
          st->scratch_lits[bw] = eql;
          bw = bw + 1u;
        }
      }
      if (st->cpcp_mode != 0u) { st->cpcp_unprovable = 1u; }
      cdclt_queue_ext_clause(st, st->scratch_lits, bw);
      return true;
    }
  }
  return emitted;
}

void cdclt_notify_assignment(CdclTState * st, i32 lit) {
  if (lit == 0) { return; }
  u32 v = (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
  if (v > st->n_vars) { return; }
  i32 lvl_code = static_cast<i32>(st->decision_level + 1u);
  st->assignments[v] = (lit > 0) ? lvl_code : -lvl_code;
  if (st->ext_read_pos < st->ext_write_pos) { return; }
  if (st->lira_ctx != 0ULL && st->var_pos_hyp != nullptr) {
    if ((st->lira_bound_vars < st->n_vars || st->lira_eg_scrub != st->eg->n_terms) &&
        !cdclt_sync_arith_eq_vars(st)) {
      st->theory_incomplete = 1u; return;
    }
    u32 hid = (lit > 0) ? st->var_pos_hyp[v] : st->var_neg_hyp[v];
    if (hid != CPC_NONE_ID) {
      st->lira_dirty = 1u;
      if (sundance_lira_assert_hyp(st->lira_ctx, hid) == 0u) {
        if (sundance_lira_check_lira(st->lira_ctx) == SOLVE_UNSAT) {
          cdclt_record_lira_conflict(st);
        } else { st->theory_incomplete = 1u; }
        if (st->ext_read_pos < st->ext_write_pos) { return; }
      }
    }
  }
  AtomInfo const & at = st->atoms[v];
  if (at.kind == ATOM_EQ || at.kind == ATOM_DISEQ) {
    bool is_eq = (at.kind == ATOM_EQ) ? (lit > 0) : (lit < 0);
    bool ok = is_eq ? pf_assert_equal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit)
                    : pf_assert_disequal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit);
    if (!ok) {
      if (st->eg->has_conflict != 0u) {
        if (st->raw_wit_ptr != nullptr) { cdclt_lira_capture_eg_wit(st); }
        cdclt_record_uf_conflict(st);
      } else { st->theory_incomplete = 1u; }
    } else if (!is_eq && st->at != nullptr &&
               at.lhs_eid < st->eg->n_terms && at.rhs_or_ctor < st->eg->n_terms) {
      u32 lt = st->eg->node_term[at.lhs_eid], rt = st->eg->node_term[at.rhs_or_ctor];
      if (arr_is_array_term(st->dag, lt)) {
        arr_notify_diseq(st->at, st->eg, lt, rt, lit); pf_sync_from_egraph(st->pf, st->eg);
      }
    }
  } else if (at.kind == ATOM_DT_TESTER) {
    if (!dt_notify_tester(st->dq, st->eg, st->pf, at.lhs_eid, at.rhs_or_ctor, lit)) {
      cdclt_flush_dt_lemmas(st);
    }
  }
}

bool cdclt_notify_new_level(CdclTState * st) {
  if (st->decision_level >= st->max_levels ||
      (st->lira_ctx != 0ULL && sundance_lira_push(st->lira_ctx) == 0u) ||
      !eg_push_level(st->eg) || !pf_push_level(st->pf, st->eg) || !dtq_push_level(st->dq) ||
      (st->at != nullptr && !arr_push_level(st->at))) { return false; }
  st->decision_level += 1u; st->stat_decisions += 1ULL;
  return true;
}

void cdclt_backtrack_theories(CdclTState * st, u32 target_lvl) {
  if (target_lvl >= st->decision_level) { return; }
  if (st->lira_ctx != 0ULL) {
    sundance_lira_backtrack(st->lira_ctx, target_lvl); st->lira_dirty = 1u;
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

void cdclt_notify_backtrack(CdclTState * st, u32 target_lvl) {
  if (target_lvl >= st->decision_level) { return; }
  if (st->sat.trail_len > 0u) {
    ::sundance::cdcl::cdcl_core_backtrack_to(st->sat, target_lvl);
    st->trail_len = st->sat.trail_len;
  }
  i32 keep_lim = static_cast<i32>(target_lvl + 1u);
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    i32 a = st->assignments[v];
    if (((a >= 0) ? a : -a) > keep_lim) {
      st->assignments[v] = 0;
      ::sundance::cdcl::cdcl_core_heap_insert(st->sat, v);
    }
  }
  cdclt_backtrack_theories(st, target_lvl);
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
    if (x_tid == CPC_NONE_ID || x_tid >= d->n_nodes || cd.arity > 64u ||
        cd.arity > st->cap_scratch_tids) {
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
        st->scratch_tids[j] = stid;
      }
      if (sel_ok) {
        c_tid = dag_mk_sym_app(d, cd.ctor_sym, st->scratch_tids, cd.arity, dt_sort);
      }
    }
    if (c_tid == CPC_NONE_ID) { st->theory_incomplete = 1u; continue; }
    u32 c_eid = eg_import_dag_term(eg, d, c_tid);
    pf_sync_from_egraph(st->pf, eg);
    if (c_eid == CPC_NONE_ID) { st->theory_incomplete = 1u; continue; }
    i32 eq_lit = cdclt_mk_eq_ordered(st, ta.term_eid, c_eid, x_tid, c_tid);
    if (eq_lit <= 0) { st->theory_incomplete = 1u; continue; }
    u32 prev_w = st->ext_write_pos;
    u32 ttid = st->atoms[static_cast<u32>(ta.tester_lit)].term_id;
    u32 eq_tid = st->atoms[static_cast<u32>(eq_lit)].term_id;
    if (st->cpcp_mode != 0u && ttid < d->n_nodes && node_op(d->nodes[ttid]) == OP_DT_TESTER &&
        d->nodes[ttid].a0 == cd.ctor_sym && d->nodes[ttid].a1 == x_tid &&
        eq_tid < d->n_nodes && d->nodes[eq_tid].a0 == x_tid) {
      u32 concl = cdclt_mk_or2(d, cdclt_mk_not(d, ttid), eq_tid);
      cdclt_cpcp_cl2(st, STEP_DT_CONS_EQ, concl, -ta.tester_lit, eq_lit);
    } else {
      st->cpcp_failed = 1u;
      st->i32_scr[0u] = -ta.tester_lit; st->i32_scr[1u] = eq_lit;
      cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    }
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
    u32 concl = (st->cpcp_mode != 0u)
                  ? cdclt_cpcp_dt_split_or(st, ds.n_ctors)
                  : (st->dag->false_term);
    if (st->cpcp_mode == 0u) {
      u32 cnt = 0u;
      for (u32 c = 0u; c < ds.n_ctors; c = c + 1u) {
        i32 l = st->scratch_lits[c];
        u32 vv = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
        u32 tt = (vv <= st->n_vars) ? st->atoms[vv].term_id : CPC_NONE_ID;
        if (tt != CPC_NONE_ID) { st->scratch_tids[cnt] = tt; cnt = cnt + 1u; }
      }
      u32 ot = (cnt == ds.n_ctors) ? dag_mk_or(st->dag, st->scratch_tids, cnt) : CPC_NONE_ID;
      concl = (ot == CPC_NONE_ID) ? st->dag->false_term : ot;
    }
    st->scratch_tids[0u] = tid;
    cdclt_emit_step(st, STEP_DT_SPLIT, concl, st->scratch_tids, 1u);
    cdclt_queue_ext_clause(st, st->scratch_lits, ds.n_ctors);
    return true;
  }
  return false;
}

bool cdclt_cb_check_found_model(CdclTState * st) {
  if (st->ext_read_pos < st->ext_write_pos || st->trail_notified < st->trail_len) { return false; }
  if (st->eg->has_conflict != 0u) { cdclt_record_uf_conflict(st); return false; }
  for (u32 v = 1u; v <= st->n_vars; v = v + 1u) {
    i32 asn = st->assignments[v];
    if (asn == 0) { continue; }
    AtomInfo const & at = st->atoms[v];
    if (at.kind != ATOM_EQ && at.kind != ATOM_DISEQ) { continue; }
    bool want_eq = (at.kind == ATOM_EQ) ? (asn > 0) : (asn < 0);
    i32 lit = (asn > 0) ? static_cast<i32>(v) : -static_cast<i32>(v);
    bool cur_eq = (eg_find(st->eg, at.lhs_eid) == eg_find(st->eg, at.rhs_or_ctor));
    if (want_eq && !cur_eq) {
      if (!pf_assert_equal(st->pf, st->eg, at.lhs_eid, at.rhs_or_ctor, lit)) {
        if (st->eg->has_conflict != 0u) { cdclt_record_uf_conflict(st); }
        else { st->theory_incomplete = 1u; }
      }
      return false;
    }
    if (!want_eq && cur_eq) {
      st->eg->has_conflict = 1u; st->eg->conflict_lhs = at.lhs_eid;
      st->eg->conflict_rhs = at.rhs_or_ctor; st->eg->conflict_diseq_lit = lit;
      cdclt_record_uf_conflict(st); return false;
    }
  }
  if (cdclt_check_dist_cliques(st, true)) { return false; }
  if (st->cpcp_mode != 0u && cdclt_cpcp_check_ext(st)) { return false; }
  if (st->at != nullptr && arr_propagate_all(st->at, st->eg) > 0u) {
    pf_sync_from_egraph(st->pf, st->eg); cdclt_flush_arr_lemmas(st); return false;
  }
  if (!dt_check_eclasses(st->dq, st->eg, st->pf)) { cdclt_flush_dt_lemmas(st); return false; }
  if (!dt_occurs_check(st->dq, st->eg, st->pf)) { cdclt_flush_dt_lemmas(st); return false; }
  if (cdclt_check_dt_cons_eq(st) || cdclt_check_dt_splits(st) || cdclt_materialize_one_qi(st)) {
    return false;
  }
  if (st->lira_ctx != 0ULL && !cdclt_lira_check_model(st)) { return false; }
  if (st->dq->n_quants > 0u) { cdclt_ensure_dag(st, 4096u, 8192u); }
  if (quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                          st->assignments, st->n_vars, st->cpcp_mode == 0u) > 0u) {
    u32 qm = 0u; while (qm < 8u && cdclt_materialize_one_qi(st)) { qm += 1u; }
    if (qm > 0u) { return false; }
  }
  if ((st->at != nullptr && st->at->overflowed != 0u) || st->dq->overflowed != 0u) {
    st->theory_incomplete = 1u;
  }
  return true;
}
} // namespace sundance
"

def cdclt_base_fns : List Fn := cdclt_base_a_fns ++ cdclt_base_grow_fns ++ cdclt_base_b_fns
theorem cdclt_base_fns_wf : ∀ f ∈ cdclt_base_fns, f.Wf := fun f hf => by
  simp only [cdclt_base_fns, List.mem_append] at hf; rcases hf with (h | h) | h
  · exact cdclt_base_a_fns_wf f h
  · exact cdclt_base_grow_fns_wf f h
  · exact cdclt_base_b_fns_wf f h
def cdclt_cpcp_theory_fns : List Fn := cdclt_cpcp_theory_a_fns ++ cdclt_cpcp_theory_b_fns
theorem cdclt_cpcp_theory_fns_wf : ∀ f ∈ cdclt_cpcp_theory_fns, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (cdclt_cpcp_theory_a_fns_wf f) (cdclt_cpcp_theory_b_fns_wf f)
def cdclt_coord_fns : List Fn := cdclt_coord_a_fns ++ cdclt_coord_b_fns
theorem cdclt_coord_fns_wf : ∀ f ∈ cdclt_coord_fns, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (cdclt_coord_a_fns_wf f) (cdclt_coord_b_fns_wf f)
end
end LeanQbe.T.Examples.Sundance.Src
