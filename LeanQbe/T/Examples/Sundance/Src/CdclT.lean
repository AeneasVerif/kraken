/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.CdclCore
public import LeanQbe.T.Examples.Sundance.Src.CdclTBase
public import LeanQbe.T.Examples.Sundance.Src.CdclTLira
public import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Examples.Sundance.Src.CdclCore
meta import LeanQbe.T.Examples.Sundance.Src.CdclTBase
meta import LeanQbe.T.Examples.Sundance.Src.CdclTLira
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit

/-!
# `Sundance.Src.CdclT`: CDCL(T) Theory-Propagator Coordinator & `CC01`/`eLRAT+` Emitter (`P1-3`)

Data-pure `C0++` CDCL(T) theory-propagator coordinator uniting `Egraph`, `ProofForest`, `Ematch`,
`DtQuant`, `ArrayTheory`, and `LIRA` with `eLRAT+`/`CPCP` (`0x50435043`) + compact `CC01`
(`0x31304343`) witness emission:
- Narrow IPASIR-UP callback surface (`notify_assignment`, `notify_new_decision_level`,
  `notify_backtrack`, `cb_decide` for recursive DT base-case testers, `cb_check_found_model`,
  `cb_has_external_clause`, `cb_add_external_clause_lit`).
- Iterative 1-UIP + binary VSIDS max-heap dynamic-variable CDCL(T) solver loop
  (`sundance_cdclt_solve`) supporting runtime theory conflict clauses, lazy N-ary `OP_DISTINCT`,
  certified non-Bool `OP_ITE` lifting, lazy DT/Array/LIRA lemmas, and deferred QI.
- Assembles closed `cdclTFullModule` (`0` externs, `0` exits, `checkAcyclic == true`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.CdclCore
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit

@[expose] public section

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_solver_a "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static inline void cdclt_sync_backtrack(CdclTState * st) {
  st->trail_len = st->sat.trail_len;
  if (st->trail_notified > st->trail_len) { st->trail_notified = st->trail_len; }
  if (st->sat.dec_lvl < st->decision_level) {
    cdclt_backtrack_theories(st, st->sat.dec_lvl);
    while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
      i32 nlit = st->sat_trail[st->trail_notified];
      st->trail_notified = st->trail_notified + 1u;
      cdclt_notify_assignment(st, nlit);
    }
  }
}

u32 sat_append_cdb_clause(CdclTState * st, const i32 * lits, u32 n_lits) {
  u32 ref = ::sundance::cdcl::cdcl_core_store_ext_clause(st->sat, lits, n_lits);
  if (st->sat.unsat != 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
  if (st->sat.oom != 0u) { st->theory_incomplete = 1u; return CPC_NONE_ID; }
  if (ref == 0u) { return CPC_NONE_ID; }
  st->sat.ext_first_ref = ref;
  st->sat.ext_end_ref = ref;
  u32 off = st->sat.cl_off[ref];
  u32 clen = st->sat.cl_len[ref];
  if (clen == 1u) {
    u32 l0 = st->sat.lit_pool[off];
    i8 v0 = st->sat.lvals[l0];
    u32 lv0 = st->sat.var_lvl[l0 >> 1];
    if (v0 < static_cast<i8>(0) && lv0 == 0u) { st->root_unsat = 1u; return ref; }
    if (v0 > static_cast<i8>(0) && lv0 == 0u) { return ref; }
    if (st->sat.dec_lvl > 0u) {
      ::sundance::cdcl::cdcl_core_backtrack_to(st->sat, 0u);
      cdclt_sync_backtrack(st);
    }
    st->sat.assign_lit(l0, 0u, ref);
    st->trail_len = st->sat.trail_len;
    return ref;
  }
  ::sundance::cdcl::cdcl_core_order_top2(st->sat, off, clen);
  u32 l0 = st->sat.lit_pool[off];
  u32 l1 = st->sat.lit_pool[off + 1u];
  if (st->sat.lvals[l1] < static_cast<i8>(0)) {
    u32 max_fl = st->sat.var_lvl[l1 >> 1];
    i8 v0 = st->sat.lvals[l0];
    if (v0 >= static_cast<i8>(0)) {
      if ((v0 == static_cast<i8>(0) && st->sat.dec_lvl > max_fl) ||
          (v0 > static_cast<i8>(0) && st->sat.var_lvl[l0 >> 1] > max_fl)) {
        ::sundance::cdcl::cdcl_core_backtrack_to(st->sat, max_fl);
        cdclt_sync_backtrack(st);
      }
    } else {
      u32 top_fl = st->sat.var_lvl[l0 >> 1];
      if (top_fl == 0u) { st->root_unsat = 1u; return ref; }
      u32 bt = (max_fl < top_fl) ? max_fl : top_fl;
      if (st->sat.dec_lvl > bt) {
        ::sundance::cdcl::cdcl_core_backtrack_to(st->sat, bt);
        cdclt_sync_backtrack(st);
      }
    }
  }
  ::sundance::cdcl::cdcl_core_commit_ext_batch(st->sat);
  if (st->sat.oom != 0u) { st->theory_incomplete = 1u; }
  if (st->sat.unsat != 0u) { st->root_unsat = 1u; }
  cdclt_sync_backtrack(st);
  st->trail_len = st->sat.trail_len;
  return ref;
}

static u32 sat_import_ext_clauses(CdclTState * st) {
  u32 rp = st->ext_read_pos;
  u32 wp = st->ext_write_pos;
  st->ext_read_pos = 0u;
  st->ext_write_pos = 0u;
  if (!::sundance::cdcl::cdcl_core_prepare_ext_batch(st->sat, st->ext_lits, rp, wp)) {
    st->theory_incomplete = 1u;
    return 0u;
  }
  if (st->sat.unsat != 0u) { st->root_unsat = 1u; return 0u; }
  cdclt_sync_backtrack(st);
  u32 cref = ::sundance::cdcl::cdcl_core_commit_ext_batch(st->sat);
  if (st->sat.oom != 0u) { st->theory_incomplete = 1u; return 0u; }
  if (st->sat.unsat != 0u) { st->root_unsat = 1u; return 0u; }
  cdclt_sync_backtrack(st);
  st->trail_len = st->sat.trail_len;
  return cref;
}

static bool sat_analyze_conflict(CdclTState * st, u32 conflict_ref) {
  if (!::sundance::cdcl::cdcl_core_analyze_uip(st->sat, conflict_ref)) {
    if (st->sat.oom != 0u) { st->theory_incomplete = 1u; return true; }
    return false;
  }
  if (st->sat.unsat != 0u) { st->root_unsat = 1u; return false; }
  st->confl_since_rst = st->confl_since_rst + 1u;
  cdclt_sync_backtrack(st);
  ::sundance::cdcl::cdcl_core_commit_uip(st->sat);
  st->trail_len = st->sat.trail_len;
  return true;
}

u64 cdclt_solve_loop(CdclTState * st, u32 max_iters) {
  if (st->root_unsat != 0u || st->sat.unsat != 0u) { return SOLVE_UNSAT; }
  u64 lim_iters = (max_iters == 0u) ? 200000000ULL : static_cast<u64>(max_iters);
  u64 max_confl = (max_iters == 0u) ? 2000000ULL : static_cast<u64>(max_iters);
  u64 start_confl = st->stat_conflicts;
  for (u64 iter = 0ULL; iter < lim_iters && (st->stat_conflicts - start_confl) < max_confl;
       iter = iter + 1ULL) {
    if (st->root_unsat != 0u || st->sat.unsat != 0u) { return SOLVE_UNSAT; }
    if (st->sat.w_pool_top + st->sat.w_guard >= st->sat.w_pool_cap) {
      if (!::sundance::cdcl::cdcl_core_rebuild_watches(st->sat)) { return SOLVE_UNKNOWN; }
    }
    if (st->ext_read_pos < st->ext_write_pos) {
      u32 ext_conf = sat_import_ext_clauses(st);
      if (st->root_unsat != 0u || st->sat.unsat != 0u) { return SOLVE_UNSAT; }
      if (st->sat.oom != 0u) { return SOLVE_UNKNOWN; }
      if (ext_conf != 0u) {
        u32 prev_cl = st->sat.n_slots;
        if (!sat_analyze_conflict(st, ext_conf)) { return SOLVE_UNSAT; }
        if (st->sat.n_slots == prev_cl && st->theory_incomplete != 0u) { return SOLVE_UNKNOWN; }
        continue;
      }
    }
    u32 prop_conf = ::sundance::cdcl::cdcl_core_bcp(st->sat);
    st->trail_len = st->sat.trail_len;
    if (st->sat.oom != 0u) { return SOLVE_UNKNOWN; }
    if (prop_conf != 0u) {
      st->stat_conflicts += 1ULL;
      u32 prev_cl = st->sat.n_slots;
      if (!sat_analyze_conflict(st, prop_conf)) { return SOLVE_UNSAT; }
      if (st->sat.n_slots == prev_cl && st->theory_incomplete != 0u) { return SOLVE_UNKNOWN; }
      continue;
    }
    while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
      i32 nlit = st->sat_trail[st->trail_notified];
      st->trail_notified += 1u;
      cdclt_notify_assignment(st, nlit);
    }
    if (st->ext_read_pos < st->ext_write_pos) { continue; }
    if (st->n_dist_cliques > 0u && cdclt_check_dist_cliques(st, false)) { continue; }
    if (st->ext_read_pos < st->ext_write_pos) { continue; }
    if (st->lira_ctx != 0ULL && st->lira_dirty != 0u) {
      st->lira_dirty = 0u;
      u64 lrc = sundance_lira_check_lra(st->lira_ctx);
      if (lrc == SOLVE_UNKNOWN) { return SOLVE_UNKNOWN; }
      if (lrc == SOLVE_UNSAT) {
        if (sundance_lira_check_lira(st->lira_ctx) != SOLVE_UNSAT) { return SOLVE_UNKNOWN; }
        cdclt_record_lira_conflict(st);
        if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
        if (st->ext_read_pos < st->ext_write_pos) { continue; }
        return SOLVE_UNKNOWN;
      }
    }
    if (st->confl_since_rst >= st->restart_lim && st->decision_level > 0u) {
      ::sundance::cdcl::cdcl_core_backtrack_to(st->sat, 0u);
      cdclt_sync_backtrack(st);
      if (st->arena.used * 2ULL >= st->arena.cap &&
          st->stat_conflicts >= static_cast<u64>(st->sat.reduce_lim)) {
        if (!::sundance::cdcl::cdcl_core_reduce_db(
                st->sat, 0u, static_cast<u32>(st->stat_conflicts))) {
          return SOLVE_UNKNOWN;
        }
      }
      st->confl_since_rst = 0u;
      st->rst_cnt = st->rst_cnt + 1u;
      st->restart_lim = ::sundance::cdcl::cdcl_core_luby(st->rst_cnt) * 64u;
      continue;
    }
    i32 dec_lit = cdclt_cb_decide(st);
    if (dec_lit == 0) {
      u32 best_v = ::sundance::cdcl::cdcl_core_pick_decision(st->sat);
      if (best_v != 0u) {
        i32 bv = static_cast<i32>(best_v);
        dec_lit = (st->sat.phase[best_v] < static_cast<i8>(0)) ? -bv : bv;
      }
    }
    if (dec_lit != 0) {
      if (!cdclt_notify_new_level(st)) { return SOLVE_UNKNOWN; }
      st->sat.dec_lvl = st->decision_level;
      st->sat.assign_lit(::sundance::cdcl::cdcl_from_i32(dec_lit), st->decision_level, 0u);
      st->trail_len = st->sat.trail_len;
      st->stat_propagations += 1ULL;
      continue;
    }
    if (cdclt_cb_check_found_model(st)) {
      if (st->ext_read_pos < st->ext_write_pos ||
          ::sundance::cdcl::cdcl_core_peek_next_var(st->sat) != 0u) {
        continue;
      }
      return (st->theory_incomplete != 0u) ? SOLVE_UNKNOWN : SOLVE_SAT;
    }
    if (st->root_unsat != 0u || st->sat.unsat != 0u) { return SOLVE_UNSAT; }
    if (st->ext_read_pos == st->ext_write_pos &&
        ::sundance::cdcl::cdcl_core_peek_next_var(st->sat) == 0u &&
        st->trail_notified >= st->trail_len && st->lira_dirty == 0u) {
      return SOLVE_UNKNOWN;
    }
  }
  return SOLVE_UNKNOWN;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_solver_b "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {
u32 sat_append_cdb_clause(CdclTState * st, const i32 * lits, u32 n_lits);
u64 cdclt_solve_loop(CdclTState * st, u32 max_iters);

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
  if (st == nullptr) { return SOLVE_UNKNOWN; }
  u64 v = cdclt_solve_loop(st, max_iters);
  if (v == SOLVE_UNSAT &&
      ((st->cpcp_unprovable & 2u) != 0u ||
       (st->cpcp_mode != 0u && st->saw_top_false == 0u &&
        (st->cpcp_unprovable != 0u || st->cpcp_failed != 0u)))) {
    return SOLVE_UNKNOWN;
  }
  return v;
}
extern \"C\" u32 sundance_cdclt_num_steps(u64 st_h) {
  return reinterpret_cast<const CdclTState *>(st_h)->n_steps;
}
extern \"C\" u32 sundance_cdclt_num_cc01(u64 st_h) {
  return reinterpret_cast<const CdclTState *>(st_h)->n_cc01_blobs;
}
extern \"C\" u64 sundance_cdclt_cc01_ptr(u64 st_h, u32 idx) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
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
  for (u32 i = 0u; i < total; i = i + 1u) { out_buf[i] = static_cast<u8>(0u); }
  u32 * hdr = reinterpret_cast<u32 *>(out_buf);
  hdr[0u] = CPC_CERT_MAGIC; hdr[1u] = CPC_WIRE_VERSION;
  hdr[7u] = st->n_steps;    hdr[8u] = st->n_step_words;
  hdr[9u] = st->max_levels; hdr[10u] = 4096u; hdr[11u] = st->n_aux_bytes;
  u32 * dst_steps = reinterpret_cast<u32 *>(out_buf + 64u);
  for (u32 i = 0u; i < st->n_step_words; i = i + 1u) { dst_steps[i] = st->step_words[i]; }
  u8 * dst_aux = out_buf + 64u + step_aligned;
  for (u32 i = 0u; i < st->n_aux_bytes; i = i + 1u) { dst_aux[i] = st->aux_bytes[i]; }
  return total;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_prob_load "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

u32 cdclt_mk_int_u64(CdclTState * st, u64 mag, bool neg);
u32 cdclt_mk_real_small(CdclTState * st, bool neg, u64 num, u64 den);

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

static bool cd_is_supported_prob(const CdclTState * st, const DagView * d, u32 orig_nn) {
  bool has_lira = (st->lira_ctx != 0ULL);
  for (u32 s = 0u; s < d->n_sorts; s = s + 1u) {
    u32 k = d->sorts[s].kind;
    if (k == SORT_BV || (k > SORT_USORT && k != SORT_DT)) {
      return false;
    }
  }
  if (!has_lira) {
    for (u32 s = 0u; s < d->n_syms; s = s + 1u) {
      u32 rs = d->syms[s].ret_sort;
      if (rs < d->n_sorts && d->sorts[rs].kind == SORT_REAL) { return false; }
    }
  }
  for (u32 i = 0u; i < orig_nn; i = i + 1u) {
    NodeRec const & nd = d->nodes[i];
    if (!has_lira && nd.sort_id < d->n_sorts && d->sorts[nd.sort_id].kind == SORT_REAL) {
      return false;
    }
    u32 op = node_op(nd), ar = node_ar(nd);
    bool is_arr_op = (op == OP_ARRAY_SELECT || op == OP_ARRAY_STORE ||
                      op == OP_ARRAY_CONST || op == OP_ARRAY_DEQ_DIFF);
    bool is_int_term_op = (op >= 0x0020u && op <= 0x0024u);
    bool is_lira_op = has_lira &&
      ((op >= 0x0020u && op <= 0x0026u) || (op >= 0x0029u && op <= 0x002Cu) ||
       (op >= 0x0030u && op <= 0x0038u) || (op >= 0x003Au && op <= 0x003Eu) || op == OP_PURIFY);
    if (op >= 0x0020u && op < 0x00A0u && !is_arr_op && !is_int_term_op && !is_lira_op) {
      return false;
    }
    if (op == OP_ITE && (ar != AR_POOLED || nd.a1 != 3u)) { return false; }
    if (op == OP_DISTINCT) {
      if (ar == AR_POOLED && nd.a1 >= 2u && nd.a1 <= 512u && nd.a0 < d->n_pool &&
          d->pool[nd.a0] < orig_nn) {
        u32 csid = d->nodes[d->pool[nd.a0]].sort_id;
        u32 ck = (csid < d->n_sorts) ? d->sorts[csid].kind : SORT_BOOL;
        if (ck == SORT_BOOL || ck == SORT_DT) { return false; }
      } else if (ar != AR_INLINE2) { return false; }
    }
    if (op == OP_EQ && ar != AR_INLINE2 && !(has_lira && ar == AR_POOLED && nd.a1 >= 2u)) {
      return false;
    }
  }
  return true;
}

static bool cd_import_ground_nodes(CdclTState * st, u32 orig_nn, u8 * has_var, bool has_q_nd) {
  DagView * d = st->dag;
  bool has_lira = (st->lira_ctx != 0ULL);
  if (eg_import_dag_term(st->eg, d, d->true_term) == CPC_NONE_ID ||
      eg_import_dag_term(st->eg, d, d->false_term) == CPC_NONE_ID) { return false; }
  for (u32 i = 0u; i < orig_nn; i = i + 1u) {
    NodeRec const & nd = d->nodes[i]; u32 op = node_op(nd), ar = node_ar(nd);
    u8 hv = 0u;
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      if (nd.a0 < d->n_syms && sym_kind(d->syms[nd.a0]) == SYM_VAR) { hv = 1u; }
    } else if (op == OP_FORALL || op == OP_EXISTS) { hv = 1u; }
    else if (ar == AR_INLINE1 && nd.a0 < i) { hv = has_var[nd.a0]; }
    else if (op == OP_DT_TESTER && ar == AR_INLINE2 && nd.a1 < i) { hv = has_var[nd.a1]; }
    else if (ar == AR_INLINE2 && nd.a0 < i && nd.a1 < i) { hv = has_var[nd.a0] | has_var[nd.a1]; }
    else if (ar == AR_SYM_APP && nd.a1 > 1u) {
      for (u32 j = 1u; j < nd.a1; j = j + 1u) { hv |= has_var[d->pool[nd.a0 + j]]; }
    } else if (ar == AR_POOLED) {
      for (u32 j = 0u; j < nd.a1; j = j + 1u) { hv |= has_var[d->pool[nd.a0 + j]]; }
    }
    has_var[i] = hv;
    if (!has_lira && hv != 0u && op >= 0x0020u && op <= 0x0024u) { return false; }
    if (hv == 0u) {
      if (!has_lira) {
        if (op == OP_INT_NEG && ar == AR_LITERAL) {
          if (eg_register_atom(st->eg, i, true) == CPC_NONE_ID) { return false; }
        } else if ((op == OP_SYM_REF && nd.sort_id != d->bool_sort) || op == OP_SYM_APP ||
                   (op == OP_ITE && nd.sort_id != d->bool_sort) ||
                   op == OP_INT_POS || (op >= 0x0020u && op <= 0x0024u) ||
                   op == OP_ARRAY_SELECT || op == OP_ARRAY_STORE ||
                   op == OP_ARRAY_CONST || op == OP_ARRAY_DEQ_DIFF) {
          if (eg_import_dag_term(st->eg, d, i) == CPC_NONE_ID) { return false; }
        }
      } else {
        bool non_ba = (nd.sort_id != d->bool_sort && !cdclt_is_arith_sort(st, nd.sort_id));
        if ((op == OP_SYM_REF && (non_ba || has_q_nd)) || op == OP_SYM_APP ||
            (op == OP_ITE && nd.sort_id != d->bool_sort) ||
            (has_q_nd && (op == OP_INT_POS || op == OP_INT_NEG || op == OP_REAL_LIT)) ||
            op == OP_ARRAY_SELECT || op == OP_ARRAY_STORE ||
            op == OP_ARRAY_CONST || op == OP_ARRAY_DEQ_DIFF) {
          if (eg_import_dag_term(st->eg, d, i) == CPC_NONE_ID) { return false; }
        }
      }
    }
  }
  if (has_lira && has_q_nd) {
    if (st->int_sort != CPC_NONE_ID) {
      u32 c0 = cdclt_mk_int_u64(st, 0ULL, false), c1 = cdclt_mk_int_u64(st, 1ULL, false);
      u32 cn = cdclt_mk_int_u64(st, 1ULL, true),  c2 = cdclt_mk_int_u64(st, 2ULL, false);
      if (c0 != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, c0); }
      if (c1 != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, c1); }
      if (cn != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, cn); }
      if (c2 != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, c2); }
      u32 n_adj = 0u;
      for (u32 i = 0u; i < orig_nn && n_adj < 16u; i = i + 1u) {
        NodeRec const & nd = d->nodes[i]; u32 op = node_op(nd);
        if ((op == OP_INT_POS || op == OP_INT_NEG) && nd.a1 <= 1u) {
          u64 mag = (nd.a1 == 0u) ? 0ULL : st->prob_lits[nd.a0];
          if (mag < 0x100000000000ULL) {
            i64 v = (op == OP_INT_NEG) ? -static_cast<i64>(mag) : static_cast<i64>(mag);
            for (i64 dl = -1; dl <= 1; dl = dl + 2) {
              i64 nv = v + dl; bool ng = (nv < 0);
              u32 ct = cdclt_mk_int_u64(st, ng ? static_cast<u64>(-nv) : static_cast<u64>(nv), ng);
              if (ct != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, ct); }
            }
            n_adj += 1u;
          }
        }
      }
    }
    if (st->real_sort != CPC_NONE_ID) {
      u32 r0 = cdclt_mk_real_small(st, false, 0ULL, 1ULL);
      u32 r1 = cdclt_mk_real_small(st, false, 1ULL, 1ULL);
      u32 rn = cdclt_mk_real_small(st, true,  1ULL, 1ULL);
      u32 rh = cdclt_mk_real_small(st, false, 1ULL, 2ULL);
      if (r0 != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, r0); }
      if (r1 != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, r1); }
      if (rn != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, rn); }
      if (rh != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, rh); }
      u32 nr_adj = 0u;
      for (u32 i = 0u; i < orig_nn && nr_adj < 16u; i = i + 1u) {
        NodeRec const & nd = d->nodes[i];
        if (node_op(nd) == OP_REAL_LIT && nd.a1 == 3u && nd.a0 + 3u <= st->n_prob_lits) {
          u64 hdr = st->prob_lits[nd.a0], num = st->prob_lits[nd.a0 + 1u];
          u64 den = st->prob_lits[nd.a0 + 2u];
          if ((hdr == 2ULL || hdr == 3ULL) && num < 0x0010000000000000ULL &&
              den > 0ULL && den < 0x04000000ULL) {
            i64 sn = ((hdr & 1ULL) != 0ULL) ? -static_cast<i64>(num) : static_cast<i64>(num);
            i64 sd = static_cast<i64>(den);
            for (i64 dl = -1; dl <= 1; dl = dl + 2) {
              i64 nn_v = sn + dl * sd; bool ng = (nn_v < 0);
              u64 um = ng ? static_cast<u64>(-nn_v) : static_cast<u64>(nn_v);
              u32 rt = cdclt_mk_real_small(st, ng, um, den);
              if (rt != CPC_NONE_ID) { eg_import_dag_term(st->eg, d, rt); }
            }
            nr_adj += 1u;
          }
        }
      }
    }
  }
  if (has_lira && !cdclt_sync_arith_eq_vars(st)) { return false; }
  pf_sync_from_egraph(st->pf, st->eg);
  return true;
}

static bool cd_encode_prob_asserts(CdclTState * st) {
  DagView * d = st->dag;
  u32 stk_cap = (st->cap_vars > 1024u) ? st->cap_vars : 1024u;
  u32 * stk = reinterpret_cast<u32 *>(st->arena.alloc_bytes(stk_cap * 8ULL, 4ULL));
  if (stk == nullptr) { return false; }
  u32 orig_na = st->orig_n_prob_asserts;
  for (u32 a = 0u; a < orig_na; a = a + 1u) {
    u32 root = st->prob_asserts[a];
    if (root >= st->orig_n_nodes) { return false; }
    st->u32_scr[0] = a;
    u32 root_step = st->n_steps;
    cdclt_emit_step(st, STEP_ASSUME, root, st->u32_scr, 1u);
    if (node_op(d->nodes[root]) == OP_BOOL_FALSE) {
      if (st->saw_top_false == 0u) {
        st->saw_top_false = 1u;
        st->top_false_steps = st->n_steps; st->top_false_words = st->n_step_words;
      }
      st->root_unsat = 1u;
    }
    stk[0] = root; stk[1] = root_step; u32 sp = 1u;
    while (sp > 0u) {
      sp = sp - 1u; u32 cur = stk[sp * 2u]; u32 cur_step = stk[sp * 2u + 1u];
      NodeRec const & nd = d->nodes[cur];
      if (node_op(nd) == OP_AND && (node_ar(nd) == AR_INLINE2 || node_ar(nd) == AR_POOLED)) {
        u32 nc = (node_ar(nd) == AR_INLINE2) ? 2u : nd.a1;
        if (sp + nc > stk_cap) { return false; }
        for (u32 k = 0u; k < nc; k = k + 1u) {
          u32 ch = (node_ar(nd) == AR_INLINE2) ? ((k == 0u) ? nd.a0 : nd.a1) : d->pool[nd.a0 + k];
          u32 cstep = st->n_steps;
          if (st->cpcp_unprovable == 0u && cdclt_ensure_steps(st, 7u)) {
            u32 off = st->n_step_words;
            st->step_words[off] = 0x0040u;        st->step_words[off + 1u] = ch;
            st->step_words[off + 2u] = 1u;        st->step_words[off + 3u] = 2u;
            st->step_words[off + 4u] = cur_step;
            st->step_words[off + 5u] = cur;       st->step_words[off + 6u] = k;
            st->n_step_words = off + 7u;          st->n_steps = cstep + 1u;
          } else {
            st->cpcp_unprovable = 1u;
          }
          if (node_op(d->nodes[ch]) == OP_BOOL_FALSE) {
            if (st->saw_top_false == 0u) {
              st->saw_top_false = 1u;
              st->top_false_steps = st->n_steps; st->top_false_words = st->n_step_words;
            }
            st->root_unsat = 1u;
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
        if (cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u) && st->n_base_cl > 0u) {
          st->base_step[st->n_base_cl - 1u] = cur_step;
        }
        cdclt_queue_ext_clause(st, st->i32_scr, 1u);
      }
    }
  }
  if (st->cpcp_failed != 0u) { st->cpcp_unprovable = 1u; st->cpcp_failed = 0u; }
  return true;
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
  if (ns + 8u > d->cap_sorts) {
    u32 nc_so = ns + 16u;
    SortRec * nso = reinterpret_cast<SortRec *>(
        st->arena.alloc_bytes(static_cast<u64>(nc_so) * sizeof(SortRec), 8ULL));
    if (nso == nullptr) { return false; }
    d->sorts = nso; d->cap_sorts = nc_so;
  }
  u32 need_sy = nsy + ndt + 512u;
  if (need_sy > d->cap_syms) {
    u32 ncs = need_sy;
    SymRec * nsy_arr = reinterpret_cast<SymRec *>(
        st->arena.alloc_bytes(static_cast<u64>(ncs) * sizeof(SymRec), 8ULL));
    if (nsy_arr == nullptr) { return false; }
    d->syms = nsy_arr; d->cap_syms = ncs;
  }
  if ((nn + 64u > d->cap_nodes || np + 256u > d->cap_pool) &&
      !cdclt_ensure_dag(st, (nn + 64u > d->n_nodes) ? (nn + 64u - d->n_nodes) : 64u,
                        (np + 256u > d->n_pool) ? (np + 256u - d->n_pool) : 256u)) {
    return false;
  }
  st->cpcp_mode = 1u; st->cpcp_failed = 0u; st->cpcp_unprovable = 0u; st->saw_top_false = 0u;
  st->top_false_steps = 0u; st->top_false_words = 0u;
  st->annot_ptr = nullptr; st->annot_len = 0ULL;
  if (annot_ptr != nullptr && annot_len >= 16ULL) {
    u32 n_pat = cd_rd32(annot_ptr, 0ULL), n_pp = cd_rd32(annot_ptr, 4ULL);
    u64 exact_alen = 16ULL + static_cast<u64>(n_pat) * 16ULL + static_cast<u64>(n_pp) * 4ULL;
    if (n_pat > 0u && exact_alen <= annot_len) {
      u8 * ab = st->arena.alloc_bytes(exact_alen, 8ULL);
      if (ab == nullptr) { return false; }
      for (u64 i = 0ULL; i < exact_alen; i = i + 1ULL) { ab[i] = annot_ptr[i]; }
      st->annot_ptr = ab; st->annot_len = exact_alen;
    }
  }
  st->cap_base_cl = na * 4u + 1024u;
  st->cap_base_lits = na * 16u + 4096u;
  st->n_base_cl = 0u; st->n_base_lits = 0u;
  st->base_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(st->cap_base_lits * 4ULL, 4ULL));
  st->base_offs = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->base_lens = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->base_step = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->not_alias_var = reinterpret_cast<u32 *>(
    st->arena.alloc_bytes(st->eg->cap_dag_terms * 4ULL, 4ULL));
  st->var_fact_step = reinterpret_cast<u32 *>(
    st->arena.alloc_bytes((st->cap_vars + 2u) * 4ULL, 4ULL));
  st->cap_prob_lits = nl + 64u;
  st->prob_lits = reinterpret_cast<u64 *>(st->arena.alloc_bytes(st->cap_prob_lits * 8ULL, 8ULL));
  st->prob_asserts = reinterpret_cast<u32 *>(st->arena.alloc_bytes((na + 1u) * 4ULL, 4ULL));
  st->prob_dt = reinterpret_cast<u32 *>(st->arena.alloc_bytes((ndt + 1u) * 4ULL, 4ULL));
  u8 * has_var = st->arena.alloc_bytes(nn + 2u, 1ULL);
  if (st->base_lits == nullptr || st->base_offs == nullptr || st->base_lens == nullptr ||
      st->base_step == nullptr ||
      st->not_alias_var == nullptr || st->var_fact_step == nullptr || st->prob_lits == nullptr ||
      st->prob_asserts == nullptr || st->prob_dt == nullptr || has_var == nullptr) {
    return false;
  }
  for (u32 v = 0u; v <= st->cap_vars + 1u; v = v + 1u) { st->var_fact_step[v] = CPC_NONE_ID; }
  for (u32 i = 0u; i <= d->hc_mask; i = i + 1u) { d->hc_slots[i] = CPC_NONE_ID; }
  u32 bsort = CPC_NONE_ID; bool has_arr = false; bool has_q_nd = false; u32 n_arr_ops = 0u;
  st->int_sort = CPC_NONE_ID; st->real_sort = CPC_NONE_ID;
  st->has_non_arith_th = (ndt > 0u) ? 1u : 0u;
  st->logic_id = cd_rd32(prob_ptr, 44ULL);
  for (u32 i = 0u; i < ns; i = i + 1u) {
    u64 ro = off_sorts + static_cast<u64>(i) * 16ULL;
    d->sorts[i].self = cd_rd32(prob_ptr, ro); d->sorts[i].kind = cd_rd32(prob_ptr, ro + 4ULL);
    d->sorts[i].a = cd_rd32(prob_ptr, ro + 8ULL); d->sorts[i].b = cd_rd32(prob_ptr, ro + 12ULL);
    if (d->sorts[i].kind == SORT_BOOL && bsort == CPC_NONE_ID) { bsort = i; }
    if (d->sorts[i].kind == SORT_INT && st->int_sort == CPC_NONE_ID) { st->int_sort = i; }
    if (d->sorts[i].kind == SORT_REAL && st->real_sort == CPC_NONE_ID) { st->real_sort = i; }
    if (d->sorts[i].kind == SORT_ARRAY) { has_arr = true; st->has_non_arith_th = 1u; }
    if (d->sorts[i].kind == SORT_USORT || d->sorts[i].kind == SORT_DT) {
      st->has_non_arith_th = 1u;
    }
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
    u32 nop_i = node_op(d->nodes[i]);
    if (nop_i == OP_SYM_APP) { st->has_non_arith_th = 1u; }
    if (nop_i == OP_FORALL || nop_i == OP_EXISTS) { has_q_nd = true; st->has_non_arith_th = 1u; }
    if (nop_i == OP_ARRAY_SELECT || nop_i == OP_ARRAY_STORE || nop_i == OP_ARRAY_CONST) {
      n_arr_ops = n_arr_ops + 1u;
    }
    u32 sl = static_cast<u32>(cd_dag_hash(d, d->nodes[i].a0, d->nodes[i].a1,
                                          d->nodes[i].op_ar, d->nodes[i].sort_id)) & d->hc_mask;
    while (d->hc_slots[sl] != CPC_NONE_ID) { sl = (sl + 1u) & d->hc_mask; }
    d->hc_slots[sl] = i;
  }
  d->n_nodes = nn; st->orig_n_nodes = nn;
  d->true_term = dag_mk_node(d, OP_BOOL_TRUE, AR_INLINE0, 0u, 0u, d->bool_sort);
  d->false_term = dag_mk_node(d, OP_BOOL_FALSE, AR_INLINE0, 0u, 0u, d->bool_sort);
  if (d->true_term == CPC_NONE_ID || d->false_term == CPC_NONE_ID ||
      !cd_is_supported_prob(st, d, nn) ||
      (st->lira_ctx != 0ULL &&
       !cdclt_lira_init_tables(st, d->cap_nodes, st->cap_vars, d->cap_syms))) {
    return false;
  }
  st->n_prob_lits = nl; st->orig_n_prob_asserts = na; st->n_prob_dt = ndt;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    st->prob_lits[i] = cd_rd64(prob_ptr, off_lits + i * 8ULL);
  }
  for (u32 i = 0u; i < na; i = i + 1u) {
    st->prob_asserts[i] = cd_rd32(prob_ptr, off_asrt + i * 4ULL);
  }
  for (u32 i = 0u; i < ndt; i = i + 1u) { st->prob_dt[i] = cd_rd32(prob_ptr, off_dt + i * 4ULL); }
  if (st->eg->cap_terms > 512u) {
    u32 ct = st->eg->cap_terms; u32 cdg = d->cap_nodes; u32 ml = st->max_levels;
    if (has_q_nd) {
      u32 cem = (ct * 2u > 4096u) ? 4096u : ((ct * 2u > 1024u) ? (ct * 2u) : 1024u);
      u32 cpat = (ct >= 1024u) ? 4096u : 512u;
      if (!ematch_init(st->em, &st->arena, ct * 4u, cpat, cem, cdg)) { return false; }
    }
    if (ndt > 0u || has_q_nd) {
      if (!dtq_init(st->dq, &st->arena, ct, cdg, ml)) { return false; }
      st->dq->dag = d;
    }
    if (has_arr) {
      u32 want_arr = n_arr_ops * 8u + 512u;
      u32 cap_arr = (want_arr < ct) ? want_arr : ct;
      if (!arr_init(st->at, &st->arena, d, cap_arr, ml)) { return false; }
    }
  }
  if (ndt > 0u && !dt_load_prob_table(st->dq, d, st->prob_dt, ndt)) { return false; }
  if (st->dq->n_dt_sorts > 64u) { st->cpcp_unprovable = 1u; }
  if (!cd_import_ground_nodes(st, nn, has_var, has_q_nd)) { return false; }
  if (st->at != nullptr) {
    if (!arr_import_dag(st->at, st->eg)) { return false; }
    pf_sync_from_egraph(st->pf, st->eg);
    if (arr_num_pending_lemmas(st->at) > 0u) { cdclt_cpcp_flush_arr(st); }
  }
  return cd_encode_prob_asserts(st);
}

extern \"C\" u32 sundance_cdclt_load_prob_bytes(u64 st_h, const u8 * prob_ptr, u64 prob_len,
                                                 const u8 * annot_ptr, u64 annot_len) {
  return cdclt_load_prob_bytes(reinterpret_cast<CdclTState *>(st_h),
                               prob_ptr, prob_len, annot_ptr, annot_len) ? 1u : 0u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_cpcp_lrat "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static inline void cl_wr32(u8 * p, u64 off, u32 v) {
  p[off] = static_cast<u8>(v & 0xFFu);         p[off + 1ULL] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16u) & 0xFFu); p[off + 3ULL] = static_cast<u8>(v >> 24u);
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

static u64 cd_write_dimacs(const CdclTState * st, const u8 * cl_used, u32 anchor_ci,
                           u8 * dst, u64 cap) {
  if (cap < 16ULL) { return 0ULL; }
  dst[0] = 112u; dst[1] = 32u; dst[2] = 99u; dst[3] = 110u; dst[4] = 102u; dst[5] = 32u;
  u64 pos = cd_put_dec(dst, cap, 6ULL, st->n_vars);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 32u; pos = cd_put_dec(dst, cap, pos + 1ULL, st->n_base_cl);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 10u; pos = pos + 1ULL;
  for (u32 ci = 0u; ci < st->n_base_cl; ci = ci + 1u) {
    u32 sci = (cl_used == nullptr || (cl_used[ci + 1u] & 64u) != 0u) ? ci : anchor_ci;
    u32 off = st->base_offs[sci]; u32 len = st->base_lens[sci];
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

static u32 cd_scan_max_depth(const u32 * sw, u32 n_steps, u32 n_words) {
  u32 max_d = 0u; u32 dcur = 0u; u32 pw = 0u;
  for (u32 si = 0u; si < n_steps && pw + 4u <= n_words; si = si + 1u) {
    u32 sop = sw[pw] & 0xFFFFu;
    pw = pw + 4u + sw[pw + 2u] + sw[pw + 3u];
    if (sop == STEP_PUSH) { dcur = dcur + 1u; if (dcur > max_d) { max_d = dcur; } }
    else if (sop == STEP_POP && dcur > 0u) { dcur = dcur - 1u; }
  }
  return max_d;
}

static u64 cd_finalize_lrat_cpcp(CdclTState * st, ::sundance::cdcl::CdclCoreCtx * g,
                                 u8 * out_cert, u64 out_cap) {
  u64 prf_len = g->prf_pos;
  if (prf_len == 0ULL || prf_len + 64ULL >= out_cap) { return 0ULL; }
  u64 tmp_prf = out_cap - prf_len;
  u64 bi = prf_len;
  while (bi > 0ULL) { bi = bi - 1ULL; out_cert[tmp_prf + bi] = out_cert[bi]; }
  u32 mv = st->n_vars;
  u32 n_prior = st->n_steps;
  u32 n_prem = st->n_base_cl;
  const u32 * sw = st->step_words;
  u32 anchor_ci = 0u;
  for (u32 ci = 0u; ci < n_prem; ci = ci + 1u) {
    if ((g->cl_used[ci + 1u] & 64u) != 0u) { anchor_ci = ci; break; }
  }
  u32 * remap = (static_cast<u64>(g->w_pool_cap) * 2ULL >= static_cast<u64>(n_prior + 1u))
                  ? reinterpret_cast<u32 *>(g->w_pool)
                  : reinterpret_cast<u32 *>(
                        st->arena.alloc_bytes(static_cast<u64>(n_prior + 1u) * 4ULL, 4ULL));
  u32 * soff = (g->pool_cap >= n_prior + 1u)
                 ? g->lit_pool
                 : reinterpret_cast<u32 *>(
                       st->arena.alloc_bytes(static_cast<u64>(n_prior + 1u) * 4ULL, 4ULL));
  bool do_prune = (remap != nullptr && soff != nullptr && n_prior > 0u);
  u32 kept_steps = n_prior;
  u32 kept_sw = st->n_step_words;
  u32 kept_aux = st->n_aux_bytes;
  u32 fixed_aux = st->n_aux_bytes;
  if (do_prune) {
    for (u32 s = 0u; s < n_prior; s = s + 1u) { remap[s] = 0u; soff[s] = 0u; }
    if (st->base_step[anchor_ci] < n_prior) { remap[st->base_step[anchor_ci]] = 1u; }
    for (u32 ci = 0u; ci < n_prem; ci = ci + 1u) {
      if ((g->cl_used[ci + 1u] & 64u) != 0u && st->base_step[ci] < n_prior) {
        remap[st->base_step[ci]] = 1u;
      }
    }
    u32 pw = 0u; u32 dcur = 0u; fixed_aux = (st->last_non_cc_aux + 7u) & (~7u);
    for (u32 s = 0u; s < n_prior && pw + 4u <= st->n_step_words; s = s + 1u) {
      soff[s] = pw;
      u32 opc = sw[pw] & 0xFFFFu; u32 nps = sw[pw + 2u]; u32 nas = sw[pw + 3u];
      if (!(dcur == 0u && opc == STEP_SUB_CC && nas == 4u)) {
        remap[s] = 1u;
        if (opc == STEP_SUB_CC && nas == 4u) {
          u32 e = (sw[pw + 4u + nps + 2u] + sw[pw + 4u + nps + 3u] * 4u + 7u) & (~7u);
          if (e > fixed_aux) { fixed_aux = e; }
        }
      }
      if (opc == STEP_PUSH) { dcur = dcur + 1u; }
      else if (opc == STEP_POP && dcur > 0u) { dcur = dcur - 1u; }
      pw = pw + 4u + nps + nas;
    }
    if (fixed_aux > st->n_aux_bytes) { fixed_aux = st->n_aux_bytes; }
    for (u32 s = 0u; s < n_prior; s = s + 1u) {
      u32 spw = soff[s]; u32 opc = sw[spw] & 0xFFFFu;
      u32 nps = sw[spw + 2u]; u32 nas = sw[spw + 3u];
      if (opc == STEP_SUB_CC && nas == 4u && sw[spw + 4u + nps] < fixed_aux) {
        remap[s] = 1u;
        u32 e = (sw[spw + 4u + nps + 2u] + sw[spw + 4u + nps + 3u] * 4u + 7u) & (~7u);
        if (e <= st->n_aux_bytes && e > fixed_aux) { fixed_aux = e; }
      }
    }
    u32 sb = n_prior;
    while (sb > 0u) {
      sb = sb - 1u;
      if (remap[sb] == 0u) { continue; }
      u32 spw = soff[sb]; u32 nps = sw[spw + 2u];
      for (u32 j = 0u; j < nps; j = j + 1u) {
        u32 pid = sw[spw + 4u + j];
        if (pid < sb) { remap[pid] = 1u; }
      }
    }
    kept_steps = 0u; kept_sw = 0u; kept_aux = (fixed_aux + 7u) & (~7u);
    for (u32 s = 0u; s < n_prior; s = s + 1u) {
      if (remap[s] == 0u) { remap[s] = CPC_NONE_ID; continue; }
      remap[s] = kept_steps; kept_steps = kept_steps + 1u;
      u32 spw = soff[s]; u32 opc = sw[spw] & 0xFFFFu;
      u32 nps = sw[spw + 2u]; u32 nas = sw[spw + 3u];
      kept_sw = kept_sw + 4u + nps + nas;
      if (opc == STEP_SUB_CC && nas == 4u && sw[spw + 4u + nps] >= fixed_aux) {
        u32 ccl = sw[spw + 4u + nps + 1u]; u32 ncc = sw[spw + 4u + nps + 3u];
        u32 moff = (kept_aux + ccl + 7u) & (~7u);
        kept_aux = (moff + ncc * 4u + 7u) & (~7u);
      }
    }
  }
  u64 lm_off = (static_cast<u64>(kept_aux) + 7ULL) & (~7ULL);
  u64 dm_off = (lm_off + static_cast<u64>(mv) * 8ULL + 7ULL) & (~7ULL);
  u32 final_sw = kept_sw + 4u + n_prem + 6u;
  u64 c_ax = (64ULL + static_cast<u64>(final_sw) * 4ULL + 7ULL) & (~7ULL);
  if (c_ax + dm_off + 16ULL >= tmp_prf) { return 0ULL; }
  u64 dm_len = cd_write_dimacs(st, do_prune ? g->cl_used : nullptr, anchor_ci,
                               out_cert + c_ax + dm_off, tmp_prf - (c_ax + dm_off));
  if (dm_len == 0ULL) { return 0ULL; }
  u64 lr_off = (dm_off + dm_len + 7ULL) & (~7ULL);
  u64 aux_tot = (lr_off + prf_len + 7ULL) & (~7ULL);
  u64 c_tot = (c_ax + aux_tot + 7ULL) & (~7ULL);
  if (c_tot > out_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < c_ax + dm_off; z = z + 1ULL) { out_cert[z] = 0u; }
  for (u64 z = c_ax + dm_off + dm_len; z < c_ax + lr_off; z = z + 1ULL) { out_cert[z] = 0u; }
  for (u64 b = 0ULL; b < prf_len; b = b + 1ULL) {
    out_cert[c_ax + lr_off + b] = out_cert[tmp_prf + b];
  }
  for (u64 z = c_ax + lr_off + prf_len; z < c_tot; z = z + 1ULL) { out_cert[z] = 0u; }
  u32 max_d = cd_scan_max_depth(sw, n_prior, st->n_step_words);
  cl_wr32(out_cert, 0ULL, CPC_CERT_MAGIC); cl_wr32(out_cert, 4ULL, CPC_WIRE_VERSION);
  cl_wr32(out_cert, 28ULL, kept_steps + 1u); cl_wr32(out_cert, 32ULL, final_sw);
  cl_wr32(out_cert, 36ULL, max_d);
  cl_wr32(out_cert, 40ULL, 65536u); cl_wr32(out_cert, 44ULL, static_cast<u32>(aux_tot));
  if (!do_prune) {
    for (u32 i = 0u; i < st->n_step_words; i = i + 1u) {
      cl_wr32(out_cert, 64ULL + i * 4ULL, sw[i]);
    }
    for (u32 b = 0u; b < st->n_aux_bytes; b = b + 1u) { out_cert[c_ax + b] = st->aux_bytes[b]; }
  } else {
    for (u32 b = 0u; b < fixed_aux; b = b + 1u) { out_cert[c_ax + b] = st->aux_bytes[b]; }
    u32 out_w = 0u; u32 out_aux = (fixed_aux + 7u) & (~7u);
    for (u32 s = 0u; s < n_prior; s = s + 1u) {
      if (remap[s] == CPC_NONE_ID) { continue; }
      u32 spw = soff[s]; u32 opc = sw[spw] & 0xFFFFu;
      u32 nps = sw[spw + 2u]; u32 nas = sw[spw + 3u];
      cl_wr32(out_cert, 64ULL + out_w * 4ULL, sw[spw]);
      cl_wr32(out_cert, 64ULL + (out_w + 1u) * 4ULL, sw[spw + 1u]);
      cl_wr32(out_cert, 64ULL + (out_w + 2u) * 4ULL, nps);
      cl_wr32(out_cert, 64ULL + (out_w + 3u) * 4ULL, nas);
      out_w = out_w + 4u;
      for (u32 j = 0u; j < nps; j = j + 1u) {
        u32 pid = sw[spw + 4u + j];
        cl_wr32(out_cert, 64ULL + out_w * 4ULL, (pid < n_prior) ? remap[pid] : 0u);
        out_w = out_w + 1u;
      }
      if (opc == STEP_SUB_CC && nas == 4u && sw[spw + 4u + nps] >= fixed_aux) {
        u32 occ = sw[spw + 4u + nps]; u32 ccl = sw[spw + 4u + nps + 1u];
        u32 omp = sw[spw + 4u + nps + 2u]; u32 ncc = sw[spw + 4u + nps + 3u];
        u32 ncc_off = out_aux;
        for (u32 b = 0u; b < ccl; b = b + 1u) {
          out_cert[c_ax + ncc_off + b] = st->aux_bytes[occ + b];
        }
        u32 nmp_off = (ncc_off + ccl + 7u) & (~7u);
        for (u32 b = 0u; b < ncc * 4u; b = b + 1u) {
          out_cert[c_ax + nmp_off + b] = st->aux_bytes[omp + b];
        }
        out_aux = (nmp_off + ncc * 4u + 7u) & (~7u);
        cl_wr32(out_cert, 64ULL + out_w * 4ULL, ncc_off);
        cl_wr32(out_cert, 64ULL + (out_w + 1u) * 4ULL, ccl);
        cl_wr32(out_cert, 64ULL + (out_w + 2u) * 4ULL, nmp_off);
        cl_wr32(out_cert, 64ULL + (out_w + 3u) * 4ULL, ncc);
        out_w = out_w + 4u;
      } else {
        for (u32 j = 0u; j < nas; j = j + 1u) {
          cl_wr32(out_cert, 64ULL + out_w * 4ULL, sw[spw + 4u + nps + j]);
          out_w = out_w + 1u;
        }
      }
    }
  }
  u64 ls = 64ULL + static_cast<u64>(kept_sw) * 4ULL;
  cl_wr32(out_cert, ls, STEP_SUB_LRAT); cl_wr32(out_cert, ls + 4ULL, st->dag->false_term);
  cl_wr32(out_cert, ls + 8ULL, n_prem); cl_wr32(out_cert, ls + 12ULL, 6u);
  for (u32 p = 0u; p < n_prem; p = p + 1u) {
    u32 sci = (!do_prune || (g->cl_used[p + 1u] & 64u) != 0u) ? p : anchor_ci;
    u32 orig_s = (st->base_step[sci] < n_prior) ? st->base_step[sci] : 0u;
    u32 sp = do_prune ? ((remap[orig_s] != CPC_NONE_ID) ? remap[orig_s] : 0u) : orig_s;
    cl_wr32(out_cert, ls + 16ULL + p * 4ULL, sp);
  }
  u64 la = ls + 16ULL + static_cast<u64>(n_prem) * 4ULL;
  cl_wr32(out_cert, la, static_cast<u32>(lm_off));      cl_wr32(out_cert, la + 4ULL, mv);
  cl_wr32(out_cert, la + 8ULL, static_cast<u32>(dm_off));
  cl_wr32(out_cert, la + 12ULL, static_cast<u32>(dm_len));
  cl_wr32(out_cert, la + 16ULL, static_cast<u32>(lr_off));
  cl_wr32(out_cert, la + 20ULL, static_cast<u32>(prf_len));
  for (u32 v = 1u; v <= mv; v = v + 1u) {
    u64 lo = c_ax + lm_off + static_cast<u64>(v - 1u) * 8ULL;
    u32 mt = (st->atoms[v].term_id < st->dag->n_nodes) ? st->atoms[v].term_id : st->dag->false_term;
    cl_wr32(out_cert, lo, v); cl_wr32(out_cert, lo + 4ULL, mt);
  }
  st->n_steps = kept_steps + 1u;
  return c_tot;
}

u64 cd_emit_unsat_cpcp(CdclTState * st, u8 * out_cert, u64 out_cap) {
  if (st->cpcp_failed != 0u || out_cap < 128ULL) { return 0ULL; }
  if (st->saw_top_false != 0u) {
    u32 ns_f = st->top_false_steps; u32 nw_f = st->top_false_words;
    u64 c_ax = (64ULL + static_cast<u64>(nw_f) * 4ULL + 7ULL) & (~7ULL);
    u64 c_tot = (c_ax + static_cast<u64>(st->n_aux_bytes) + 7ULL) & (~7ULL);
    if (c_tot > out_cap) { return 0ULL; }
    for (u64 z = 0ULL; z < c_tot; z = z + 1ULL) { out_cert[z] = 0u; }
    u32 max_d = cd_scan_max_depth(st->step_words, ns_f, nw_f);
    cl_wr32(out_cert, 0ULL, CPC_CERT_MAGIC); cl_wr32(out_cert, 4ULL, CPC_WIRE_VERSION);
    cl_wr32(out_cert, 28ULL, ns_f);          cl_wr32(out_cert, 32ULL, nw_f);
    cl_wr32(out_cert, 36ULL, max_d);
    cl_wr32(out_cert, 40ULL, 65536u);        cl_wr32(out_cert, 44ULL, st->n_aux_bytes);
    for (u32 i = 0u; i < nw_f; i = i + 1u) {
      cl_wr32(out_cert, 64ULL + i * 4ULL, st->step_words[i]);
    }
    for (u32 b = 0u; b < st->n_aux_bytes; b = b + 1u) { out_cert[c_ax + b] = st->aux_bytes[b]; }
    st->n_steps = ns_f;
    return c_tot;
  }
  if (st->cpcp_unprovable != 0u || st->n_base_cl == 0u) { return 0ULL; }
  u32 mv = st->n_vars;
  ::sundance::cdcl::CdclCoreCtx * g = &st->sat;
  g->dyn_base = st->arena.base;
  g->dyn_cap  = st->arena.cap;
  g->dyn_used = &st->arena.used;
  if (!::sundance::cdcl::cdcl_core_load_i32_clauses(
          g, mv, st->n_base_cl, st->base_lits, st->base_offs, st->base_lens)) {
    return 0ULL;
  }
  g->prf_out = out_cert;
  g->prf_cap = out_cap - 64ULL;
  g->prf_pos = 0ULL;
  if (::sundance::cdcl::cdcl_core_solve_loaded(*g, 2000000u, 1u) != 20ULL || g->prf_pos == 0ULL) {
    return 0ULL;
  }
  return cd_finalize_lrat_cpcp(st, g, out_cert, out_cap);
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_cpcp_model "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static u32 cd_model_eid_val(CdclTState * st, u32 eid, u32 sort_id) {
  const DagView * d = st->dag; const Egraph * eg = st->eg;
  if (eid >= eg->n_terms) {
    return (st->lira_ctx != 0ULL && !cdclt_is_arith_sort(st, sort_id) && sort_id != d->bool_sort)
             ? 0x10000000u : ((st->lira_ctx != 0ULL && cdclt_is_arith_sort(st, sort_id)) ? 1u : 0u);
  }
  if (sort_id == d->bool_sort) {
    u32 r = eg_find(eg, eid); u32 cur = r; u32 guard = 0u;
    while (guard <= eg->n_terms) {
      guard = guard + 1u;
      u32 et = eg->node_term[cur];
      if (et < d->n_nodes) {
        if (node_op(d->nodes[et]) == OP_BOOL_TRUE) { return 1u; }
        if (node_op(d->nodes[et]) == OP_BOOL_FALSE) { return 0u; }
        u32 bv = (et < eg->cap_dag_terms) ? st->term_to_var[et] : 0u;
        if (bv > 0u && st->assignments[bv] != 0) { return (st->assignments[bv] > 0) ? 1u : 0u; }
        if (et < eg->cap_dag_terms && st->tseitin_done[et] == 2u) {
          i32 tl = st->tseitin_lits[et];
          u32 tv = (tl > 0) ? static_cast<u32>(tl) : static_cast<u32>(-tl);
          if (tv > 0u && tv <= st->n_vars && st->assignments[tv] != 0) {
            return ((st->assignments[tv] > 0) == (tl > 0)) ? 1u : 0u;
          }
        }
      }
      cur = eg->class_next[cur]; if (cur == r) { break; }
    }
    return 0u;
  }
  if (st->lira_ctx != 0ULL) {
    if (cdclt_is_arith_sort(st, sort_id)) {
      return cdclt_lira_term_val_eid(st, eg->node_term[eid]);
    }
    return 0x10000000u + eg_find(eg, eid);
  }
  return eg_find(eg, eid);
}

static u64 cd_collect_arr_pairs(CdclTState * st, u32 rep, u32 arr_sort) {
  const DagView * d = st->dag; const Egraph * eg = st->eg; const ArrayTheoryEngine * at = st->at;
  if (at == nullptr || arr_sort >= d->n_sorts) { return 0ULL; }
  u32 idx_sort = d->sorts[arr_sort].a; u32 elem_sort = d->sorts[arr_sort].b;
  u32 esk = (elem_sort < d->n_sorts) ? d->sorts[elem_sort].kind : 0u;
  u32 def_val = (st->lira_ctx != 0ULL)
                  ? ((esk == 0u) ? 0u : ((esk == 5u || esk == 9u) ? 0x10000000u : 1u)) : 0u;
  u32 max_p = (st->cap_vars >= 16u) ? (st->cap_vars >> 1u) : 8u;
  if (max_p > 2048u) { max_p = 2048u; }
  u32 np = 0u; u32 cur_r = rep; bool has_def = false;
  for (u32 hop = 0u; hop < 64u; hop = hop + 1u) {
    for (u32 ci = 0u; ci < at->n_consts && !has_def; ci = ci + 1u) {
      if (at->consts[ci].arr_sort == arr_sort &&
          eg_are_equal(eg, cur_r, at->consts[ci].const_eid)) {
        def_val = cd_model_eid_val(st, at->consts[ci].val_eid, elem_sort);
        has_def = true;
      }
    }
    for (u32 si = 0u; si < at->n_selects && np < max_p; si = si + 1u) {
      if (at->selects[si].arr_sort != arr_sort ||
          !eg_are_equal(eg, cur_r, at->selects[si].arr_eid)) {
        continue;
      }
      u32 iv = cd_model_eid_val(st, at->selects[si].idx_eid, idx_sort);
      u32 ev = cd_model_eid_val(st, at->selects[si].sel_eid, elem_sort);
      bool seen = false;
      for (u32 k = 0u; k < np; k = k + 1u) { if (st->scratch_tids[k * 2u] == iv) { seen = true; } }
      if (!seen) { st->scratch_tids[np * 2u] = iv; st->scratch_tids[np * 2u + 1u] = ev; np += 1u; }
    }
    u32 next_r = CPC_NONE_ID;
    for (u32 wi = 0u; wi < at->n_stores && np < max_p; wi = wi + 1u) {
      if (at->stores[wi].arr_sort != arr_sort ||
          !eg_are_equal(eg, cur_r, at->stores[wi].store_eid)) {
        continue;
      }
      u32 iv = cd_model_eid_val(st, at->stores[wi].idx_eid, idx_sort);
      u32 ev = cd_model_eid_val(st, at->stores[wi].val_eid, elem_sort);
      bool seen = false;
      for (u32 k = 0u; k < np; k = k + 1u) { if (st->scratch_tids[k * 2u] == iv) { seen = true; } }
      if (!seen) { st->scratch_tids[np * 2u] = iv; st->scratch_tids[np * 2u + 1u] = ev; np += 1u; }
      u32 br = eg_find(eg, at->stores[wi].base_eid);
      if (br != cur_r && next_r == CPC_NONE_ID) { next_r = br; }
    }
    if (next_r == CPC_NONE_ID) { break; }
    cur_r = next_r;
  }
  return (static_cast<u64>(def_val) << 32ULL) | static_cast<u64>(np);
}

u64 cd_emit_uf_dt_model(CdclTState * st, u8 * dst, u64 cap) {
  if (cap < 32ULL) { return 0ULL; }
  if (st->lira_ctx != 0ULL && st->has_non_arith_th == 0u) {
    return cdclt_emit_lrmd_model(st, dst, cap);
  }
  const DagView * d = st->dag; const Egraph * eg = st->eg;
  bool has_lira = (st->lira_ctx != 0ULL);
  if (has_lira) {
    st->n_rats = 0u;
    BigRat z = st->br_zero;
    if (st->cap_rats == 0u) {
      st->rat_eids = reinterpret_cast<u32 *>(st->arena.alloc_bytes(64ULL * 4ULL, 4ULL));
      st->rat_nums = reinterpret_cast<u64 *>(st->arena.alloc_bytes(64ULL * 8ULL, 8ULL));
      st->rat_dens = reinterpret_cast<u64 *>(st->arena.alloc_bytes(64ULL * 8ULL, 8ULL));
      if (st->rat_eids == nullptr || st->rat_nums == nullptr || st->rat_dens == nullptr) {
        return 0ULL;
      }
      st->cap_rats = 64u;
    }
    st->rat_eids[0] = 1u; st->rat_nums[0] = z.num; st->rat_dens[0] = z.den; st->n_rats = 1u;
    for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
      u32 t = eg->node_term[e];
      if (t < d->n_nodes && cdclt_is_arith_sort(st, d->nodes[t].sort_id)) {
        cdclt_lira_term_val_eid(st, t);
      }
    }
    for (u32 s = 0u; s < st->orig_n_syms; s = s + 1u) {
      SymRec const & sy = d->syms[s];
      if (sym_kind(sy) == SYM_FUN && sym_arity(sy) == 0u && cdclt_is_arith_sort(st, sy.ret_sort) &&
          st->sym_to_lvar[s] != CPC_NONE_ID &&
          sundance_lira_get_model_bignum(st->lira_ctx, st->sym_to_lvar[s],
                                         st->lira_u64_scr) != 0u) {
        st->br_s[0].num = st->lira_u64_scr[0]; st->br_s[0].den = st->lira_u64_scr[1];
        BigRat sv = st->br_s[0];
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            cdclt_lira_term_val_eid(st, t); break;
          }
        }
        st->br_s[0] = sv; bool seen = false;
        for (u32 k = 0u; k < st->n_rats; k = k + 1u) {
          st->br_s[1].num = st->rat_nums[k]; st->br_s[1].den = st->rat_dens[k];
          if (br_cmp(st->bi_pool, &st->br_s[0], &st->br_s[1]) == 0) { seen = true; break; }
        }
        if (!seen && st->n_rats < st->cap_rats) {
          u32 idx = st->n_rats; st->rat_eids[idx] = idx + 1u;
          st->rat_nums[idx] = sv.num; st->rat_dens[idx] = sv.den; st->n_rats = idx + 1u;
        }
      }
    }
  }
  u32 magic = (st->dq->n_dt_sorts > 0u) ? DTMD_MAGIC_U32 : UFMD_MAGIC_U32;
  u64 pos = 16ULL; u32 n_ent = 0u;
  if (magic == DTMD_MAGIC_U32) {
    u32 n_cls = 0u; u32 fresh_leaf = 1u;
    for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
      if (eg_find(eg, e) != e) { continue; }
      u32 tid = eg->node_term[e]; u32 sid = (tid < d->n_nodes) ? d->nodes[tid].sort_id : 0u;
      if (has_lira && (sid == d->bool_sort || cdclt_is_arith_sort(st, sid))) { continue; }
      n_cls = n_cls + 1u;
    }
    if (pos + 8ULL + static_cast<u64>(n_cls) * 16ULL > cap) { return 0ULL; }
    cdclt_wr_u32_le(dst, pos, n_cls); cdclt_wr_u32_le(dst, pos + 4ULL, 0u); pos = pos + 8ULL;
    for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
      if (eg_find(eg, e) != e) { continue; }
      u32 tid = eg->node_term[e]; u32 sid = (tid < d->n_nodes) ? d->nodes[tid].sort_id : 0u;
      if (has_lira && (sid == d->bool_sort || cdclt_is_arith_sort(st, sid))) { continue; }
      u32 csym = CPC_NONE_ID, c_eid = e, t_ci = CPC_NONE_ID, c_idx = CPC_NONE_ID, cur = e, g = 0u;
      while (g <= eg->n_terms) {
        g = g + 1u; u32 ci = dt_eid_ctor_idx(st->dq, eg, cur);
        if (ci != CPC_NONE_ID) {
          c_idx = ci; csym = st->dq->dt_ctors[ci].ctor_sym; c_eid = cur; break;
        }
        cur = eg->class_next[cur]; if (cur == e) { break; }
      }
      u32 car = (csym != CPC_NONE_ID) ? eg->node_arity[c_eid] : 0u;
      u32 dt_si = dt_find_sort_idx(st->dq, sid);
      if (csym == CPC_NONE_ID && dt_si != CPC_NONE_ID) {
        for (u32 k = 0u; k < st->dq->n_tester_asns; k = k + 1u) {
          if (st->dq->tester_asns[k].tester_lit > 0 &&
              eg_find(eg, st->dq->tester_asns[k].term_eid) == e) {
            t_ci = st->dq->tester_asns[k].ctor_idx; c_idx = t_ci;
            csym = st->dq->dt_ctors[t_ci].ctor_sym; car = st->dq->dt_ctors[t_ci].arity;
            break;
          }
        }
        if (csym == CPC_NONE_ID) {
          u32 pick = st->dq->dt_sorts[dt_si].first_ctor;
          t_ci = pick; c_idx = pick;
          csym = st->dq->dt_ctors[pick].ctor_sym; car = st->dq->dt_ctors[pick].arity;
        }
      }
      if (pos + 16ULL + static_cast<u64>(car) * 4ULL > cap) { return 0ULL; }
      cdclt_wr_u32_le(dst, pos, has_lira ? (0x10000000u + e) : e);
      cdclt_wr_u32_le(dst, pos + 4ULL, sid);
      cdclt_wr_u32_le(dst, pos + 8ULL, csym);
      cdclt_wr_u32_le(dst, pos + 12ULL, car);
      pos = pos + 16ULL;
      for (u32 j = 0u; j < car; j = j + 1u) {
        u32 fsid = (c_idx != CPC_NONE_ID)
                     ? st->dq->sel_sorts[st->dq->dt_ctors[c_idx].sel_off + j] : 0u;
        u32 ae = 0u;
        if (t_ci == CPC_NONE_ID) {
          u32 arg_e = eg->arg_pool[eg->node_args_off[c_eid] + j];
          ae = has_lira ? cd_model_eid_val(st, arg_e, fsid) : eg_find(eg, arg_e);
        } else {
          u32 want_sel = st->dq->sel_syms[st->dq->dt_ctors[t_ci].sel_off + j];
          bool found_sel = false;
          for (u32 se = 0u; se < eg->n_terms; se = se + 1u) {
            if (eg->node_sym[se] == want_sel && eg->node_arity[se] == 1u &&
                eg_find(eg, eg->arg_pool[eg->node_args_off[se]]) == e) {
              ae = has_lira ? cd_model_eid_val(st, se, fsid) : eg_find(eg, se);
              found_sel = true; break;
            }
          }
          if (!found_sel) {
            if (has_lira && fsid == d->bool_sort) { ae = 0u; }
            else if (has_lira && cdclt_is_arith_sort(st, fsid)) { ae = 1u; }
            else {
              ae = (has_lira ? 0x50000000u : eg->n_terms) + fresh_leaf;
              fresh_leaf = fresh_leaf + 1u;
            }
          }
        }
        cdclt_wr_u32_le(dst, pos, ae); pos = pos + 4ULL;
      }
    }
    u64 ap = (pos + 7ULL) & (~7ULL);
    for (u64 z = pos; z < ap && z < cap; z = z + 1ULL) { dst[z] = 0u; }
    pos = ap;
  }
  if (has_lira) {
    st->u32_scr[15] = n_ent;
    pos = cdclt_lira_emit_model_rats(st, dst, cap, pos);
    if (pos == 0ULL) { return 0ULL; }
    n_ent = st->u32_scr[15];
  }
  for (u32 s = 0u; s < st->orig_n_syms; s = s + 1u) {
    SymRec const & sy = d->syms[s];
    u32 sk = sym_kind(sy);
    if (sk != SYM_FUN && sk != SYM_SEL) { continue; }
    u32 ar = sym_arity(sy);
    if (ar == 0u && sk == SYM_FUN) {
      if (sy.ret_sort < d->n_sorts && d->sorts[sy.ret_sort].kind == SORT_ARRAY) {
        u32 rep = 0u;
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            if (t < eg->cap_dag_terms && eg->term_to_eid[t] != CPC_NONE_ID) {
              rep = eg_find(eg, eg->term_to_eid[t]);
            }
            break;
          }
        }
        u64 arr_pk = cd_collect_arr_pairs(st, rep, sy.ret_sort);
        u32 np = static_cast<u32>(arr_pk & 0xFFFFFFFFULL);
        u32 def_val = static_cast<u32>(arr_pk >> 32ULL);
        if (pos + 16ULL + static_cast<u64>(np) * 8ULL > cap) { return 0ULL; }
        cdclt_wr_u32_le(dst, pos, s); cdclt_wr_u32_le(dst, pos + 4ULL, 3u);
        cdclt_wr_u32_le(dst, pos + 8ULL, np); cdclt_wr_u32_le(dst, pos + 12ULL, def_val);
        pos = pos + 16ULL;
        for (u32 k = 0u; k < np; k = k + 1u) {
          cdclt_wr_u32_le(dst, pos, st->scratch_tids[k * 2u]);
          cdclt_wr_u32_le(dst, pos + 4ULL, st->scratch_tids[k * 2u + 1u]);
          pos = pos + 8ULL;
        }
        n_ent = n_ent + 1u;
        continue;
      }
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
        cdclt_wr_u32_le(dst, pos, s); cdclt_wr_u32_le(dst, pos + 4ULL, 0u);
        cdclt_wr_u32_le(dst, pos + 8ULL, bval); cdclt_wr_u32_le(dst, pos + 12ULL, 0u);
      } else if (has_lira && cdclt_is_arith_sort(st, sy.ret_sort)) {
        u32 eid = 1u;
        if (st->sym_to_lvar[s] != CPC_NONE_ID &&
            sundance_lira_get_model_bignum(st->lira_ctx, st->sym_to_lvar[s],
                                           st->lira_u64_scr) != 0u) {
          st->br_s[0].num = st->lira_u64_scr[0]; st->br_s[0].den = st->lira_u64_scr[1];
          for (u32 k = 0u; k < st->n_rats; k = k + 1u) {
            st->br_s[1].num = st->rat_nums[k]; st->br_s[1].den = st->rat_dens[k];
            if (br_cmp(st->bi_pool, &st->br_s[0], &st->br_s[1]) == 0) {
              eid = st->rat_eids[k]; break;
            }
          }
        }
        cdclt_wr_u32_le(dst, pos, s); cdclt_wr_u32_le(dst, pos + 4ULL, 1u);
        cdclt_wr_u32_le(dst, pos + 8ULL, eid); cdclt_wr_u32_le(dst, pos + 12ULL, sy.ret_sort);
      } else {
        u32 rep = has_lira ? 0x10000000u : 0u;
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            if (t < eg->cap_dag_terms && eg->term_to_eid[t] != CPC_NONE_ID) {
              rep = (has_lira ? 0x10000000u : 0u) + eg_find(eg, eg->term_to_eid[t]);
            }
            break;
          }
        }
        cdclt_wr_u32_le(dst, pos, s); cdclt_wr_u32_le(dst, pos + 4ULL, 1u);
        cdclt_wr_u32_le(dst, pos + 8ULL, rep); cdclt_wr_u32_le(dst, pos + 12ULL, sy.ret_sort);
      }
      pos = pos + 16ULL; n_ent = n_ent + 1u;
    } else if (ar > 0u) {
      u32 nrows = 0u;
      for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
        if (eg->node_sym[e] == s && eg->node_arity[e] == ar) { nrows = nrows + 1u; }
      }
      if ((sk == SYM_SEL || has_lira) && nrows == 0u) { continue; }
      u64 rbytes = static_cast<u64>(nrows) * static_cast<u64>(ar + 1u) * 4ULL;
      u64 abytes = (rbytes + 7ULL) & (~7ULL);
      if (pos + 16ULL + abytes > cap) { return 0ULL; }
      cdclt_wr_u32_le(dst, pos, s); cdclt_wr_u32_le(dst, pos + 4ULL, 2u);
      cdclt_wr_u32_le(dst, pos + 8ULL, ar | (nrows << 16u));
      cdclt_wr_u32_le(dst, pos + 12ULL, sy.ret_sort);
      pos = pos + 16ULL; u64 rstart = pos;
      for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
        if (eg->node_sym[e] != s || eg->node_arity[e] != ar) { continue; }
        for (u32 j = 0u; j < ar; j = j + 1u) {
          u32 ae = eg->arg_pool[eg->node_args_off[e] + j];
          u32 asid = (sy.pool_off + j < d->n_pool) ? d->pool[sy.pool_off + j] : 0xFFFFFFFFu;
          cdclt_wr_u32_le(dst, pos, cd_model_eid_val(st, ae, asid)); pos = pos + 4ULL;
        }
        cdclt_wr_u32_le(dst, pos, cd_model_eid_val(st, e, sy.ret_sort)); pos = pos + 4ULL;
      }
      for (u64 z = pos; z < rstart + abytes; z = z + 1ULL) { dst[z] = 0u; }
      pos = rstart + abytes; n_ent = n_ent + 1u;
    }
  }
  for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
    u32 op = node_op(d->nodes[t]), tsid = d->nodes[t].sort_id;
    bool emit_k4 = has_lira
      ? (tsid != d->bool_sort && !cdclt_is_arith_sort(st, tsid))
      : (op == OP_INT_POS || op == OP_INT_NEG || (op >= 0x0020u && op <= 0x0024u));
    if (emit_k4 && t < eg->cap_dag_terms && eg->term_to_eid[t] != CPC_NONE_ID) {
      if (pos + 16ULL > cap) { return 0ULL; }
      cdclt_wr_u32_le(dst, pos, t); cdclt_wr_u32_le(dst, pos + 4ULL, 4u);
      cdclt_wr_u32_le(dst, pos + 8ULL,
                      (has_lira ? 0x10000000u : 0u) + eg_find(eg, eg->term_to_eid[t]));
      cdclt_wr_u32_le(dst, pos + 12ULL, tsid);
      pos = pos + 16ULL; n_ent = n_ent + 1u;
    }
  }
  u64 tot = (pos + 7ULL) & (~7ULL);
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  cdclt_wr_u32_le(dst, 0ULL, magic); cdclt_wr_u32_le(dst, 4ULL, 1u);
  cdclt_wr_u32_le(dst, 8ULL, n_ent); cdclt_wr_u32_le(dst, 12ULL, static_cast<u32>(tot));
  return tot;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_cpcp_out "
#include \"sundance_p1_3_cdclt.hpp\"

extern \"C\" u64 sundance_cdclt_init(u8 * arena_ptr, u64 arena_cap,
                                     u32 cap_terms, u32 cap_vars, u32 cap_clauses);
extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters);

namespace sundance {

u64 cd_emit_uf_dt_model(CdclTState * st, u8 * dst, u64 cap);

static inline void cd_wr64(u8 * p, u64 off, u64 v) {
  cdclt_wr_u32_le(p, off, static_cast<u32>(v & 0xFFFFFFFFULL));
  cdclt_wr_u32_le(p, off + 4ULL, static_cast<u32>(v >> 32ULL));
}

static u64 cd_serialize_out_prob(const CdclTState * st, u8 * dst, u64 cap) {
  const DagView * d = st->dag;
  u32 ns = d->n_sorts; u32 nsy = st->orig_n_syms; u32 nn = d->n_nodes; u32 np = d->n_pool;
  u32 nl = st->n_prob_lits;
  u32 na = st->orig_n_prob_asserts;
  u32 ndt = st->n_prob_dt;
  u64 p_bytes = (static_cast<u64>(np) * 4ULL + 7ULL) & (~7ULL);
  u64 a_bytes = (static_cast<u64>(na) * 4ULL + 7ULL) & (~7ULL);
  u64 d_bytes = (static_cast<u64>(ndt) * 4ULL + 7ULL) & (~7ULL);
  u64 tot = 64ULL + static_cast<u64>(ns) * 16ULL + static_cast<u64>(nsy) * 16ULL +
            static_cast<u64>(nn) * 16ULL + p_bytes + static_cast<u64>(nl) * 8ULL +
            a_bytes + d_bytes;
  if (tot > cap) { return 0ULL; }
  for (u64 z = 0ULL; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  cdclt_wr_u32_le(dst, 0ULL, 0x31435043u); cdclt_wr_u32_le(dst, 4ULL, 1u);
  cdclt_wr_u32_le(dst, 8ULL, ns);  cdclt_wr_u32_le(dst, 12ULL, nsy);
  cdclt_wr_u32_le(dst, 16ULL, nn); cdclt_wr_u32_le(dst, 20ULL, np);
  cdclt_wr_u32_le(dst, 24ULL, nl); cdclt_wr_u32_le(dst, 28ULL, na);
  cdclt_wr_u32_le(dst, 36ULL, ndt); cdclt_wr_u32_le(dst, 40ULL, static_cast<u32>(tot));
  cdclt_wr_u32_le(dst, 44ULL, st->logic_id);
  u64 cur = 64ULL;
  for (u32 i = 0u; i < ns; i = i + 1u) {
    cdclt_wr_u32_le(dst, cur, d->sorts[i].self); cdclt_wr_u32_le(dst, cur + 4ULL, d->sorts[i].kind);
    cdclt_wr_u32_le(dst, cur + 8ULL, d->sorts[i].a);
    cdclt_wr_u32_le(dst, cur + 12ULL, d->sorts[i].b);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    cdclt_wr_u32_le(dst, cur, d->syms[i].self);
    cdclt_wr_u32_le(dst, cur + 4ULL, d->syms[i].kind_arity);
    cdclt_wr_u32_le(dst, cur + 8ULL, d->syms[i].ret_sort);
    cdclt_wr_u32_le(dst, cur + 12ULL, d->syms[i].pool_off);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    cdclt_wr_u32_le(dst, cur, d->nodes[i].a0); cdclt_wr_u32_le(dst, cur + 4ULL, d->nodes[i].a1);
    cdclt_wr_u32_le(dst, cur + 8ULL, d->nodes[i].op_ar);
    cdclt_wr_u32_le(dst, cur + 12ULL, d->nodes[i].sort_id);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < np; i = i + 1u) { cdclt_wr_u32_le(dst, cur + i * 4ULL, d->pool[i]); }
  cur = cur + p_bytes;
  for (u32 i = 0u; i < nl; i = i + 1u) { cd_wr64(dst, cur + i * 8ULL, st->prob_lits[i]); }
  cur = cur + static_cast<u64>(nl) * 8ULL;
  for (u32 i = 0u; i < na; i = i + 1u) {
    cdclt_wr_u32_le(dst, cur + i * 4ULL, st->prob_asserts[i]);
  }
  cur = cur + a_bytes;
  for (u32 i = 0u; i < ndt; i = i + 1u) { cdclt_wr_u32_le(dst, cur + i * 4ULL, st->prob_dt[i]); }
  return tot;
}

static u64 cd_solve_prob_annot_core(const u8 * prob_ptr, u64 prob_len_and_it,
                                    const u8 * annot_ptr, u64 annot_len,
                                    u8 * out_ptr, u64 out_and_work_h) {
  if (prob_ptr == nullptr || out_and_work_h == 0ULL) { return SOLVE_UNKNOWN; }
  u64 prob_len = prob_len_and_it & 0xFFFFFFFFULL;
  u32 max_it = static_cast<u32>(prob_len_and_it >> 32ULL);
  u64 * wh = reinterpret_cast<u64 *>(out_and_work_h);
  u64 raw_flag = wh[0] & (1ULL << 62ULL);
  u64 out_cap = wh[0] & ~(1ULL << 62ULL);
  u8 * work_ptr = reinterpret_cast<u8 *>(wh[1]); u64 work_cap = wh[2];
  bool raw_wit = (raw_flag != 0ULL);
  bool solve_only = raw_wit || (out_ptr == nullptr || out_cap == 0ULL);
  if ((!solve_only && out_cap < 128ULL) || work_ptr == nullptr || work_cap < 262144ULL) {
    return SOLVE_UNKNOWN;
  }
  if (!solve_only) { for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { out_ptr[i] = 0u; } }
  u32 nn_est = 128u; u32 eg_est = 128u; bool has_th = false; bool has_dtq = false;
  bool has_int = false, has_real = false, has_arr = false;
  if (prob_len >= 64ULL) {
    u32 ns_p = static_cast<u32>(prob_ptr[8]) | (static_cast<u32>(prob_ptr[9]) << 8u);
    u32 nsy_est = static_cast<u32>(prob_ptr[12]) | (static_cast<u32>(prob_ptr[13]) << 8u) |
                  (static_cast<u32>(prob_ptr[14]) << 16u);
    nn_est = static_cast<u32>(prob_ptr[16]) | (static_cast<u32>(prob_ptr[17]) << 8u) |
             (static_cast<u32>(prob_ptr[18]) << 16u);
    u32 ndt_p = static_cast<u32>(prob_ptr[36]) | (static_cast<u32>(prob_ptr[37]) << 8u);
    if (ndt_p > 0u) { has_th = true; has_dtq = true; }
    u64 so = 64ULL;
    u64 no = so + static_cast<u64>(ns_p + nsy_est) * 16ULL;
    if (no + static_cast<u64>(nn_est) * 16ULL <= prob_len) {
      u32 bsid = 0u, isid = 0xFFFFFFFFu, rsid = 0xFFFFFFFFu; bool saw_b = false;
      for (u32 s = 0u; s < ns_p; s = s + 1u) {
        u8 sk = prob_ptr[so + static_cast<u64>(s) * 16ULL + 4ULL];
        if (sk == 0u && !saw_b) { bsid = s; saw_b = true; }
        if (sk == static_cast<u8>(SORT_INT) && isid == 0xFFFFFFFFu) { isid = s; }
        if (sk == static_cast<u8>(SORT_REAL) && rsid == 0xFFFFFFFFu) { rsid = s; }
        if (sk == static_cast<u8>(SORT_ARRAY)) { has_th = true; has_arr = true; }
      }
      u64 syo = so + static_cast<u64>(ns_p) * 16ULL;
      for (u32 s = 0u; s < nsy_est; s = s + 1u) {
        u64 ro = syo + static_cast<u64>(s) * 16ULL + 8ULL;
        u32 rsid_sy = static_cast<u32>(prob_ptr[ro]) |
                      (static_cast<u32>(prob_ptr[ro + 1ULL]) << 8u);
        if (rsid_sy == isid) { has_int = true; }
        if (rsid_sy == rsid) { has_real = true; }
      }
      u32 cnt = 16u;
      for (u32 i = 0u; i < nn_est; i = i + 1u) {
        u64 r = no + static_cast<u64>(i) * 16ULL;
        u32 op = static_cast<u32>(prob_ptr[r + 8ULL]) |
                 (static_cast<u32>(prob_ptr[r + 9ULL]) << 8u);
        u32 sid = static_cast<u32>(prob_ptr[r + 12ULL]) |
                  (static_cast<u32>(prob_ptr[r + 13ULL]) << 8u);
        if (op == OP_FORALL || op == OP_EXISTS) { has_th = true; has_dtq = true; }
        if (sid == isid || (op >= 0x0020u && op <= 0x002Cu)) { has_int = true; }
        if (sid == rsid || (op >= 0x0030u && op <= 0x003Eu) || op == OP_PURIFY) {
          has_real = true;
        }
        bool is_asid = (sid == isid || sid == rsid);
        if (op == OP_SYM_APP || op == OP_ARRAY_SELECT || op == OP_ARRAY_STORE ||
            op == OP_ARRAY_CONST || op == OP_EQ || op == OP_DISTINCT ||
            (sid != bsid && !is_asid)) {
          cnt = cnt + 2u;
        }
      }
      if (has_dtq && (has_int || has_real)) { cnt = cnt + 128u; }
      eg_est = cnt;
    } else {
      eg_est = nn_est;
    }
  }
  bool use_lira = has_int || has_real || raw_wit;
  u64 lira_ctx = 0ULL;
  if (use_lira) {
    u64 lcap = (work_cap / 4ULL) & (~4095ULL);
    if (lcap > 16777216ULL && work_cap < 134217728ULL) { lcap = 16777216ULL; }
    if (lcap < 65536ULL) { lcap = (work_cap / 2ULL) & (~63ULL); }
    if (lcap < 32768ULL || work_cap <= lcap + 131072ULL) { return SOLVE_UNKNOWN; }
    lira_ctx = sundance_lira_ctx_new(work_ptr + (work_cap - lcap), lcap, 64u, 16384u, 131072u);
    if (lira_ctx == 0ULL) { return SOLVE_UNKNOWN; }
    sundance_lira_enable_cutsat(lira_ctx, raw_wit ? 0u : 1u);
    work_cap = work_cap - lcap;
  }
  bool big_wk = (work_cap >= 16777216ULL);
  u32 min_t = eg_est + (big_wk ? 64u : 32u);
  u32 pad_t = (!has_dtq && big_wk)
                ? (has_arr ? ((work_cap >= 25165824ULL) ? 8192u : 4096u)
                           : ((has_th && work_cap >= 33554432ULL) ? 3072u : 2048u))
                : (big_wk ? 256u : ((eg_est < 128u) ? 32u : 128u));
  u32 want_t = eg_est + (eg_est >> 2u) + pad_t;
  if (want_t < min_t) { want_t = min_t; }
  u32 max_by_mem = static_cast<u32>(work_cap / (has_th ? 3584ULL : 2560ULL));
  if (want_t > max_by_mem) { want_t = (min_t < max_by_mem) ? max_by_mem : min_t; }
  u32 floor_t = big_wk ? 256u : 64u;
  u32 cap_t = (want_t < floor_t) ? floor_t : want_t;
  u32 v_ceil = (work_cap >= 200000000ULL) ? 262144u
                 : ((work_cap >= 134217728ULL) ? 204800u : 65536u);
  u32 v_pad = big_wk ? 1024u : 128u;
  u32 base_v = (nn_est * 4u + v_pad > cap_t * 2u) ? (nn_est * 4u + v_pad) : (cap_t * 2u);
  if (base_v > v_ceil) { base_v = v_ceil; }
  u64 st_h = 0ULL;
  u64 max_used = (has_dtq || (has_arr && use_lira)) ? ((work_cap * 3ULL) / 8ULL)
                   : (has_th ? ((work_cap * 5ULL) / 8ULL) : ((work_cap * 3ULL) / 4ULL));
  for (u32 att = 0u; att < 8u && st_h == 0ULL; att = att + 1u) {
    u32 cap_v = (att == 0u) ? base_v : ((base_v >> att) < 512u ? 512u : (base_v >> att));
    u32 cap_c = cap_v * 2u;
    u64 try_h = sundance_cdclt_init(work_ptr, work_cap, cap_t, cap_v, cap_c);
    if (try_h != 0ULL) {
      CdclTState * tst = reinterpret_cast<CdclTState *>(try_h);
      if (tst->arena.used <= max_used || cap_t <= floor_t ||
          (att >= 5u && tst->arena.used <= (work_cap * 3ULL) / 4ULL)) {
        st_h = try_h; break;
      }
    }
    if (att >= 1u && cap_t > floor_t) {
      u32 half_t = cap_t >> 1u;
      cap_t = (half_t < floor_t) ? floor_t : half_t;
    }
  }
  if (st_h == 0ULL) { return SOLVE_UNKNOWN; }
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  st->lira_ctx = lira_ctx;
  st->raw_wit_mode = raw_wit ? 1u : 0u;
  st->raw_wit_ptr = (raw_wit && out_ptr != nullptr && out_cap >= 32ULL) ? out_ptr : nullptr;
  st->raw_wit_cap = (st->raw_wit_ptr != nullptr) ? out_cap : 0ULL;
  if (!cdclt_load_prob_bytes(st, prob_ptr, prob_len, annot_ptr, annot_len)) {
    return SOLVE_UNKNOWN;
  }
  u64 v = sundance_cdclt_solve(st_h, max_it);
  if (raw_wit && st->raw_wit_ptr != nullptr) {
    if (v == SOLVE_UNSAT && st->decision_level == 0u && lira_ctx != 0ULL) {
      sundance_lira_emit_witness(lira_ctx, st->raw_wit_ptr, st->raw_wit_cap, 1u);
    } else if (v != SOLVE_UNSAT) {
      for (u64 z = 0ULL; z < 24ULL; z = z + 1ULL) { st->raw_wit_ptr[z] = 0u; }
    }
  }
  if (v != SOLVE_SAT && v != SOLVE_UNSAT) { return SOLVE_UNKNOWN; }
  if (solve_only) { return v; }
  u64 plen = cd_serialize_out_prob(st, out_ptr + 32ULL, out_cap - 32ULL);
  if (plen == 0ULL) { return SOLVE_UNKNOWN; }
  u64 pay_off = (32ULL + plen + 7ULL) & (~7ULL);
  if (pay_off >= out_cap) { return SOLVE_UNKNOWN; }
  for (u64 z = 32ULL + plen; z < pay_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  u64 pay_len = (v == SOLVE_SAT)
                  ? cd_emit_uf_dt_model(st, out_ptr + pay_off, out_cap - pay_off)
                  : cd_emit_unsat_cpcp(st, out_ptr + pay_off, out_cap - pay_off);
  if (pay_len == 0ULL) { return SOLVE_UNKNOWN; }
  cdclt_wr_u32_le(out_ptr, 0ULL,  SCPR_MAGIC_U32);
  cdclt_wr_u32_le(out_ptr, 4ULL,  static_cast<u32>(v));
  cdclt_wr_u32_le(out_ptr, 8ULL,  32u);
  cdclt_wr_u32_le(out_ptr, 12ULL, static_cast<u32>(plen));
  cdclt_wr_u32_le(out_ptr, 16ULL, static_cast<u32>(pay_off));
  cdclt_wr_u32_le(out_ptr, 20ULL, static_cast<u32>(pay_len));
  cdclt_wr_u32_le(out_ptr, 24ULL, (v == SOLVE_UNSAT) ? st->n_steps : 0u);
  cdclt_wr_u32_le(out_ptr, 28ULL, (v == SOLVE_UNSAT) ? 1u : 0u);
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

extern \"C\" u64 sundance_nop_solve_fe_bytes(const u8 * fe_ptr, u64 fe_len_and_fuel,
                                             u8 * out_ptr, u64 out_cap,
                                             u8 * work_ptr, u64 work_cap) {
  return sundance_cdclt_solve_fe_bytes(fe_ptr, fe_len_and_fuel, out_ptr, out_cap,
                                       work_ptr, work_cap);
}

} // namespace sundance
"

def cdclt_solver_fns : List Fn :=
  cdclt_solver_a_fns ++ cdclt_solver_b_fns

theorem cdclt_solver_fns_wf : ∀ f ∈ cdclt_solver_fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact cdclt_solver_a_fns_wf f h
  · exact cdclt_solver_b_fns_wf f h

def cdclt_cpcp_end_fns : List Fn :=
  cdclt_cpcp_model_fns ++ cdclt_cpcp_out_fns

theorem cdclt_cpcp_end_fns_wf : ∀ f ∈ cdclt_cpcp_end_fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact cdclt_cpcp_model_fns_wf f h
  · exact cdclt_cpcp_out_fns_wf f h

/-- Functions elaborated in `Sundance.Src.CdclT{Base,Lira,}`. -/
def cdclt_fns : List Fn :=
  cdclt_base_fns ++ cdclt_lira_head_fns ++ cdclt_cpcp_tseitin_fns ++ cdclt_cpcp_theory_fns ++
  cdclt_lira_b_fns ++ cdclt_coord_fns ++ cdclt_solver_fns ++ cdclt_prob_load_fns ++
  cdclt_cpcp_lrat_fns ++ cdclt_cpcp_end_fns

/-- Topological function list across the `P1-3` + `LIRA` theory modules (assuming `cdclCoreFns`,
`Std.Alloc`, `Std.BigNum`, and `LiraTableau`..`FarkasEmit` linked ahead, as in
`Driver.sundanceSolverFns`). -/
def cdclTNoCoreFns : List Fn :=
  egraph_fns ++ proof_forest_fns ++ ematch_fns ++ dt_quant_fns ++ array_theory_fns ++ cdclt_fns

/-- Complete standalone topological function list uniting `sundanceLiraCoreFns` (which includes
`cdclCoreFns`) and all `P1-3` + `LIRA` modules. -/
def cdclTFullFns : List Fn :=
  sundanceLiraCoreFns ++ cdclTNoCoreFns

/-- Closed acyclic `LeanQbe.T.Module` linking `CdclCore` + `LIRA` + all 6 `P1-3` `C0++` modules
(`0` externs). -/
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
  simp only [cdclt_fns, List.append_assoc, List.mem_append] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h
  · exact cdclt_base_fns_wf f h
  · exact cdclt_lira_head_fns_wf f h
  · exact cdclt_cpcp_tseitin_fns_wf f h
  · exact cdclt_cpcp_theory_fns_wf f h
  · exact cdclt_lira_b_fns_wf f h
  · exact cdclt_coord_fns_wf f h
  · exact cdclt_solver_fns_wf f h
  · exact cdclt_prob_load_fns_wf f h
  · exact cdclt_cpcp_lrat_fns_wf f h
  · exact cdclt_cpcp_end_fns_wf f h

theorem cdclTNoCore_fns_wf : ∀ f ∈ cdclTNoCoreFns, f.Wf := fun f hf => by
  simp only [cdclTNoCoreFns, List.append_assoc, List.mem_append] at hf
  rcases hf with h | h | h | h | h | h
  · exact egraph_fns_wf f h
  · exact proof_forest_fns_wf f h
  · exact ematch_fns_wf f h
  · exact dt_quant_fns_wf f h
  · exact array_theory_fns_wf f h
  · exact cdclt_fns_wf f h

theorem cdclTFull_fns_wf : ∀ f ∈ cdclTFullFns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact sundanceLiraCoreMod_wf f h
  · exact cdclTNoCore_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src
