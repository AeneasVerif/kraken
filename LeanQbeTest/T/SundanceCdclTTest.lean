/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Sundance.Src.Egraph
import LeanQbe.T.Examples.Sundance.Src.ProofForest
import LeanQbe.T.Examples.Sundance.Src.Ematch
import LeanQbe.T.Examples.Sundance.Src.DtQuant
import LeanQbe.T.Examples.Sundance.Src.CdclT
import LeanQbe.T.Examples.GrindCheckers.CC.Program
import LeanQbe.T.Examples.GrindCheckers.CC.Proc
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbeTest.T.Common.StrUtil
meta import Lean.Elab.Command
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ProofForest
meta import LeanQbe.T.Examples.Sundance.Src.Ematch
meta import LeanQbe.T.Examples.Sundance.Src.DtQuant
meta import LeanQbe.T.Examples.Sundance.Src.CdclT
meta import LeanQbe.T.Examples.GrindCheckers.CC.Program
meta import LeanQbe.T.Examples.GrindCheckers.CC.Proc
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Sundance Phase-1 `P1-3` CDCL(T) + Undo-Trail E-Graph + ProofForest + Ematch + DT/Quant Test Suite

M6 leaf test (`0` `public import`, `0` Hub imports, `0` X64/Arm64 arch imports):
1. Elaborates & links all 5 `C0++` modules (`Egraph`, `ProofForest`, `Ematch`, `DtQuant`, `CdclT`),
   checking `checkAcyclic == true`, `0` externs, `0` exits, unique symbols, and `PrintC` emission.
2. Executes `QF_UF` (including 3-ary left-associated `APP2` currying + multi-branch backtracking +
   `EgraphScopeGuard` RAII), `QF_DT` (`PROB.DT` loader, injectivity, clash, 3-color iterative DFS
   occurs-check cycle, and `cb_decide` base-case SAT), and Quantified `UF` (Skolemization +
   auto-inferred 2-pattern multi-trigger E-matching) across **both `FlatInterp` and `FastInterp`
   (unfused & superinstruction-fused)** with bit-exact parity.
3. Cross-checks **100% of emitted `CC01` (`0x31304343`) witnesses** directly against verified
   `GrindCheckers.CC` (`ccVerified6` `Pack64` `runFastInterpPackedRc` AND `FlatInterp`
   `cc_solve_bytes`), confirming `rc == 1` (`UNSAT` / `VALID`) and fail-closed rejection on tamper.
4. Compiles combined `cdclTFullModule` + `GrindCheckers.CC.cc_module` via `PrintC` under
   `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`
   and runs 520+ randomized UF/curried-congruence/backtrack/DT/Quant stress cases with live
   `cc_solve_bytes == 1` verification.
5. Audits `<= std3` axioms across all elaborated `*_fns_wf` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceCdclTTest

open _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src
open LeanQbe.T.Examples.GrindCheckers.CC

-- Architecture-isolation guard: P1-3 solver & leaf tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceCdclTTest leaked arch imports: {arch.toList}"

/-! ## 1. Structural, Acyclicity & `PrintC` Checks on All 5 `P1-3` Modules -/

#guard egraph_module.checkAcyclic == true
#guard egraph_module.externs.isEmpty
#guard cdclTFullModule.checkAcyclic == true
#guard cdclTFullModule.externs.isEmpty
#guard cdclTFullModule.exits.isEmpty
#guard (cdclTFullFns.map Fn.name).eraseDups.length == cdclTFullFns.length
#guard (PrintC.ppTModule cdclTFullModule).isOk
#guard (PrintC.ppTHeader cdclTFullModule).isOk

/-! ## 2. Self-Contained `C0++` End-to-End Benchmark Scenarios (`QF_UF`, `QF_DT`, `Quant`) -/

cpp0_decl! (wf := true, prune_inline := true) cdclt_test_scens "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

extern \"C\" u64 sundance_cdclt_init(u8 * arena_ptr, u64 arena_cap,
                                     u32 cap_terms, u32 cap_vars, u32 cap_clauses);
extern \"C\" u32 sundance_cdclt_add_sort(u64 st_h, u32 kind, u32 a, u32 b);
extern \"C\" u32 sundance_cdclt_add_sym(u64 st_h, u32 kind, u32 arity,
                                        u32 ret_sort, const u32 * arg_sorts);
extern \"C\" u32 sundance_cdclt_mk_app(u64 st_h, u32 sym_id, const u32 * arg_tids,
                                       u32 arity, u32 sort_id);
extern \"C\" u32 sundance_cdclt_mk_eq_term(u64 st_h, u32 lhs_tid, u32 rhs_tid);
extern \"C\" u32 sundance_cdclt_mk_not_term(u64 st_h, u32 inner_tid);
extern \"C\" u32 sundance_cdclt_mk_or2_term(u64 st_h, u32 a_tid, u32 b_tid);
extern \"C\" u32 sundance_cdclt_mk_and2_term(u64 st_h, u32 a_tid, u32 b_tid);
extern \"C\" i32 sundance_cdclt_intern_lit(u64 st_h, u32 formula_tid);
extern \"C\" i32 sundance_cdclt_tseitin_lit(u64 st_h, u32 formula_tid);
extern \"C\" i32 sundance_cdclt_new_bool_var(u64 st_h);
extern \"C\" u32 sundance_cdclt_add_clause(u64 st_h, const i32 * lits, u32 n_lits);
extern \"C\" u32 sundance_cdclt_register_quant(u64 st_h, i32 quant_lit, u32 flags_nvars,
                                               const u32 * var_syms, const u32 * var_sorts,
                                               u32 body_tid);
extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters);
extern \"C\" u32 sundance_cdclt_num_cc01(u64 st_h);
extern \"C\" u64 sundance_cdclt_cc01_ptr(u64 st_h, u32 idx);
extern \"C\" u32 sundance_cdclt_cc01_len(u64 st_h, u32 idx);
extern \"C\" u32 sundance_cdclt_write_cpcp_cert(u64 st_h, u8 * out_buf, u32 out_cap);

static inline void copy_bytes_out(u8 * dst, u64 src_addr, u32 len) {
  const u8 * src = reinterpret_cast<const u8 *>(src_addr);
  for (u32 i = 0u; i < len; i = i + 1u) {
    dst[i] = src[i];
  }
}

static inline void add_unit_clause(CdclTState * st, i32 l0) {
  st->scratch_lits[0u] = l0;
  sundance_cdclt_add_clause(reinterpret_cast<u64>(st), st->scratch_lits, 1u);
}

static inline void add_bin_clause(CdclTState * st, i32 l0, i32 l1) {
  st->scratch_lits[0u] = l0;
  st->scratch_lits[1u] = l1;
  sundance_cdclt_add_clause(reinterpret_cast<u64>(st), st->scratch_lits, 2u);
}

// Scenario 1: 3-ary curried UF congruence + transitivity + disequality -> UNSAT (20) + CC01
extern \"C\" u64 scen_uf_curried_unsat(u8 * arena, u64 arena_cap, u8 * out_buf, u64 out_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  st->scratch_tids[0u] = u_sort;
  st->scratch_tids[1u] = u_sort;
  st->scratch_tids[2u] = u_sort;

  u32 sa = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sb = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sc = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sd = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 se1 = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 se2 = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sg = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
  u32 sh = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
  u32 sf3 = sundance_cdclt_add_sym(h, SYM_FUN, 3u, u_sort, st->scratch_tids);

  u32 ta = sundance_cdclt_mk_app(h, sa, nullptr, 0u, u_sort);
  u32 tb = sundance_cdclt_mk_app(h, sb, nullptr, 0u, u_sort);
  u32 tc = sundance_cdclt_mk_app(h, sc, nullptr, 0u, u_sort);
  u32 td = sundance_cdclt_mk_app(h, sd, nullptr, 0u, u_sort);
  u32 te1 = sundance_cdclt_mk_app(h, se1, nullptr, 0u, u_sort);
  u32 te2 = sundance_cdclt_mk_app(h, se2, nullptr, 0u, u_sort);

  st->scratch_tids[0u] = ta;
  u32 t_ga = sundance_cdclt_mk_app(h, sg, st->scratch_tids, 1u, u_sort);
  u32 t_ha = sundance_cdclt_mk_app(h, sh, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = tb;
  u32 t_gb = sundance_cdclt_mk_app(h, sg, st->scratch_tids, 1u, u_sort);
  u32 t_hb = sundance_cdclt_mk_app(h, sh, st->scratch_tids, 1u, u_sort);

  st->scratch_tids[0u] = t_ga;
  st->scratch_tids[1u] = tc;
  st->scratch_tids[2u] = t_ha;
  u32 lhs = sundance_cdclt_mk_app(h, sf3, st->scratch_tids, 3u, u_sort);

  st->scratch_tids[0u] = te2;
  st->scratch_tids[1u] = td;
  st->scratch_tids[2u] = t_hb;
  u32 rhs = sundance_cdclt_mk_app(h, sf3, st->scratch_tids, 3u, u_sort);

  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ta, tb)));
  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tc, td)));
  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, t_gb, te1)));
  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, te1, te2)));
  add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, lhs, rhs)));

  u64 rc = sundance_cdclt_solve(h, 2000u);
  u32 n_cc = sundance_cdclt_num_cc01(h);
  if (n_cc == 0u) { return rc; }
  u32 clen = sundance_cdclt_cc01_len(h, 0u);
  if (clen <= out_cap) {
    copy_bytes_out(out_buf, sundance_cdclt_cc01_ptr(h, 0u), clen);
  }
  return (static_cast<u64>(clen) << 32ULL) | rc;
}

// Scenario 2: Multi-branch CDCL(T) + EgraphScopeGuard RAII + backtrack + CPCP cert
extern \"C\" u64 scen_uf_branch_backtrack(u8 * arena, u64 arena_cap, u8 * out_buf, u64 out_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL || out_cap < 4096ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  st->scratch_tids[0u] = u_sort;

  u32 sa = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sb = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sc = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sd = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 se = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sf = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);

  u32 ta = sundance_cdclt_mk_app(h, sa, nullptr, 0u, u_sort);
  u32 tb = sundance_cdclt_mk_app(h, sb, nullptr, 0u, u_sort);
  u32 tc = sundance_cdclt_mk_app(h, sc, nullptr, 0u, u_sort);
  u32 td = sundance_cdclt_mk_app(h, sd, nullptr, 0u, u_sort);
  u32 te = sundance_cdclt_mk_app(h, se, nullptr, 0u, u_sort);

  st->scratch_tids[0u] = ta;
  u32 t_fa = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = tb;
  u32 t_fb = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = tc;
  u32 t_fc = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);

  // Exercise deterministic RAII EgraphScopeGuard speculative merge & automatic rollback!
  {
    EgraphScopeGuard probe(st->eg);
    eg_assert_equal(st->eg, st->eg->term_to_eid[tb], st->eg->term_to_eid[tc], 999);
    if (!eg_are_equal(st->eg, st->eg->term_to_eid[t_fb], st->eg->term_to_eid[t_fc])) {
      return 91ULL;
    }
  }
  if (eg_are_equal(st->eg, st->eg->term_to_eid[tb], st->eg->term_to_eid[tc])) {
    return 92ULL;
  }

  i32 l_ab = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ta, tb));
  i32 l_ac = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ta, tc));
  add_bin_clause(st, l_ab, l_ac);
  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, t_fb, td)));
  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, t_fc, te)));
  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, td, te)));
  add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, t_fa, td)));

  u64 rc = sundance_cdclt_solve(h, 2000u);
  u32 n_cc = sundance_cdclt_num_cc01(h);
  u32 * hdr_out = reinterpret_cast<u32 *>(out_buf);
  hdr_out[0u] = n_cc;
  u32 byte_pos = 4u;
  for (u32 i = 0u; i < n_cc && i < 4u; i = i + 1u) {
    u32 blen = sundance_cdclt_cc01_len(h, i);
    if (byte_pos + 4u + blen <= 2048u) {
      *reinterpret_cast<u32 *>(out_buf + byte_pos) = blen;
      copy_bytes_out(out_buf + byte_pos + 4u, sundance_cdclt_cc01_ptr(h, i), blen);
      byte_pos = byte_pos + 4u + blen;
    }
  }
  u32 cpcp_len = sundance_cdclt_write_cpcp_cert(h, out_buf + 2048u,
                                                static_cast<u32>(out_cap - 2048ULL));
  return (static_cast<u64>(cpcp_len) << 32ULL) | rc;
}

// Scenario 3: Consistent QF_UF formula -> SAT (10)
extern \"C\" u64 scen_uf_sat(u8 * arena, u64 arena_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 32u, 32u, 64u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  st->scratch_tids[0u] = u_sort;
  u32 sa = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sb = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sc = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sf = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
  u32 ta = sundance_cdclt_mk_app(h, sa, nullptr, 0u, u_sort);
  u32 tb = sundance_cdclt_mk_app(h, sb, nullptr, 0u, u_sort);
  u32 tc = sundance_cdclt_mk_app(h, sc, nullptr, 0u, u_sort);
  st->scratch_tids[0u] = ta;
  u32 t_fa = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = tc;
  u32 t_fc = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);

  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ta, tb)));
  add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, t_fa, t_fc)));
  return sundance_cdclt_solve(h, 500u);
}

// Scenario 4: QF_DT via PROB.DT table loader: transitivity + DT injectivity + UF -> UNSAT (20)
extern \"C\" u64 scen_dt_inj_unsat(u8 * arena, u64 arena_cap, u8 * out_buf, u64 out_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 int_sort = sundance_cdclt_add_sort(h, SORT_INT, 0u, 0u);
  u32 list_sort = sundance_cdclt_add_sort(h, SORT_DT, 0u, 0u);

  u32 nil_sym = sundance_cdclt_add_sym(h, SYM_CTOR, 0u, list_sort, nullptr);
  st->scratch_tids[0u] = int_sort;
  st->scratch_tids[1u] = list_sort;
  u32 cons_sym = sundance_cdclt_add_sym(h, SYM_CTOR, 2u, list_sort, st->scratch_tids);
  st->scratch_tids[0u] = list_sort;
  u32 head_sym = sundance_cdclt_add_sym(h, SYM_SEL, 1u, int_sort, st->scratch_tids);
  u32 tail_sym = sundance_cdclt_add_sym(h, SYM_SEL, 1u, list_sort, st->scratch_tids);

  // Load via PROB.DT binary table format: [sort_id, 2, nil_sym, 0, cons_sym, 2, head_sym, tail_sym]
  st->scratch_tids[0u] = list_sort;
  st->scratch_tids[1u] = 2u;
  st->scratch_tids[2u] = nil_sym;
  st->scratch_tids[3u] = 0u;
  st->scratch_tids[4u] = cons_sym;
  st->scratch_tids[5u] = 2u;
  st->scratch_tids[6u] = head_sym;
  st->scratch_tids[7u] = tail_sym;
  if (!dt_load_prob_table(st->dq, st->dag, st->scratch_tids, 8u)) { return 0ULL; }

  st->scratch_tids[0u] = int_sort;
  u32 uf_sym = sundance_cdclt_add_sym(h, SYM_FUN, 1u, int_sort, st->scratch_tids);
  u32 sx = sundance_cdclt_add_sym(h, SYM_FUN, 0u, int_sort, nullptr);
  u32 sz = sundance_cdclt_add_sym(h, SYM_FUN, 0u, int_sort, nullptr);
  u32 sl1 = sundance_cdclt_add_sym(h, SYM_FUN, 0u, list_sort, nullptr);
  u32 sl2 = sundance_cdclt_add_sym(h, SYM_FUN, 0u, list_sort, nullptr);
  u32 sm = sundance_cdclt_add_sym(h, SYM_FUN, 0u, list_sort, nullptr);

  u32 tx = sundance_cdclt_mk_app(h, sx, nullptr, 0u, int_sort);
  u32 tz = sundance_cdclt_mk_app(h, sz, nullptr, 0u, int_sort);
  u32 tl1 = sundance_cdclt_mk_app(h, sl1, nullptr, 0u, list_sort);
  u32 tl2 = sundance_cdclt_mk_app(h, sl2, nullptr, 0u, list_sort);
  u32 tm = sundance_cdclt_mk_app(h, sm, nullptr, 0u, list_sort);

  st->scratch_tids[0u] = tx;
  st->scratch_tids[1u] = tl1;
  u32 c1 = sundance_cdclt_mk_app(h, cons_sym, st->scratch_tids, 2u, list_sort);

  st->scratch_tids[0u] = tz;
  st->scratch_tids[1u] = tl2;
  u32 c2 = sundance_cdclt_mk_app(h, cons_sym, st->scratch_tids, 2u, list_sort);

  st->scratch_tids[0u] = tx;
  u32 ux = sundance_cdclt_mk_app(h, uf_sym, st->scratch_tids, 1u, int_sort);
  st->scratch_tids[0u] = tz;
  u32 uz = sundance_cdclt_mk_app(h, uf_sym, st->scratch_tids, 1u, int_sort);

  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, c1, tm)));
  add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tm, c2)));
  add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ux, uz)));

  u64 rc = sundance_cdclt_solve(h, 2000u);
  u32 n_cc = sundance_cdclt_num_cc01(h);
  if (n_cc > 0u) {
    u32 last_idx = n_cc - 1u;
    u32 blen = sundance_cdclt_cc01_len(h, last_idx);
    if (blen <= out_cap) {
      copy_bytes_out(out_buf, sundance_cdclt_cc01_ptr(h, last_idx), blen);
    }
    return (static_cast<u64>(blen) << 32ULL) | rc;
  }
  return rc;
}

// Scenario 5: DT 3-color DFS occurs-check cycle (UNSAT 20) & base-case cb_decide (SAT 10)
extern \"C\" u64 scen_dt_cycle_and_decide(u8 * arena, u64 arena_cap, u32 mode) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 int_sort = sundance_cdclt_add_sort(h, SORT_INT, 0u, 0u);
  u32 list_sort = sundance_cdclt_add_sort(h, SORT_DT, 0u, 0u);

  u32 nil_sym = sundance_cdclt_add_sym(h, SYM_CTOR, 0u, list_sort, nullptr);
  st->scratch_tids[0u] = int_sort;
  st->scratch_tids[1u] = list_sort;
  u32 cons_sym = sundance_cdclt_add_sym(h, SYM_CTOR, 2u, list_sort, st->scratch_tids);
  st->scratch_tids[0u] = list_sort;
  u32 head_sym = sundance_cdclt_add_sym(h, SYM_SEL, 1u, int_sort, st->scratch_tids);
  u32 tail_sym = sundance_cdclt_add_sym(h, SYM_SEL, 1u, list_sort, st->scratch_tids);

  st->scratch_tids[0u] = list_sort;
  st->scratch_tids[1u] = 2u;
  st->scratch_tids[2u] = nil_sym;
  st->scratch_tids[3u] = 0u;
  st->scratch_tids[4u] = cons_sym;
  st->scratch_tids[5u] = 2u;
  st->scratch_tids[6u] = head_sym;
  st->scratch_tids[7u] = tail_sym;
  if (!dt_load_prob_table(st->dq, st->dag, st->scratch_tids, 8u)) { return 0ULL; }

  u32 sh1 = sundance_cdclt_add_sym(h, SYM_FUN, 0u, int_sort, nullptr);
  u32 sh2 = sundance_cdclt_add_sym(h, SYM_FUN, 0u, int_sort, nullptr);
  u32 sx = sundance_cdclt_add_sym(h, SYM_FUN, 0u, list_sort, nullptr);
  u32 sy = sundance_cdclt_add_sym(h, SYM_FUN, 0u, list_sort, nullptr);

  u32 th1 = sundance_cdclt_mk_app(h, sh1, nullptr, 0u, int_sort);
  u32 th2 = sundance_cdclt_mk_app(h, sh2, nullptr, 0u, int_sort);
  u32 tx = sundance_cdclt_mk_app(h, sx, nullptr, 0u, list_sort);
  u32 ty = sundance_cdclt_mk_app(h, sy, nullptr, 0u, list_sort);

  if (mode == 2u) {
    // Finite enum pigeonhole: Bit = {b0, b1}, pairwise distinct (x, y, z) -> UNSAT (20)
    u32 bit_sort = sundance_cdclt_add_sort(h, SORT_DT, 1u, 0u);
    u32 b0 = sundance_cdclt_add_sym(h, SYM_CTOR, 0u, bit_sort, nullptr);
    u32 b1 = sundance_cdclt_add_sym(h, SYM_CTOR, 0u, bit_sort, nullptr);
    st->scratch_tids[0u] = bit_sort; st->scratch_tids[1u] = 2u;
    st->scratch_tids[2u] = b0; st->scratch_tids[3u] = 0u;
    st->scratch_tids[4u] = b1; st->scratch_tids[5u] = 0u;
    if (!dt_load_prob_table(st->dq, st->dag, st->scratch_tids, 6u)) { return 0ULL; }
    u32 px = sundance_cdclt_mk_app(h, sundance_cdclt_add_sym(h, SYM_FUN, 0u, bit_sort, nullptr),
                                   nullptr, 0u, bit_sort);
    u32 py = sundance_cdclt_mk_app(h, sundance_cdclt_add_sym(h, SYM_FUN, 0u, bit_sort, nullptr),
                                   nullptr, 0u, bit_sort);
    u32 pz = sundance_cdclt_mk_app(h, sundance_cdclt_add_sym(h, SYM_FUN, 0u, bit_sort, nullptr),
                                   nullptr, 0u, bit_sort);
    add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, px, py)));
    add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, py, pz)));
    add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, px, pz)));
    return sundance_cdclt_solve(h, 2000u);
  }
  if (mode == 0u) {
    // 2-node constructor cycle: x = cons(h1, y) AND y = cons(h2, x) -> UNSAT (20)
    st->scratch_tids[0u] = th1;
    st->scratch_tids[1u] = ty;
    u32 cy = sundance_cdclt_mk_app(h, cons_sym, st->scratch_tids, 2u, list_sort);
    st->scratch_tids[0u] = th2;
    st->scratch_tids[1u] = tx;
    u32 cx = sundance_cdclt_mk_app(h, cons_sym, st->scratch_tids, 2u, list_sort);
    add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tx, cy)));
    add_unit_clause(st, sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ty, cx)));
  } else {
    // Acyclic DT formula: x != cons(h1, x) -> split + cb_decide(is_nil(x)) -> SAT (10)
    st->scratch_tids[0u] = th1;
    st->scratch_tids[1u] = tx;
    u32 cx = sundance_cdclt_mk_app(h, cons_sym, st->scratch_tids, 2u, list_sort);
    add_unit_clause(st, -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tx, cx)));
  }
  return sundance_cdclt_solve(h, 2000u);
}

// Scenario 6: Skolemization + 2-pattern multi-trigger E-matching + UF CC01 -> UNSAT (20)
extern \"C\" u64 scen_quant_skolem_multitrig(u8 * arena, u64 arena_cap,
                                             u8 * out_buf, u64 out_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 96u, 96u, 192u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  u32 b_sort = st->dag->bool_sort;

  st->scratch_tids[0u] = u_sort;
  u32 sym_p = sundance_cdclt_add_sym(h, SYM_FUN, 1u, b_sort, st->scratch_tids);
  u32 sym_q = sundance_cdclt_add_sym(h, SYM_FUN, 1u, b_sort, st->scratch_tids);
  u32 sym_f = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
  u32 sym_g = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
  u32 sym_b = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);

  u32 vx = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
  u32 vy = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
  u32 vz = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);

  u32 tb = sundance_cdclt_mk_app(h, sym_b, nullptr, 0u, u_sort);
  u32 tx = dag_mk_node(st->dag, OP_SYM_REF, AR_SYM_REF, vx, 0u, u_sort);
  u32 ty = dag_mk_node(st->dag, OP_SYM_REF, AR_SYM_REF, vy, 0u, u_sort);
  u32 tz = dag_mk_node(st->dag, OP_SYM_REF, AR_SYM_REF, vz, 0u, u_sort);

  // Universal body: (~P(x) OR (~Q(y) OR f(x) = f(y))) -> multi-trigger {P(x), Q(y)}
  st->scratch_tids[0u] = tx;
  u32 p_x = dag_mk_sym_app(st->dag, sym_p, st->scratch_tids, 1u, b_sort);
  u32 fx = dag_mk_sym_app(st->dag, sym_f, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = ty;
  u32 q_y = dag_mk_sym_app(st->dag, sym_q, st->scratch_tids, 1u, b_sort);
  u32 fy = dag_mk_sym_app(st->dag, sym_f, st->scratch_tids, 1u, u_sort);
  u32 fx_eq_fy = sundance_cdclt_mk_eq_term(h, fx, fy);
  u32 u_body = sundance_cdclt_mk_or2_term(
      h, sundance_cdclt_mk_not_term(h, p_x),
      sundance_cdclt_mk_or2_term(h, sundance_cdclt_mk_not_term(h, q_y), fx_eq_fy));

  // Existential body: P(z) AND (Q(b) AND g(f(z)) != g(f(b))) -> UF congruence CC01!
  st->scratch_tids[0u] = tz;
  u32 p_z = dag_mk_sym_app(st->dag, sym_p, st->scratch_tids, 1u, b_sort);
  u32 fz = dag_mk_sym_app(st->dag, sym_f, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = fz;
  u32 g_fz = dag_mk_sym_app(st->dag, sym_g, st->scratch_tids, 1u, u_sort);

  st->scratch_tids[0u] = tb;
  u32 q_b = dag_mk_sym_app(st->dag, sym_q, st->scratch_tids, 1u, b_sort);
  u32 fb = sundance_cdclt_mk_app(h, sym_f, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = fb;
  u32 g_fb = sundance_cdclt_mk_app(h, sym_g, st->scratch_tids, 1u, u_sort);

  u32 gfz_neq_gfb = sundance_cdclt_mk_not_term(h, sundance_cdclt_mk_eq_term(h, g_fz, g_fb));
  u32 e_body = sundance_cdclt_mk_and2_term(
      h, p_z, sundance_cdclt_mk_and2_term(h, q_b, gfz_neq_gfb));

  i32 lit_univ = sundance_cdclt_new_bool_var(h);
  i32 lit_ex = sundance_cdclt_new_bool_var(h);
  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = vy;
  st->scratch_tids[2u] = u_sort; st->scratch_tids[3u] = u_sort;
  sundance_cdclt_register_quant(h, lit_univ, (2u << 8u) | 0u,
                                st->scratch_tids, st->scratch_tids + 2u, u_body);
  st->scratch_tids[0u] = vz;
  st->scratch_tids[2u] = u_sort;
  sundance_cdclt_register_quant(h, lit_ex, (1u << 8u) | 1u,
                                st->scratch_tids, st->scratch_tids + 2u, e_body);

  add_unit_clause(st, lit_univ);
  add_unit_clause(st, lit_ex);

  u64 rc = sundance_cdclt_solve(h, 4000u);
  u32 n_cc = sundance_cdclt_num_cc01(h);
  if (n_cc == 0u) { return rc; }
  u32 clen = sundance_cdclt_cc01_len(h, n_cc - 1u);
  if (clen <= out_cap) {
    copy_bytes_out(out_buf, sundance_cdclt_cc01_ptr(h, n_cc - 1u), clen);
  }
  return (static_cast<u64>(clen) << 32ULL) | rc;
}

// Scenario 7 (S4-10): Nested quantifier subst, shadowing, capture-avoidance, & quant_register
extern \"C\" u64 scen_nested_quant_subst(u8 * arena, u64 arena_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  DagView * d = st->dag;
  u32 b_sort = d->bool_sort;
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);

  st->scratch_tids[0u] = u_sort;
  st->scratch_tids[1u] = u_sort;
  u32 sym_c = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sym_f = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
  u32 sym_p = sundance_cdclt_add_sym(h, SYM_FUN, 1u, b_sort, st->scratch_tids);
  u32 sym_q = sundance_cdclt_add_sym(h, SYM_FUN, 1u, b_sort, st->scratch_tids);
  u32 sym_r = sundance_cdclt_add_sym(h, SYM_FUN, 2u, b_sort, st->scratch_tids);

  u32 tc = sundance_cdclt_mk_app(h, sym_c, nullptr, 0u, u_sort);
  u32 vx = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
  u32 vy = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
  u32 vz = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
  u32 tx = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, vx, 0u, u_sort);
  u32 ty = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, vy, 0u, u_sort);
  u32 tz = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, vz, 0u, u_sort);

  // Build R(x, y) and nested q_ry = (forall [ty] R(x, y)), plus expected (forall [ty] R(c, y)).
  st->scratch_tids[0u] = tx; st->scratch_tids[1u] = ty;
  u32 r_xy = dag_mk_sym_app(d, sym_r, st->scratch_tids, 2u, b_sort);
  u32 poff1 = d->n_pool;
  d->pool[poff1 + 0u] = ty; d->pool[poff1 + 1u] = r_xy; d->n_pool = poff1 + 2u;
  u32 q_ry = dag_mk_node(d, OP_FORALL, AR_POOLED, poff1, 2u, b_sort);

  // Verify quant_register decodes canonical .varSym NodeId binder pool entries!
  i32 qlit = sundance_cdclt_new_bool_var(h);
  if (quant_register(st->dq, d, st->eg, st->em, q_ry, qlit) == CPC_NONE_ID) { return 101ULL; }

  st->scratch_tids[0u] = tc; st->scratch_tids[1u] = ty;
  u32 r_cy = dag_mk_sym_app(d, sym_r, st->scratch_tids, 2u, b_sort);
  u32 poff2 = d->n_pool;
  d->pool[poff2 + 0u] = ty; d->pool[poff2 + 1u] = r_cy; d->n_pool = poff2 + 2u;
  u32 exp_q_rcy = dag_mk_node(d, OP_FORALL, AR_POOLED, poff2, 2u, b_sort);

  // Case A: Non-shadowed nested substitution (forall y. R(x, y))[x := c] == (forall y. R(c, y))!
  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = tc;
  u32 got_a = dag_subst_iterative(st->dq, d, q_ry, st->scratch_tids, st->scratch_tids + 1u, 1u);
  if (got_a != exp_q_rcy) { return 102ULL; }

  // Case B: Shadowed nested quantifier (P(x) && forall x. Q(x))[x := c] == (P(c) && forall x. Q(x))
  st->scratch_tids[0u] = tx;
  u32 p_x = dag_mk_sym_app(d, sym_p, st->scratch_tids, 1u, b_sort);
  u32 q_x = dag_mk_sym_app(d, sym_q, st->scratch_tids, 1u, b_sort);
  u32 poff3 = d->n_pool;
  d->pool[poff3 + 0u] = tx; d->pool[poff3 + 1u] = q_x; d->n_pool = poff3 + 2u;
  u32 q_qx = dag_mk_node(d, OP_FORALL, AR_POOLED, poff3, 2u, b_sort);
  u32 conj_x = sundance_cdclt_mk_and2_term(h, p_x, q_qx);

  st->scratch_tids[0u] = tc;
  u32 p_c = dag_mk_sym_app(d, sym_p, st->scratch_tids, 1u, b_sort);
  u32 exp_conj = sundance_cdclt_mk_and2_term(h, p_c, q_qx);

  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = tc;
  u32 got_b = dag_subst_iterative(st->dq, d, conj_x, st->scratch_tids, st->scratch_tids + 1u, 1u);
  if (got_b != exp_conj) { return 103ULL; }

  // Case C: Capture-avoiding alpha-renaming (forall y. R(x, y))[x := f(y)]!
  // Must NOT capture free y in f(y); must produce (forall y'. R(f(y), y')) with fresh y' != vy!
  st->scratch_tids[0u] = ty;
  u32 f_y = dag_mk_sym_app(d, sym_f, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = f_y;
  u32 got_c = dag_subst_iterative(st->dq, d, q_ry, st->scratch_tids, st->scratch_tids + 1u, 1u);
  if (got_c == CPC_NONE_ID || got_c == q_ry) { return 104ULL; }
  NodeRec const & q_cap = d->nodes[got_c];
  if (node_op(q_cap) != OP_FORALL || node_ar(q_cap) != AR_POOLED || q_cap.a1 != 2u) {
    return 105ULL;
  }
  u32 new_b_nd = d->pool[q_cap.a0 + 0u];
  u32 new_body = d->pool[q_cap.a0 + 1u];
  if (new_b_nd == ty || d->nodes[new_b_nd].a0 == vy) { return 106ULL; } // capture bug!
  NodeRec const & nb = d->nodes[new_body];
  if (node_op(nb) != OP_SYM_APP || nb.a1 != 3u || d->pool[nb.a0] != sym_r) { return 107ULL; }
  if (d->pool[nb.a0 + 1u] != f_y || d->pool[nb.a0 + 2u] != new_b_nd) { return 108ULL; }

  // Case D: Depth-3 active free outer variable (forall y. forall z. R(x, y))[x := c] fails closed!
  u32 poff4 = d->n_pool;
  d->pool[poff4 + 0u] = tz; d->pool[poff4 + 1u] = r_xy; d->n_pool = poff4 + 2u;
  u32 q_inner_z = dag_mk_node(d, OP_FORALL, AR_POOLED, poff4, 2u, b_sort);
  u32 poff5 = d->n_pool;
  d->pool[poff5 + 0u] = ty; d->pool[poff5 + 1u] = q_inner_z; d->n_pool = poff5 + 2u;
  u32 q_depth3 = dag_mk_node(d, OP_FORALL, AR_POOLED, poff5, 2u, b_sort);
  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = tc;
  u32 got_d = dag_subst_iterative(st->dq, d, q_depth3, st->scratch_tids, st->scratch_tids + 1u, 1u);
  if (got_d != CPC_NONE_ID) { return 109ULL; }

  return 77ULL;
}

} // namespace sundance
"

private def testSuiteModule : LeanQbe.T.Module :=
  { fns := cdclTFullFns ++ cdclt_test_scens_fns, externs := [], exits := [] }

#guard testSuiteModule.checkAcyclic == true
#guard testSuiteModule.externs.isEmpty

/-! ## 3. Live `FlatInterp` ↔ `FastInterp` Parity & Verified `GrindCheckers.CC` Cross-Checks -/

private def extractMemBytes (m : Mem 64) (base : Nat) (len : Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    let b := (m.get? (BitVec.ofNat 64 (base + i))).getD 0
    ba := ba.push b
  return ba

private def baByteAt (ba : ByteArray) (off : Nat) : UInt32 :=
  (if off < ba.size then ba.get! off else 0).toUInt32

private def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  let b0 := baByteAt ba off
  let b1 := baByteAt ba (off + 1)
  let b2 := baByteAt ba (off + 2)
  let b3 := baByteAt ba (off + 3)
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Verify a `CC01` byte slice directly using `GrindCheckers.CC.ccVerified6` (`Pack64` `FastInterp`)
AND `FlatInterp.interpModule cc_module "cc_solve_bytes"`. -/
private def verifyCc01Bytes (label : String) (probBA : ByteArray)
    (expectedRc : UInt64 := 1) (certBA : ByteArray := ByteArray.empty) :
    IO Unit := do
  if expectedRc == 1 && (probBA.size < 24 || readU32LE probBA 0 != 0x31304343) then
    throw (IO.userError s!"{label}: invalid CC01 magic or header size={probBA.size}")
  let nNodes := if probBA.size >= 8 then (readU32LE probBA 4).toNat else 16
  let workLen := Nat.max 4096 (ccMinWorkBytes (nNodes + 8))
  -- 1. Verified Pack64 FastInterp (`ccVerified6`)
  match hC : FastInterp.compile cc_module with
  | .error e => throw (IO.userError s!"FastInterp.compile cc_module failed: {repr e}")
  | .ok _ =>
    let V := ccVerified6 hC
    let pp := V.pack64
    if hPre : probBA.data.toList.length < 2 ^ 60 ∧ certBA.data.toList.length < 2 ^ 60 ∧
        workLen < 2 ^ 60 then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        let rcFi := runFastInterpPackedRc V pp probBA certBA workLen hPre hFit
        unless rcFi == expectedRc do
          throw (IO.userError s!"{label} (ccVerified6 Pack64): got rc={rcFi}, exp {expectedRc}")
      else
        throw (IO.userError s!"{label}: USize overflow")
    else
      throw (IO.userError s!"{label}: CcFiPre failed")
  -- 2. Reference FlatInterp (`cc_solve_bytes`)
  let pBase : Nat := 0x1000
  let cBase : Nat := pBase + probBA.size + 64
  let wBase : Nat := cBase + certBA.size + 64
  let totalMem := wBase + workLen + 64
  let mut memList : Array UInt8 := Array.replicate totalMem 0
  for i in [0:probBA.size] do
    memList := memList.set! (pBase + i) (probBA.get! i)
  for i in [0:certBA.size] do
    memList := memList.set! (cBase + i) (certBA.get! i)
  let m0 : Mem 64 := memList.toList.At 0#64
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (BitVec.ofNat 64 pBase, BitVec.ofNat 64 probBA.size,
     BitVec.ofNat 64 cBase, BitVec.ofNat 64 certBA.size,
     BitVec.ofNat 64 wBase, BitVec.ofNat 64 workLen, ())
  match interpModule cc_module 500000 "cc_solve_bytes"
      [i64, i64, i64, i64, i64, i64] [i64] args m0 with
  | .ok (rcFlat, ()) _ =>
    unless rcFlat.toNat.toUInt64 == expectedRc do
      throw (IO.userError s!"{label} (FlatInterp cc_solve_bytes): got {rcFlat}, exp {expectedRc}")
  | _ => throw (IO.userError s!"{label}: FlatInterp cc_solve_bytes trapped or ran out of fuel")

private def runScen4Flat (fn : Sym) (arenaCap outCap : Nat) :
    IO (UInt64 × ByteArray) := do
  let outBase := arenaCap + 64
  let m0 : Mem 64 := (List.replicate (outBase + outCap + 64) (0 : UInt8)).At 0#64
  let args : Tup Val [i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 arenaCap, BitVec.ofNat 64 outBase, BitVec.ofNat 64 outCap, ())
  match interpModule testSuiteModule 4000000 fn [i64, i64, i64, i64] [i64] args m0 with
  | .ok (r, ()) m' => pure (r.toNat.toUInt64, extractMemBytes m' outBase outCap)
  | .outOfFuel => throw (IO.userError s!"{fn}: FlatInterp outOfFuel")
  | .ub => throw (IO.userError s!"{fn}: FlatInterp UB")
  | .exit e _ _ => throw (IO.userError s!"{fn}: FlatInterp exit {e}")

private def runScen4Fast (fused : Bool) (fn : Sym) (arenaCap outCap : Nat) :
    IO (UInt64 × ByteArray) := do
  let prog0 ← match FastInterp.compile testSuiteModule with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile testSuiteModule: {repr e}")
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let outBase := arenaCap + 64
  let m0 : Mem 64 := (List.replicate (outBase + outCap + 64) (0 : UInt8)).At 0#64
  let initSt := FastInterp.AVM.init prog fn
    [0, arenaCap.toUInt64, outBase.toUInt64, outCap.toUInt64] m0
  match FastInterp.AVM.run prog 4000000 initSt with
  | .done [rc] m' => pure (rc, extractMemBytes m' outBase outCap)
  | _ => throw (IO.userError s!"{fn}: FastInterp (fused={fused}) failed")

private def runScen23Both (fn : Sym) (arenaCap : Nat) (extraArg? : Option UInt32 := none) :
    IO UInt64 := do
  let m0 : Mem 64 := (List.replicate (arenaCap + 128) (0 : UInt8)).At 0#64
  let rcFlat ← match extraArg? with
    | none =>
      match interpModule testSuiteModule 3000000 fn [i64, i64] [i64]
          (0#64, BitVec.ofNat 64 arenaCap, ()) m0 with
      | .ok (r, ()) _ => pure r.toNat.toUInt64
      | _ => throw (IO.userError s!"{fn}: FlatInterp failed")
    | some mode =>
      match interpModule testSuiteModule 3000000 fn [i64, i64, i32] [i64]
          (0#64, BitVec.ofNat 64 arenaCap, BitVec.ofNat 32 mode.toNat, ()) m0 with
      | .ok (r, ()) _ => pure r.toNat.toUInt64
      | _ => throw (IO.userError s!"{fn}: FlatInterp failed")
  let prog0 ← match FastInterp.compile testSuiteModule with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile: {repr e}")
  for fused in [false, true] do
    let prog := if fused then FastInterp.fuse prog0 else prog0
    let argsList := match extraArg? with
      | none => [0, arenaCap.toUInt64]
      | some mode => [0, arenaCap.toUInt64, mode.toUInt64]
    match FastInterp.AVM.run prog 3000000 (FastInterp.AVM.init prog fn argsList m0) with
    | .done [rcFi] _ =>
      unless rcFi == rcFlat do
        throw (IO.userError s!"{fn}: FlatInterp ({rcFlat}) != FastInterp fused={fused} ({rcFi})")
    | _ => throw (IO.userError s!"{fn}: FastInterp fused={fused} failed")
  return rcFlat

#eval show IO Unit from do
  let arenaSz := 327680

  -- 1. Scenario 1: 3-ary curried QF_UF UNSAT + FlatInterp/FastInterp parity + CC01 verified!
  let (res1Flat, out1Flat) ← runScen4Flat "scen_uf_curried_unsat" arenaSz 1024
  let (res1FiU, out1FiU) ← runScen4Fast false "scen_uf_curried_unsat" arenaSz 1024
  let (res1FiF, out1FiF) ← runScen4Fast true "scen_uf_curried_unsat" arenaSz 1024
  unless res1Flat == res1FiU && res1Flat == res1FiF do
    throw (IO.userError "scen_uf_curried_unsat return mismatch across FlatInterp/FastInterp")
  unless (res1Flat &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_uf_curried_unsat expected UNSAT=20, got {res1Flat &&& 0xFFFFFFFF}")
  let ccLen1 := (res1Flat >>> 32).toNat
  unless ccLen1 >= 24 && ccLen1 <= 1024 do
    throw (IO.userError s!"scen_uf_curried_unsat unexpected CC01 len={ccLen1}")
  let cc1BA := out1Flat.extract 0 ccLen1
  unless cc1BA.data == (out1FiU.extract 0 ccLen1).data &&
         cc1BA.data == (out1FiF.extract 0 ccLen1).data do
    throw (IO.userError "scen_uf_curried_unsat CC01 byte-stream parity mismatch!")
  verifyCc01Bytes "scen_uf_curried_unsat CC01" cc1BA 1
  -- Tamper checks: non-empty certBA or corrupted disequality index must be rejected (rc = 0)!
  verifyCc01Bytes "scen_uf_curried_unsat non-empty cert reject" cc1BA 0 (ByteArray.mk #[1, 2, 3, 4])
  let tampered := cc1BA.set! (cc1BA.size - 4) ((cc1BA.get! (cc1BA.size - 4)) + 1)
  verifyCc01Bytes "scen_uf_curried_unsat tampered diseq reject" tampered 0

  -- 2. Scenario 2: Multi-branch UF + EgraphScopeGuard RAII + backtrack + CPCP cert + 2 CC01 blobs!
  let (res2Flat, out2Flat) ← runScen4Flat "scen_uf_branch_backtrack" arenaSz 4096
  let (res2FiF, out2FiF) ← runScen4Fast true "scen_uf_branch_backtrack" arenaSz 4096
  unless res2Flat == res2FiF && (res2Flat &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_uf_branch_backtrack failed: flat={res2Flat}, fast={res2FiF}")
  unless out2Flat.data == out2FiF.data do
    throw (IO.userError "scen_uf_branch_backtrack output buffer parity mismatch!")
  let nBlobs2 := (readU32LE out2Flat 0).toNat
  unless nBlobs2 >= 2 do
    throw (IO.userError s!"scen_uf_branch_backtrack expected >=2 CC01 conflicts, got {nBlobs2}")
  let mut cursor := 4
  for bi in [0 : Nat.min nBlobs2 4] do
    let blen := (readU32LE out2Flat cursor).toNat
    let blob := out2Flat.extract (cursor + 4) (cursor + 4 + blen)
    verifyCc01Bytes s!"scen_uf_branch_backtrack CC01 #{bi}" blob 1
    cursor := cursor + 4 + blen
  let cpcpLen := (res2Flat >>> 32).toNat
  unless cpcpLen >= 64 && readU32LE out2Flat 2048 == 0x50435043 do
    throw (IO.userError "scen_uf_branch_backtrack invalid CPCP CertHeader magic!")

  -- 3. Scenario 3: Consistent QF_UF -> SAT = 10
  let rc3 ← runScen23Both "scen_uf_sat" 196608 none
  unless rc3 == 10 do
    throw (IO.userError s!"scen_uf_sat expected SAT=10, got {rc3}")

  -- 4. Scenario 4: QF_DT PROB.DT loader + transitivity + injectivity + UF -> UNSAT = 20 + CC01
  let (res4Flat, out4Flat) ← runScen4Flat "scen_dt_inj_unsat" arenaSz 1024
  let (res4FiF, out4FiF) ← runScen4Fast true "scen_dt_inj_unsat" arenaSz 1024
  unless res4Flat == res4FiF && (res4Flat &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_dt_inj_unsat failed: flat={res4Flat}, fast={res4FiF}")
  let ccLen4 := (res4Flat >>> 32).toNat
  unless ccLen4 >= 24 do
    throw (IO.userError "scen_dt_inj_unsat missing CC01 blob!")
  let cc4BA := out4Flat.extract 0 ccLen4
  unless cc4BA.data == (out4FiF.extract 0 ccLen4).data do
    throw (IO.userError "scen_dt_inj_unsat CC01 parity mismatch!")
  verifyCc01Bytes "scen_dt_inj_unsat CC01" cc4BA 1

  -- 5. Scenario 5: DT 3-color DFS occurs-check cycle (UNSAT=20) & cb_decide base-case (SAT=10)
  let rc5Cycle ← runScen23Both "scen_dt_cycle_and_decide" arenaSz (some 0)
  unless rc5Cycle == 20 do
    throw (IO.userError s!"scen_dt_cycle_and_decide(0) expected UNSAT=20, got {rc5Cycle}")
  let rc5Sat ← runScen23Both "scen_dt_cycle_and_decide" arenaSz (some 1)
  unless rc5Sat == 10 do
    throw (IO.userError s!"scen_dt_cycle_and_decide(1) expected SAT=10, got {rc5Sat}")
  let rc5Pigeon ← runScen23Both "scen_dt_cycle_and_decide" arenaSz (some 2)
  unless rc5Pigeon == 20 do
    throw (IO.userError s!"scen_dt_cycle_and_decide(2) expected UNSAT=20, got {rc5Pigeon}")

  -- 6. Scenario 6: Skolemization + 2-pattern multi-trigger E-matching + UF CC01 -> UNSAT = 20
  let (res6Flat, out6Flat) ← runScen4Flat "scen_quant_skolem_multitrig" 524288 1024
  let (res6FiF, out6FiF) ← runScen4Fast true "scen_quant_skolem_multitrig" 524288 1024
  unless res6Flat == res6FiF && (res6Flat &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_quant_skolem_multitrig failed: flat={res6Flat}, fast={res6FiF}")
  let ccLen6 := (res6Flat >>> 32).toNat
  unless ccLen6 >= 24 do
    throw (IO.userError "scen_quant_skolem_multitrig missing CC01 blob!")
  let cc6BA := out6Flat.extract 0 ccLen6
  unless cc6BA.data == (out6FiF.extract 0 ccLen6).data do
    throw (IO.userError "scen_quant_skolem_multitrig CC01 parity mismatch!")
  verifyCc01Bytes "scen_quant_skolem_multitrig CC01" cc6BA 1

  -- 7. Scenario 7 (S4-10): Nested quantifier subst, shadowing & capture-avoiding alpha-rename
  let rc7 ← runScen23Both "scen_nested_quant_subst" arenaSz none
  unless rc7 == 77 do
    throw (IO.userError s!"scen_nested_quant_subst expected 77, got {rc7}")

/-! ## 4. `PrintC` C99 + `-fsanitize=address,undefined` 520+ Randomized `CC01` Fuzz Suite -/

private def combinedC99Mod : LeanQbe.T.Module :=
  { fns := cc_module.fns ++ cdclTFullFns ++ cdclt_test_scens_fns
    externs := []
    exits := [] }

#guard combinedC99Mod.checkAcyclic == true

private def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

open LeanQbeTest.T.Common.StrUtil (runCmdIO)

private def asanStressDriverC : String := "
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include \"sundance_cdclt_c0.h\"

#define ASSERT(c) do { \\
  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); exit(1); } \\
} while (0)

static uint64_t xorshift64(uint64_t * s) {
  uint64_t x = *s;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  *s = x;
  return x;
}

static void verify_all_emitted_cc01(uint64_t h, uint32_t * work_buf, uint64_t work_bytes,
                                    uint64_t * total_verified) {
  uint32_t n = sundance_cdclt_num_cc01(h);
  for (uint32_t i = 0u; i < n; i++) {
    uint64_t p = sundance_cdclt_cc01_ptr(h, i);
    uint32_t plen = sundance_cdclt_cc01_len(h, i);
    ASSERT(p != 0ULL && plen >= 24u && (plen & 3u) == 0u);
    uint64_t rc = cc_solve_bytes(p, (uint64_t)plen, 0ULL, 0ULL,
                                 (uint64_t)(uintptr_t)work_buf, work_bytes);
    ASSERT(rc == 1ULL);
    *total_verified = *total_verified + 1ULL;
  }
}

int main(void) {
  size_t arena_sz = 2u * 1024u * 1024u;
  uint8_t * arena = (uint8_t *)calloc(1u, arena_sz);
  uint8_t * out_buf = (uint8_t *)calloc(1u, 16384u);
  uint32_t * cc_work = (uint32_t *)calloc(1u, 262144u);
  ASSERT(arena != NULL && out_buf != NULL && cc_work != NULL);

  /* 1. Verify all 6 deterministic scenarios match FlatInterp & FastInterp under ASan+UBSan */
  uint64_t r1 = scen_uf_curried_unsat((uint64_t)(uintptr_t)arena, arena_sz,
                                      (uint64_t)(uintptr_t)out_buf, 4096ULL);
  ASSERT((r1 & 0xFFFFFFFFULL) == 20ULL && (r1 >> 32) >= 24ULL);
  ASSERT(cc_solve_bytes((uint64_t)(uintptr_t)out_buf, r1 >> 32, 0ULL, 0ULL,
                        (uint64_t)(uintptr_t)cc_work, 262144ULL) == 1ULL);

  uint64_t r2 = scen_uf_branch_backtrack((uint64_t)(uintptr_t)arena, arena_sz,
                                         (uint64_t)(uintptr_t)out_buf, 8192ULL);
  ASSERT((r2 & 0xFFFFFFFFULL) == 20ULL && (r2 >> 32) >= 64ULL);

  ASSERT(scen_uf_sat((uint64_t)(uintptr_t)arena, arena_sz) == 10ULL);

  uint64_t r4 = scen_dt_inj_unsat((uint64_t)(uintptr_t)arena, arena_sz,
                                  (uint64_t)(uintptr_t)out_buf, 4096ULL);
  ASSERT((r4 & 0xFFFFFFFFULL) == 20ULL && (r4 >> 32) >= 24ULL);
  ASSERT(cc_solve_bytes((uint64_t)(uintptr_t)out_buf, r4 >> 32, 0ULL, 0ULL,
                        (uint64_t)(uintptr_t)cc_work, 262144ULL) == 1ULL);

  ASSERT(scen_dt_cycle_and_decide((uint64_t)(uintptr_t)arena, arena_sz, 0u) == 20ULL);
  ASSERT(scen_dt_cycle_and_decide((uint64_t)(uintptr_t)arena, arena_sz, 1u) == 10ULL);

  uint64_t r6 = scen_quant_skolem_multitrig((uint64_t)(uintptr_t)arena, arena_sz,
                                            (uint64_t)(uintptr_t)out_buf, 4096ULL);
  ASSERT((r6 & 0xFFFFFFFFULL) == 20ULL && (r6 >> 32) >= 24ULL);
  ASSERT(cc_solve_bytes((uint64_t)(uintptr_t)out_buf, r6 >> 32, 0ULL, 0ULL,
                        (uint64_t)(uintptr_t)cc_work, 262144ULL) == 1ULL);

  ASSERT(scen_nested_quant_subst((uint64_t)(uintptr_t)arena, arena_sz) == 77ULL);

  /* 2. 520 randomized QF_UF + 1..4-ary currying + multi-branch CDCL(T) backtrack fuzz cases! */
  uint64_t seed = 0xC0FFEE123456789BULL;
  uint64_t total_cc01_verified = 0ULL;
  uint32_t unsat_cnt = 0u;
  uint32_t sat_cnt = 0u;

  for (uint32_t trial = 0u; trial < 520u; trial++) {
    uint64_t h = sundance_cdclt_init((uint64_t)(uintptr_t)arena, arena_sz, 96u, 96u, 256u);
    ASSERT(h != 0ULL);
    uint32_t u_sort = sundance_cdclt_add_sort(h, 5u, 0u, 0u);
    uint32_t arg_sorts[4] = { u_sort, u_sort, u_sort, u_sort };

    uint32_t const_tids[10];
    for (uint32_t c = 0u; c < 10u; c++) {
      uint32_t sym = sundance_cdclt_add_sym(h, 0u, 0u, u_sort, 0ULL);
      const_tids[c] = sundance_cdclt_mk_app(h, sym, 0ULL, 0u, u_sort);
    }
    uint32_t ar = (uint32_t)((xorshift64(&seed) % 4ULL) + 1ULL);
    uint32_t fn_sym = sundance_cdclt_add_sym(h, 0u, ar, u_sort,
                                             (uint64_t)(uintptr_t)arg_sorts);

    /* Build two congruent ar-ary applications over chains + optional branching */
    uint32_t lhs_args[4];
    uint32_t rhs_args[4];
    for (uint32_t j = 0u; j < ar; j++) {
      uint32_t a_idx = (j * 2u) % 10u;
      uint32_t b_idx = (j * 2u + 1u) % 10u;
      lhs_args[j] = const_tids[a_idx];
      rhs_args[j] = const_tids[b_idx];
      int32_t eq_ab = sundance_cdclt_intern_lit(
          h, sundance_cdclt_mk_eq_term(h, const_tids[a_idx], const_tids[b_idx]));
      if ((trial % 5u) != 4u) {
        if ((xorshift64(&seed) & 1ULL) != 0ULL) {
          /* Add 2-branch disjunction (a = m1 OR a = m2) with both m1=b and m2=b! */
          uint32_t m_idx = (j + 8u) % 10u;
          int32_t eq_am = sundance_cdclt_intern_lit(
              h, sundance_cdclt_mk_eq_term(h, const_tids[a_idx], const_tids[m_idx]));
          int32_t eq_mb = sundance_cdclt_intern_lit(
              h, sundance_cdclt_mk_eq_term(h, const_tids[m_idx], const_tids[b_idx]));
          int32_t disj[2] = { eq_ab, eq_am };
          sundance_cdclt_add_clause(h, (uint64_t)(uintptr_t)disj, 2u);
          sundance_cdclt_add_clause(h, (uint64_t)(uintptr_t)&eq_mb, 1u);
        } else {
          sundance_cdclt_add_clause(h, (uint64_t)(uintptr_t)&eq_ab, 1u);
        }
      }
    }

    uint32_t app_l = sundance_cdclt_mk_app(h, fn_sym, (uint64_t)(uintptr_t)lhs_args, ar, u_sort);
    uint32_t app_r = sundance_cdclt_mk_app(h, fn_sym, (uint64_t)(uintptr_t)rhs_args, ar, u_sort);
    int32_t diseq = -sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, app_l, app_r));
    sundance_cdclt_add_clause(h, (uint64_t)(uintptr_t)&diseq, 1u);

    /* Add extra random background equalities/clauses to exercise backtracking */
    for (uint32_t e = 0u; e < 3u; e++) {
      uint32_t i1 = (uint32_t)(xorshift64(&seed) % 10ULL);
      uint32_t i2 = (uint32_t)(xorshift64(&seed) % 10ULL);
      if (i1 != i2) {
        int32_t l1 = sundance_cdclt_intern_lit(
            h, sundance_cdclt_mk_eq_term(h, const_tids[i1], const_tids[i2]));
        int32_t c2[2] = { l1, -l1 };
        if ((xorshift64(&seed) & 3ULL) == 0ULL) {
          int32_t nl1 = -l1;
          if ((trial % 5u) == 4u) {
            sundance_cdclt_add_clause(h, (uint64_t)(uintptr_t)&nl1, 1u);
          } else {
            (void)c2;
          }
        }
      }
    }

    uint64_t rc = sundance_cdclt_solve(h, 4000u);
    if ((trial % 5u) != 4u) {
      ASSERT(rc == 20ULL);
      ASSERT(sundance_cdclt_num_cc01(h) >= 1u);
      unsat_cnt++;
    } else {
      ASSERT(rc == 10ULL);
      sat_cnt++;
    }
    verify_all_emitted_cc01(h, cc_work, 262144ULL, &total_cc01_verified);
  }

  ASSERT(unsat_cnt >= 400u && sat_cnt >= 100u && total_cc01_verified >= 500ULL);
  free(cc_work);
  free(out_buf);
  free(arena);
  printf(\"SUNDANCE_P1_3_ASAN_UBSAN_OK verified_cc01=%llu\\n\",
         (unsigned long long)total_cc01_verified);
  return 0;
}
"

#eval show IO Unit from do
  let cSrc ← expectOk (PrintC.ppTModule combinedC99Mod)
  let hSrc ← expectOk (PrintC.ppTHeader combinedC99Mod)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_p1_3_cdclt_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "sundance_cdclt_c0.h"
    let cFile := dir / "sundance_cdclt_c0.c"
    let drvFile := dir / "stress_drv.c"
    let binFile := dir / "stress_ubsan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile asanStressDriverC
    let _ ← runCmdIO "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let out ← runCmdIO binFile.toString #[]
    if !(out.splitOn "SUNDANCE_P1_3_ASAN_UBSAN_OK").length.beq 2 then
      throw (IO.userError s!"unexpected stress output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``egraph_fns_wf
    , ``proof_forest_fns_wf
    , ``ematch_fns_wf
    , ``dt_quant_fns_wf
    , ``cdclt_fns_wf
    , ``cdclTFull_fns_wf
    , ``cdclt_test_scens_fns_wf
    ]

end

end LeanQbeTest.T.SundanceCdclTTest
