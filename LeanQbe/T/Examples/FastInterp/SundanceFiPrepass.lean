/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.CheckCert
public import LeanQbe.T.Examples.Sundance.Src.Driver
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.IrPrepass
public import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Plan-Driven FastInterp IR Pre-Passes for Sundance Checker & Solver (`SundanceFiPrepass`)

Zero-reproof (`Verified6.ofPrepassEq`, `Verified6.ofPrepassPar`, `Verified6.ofPrepassNoInlEq`,
`<= std3`) static inlining plans and IR optimization bundles for both Sundance pipelines:

1. **Verified Proof Checker (`sundanceCheckModule`, `145` fns)**:
   - `sundanceCheckFiPlan`: `78`-entry curated `InlPlan` collapsing `sc_rd32`/`sc_rd64`/`sc_align8`/
     section-offset/not-unwrapping helpers into Pass-1/Pass-2 checker callers while keeping
     shared sub-checker `op 130` stdkernels intact (`std`: `27 → 42`, `limbs = 1`, superops:
     `683 → 1944`, `op 70` calls: `1190 → 264`).
   - Exports `sundanceCheckFiOpt_verified6*`, `sundanceCheckNoInl_verified6`, and `runFastInterp*` /
     `runFastInterpPacked*` `SundanceUnsat` soundness theorems.
2. **Unified Solver (`sundanceSolverMod`, `1206` fns)**:
   - `sundanceSolverFiPlan`: `179`-entry curated `InlPlan` across `BigRat`/`BigInt`/`Quad`/
     checker/arena/Kissat/Bitblast/EGraph/CDCL(T)/LIRA hot leaf helpers while keeping `MemKernel`,
     `SortShiftKernel`, `ScanKernel`, `IndirectScanKernel`, `Float64`, `LimbAdd`, and `AddMul`
     kernels intact (`std`: `414 → 464`, `limbs = 4`, `P2`: `218985 → 170020`, superops:
     `19806 → 20548`).
   - `sundanceSolverPrepassFn` skips only `.condThread` on the two large SMT-LIB2 parser branch
     cascades (`sundance__build_bv_op`, `sundance__parse_command`), preventing exponential
     control-flow blowup while running full `fiPrepassFn` on all remaining `1204` functions and
     proving `Wf` / `externs = []` / `exits = []` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Proofs
open LeanQbe.T.Examples.Sundance.Src.Driver

/-! ## 1. Verified Sundance Checker Plan & Zero-Reproof Soundness (`sundanceCheckModule`) -/

/-- Curated `78`-entry acyclic `InlPlan` for `sundanceCheckModule` (`145` fns) preserving all
shared sub-checker `op 130` stdkernels while eliminating leaf wire-decode call overhead. -/
@[expose] public def sundanceCheckFiPlan : InlPlan :=
  [ ("sc_rd64", ["sc_rd32"])
  , ("sc_prob_section_off", ["sc_rd32", "sc_align8"])
  , ("sc_cert_section_off", ["sc_rd32", "sc_align8"])
  , ("sc_find_step_off", ["sc_rd32"])
  , ("sc_validate_sorts", ["sc_rd32"])
  , ("sc_validate_syms", ["sc_rd32"])
  , ("sc_validate_ids_lt", ["sc_rd32"])
  , ("sc_validate_prob_nodes", ["sc_rd32", "sc_validate_ids_lt"])
  , ("sc_validate_dt", ["sc_rd32"])
  , ("sc_dt_has_dtid", ["sc_rd32"])
  , ("sc_dt_sym_count", ["sc_rd32"])
  , ("sc_dt_validate_ctor", ["sc_rd32", "sc_prob_section_off"])
  , ("sc_dt_sort_inhab", ["sc_rd32"])
  , ("sc_dt_ctor_inhab", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_validate_dt_decls", ["sc_rd32", "sc_prob_section_off"])
  , ("sc_validate_prob_ext_closed", ["sc_rd32", "sc_prob_section_off", "sc_validate_ids_lt"])
  , ("sc_validate_cert_nodes", ["sc_rd32", "sc_cert_section_off", "sc_validate_ids_lt"])
  , ("sc_validate_steps", ["sc_rd32", "sc_validate_ids_lt"])
  , ("sc_check_lit_typed", ["sc_rd32", "sc_prob_section_off", "sc_rd64"])
  , ("sc_read_nat_lit", ["sc_rd32", "sc_rd64"])
  , ("sc_check_pool_kinds_eq", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_check_pool_sorts_eq", ["sc_rd32"])
  , ("sc_check_pool_bv_concat", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_check_binder_pool", ["sc_rd32"])
  , ("sc_check_dt_tester_sym", ["sc_rd32", "sc_validate_ids_lt"])
  , ("sc_check_inline1_typed", ["sc_rd32"])
  , ("sc_check_inline2_typed", ["sc_rd32", "sc_prob_section_off"])
  , ("sc_check_pooled_typed", ["sc_rd32", "sc_prob_section_off"])
  , ("sc_check_node_typed_one", ["sc_rd32"])
  , ("sc_check_prob_typed", ["sc_rd32", "sc_prob_section_off"])
  , ("sc_validate_prob", ["sc_rd32", "sc_prob_section_off", "sc_validate_ids_lt"])
  , ("sc_validate_cert", ["sc_rd32", "sc_cert_section_off"])
  , ("sc_match_not", ["sc_rd32"])
  , ("sc_unwrap_not", ["sc_rd32"])
  , ("sc_child_in_op", ["sc_rd32"])
  , ("sc_check_tseitin_2lit", ["sc_unwrap_not", "sc_rd32", "sc_match_not"])
  , ("sc_check_tseitin_3lit", ["sc_rd32", "sc_match_not", "sc_unwrap_not", "sc_prob_section_off"])
  , ("sc_check_tseitin_nary", ["sc_rd32", "sc_match_not", "sc_unwrap_not"])
  , ("sc_check_tseitin",
      [ "sc_cert_section_off", "sc_rd32", "sc_find_step_off"
      , "sc_prob_section_off", "sc_is_fact_proven" ])
  , ("sc_dt_find_ctor", ["sc_rd32"])
  , ("sc_dt_find_pair", ["sc_rd32"])
  , ("sc_dt_term_ctor", ["sc_rd32", "sc_prob_section_off"])
  , ("sc_check_dt_split", ["sc_rd32"])
  , ("sc_check_dt_core", ["sc_rd32", "sc_prob_section_off", "sc_unwrap_not"])
  , ("sc_check_dt_cycle", ["sc_prob_section_off", "sc_unwrap_not", "sc_rd32"])
  , ("sc_check_subst_iter", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_check_dt_quant",
      [ "sc_cert_section_off", "sc_rd32", "sc_find_step_off"
      , "sc_prob_section_off", "sc_unwrap_not" ])
  , ("sc_eq_matches", ["sc_rd32"])
  , ("sc_lit_justifies_eq", ["sc_eq_matches", "sc_unwrap_not"])
  , ("sc_justify_eq", ["sc_prob_section_off", "sc_rd32", "sc_lit_justifies_eq"])
  , ("sc_check_sub_cc",
      ["sc_cert_section_off", "sc_rd32", "sc_find_step_off", "sc_prob_section_off"])
  , ("sc_lin_read_const", ["sc_rd32", "sc_rd64"])
  , ("sc_lin_accum_expr", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_match_lfk_atom", ["sc_prob_section_off", "sc_unwrap_not", "sc_rd32", "sc_rd64"])
  , ("sc_justify_lfk_hyp", ["sc_rd64", "sc_prob_section_off", "sc_rd32"])
  , ("sc_validate_vmap", ["sc_rd32", "sc_prob_section_off"])
  , ("sc_check_ord_edges", ["sc_rd64"])
  , ("sc_check_sub_lfk",
      ["sc_cert_section_off", "sc_rd32", "sc_find_step_off", "sc_rd64", "sc_align8"])
  , ("sc_match_bb_path_bound", ["sc_rd64", "sc_rd32"])
  , ("sc_check_bb_leaf", ["sc_cert_section_off", "sc_rd32", "sc_rd64", "sc_align8"])
  , ("sc_check_sub_lia_bb",
      ["sc_cert_section_off", "sc_rd32", "sc_find_step_off", "sc_prob_section_off", "sc_rd64"])
  , ("sc_bv_read_monom", ["sc_prob_section_off", "sc_rd32", "sc_rd64"])
  , ("sc_bv_accum_expr", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_bv_neg_poly_acc", ["sc_rd64"])
  , ("sc_bv_lit_matches_hyp", ["sc_prob_section_off", "sc_rd32", "sc_unwrap_not"])
  , ("sc_bv_justify_hyp", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_bv_check_sop", ["sc_prob_section_off", "sc_rd64", "sc_rd32"])
  , ("sc_bv_match_goal_lit", ["sc_prob_section_off", "sc_rd32", "sc_rd64", "sc_unwrap_not"])
  , ("sc_bv_justify_goal", ["sc_prob_section_off", "sc_rd32"])
  , ("sc_check_sub_bvp",
      [ "sc_cert_section_off", "sc_rd32", "sc_find_step_off"
      , "sc_rd64", "sc_align8", "sc_prob_section_off" ])
  , ("sc_lrat_skip_ws_comments", ["sc_lrat_is_ws"])
  , ("sc_lrat_parse_nat", ["sc_lrat_is_ws"])
  , ("sc_lrat_lit_in_clause", ["sc_unwrap_not", "sc_rd32"])
  , ("sc_lrat_formula_entails_cl", ["sc_rd32"])
  , ("sc_check_sub_lrat",
      ["sc_cert_section_off", "sc_rd32", "sc_find_step_off", "sc_prob_section_off"])
  , ("sundance_check_bytes",
      ["sc_rd32", "sc_align8", "sc_prob_section_off", "sc_cert_section_off"]) ]

/-- Parameterized plan-driven IR pre-pass over `sundanceCheckModule`. -/
@[expose] public def sundanceCheckFiOptModOf (plan : InlPlan) : Module :=
  fiPrepass plan sundanceCheckModule

/-- Canonical optimized `145`-function `sundanceCheckModule` under `sundanceCheckFiPlan`. -/
@[expose] public def sundanceCheckFiOptMod : Module :=
  sundanceCheckFiOptModOf sundanceCheckFiPlan

/-- Zero-reproof `Verified6` builder for `sundanceCheckModule` under any `plan`. -/
@[expose] public def sundanceCheckFiOpt_verified6_of_plan (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (sundanceCheckFiOptModOf plan) = .ok prog) : Verified6 :=
  Verified6.ofPrepassEq plan rfl sundanceCheckModule_ok sundanceCheckModule_externs
    sundance_check_bytes_mem sundance_spec6At hc

/-- Zero-reproof `Verified6` builder for any `M' = sundanceCheckFiOptMod`. -/
@[expose] public def sundanceCheckFiOpt_verified6_of {M' : Module}
    (hEq : M' = sundanceCheckFiOptMod) {prog : Prog}
    (hc : FastInterp.compile M' = .ok prog) : Verified6 :=
  Verified6.ofPrepassEq sundanceCheckFiPlan hEq sundanceCheckModule_ok sundanceCheckModule_externs
    sundance_check_bytes_mem sundance_spec6At hc

/-- Zero-reproof `Verified6` builder for canonical `sundanceCheckFiOptMod`. -/
@[expose] public def sundanceCheckFiOpt_verified6 {prog : Prog}
    (hc : FastInterp.compile sundanceCheckFiOptMod = .ok prog) : Verified6 :=
  sundanceCheckFiOpt_verified6_of rfl hc

/-- Parallel-compiled zero-reproof `Verified6` builder for `sundanceCheckFiPlan`. -/
@[expose] public def sundanceCheckFiOpt_verified6_par {prog : Prog}
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    (hc : FastInterp.compilePar
      (fiPrepassPar sundanceCheckFiPlan sundanceCheckModule workers threshold)
      workers threshold = .ok prog) : Verified6 :=
  Verified6.ofPrepassPar sundanceCheckFiPlan sundanceCheckModule_ok sundanceCheckModule_externs
    sundance_check_bytes_mem sundance_spec6At workers threshold hc

/-- Zero-reproof no-inlining (`fiPrepassNoInl`) `Verified6` builder for `sundanceCheckModule`. -/
@[expose] public def sundanceCheckNoInl_verified6 {prog : Prog}
    (hc : FastInterp.compile (fiPrepassNoInl sundanceCheckModule) = .ok prog) : Verified6 :=
  Verified6.ofPrepassNoInlEq rfl sundanceCheckModule_ok sundanceCheckModule_externs
    sundance_check_bytes_mem sundance_spec6At hc

private theorem sc_u64_post_of_bv64 {P : Prop} {u : UInt64}
    (h01 : u.toBitVec = 0#64 ∨ u.toBitVec = 1#64) (h1 : u.toBitVec = 1#64 → P) :
    (u = 0 ∨ u = 1) ∧ (u = 1 → P) := by
  refine ⟨?_, fun hu => h1 (by subst hu; rfl)⟩
  rcases h01 with h | h
  · exact Or.inl (congrArg UInt64.ofBitVec h)
  · exact Or.inr (congrArg UInt64.ofBitVec h)

/-- Soundness of `runFastInterpRc` for `sundanceCheckFiOptModOf plan`. -/
public theorem sundanceCheckOpt_runFastInterpRc_sound_of_plan (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (sundanceCheckFiOptModOf plan) = .ok prog)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size) :
    let rc := runFastInterpRc (sundanceCheckFiOpt_verified6_of_plan plan hc)
      probBA certBA workLen hPre hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
      SundanceUnsat p) := by
  intro rc
  obtain ⟨_, _, _, _, h01, h1⟩ :=
    runFastInterpRc_post (sundanceCheckFiOpt_verified6_of_plan plan hc)
      probBA certBA workLen hPre hFit
  exact sc_u64_post_of_bv64 h01 h1

/-- CPS soundness of `runFastInterpWith` for `sundanceCheckFiOptModOf plan`. -/
public theorem sundanceCheckOpt_runFastInterpWith_sound_of_plan {α : Type} (plan : InlPlan)
    {prog : Prog} (hc : FastInterp.compile (sundanceCheckFiOptModOf plan) = .ok prog)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpWith (sundanceCheckFiOpt_verified6_of_plan plan hc)
        probBA certBA workLen hPre hFit k = k rc mem' ∧
      mem'.size = probBA.size + certBA.size + workLen ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
        SundanceUnsat p) := by
  obtain ⟨rc, mem', m', heq, hsz, href, h01, h1⟩ :=
    runFastInterpWith_sound (sundanceCheckFiOpt_verified6_of_plan plan hc)
      probBA certBA workLen hPre hFit k
  exact ⟨rc, mem', m', heq, hsz, href, sc_u64_post_of_bv64 h01 h1⟩

/-- `Pack64` soundness of `runFastInterpPackedRc` for `sundanceCheckFiOptModOf plan`. -/
public theorem sundanceCheckOpt_runFastInterpPackedRc_sound_of_plan (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (sundanceCheckFiOptModOf plan) = .ok prog)
    (pp : PackedProg := (sundanceCheckFiOpt_verified6_of_plan plan hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size) :
    let rc := runFastInterpPackedRc (sundanceCheckFiOpt_verified6_of_plan plan hc)
      pp probBA certBA workLen hPre hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
      SundanceUnsat p) := by
  intro rc
  obtain ⟨_, _, _, _, h01, h1⟩ :=
    runFastInterpPackedRc_post (sundanceCheckFiOpt_verified6_of_plan plan hc)
      pp probBA certBA workLen hPre hFit
  exact sc_u64_post_of_bv64 h01 h1

/-- `Pack64` CPS soundness of `runFastInterpPackedWith` for `sundanceCheckFiOptModOf plan`. -/
public theorem sundanceCheckOpt_runFastInterpPackedWith_sound_of_plan {α : Type} (plan : InlPlan)
    {prog : Prog} (hc : FastInterp.compile (sundanceCheckFiOptModOf plan) = .ok prog)
    (pp : PackedProg := (sundanceCheckFiOpt_verified6_of_plan plan hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith (sundanceCheckFiOpt_verified6_of_plan plan hc)
        pp probBA certBA workLen hPre hFit k = k rc mem' ∧
      mem'.size = probBA.size + certBA.size + workLen ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
        SundanceUnsat p) := by
  obtain ⟨rc, mem', m', heq, hsz, href, h01, h1⟩ :=
    runFastInterpPackedWith_sound (sundanceCheckFiOpt_verified6_of_plan plan hc)
      pp probBA certBA workLen hPre hFit k
  exact ⟨rc, mem', m', heq, hsz, href, sc_u64_post_of_bv64 h01 h1⟩

/-- Concrete `runFastInterpRc` soundness for `sundanceCheckFiOptMod`. -/
public theorem sundanceCheckOpt_runFastInterpRc_sound {prog : Prog}
    (hc : FastInterp.compile sundanceCheckFiOptMod = .ok prog)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size) :
    let rc := runFastInterpRc (sundanceCheckFiOpt_verified6 hc) probBA certBA workLen hPre hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
      SundanceUnsat p) :=
  sundanceCheckOpt_runFastInterpRc_sound_of_plan sundanceCheckFiPlan hc
    probBA certBA workLen hPre hFit

/-- Concrete `runFastInterpWith` soundness for `sundanceCheckFiOptMod`. -/
public theorem sundanceCheckOpt_runFastInterpWith_sound {α : Type} {prog : Prog}
    (hc : FastInterp.compile sundanceCheckFiOptMod = .ok prog)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpWith (sundanceCheckFiOpt_verified6 hc)
        probBA certBA workLen hPre hFit k = k rc mem' ∧
      mem'.size = probBA.size + certBA.size + workLen ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
        SundanceUnsat p) :=
  sundanceCheckOpt_runFastInterpWith_sound_of_plan sundanceCheckFiPlan hc
    probBA certBA workLen hPre hFit k

/-- Concrete `Pack64` `runFastInterpPackedRc` soundness for `sundanceCheckFiOptMod`. -/
public theorem sundanceCheckOpt_runFastInterpPackedRc_sound {prog : Prog}
    (hc : FastInterp.compile sundanceCheckFiOptMod = .ok prog)
    (pp : PackedProg := (sundanceCheckFiOpt_verified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size) :
    let rc := runFastInterpPackedRc (sundanceCheckFiOpt_verified6 hc)
      pp probBA certBA workLen hPre hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
      SundanceUnsat p) :=
  sundanceCheckOpt_runFastInterpPackedRc_sound_of_plan sundanceCheckFiPlan hc
    pp probBA certBA workLen hPre hFit

/-- Concrete `Pack64` `runFastInterpPackedWith` soundness for `sundanceCheckFiOptMod`. -/
public theorem sundanceCheckOpt_runFastInterpPackedWith_sound {α : Type} {prog : Prog}
    (hc : FastInterp.compile sundanceCheckFiOptMod = .ok prog)
    (pp : PackedProg := (sundanceCheckFiOpt_verified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith (sundanceCheckFiOpt_verified6 hc)
        pp probBA certBA workLen hPre hFit k = k rc mem' ∧
      mem'.size = probBA.size + certBA.size + workLen ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p : SundanceProb, decodeProbBytes? probBA.data.toList = some p ∧
        SundanceUnsat p) :=
  sundanceCheckOpt_runFastInterpPackedWith_sound_of_plan sundanceCheckFiPlan hc
    pp probBA certBA workLen hPre hFit k

/-! ## 2. Unified Sundance Solver Plan & `Wf` Bundle (`sundanceSolverMod`, `1206` fns) -/

/-- Curated `179`-entry acyclic `InlPlan` for `sundanceSolverMod` (`1206` fns) targeting small
loop-free hot helpers across `BigInt`/`BigRat`/`Quad`/Checker/Arena/Kissat/Bitblast/CDCL(T)/LIRA
while preserving all `op 130` stdkernels and `limbs = 4`. -/
@[expose] public def sundanceSolverFiPlan : InlPlan :=
  [ ("bi_gcd", ["bi_is_neg"])
  , ("br_normalize", ["bi_is_neg"])
  , ("br_add", ["bi_add"])
  , ("br_sub", ["bi_sub"])
  , ("qd_cmp", ["br_cmp"])
  , ("qd_floor", ["bi_is_neg", "bi_sub", "br_floor"])
  , ("sc_rd64", ["sc_rd32"])
  , ("sc_prob_section_off", ["sc_rd32", "sc_align8"])
  , ("sc_cert_section_off", ["sc_rd32", "sc_align8"])
  , ("sc_find_step_off", ["sc_rd32"])
  , ("sc_validate_sorts", ["sc_rd32"])
  , ("sc_validate_syms", ["sc_rd32"])
  , ("sc_validate_ids_lt", ["sc_rd32"])
  , ("sc_validate_prob_nodes", ["sc_rd32"])
  , ("sc_validate_dt", ["sc_rd32"])
  , ("sc_dt_has_dtid", ["sc_rd32"])
  , ("sc_dt_sym_count", ["sc_rd32"])
  , ("sc_dt_validate_ctor", ["sc_rd32"])
  , ("sc_dt_sort_inhab", ["sc_rd32"])
  , ("sc_dt_ctor_inhab", ["sc_rd32"])
  , ("sc_validate_dt_decls", ["sc_rd32"])
  , ("sc_validate_prob_ext_closed", ["sc_rd32"])
  , ("sc_validate_cert_nodes", ["sc_rd32"])
  , ("sc_validate_steps", ["sc_rd32"])
  , ("sc_check_lit_typed", ["sc_rd32", "sc_rd64"])
  , ("sc_read_nat_lit", ["sc_rd32", "sc_rd64"])
  , ("sc_check_pool_kinds_eq", ["sc_rd32"])
  , ("sc_check_pool_sorts_eq", ["sc_rd32"])
  , ("sc_check_pool_bv_concat", ["sc_rd32"])
  , ("sc_check_binder_pool", ["sc_rd32"])
  , ("sc_check_dt_tester_sym", ["sc_rd32"])
  , ("sc_check_inline1_typed", ["sc_rd32"])
  , ("sc_check_inline2_typed", ["sc_rd32"])
  , ("sc_check_pooled_typed", ["sc_rd32"])
  , ("sc_check_node_typed_one", ["sc_rd32"])
  , ("sc_check_prob_typed", ["sc_rd32"])
  , ("sc_validate_prob", ["sc_rd32"])
  , ("sc_validate_cert", ["sc_rd32"])
  , ("sc_match_not", ["sc_rd32"])
  , ("sc_unwrap_not", ["sc_rd32"])
  , ("sc_child_in_op", ["sc_rd32"])
  , ("sc_check_tseitin_2lit", ["sc_unwrap_not", "sc_rd32", "sc_match_not"])
  , ("sc_check_tseitin_3lit", ["sc_rd32", "sc_match_not", "sc_unwrap_not"])
  , ("sc_check_tseitin_nary", ["sc_rd32", "sc_match_not", "sc_unwrap_not"])
  , ("sc_check_tseitin", ["sc_rd32"])
  , ("sc_dt_find_ctor", ["sc_rd32"])
  , ("sc_dt_find_pair", ["sc_rd32"])
  , ("sc_dt_term_ctor", ["sc_rd32"])
  , ("sc_check_dt_split", ["sc_rd32"])
  , ("sc_check_dt_core", ["sc_rd32", "sc_unwrap_not"])
  , ("sc_check_dt_cycle", ["sc_unwrap_not", "sc_rd32"])
  , ("sc_check_subst_iter", ["sc_rd32"])
  , ("sc_check_dt_quant", ["sc_rd32", "sc_unwrap_not"])
  , ("sc_eq_matches", ["sc_rd32"])
  , ("sc_lit_justifies_eq", ["sc_unwrap_not"])
  , ("sc_justify_eq", ["sc_rd32", "sc_lit_justifies_eq"])
  , ("sc_check_sub_cc", ["sc_rd32"])
  , ("sc_lin_read_const", ["sc_rd32", "sc_rd64"])
  , ("sc_lin_accum_expr", ["sc_rd32"])
  , ("sc_match_lfk_atom", ["sc_unwrap_not", "sc_rd32", "sc_rd64"])
  , ("sc_justify_lfk_hyp", ["sc_rd64", "sc_rd32"])
  , ("sc_validate_vmap", ["sc_rd32"])
  , ("sc_check_ord_edges", ["sc_rd64"])
  , ("sc_check_sub_lfk", ["sc_rd32", "sc_rd64", "sc_align8"])
  , ("sc_match_bb_path_bound", ["sc_rd64", "sc_rd32"])
  , ("sc_check_bb_leaf", ["sc_rd32", "sc_rd64", "sc_align8"])
  , ("sc_check_sub_lia_bb", ["sc_rd32", "sc_rd64"])
  , ("sc_bv_read_monom", ["sc_rd32", "sc_rd64"])
  , ("sc_bv_accum_expr", ["sc_rd32"])
  , ("sc_bv_neg_poly_acc", ["sc_rd64"])
  , ("sc_bv_lit_matches_hyp", ["sc_rd32", "sc_unwrap_not"])
  , ("sc_bv_justify_hyp", ["sc_rd32"])
  , ("sc_bv_check_sop", ["sc_rd64", "sc_rd32"])
  , ("sc_bv_match_goal_lit", ["sc_rd32", "sc_rd64", "sc_unwrap_not"])
  , ("sc_bv_justify_goal", ["sc_rd32"])
  , ("sc_check_sub_bvp", ["sc_rd32", "sc_rd64", "sc_align8"])
  , ("sc_lrat_skip_ws_comments", ["sc_lrat_is_ws"])
  , ("sc_lrat_parse_nat", ["sc_lrat_is_ws"])
  , ("sc_lrat_lit_in_clause", ["sc_unwrap_not", "sc_rd32"])
  , ("sc_lrat_formula_entails_cl", ["sc_rd32"])
  , ("sc_check_sub_lrat", ["sc_rd32"])
  , ("sundance_check_bytes", ["sc_rd32", "sc_align8"])
  , ("sundance__arena_init", ["sundance__arena_mk_const0"])
  , ("sundance__arena_mk_node",
      ["sundance__arena_mk_const0", "sundance__arena_mk_unary", "sundance__arena_mk_binary"])
  , ("sundance__arena_mk_not", ["sundance__arena_mk_unary"])
  , ("sundance__arena_mk_eq", ["sundance__arena_mk_binary"])
  , ("sundance__arena_reset", ["sundance__arena_mk_const0"])
  , ("sundance__ensure_prims", ["sundance__arena_mk_const0"])
  , ("sundance__promote_real", ["sundance__arena_mk_unary"])
  , ("sundance__build_indexed", ["sundance__arena_mk_binary", "sundance__arena_mk_eq"])
  , ("sundance__chain_rel", ["sundance__arena_mk_binary"])
  , ("sundance__simplify_node",
      ["sundance__arena_mk_not", "sundance__arena_mk_binary", "sundance__arena_mk_eq"])
  , ("sundance__emit_cl_step", ["sundance__arena_mk_binary"])
  , ("kissat_mark_added_literal", ["kissat_ext_get64", "kissat_ext_set64"])
  , ("kissat_mode_state_init", ["kissat_ext_get64", "kissat_ext_set64"])
  , ("kissat_swap_averages", ["kissat_ext_set64", "kissat_ext_get64"])
  , ("kissat_bump_analyzed", ["kissat_delaying", "kissat_reduce_delay"])
  , ("kissat_classify", ["kissat_get_watermark4", "kissat_set_watermark4"])
  , ("kissat_reducible_sift", ["kissat_reducible_less"])
  , ("kissat_reduce", ["kissat_set_watermark"])
  , ("kissat_one_literal_on_conflict_level", ["kissat_determine_new_level"])
  , ("kissat_learn_clause", ["kissat_determine_new_level"])
  , ("kissat_analyze_reason_side_literals", ["kissat_delaying", "kissat_reduce_delay"])
  , ("kissat_next_random_decision_level",
      ["kissat_ext_get64", "kissat_lcg_next", "kissat_ext_set64"])
  , ("kissat_decide_core", ["kissat_assign"])
  , ("kissat_switch_search_mode",
      [ "kissat_ext_get64", "kissat_ext_set64"
      , "kissat_get_watermark4", "kissat_set_watermark4" ])
  , ("kissat_lucky_scan", ["kissat_assign"])
  , ("kissat_lucky", ["kissat_assign"])
  , ("kissat_vivify_clause", ["kissat_assign"])
  , ("kissat_vivify_tier", ["kissat_get_watermark"])
  , ("kissat_vivify", ["kissat_get_watermark", "kissat_reduce_delay", "kissat_delaying"])
  , ("kissat_binary_clauses_backbone", ["kissat_get_watermark4", "kissat_set_watermark4"])
  , ("kissat_substitute",
      ["kissat_get_watermark4", "kissat_set_watermark4", "kissat_get_watermark"])
  , ("kissat_eliminate", ["kissat_set_watermark"])
  , ("kissat_probe_delta_ticks", ["kissat_get_watermark"])
  , ("kissat_walk_effort", ["kissat_get_watermark"])
  , ("kissat_warmup", ["kissat_assign"])
  , ("kissat_search", ["kissat_set_watermark"])
  , ("bv_count_atoms", ["bv_read_u32"])
  , ("bv_validate_node", ["bv_read_u32"])
  , ("bv_validate", ["bv_read_u32"])
  , ("bv_mk_and", ["bv_hash_pair"])
  , ("bv_aig_beq", ["bv_aig_xor"])
  , ("bv_blast_not", ["bv_aig_not"])
  , ("bv_blast_bin_bitwise", ["bv_aig_or", "bv_aig_xor"])
  , ("bv_full_adder_carry", ["bv_aig_xor", "bv_aig_or"])
  , ("bv_blast_add", ["bv_aig_xor"])
  , ("bv_blast_eq", ["bv_aig_beq"])
  , ("bv_blast_ult", ["bv_aig_not"])
  , ("bv_blast_shift_var", ["bv_aig_ite", "bv_aig_or", "bv_lits_mark"])
  , ("bv_blast_mul", ["bv_lits_mark", "bv_aig_ite"])
  , ("bv_blast_clz", ["bv_aig_ite"])
  , ("bv_blast_ite_into", ["bv_aig_ite"])
  , ("bv_blast_ite_slice", ["bv_lits_mark"])
  , ("bv_blast_sub_with_borrow", ["bv_aig_not", "bv_aig_xor", "bv_aig_or"])
  , ("bv_blast_udiv_umod", ["bv_lits_mark", "bv_aig_not"])
  , ("bv_blast_add_into", ["bv_aig_xor", "bv_aig_or"])
  , ("bv_blast_cpop", ["bv_lits_mark"])
  , ("bv_eval_ops_core", ["bv_read_u32"])
  , ("bv_eval_ops_shift_mul", ["bv_read_u32"])
  , ("bv_eval_ops_div_cpop", ["bv_read_u32"])
  , ("bv_eval_node",
      ["bv_read_u32", "bv_aig_not", "bv_aig_xor", "bv_aig_beq", "bv_aig_or", "bv_aig_ite"])
  , ("bv_init_workspace", ["bv_read_u32"])
  , ("sundance__cdclt_cpcp_cl2", ["sundance__cdclt_cpcp_emit_cl"])
  , ("sundance__cdclt_cpcp_cl3", ["sundance__cdclt_cpcp_emit_cl"])
  , ("sundance__cdclt_cpcp_pos_lit",
      [ "sundance__cdclt_mk_not", "sundance__cdclt_mk_or2"
      , "sundance__cdclt_cpcp_cl2", "sundance__cdclt_mk_or3", "sundance__cdclt_cpcp_cl3" ])
  , ("sundance__cdclt_cpcp_lits_to_or", ["sundance__cdclt_mk_not"])
  , ("sundance__cdclt_cpcp_handle_dt_cycle",
      ["sundance__cdclt_mk_eq_ordered", "sundance__cdclt_mk_not"])
  , ("sundance__cdclt_cpcp_flush_dt",
      [ "sundance__cdclt_mk_eq_ordered", "sundance__cdclt_cpcp_cl2", "sundance__cdclt_mk_not"
      , "sundance__cdclt_mk_or2", "sundance__cdclt_cpcp_emit_cl", "sundance__dtq_clear_lemmas" ])
  , ("sundance__cdclt_cpcp_materialize_qi", ["sundance__cdclt_mk_not", "sundance__cdclt_mk_or2"])
  , ("sundance__cdclt_cpcp_check_ext",
      [ "sundance__cdclt_cpcp_emit_cl", "sundance__cdclt_mk_eq_ordered", "sundance__cdclt_mk_not"
      , "sundance__cdclt_mk_or3", "sundance__cdclt_cpcp_cl3" ])
  , ("sundance__cdclt_flush_dt_lemmas", ["sundance__dtq_clear_lemmas"])
  , ("sundance__cdclt_notify_assignment",
      ["sundance__pf_assert_equal", "sundance__pf_assert_disequal"])
  , ("sundance__lira__lra_update_nonbasic", ["qd_sub", "qd_mul_rat", "qd_add"])
  , ("sundance__lira__lra_pivot_and_update", ["qd_sub", "qd_mul_rat", "qd_add"])
  , ("sundance__lira__lra_assert_hyp", ["bi_is_neg"])
  , ("sundance__lira__lra_extract_row_conflict", ["bi_is_neg"])
  , ("sundance__lira__lra_materialize_model", ["br_from_i64_pair", "br_cmp", "bi_is_neg"])
  , ("sundance__lira__lra_simplex_check", ["qd_cmp", "bi_is_neg"])
  , ("sundance__lira__lira_find_fractional_var", ["qd_floor"])
  , ("sundance__lira__lira_bb_solve", ["bi_add"])
  , ("sundance__lira__lira_no_discover_model_equalities", ["br_cmp"])
  , ("sundance__lira__ws_rat_cmp", ["br_cmp"])
  , ("sundance__lira__ws_link_guarded_eq", ["sundance__lira__ws_add_cl2"])
  , ("sundance__lira__ws_mk_arith_eq_atom",
      ["sundance__lira__ws_add_cl2", "sundance__lira__ws_add_cl3"])
  , ("sundance__lira__ws_mk_equiv_pair", ["sundance__lira__ws_add_cl3"])
  , ("sundance__lira__ws_mk_conj_from_scr", ["sundance__lira__ws_add_cl2"])
  , ("sundance__lira__ws_mk_arith_neq",
      ["sundance__lira__ws_add_cl3", "sundance__lira__ws_add_cl2"])
  , ("sundance__lira__ws_mk_not_tid", ["sundance__arena_mk_not"])
  , ("sundance__lira__ws_mk_or2_tid", ["sundance__arena_mk_binary"])
  , ("sundance__lira__ws_cpcp_pos_lit",
      [ "sundance__arena_mk_binary", "sundance__lira__ws_mk_not_tid"
      , "sundance__lira__ws_mk_or2_tid", "sundance__lira__ws_cpcp_cl2"
      , "sundance__lira__ws_mk_or3_tid", "sundance__lira__ws_cpcp_cl3" ])
  , ("sundance__lira__ws_cpcp_trans_and_or",
      [ "sundance__lira__ws_mk_not_tid", "sundance__lira__ws_mk_or2_tid"
      , "sundance__lira__ws_cpcp_cl2" ])
  , ("sundance__lira__ws_cpcp_trans_bin_ite",
      [ "sundance__lira__ws_mk_not_tid", "sundance__lira__ws_mk_or3_tid"
      , "sundance__lira__ws_cpcp_cl3", "sundance__lira__ws_mk_or2_tid"
      , "sundance__lira__ws_cpcp_cl2" ])
  , ("sundance__lira__ws_cpcp_emit_assertions", ["sundance__lira__ws_add_cl1"])
  , ("sundance__lira__ws_cpcp_record_theory_conflict",
      [ "sundance__arena_mk_const0", "sundance__lira__ws_mk_not_tid"
      , "sundance__lira__ws_mk_or2_tid" ])
  , ("sundance__lira__ws_cpcp_check_neq_model", ["sundance__lira__ws_add_cl3"])
  , ("sundance__lira__ws_translate_problem", ["sundance__lira__ws_add_cl1"])
  , ("sundance__lira__ws_cpcp_finalize", ["sundance__arena_mk_const0"])
  , ("sundance__drv__drv_vals_equal", ["br_cmp"]) ]

/-- Pre-pass pipeline excluding `.condThread` for cold SMT-LIB2 parser branch cascades. -/
@[expose] public def sundanceSolverFiPasses : List FiPassKind :=
  fiPrepassPasses.filter (· != .condThread)

public def sundanceSolverAltFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  runFiPasses sundanceSolverFiPasses as tf

attribute [irreducible] sundanceSolverAltFlat

/-- Per-function optimizer for `sundanceSolverMod`: full `fiPrepassFn` on all `1204` solver and
checker functions, skipping only `.condThread` on the two parser-cascade functions
`sundance__build_bv_op` and `sundance__parse_command`. -/
@[expose] public def sundanceSolverPrepassFn (f : Fn) : Fn :=
  if f.name == "sundance__build_bv_op" || f.name == "sundance__parse_command" then
    (TFlatFn.mk f.name f.as f.rs (sundanceSolverAltFlat f.as (reifyFunc f.body))).toFn
  else
    fiPrepassFn f

/-- Parameterized plan-driven IR pre-pass over `sundanceSolverMod`. -/
@[expose] public def sundanceSolverFiOptModOf (plan : InlPlan) : Module :=
  Module.mapFns sundanceSolverPrepassFn (sundanceSolverMod.inlinePlan plan)

/-- Canonical optimized `1206`-function `sundanceSolverMod` module under `sundanceSolverFiPlan`. -/
@[expose] public def sundanceSolverFiOptMod : Module :=
  sundanceSolverFiOptModOf sundanceSolverFiPlan

/-- `sundanceSolverPrepassFn` unconditionally produces a well-formed function body (`<= std3`). -/
public theorem sundanceSolverPrepassFn_wf (f : Fn) : (sundanceSolverPrepassFn f).Wf := by
  unfold sundanceSolverPrepassFn
  split
  · exact Func.wf_of_denote (sundanceSolverAltFlat f.as (reifyFunc f.body)) rfl
  · exact fiPrepassFn_wf f

/-- Every function in `sundanceSolverFiOptModOf plan` is well-formed (`<= std3`). -/
public theorem sundanceSolverFiOptModOf_wf (plan : InlPlan) :
    ∀ f ∈ (sundanceSolverFiOptModOf plan).fns, f.Wf := by
  intro f hf
  dsimp only [sundanceSolverFiOptModOf, Module.mapFns] at hf
  rcases List.mem_map.mp hf with ⟨f₀, _, rfl⟩
  exact sundanceSolverPrepassFn_wf f₀

/-- Every function in `sundanceSolverFiOptMod` is well-formed (`<= std3`). -/
public theorem sundanceSolverFiOptMod_wf :
    ∀ f ∈ sundanceSolverFiOptMod.fns, f.Wf :=
  sundanceSolverFiOptModOf_wf sundanceSolverFiPlan

/-- `sundanceSolverFiOptModOf plan` declares zero externs (`<= std3`). -/
public theorem sundanceSolverFiOptModOf_externs (plan : InlPlan) :
    (sundanceSolverFiOptModOf plan).externs = [] := by
  dsimp only [sundanceSolverFiOptModOf]
  rw [Module.mapFns_externs]
  exact sundanceSolverMod_externs

/-- `sundanceSolverFiOptMod` declares zero externs (`<= std3`). -/
public theorem sundanceSolverFiOptMod_externs :
    sundanceSolverFiOptMod.externs = [] :=
  sundanceSolverFiOptModOf_externs sundanceSolverFiPlan

/-- `sundanceSolverFiOptModOf plan` has zero exit functions (`<= std3`). -/
public theorem sundanceSolverFiOptModOf_noExit (plan : InlPlan) :
    (sundanceSolverFiOptModOf plan).exits = [] := by
  dsimp only [sundanceSolverFiOptModOf]
  rw [Module.mapFns_exits]
  exact sundanceSolverMod_noExit

/-- `sundanceSolverFiOptMod` has zero exit functions (`<= std3`). -/
public theorem sundanceSolverFiOptMod_noExit :
    sundanceSolverFiOptMod.exits = [] :=
  sundanceSolverFiOptModOf_noExit sundanceSolverFiPlan

/-! ## 3. Compile-Time `#assert_std3` & Kernel Axiom Audits -/

#assert_std3 sundanceSolverPrepassFn_wf
#assert_std3 sundanceSolverFiOptModOf_wf
#assert_std3 sundanceSolverFiOptMod_wf
#assert_std3 sundanceSolverFiOptModOf_externs
#assert_std3 sundanceSolverFiOptMod_externs
#assert_std3 sundanceSolverFiOptModOf_noExit
#assert_std3 sundanceSolverFiOptMod_noExit

run_meta do
  let std3 : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← Lean.getEnv
  let decls : Array Lean.Name :=
    #[ ``sundanceCheckFiOpt_verified6_of_plan
     , ``sundanceCheckFiOpt_verified6_of
     , ``sundanceCheckFiOpt_verified6
     , ``sundanceCheckFiOpt_verified6_par
     , ``sundanceCheckNoInl_verified6
     , ``sundanceCheckOpt_runFastInterpRc_sound_of_plan
     , ``sundanceCheckOpt_runFastInterpWith_sound_of_plan
     , ``sundanceCheckOpt_runFastInterpPackedRc_sound_of_plan
     , ``sundanceCheckOpt_runFastInterpPackedWith_sound_of_plan
     , ``sundanceCheckOpt_runFastInterpRc_sound
     , ``sundanceCheckOpt_runFastInterpWith_sound
     , ``sundanceCheckOpt_runFastInterpPackedRc_sound
     , ``sundanceCheckOpt_runFastInterpPackedWith_sound
     , ``sundanceSolverPrepassFn_wf
     , ``sundanceSolverFiOptModOf_wf
     , ``sundanceSolverFiOptMod_wf
     , ``sundanceSolverFiOptModOf_externs
     , ``sundanceSolverFiOptMod_externs
     , ``sundanceSolverFiOptModOf_noExit
     , ``sundanceSolverFiOptMod_noExit ]
  for d in decls do
    let some ci := env.find? d | throwError "missing declaration {d}"
    if ci.isUnsafe then throwError "unsafe declaration {d}"
    let axs ← Lean.collectAxioms d
    for ax in axs do
      if !std3.contains ax then throwError "disallowed axiom {ax} in {d}"

end LeanQbe.T.Examples.FastInterp
