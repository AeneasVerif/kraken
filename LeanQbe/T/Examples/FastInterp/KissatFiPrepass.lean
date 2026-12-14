/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.IrPrepass
public import LeanQbe.T.FastInterp.IrPrepassLemmas
public import LeanQbe.T.Examples.FastInterp.SolverInstances
public import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
public import LeanQbe.T.Examples.Kissat.Proofs.Full

/-!
# Verified IR-Prepass Wiring for `455`-Fn Kissat FastInterp (`FastInterp.KissatFiPrepass`)

Wires LeanQBE's verified native IR pre-pass (`fiPrepass` / `fiPrepassNoInl`: `Module.inlinePlan`
+ flat `Fn.opt` + `tailDup` + cleanup) ahead of `FastInterp.compile` for `455`-function dual
SAT+UNSAT Kissat (`kissatFiMod`), with **zero** kernel unfolding of `kissatFiMod` or `fullPlan`,
**zero** solver re-proof, and **zero** TCB change (`<= std3`):

* `kissatFiOptDualModOf`: parametric `fiPrepass plan (kissatFiModOfDual P)`.
* `kissatFiOptDualMod`: concrete `fiPrepass kissatFiPlan kissatFiMod` (inlines Kissat internals
  via `kissatFiPlan` while preserving `kissat_solve_fi` as the base-0 entry).
* `mkKissatFiOptDualNoInlMod`: lazy builder for `fiPrepassNoInl kissatFiMod`.
* `kissatFiOptDual_verified6` / `kissatFiOptDual_runFastInterpRc_sound` /
  `kissatFiOptDual_runFastInterpWith_sound`: concrete end-to-end dual SAT+UNSAT soundness
  (`rc ∈ {0, 10, 20}`, `20 → CNF.Unsat`, `10 → CNF.Sat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan

/-! ## 1. Parametric Kissat Dual IR-Prepass Wiring -/

/-- Parametric IR-prepass module `fiPrepass plan (kissatFiModOfDual P)` for ANY `KissatDualPkg`
and ANY `InlPlan`. -/
@[expose] public def kissatFiOptDualModOf (P : KissatDualPkg) (plan : InlPlan) : Module :=
  fiPrepass plan (kissatFiModOfDual P)

/-- Parametric runtime-compiled `Verified6` bundle for `kissatFiOptDualModOf P plan`. -/
@[expose] public def kissatFiOptDual_pkg_verified6 (P : KissatDualPkg) (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiOptDualModOf P plan) = .ok prog) :
    Verified6 :=
  Verified6.ofPrepassEq plan rfl
    (kissatFiModOfDual_moduleOk P hEntry hEx hFresh)
    ((kissatFiModOf_externs P.toKissatUnsatPkg).trans hExt)
    (kissatFiModOf_entry_mem P.toKissatUnsatPkg)
    (kissatFiDual_spec6At P hEntry hEx hFresh)
    hc

/-- Parametric dual SAT+UNSAT soundness of `runFastInterpRc` on `kissatFiOptDualModOf P plan`:
`rc ∈ {0, 10, 20}`, `rc = 20 → CNF.Unsat`, and `rc = 10 → CNF.Sat`. -/
public theorem kissatFiOptDual_pkg_runFastInterpRc_sound (P : KissatDualPkg) (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiOptDualModOf P plan) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc
      (kissatFiOptDual_pkg_verified6 P plan hEntry hExt hEx hFresh hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpRc_post (kissatFiOptDual_pkg_verified6 P plan hEntry hExt hEx hFresh hc)
      bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (u64_eq_of_bv64 h0')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h20'))

/-! ## 2. FI-Tuned Kissat `InlPlan` (`kissatFiPlan`) & Concrete `455`-Fn Kissat -/

@[expose] public def dedupSyms : List Sym → List Sym → List Sym
  | seen, [] => seen.reverse
  | seen, x :: xs => if seen.contains x then dedupSyms seen xs else dedupSyms (x :: seen) xs

@[expose] public def extraTargetsFor (extra : InlPlan) (caller : Sym) : List Sym :=
  extra.foldl (fun acc (k, cs) => if k == caller then acc ++ cs else acc) []

/-- Merge `extra` per-caller inline targets onto `base`, deduplicating targets per caller and
preserving `base` order so `planFor` finds the merged callee list on the first match. -/
@[expose] public def mergeInlPlan (base extra : InlPlan) : InlPlan :=
  let baseSyms := base.map Prod.fst
  let mergedBase := base.map fun (caller, cs) =>
    (caller, dedupSyms [] (cs ++ extraTargetsFor extra caller))
  let newCallers := dedupSyms [] ((extra.map Prod.fst).filter fun k => !baseSyms.contains k)
  mergedBase ++ newCallers.map fun k => (k, dedupSyms [] (extraTargetsFor extra k))

/-- Remove `callee` from every caller's target list in `plan`, dropping empty caller entries. -/
@[expose] public def stripCalleeFromPlan (callee : Sym) (plan : InlPlan) : InlPlan :=
  plan.filterMap fun (caller, cs) =>
    let cs' := cs.filter (· != callee)
    if cs'.isEmpty then none else some (caller, cs')

/-- Additional FastInterp-tuned inlining edges atop `fullPlan` (leaving `FullInlPolicy` and
`Kissat/Src` untouched). Keeps `kitten_propagate` out-of-line so its `op 130`
`indirectScan.link32U8` and `u32U8` kernels fire, keeps `f64u_round_pack` un-inlined to preserve
the `Pack64Float64` canonical call closures for `f64u_add` and `f64u_mul`, lists
`kitten_assign` / `kitten_analyze_clause` on both `kitten_analyze` and `kitten_solve` for
single-pass callee-first `inlineFnsPlan`, and adds kernel-preserving search, Kitten, Vivify,
Forward, Congruence, and watch-push call edges (`op 130` unchanged at `172`). -/
@[expose] public def kissatFiExtraPlan : InlPlan :=
  [ ("f64u_from_u64", ["f64u_msb64"])
  , ("kissat_backtrack_without_updating_phases", ["kissat_push_heap"])
  , ("kissat_new_clause", ["kissat_mark_added_literal", "kissat_push_watch"])
  , ("kissat_bump_analyzed", ["kissat_bump_variable", "kissat_move_to_front"])
  , ("kissat_parse_clause", ["kissat_activate_literal"])
  , ("kissat_deduce_first_uip_clause", ["kissat_analyze_reason"])
  , ("kissat_minimize_literal", ["kissat_minimize_mark"])
  , ("kissat_shrink_lower_literal", ["kissat_minimize_mark"])
  , ("kissat_shrink_block", ["kissat_minimize_mark", "kissat_shrink_lower_literal"])
  , ("kissat_shrink_and_minimize_impl", ["kissat_minimize_mark"])
  , ("kitten_analyze",
      ["kitten_move_to_front", "kitten_assign", "kitten_analyze_clause", "kitten_watch_clause"])
  , ("kitten_solve", ["kitten_analyze", "kitten_assign", "kitten_analyze_clause"])
  , ("kitten_add_clause", ["kitten_watch_clause"])
  , ("kissat_learn_clause", ["kissat_backtrack_after_conflict"])
  , ("kissat_one_literal_on_conflict_level", ["kissat_backtrack_after_conflict"])
  , ("kissat_next_random_decision_level", ["kissat_mode_state_init"])
  , ("kissat_swap_averages", ["kissat_mode_state_init"])
  , ("kissat_analyze_core", ["kissat_reset_analyzed"])
  , ("kissat_restore_bump_analyzed_mode", ["kissat_reset_analyzed"])
  , ("kissat_new_binary_clause_impl", ["kissat_mark_added_literal", "kissat_push_watch"])
  , ("kissat_activate_literal", ["kissat_mark_added_literal"])
  , ("kissat_bve_commit_resolvents", ["kissat_mark_added_literal"])
  , ("kissat_forward_check_clause",
      ["kissat_mark_added_literal", "kissat_forward_mark_removed_clause"])
  , ("kissat_forward_scan_literal", ["kissat_forward_mark_removed_clause"])
  , ("kissat_congruence_eval_gate", ["kissat_congruence_ht_remove"])
  , ("kissat_congruence", ["kissat_push_watch"])
  , ("kissat_enter_dense_mode_opts", ["kissat_push_watch"])
  , ("kissat_cong_restore_bins", ["kissat_push_watch"])
  , ("kissat_factor_connect_clauses", ["kissat_push_watch"])
  , ("kissat_flush_delayed_slow", ["kissat_push_watch"])
  , ("kissat_congruence_extract_ites", ["kissat_push_watch"])
  , ("kissat_sweep_add_cone", ["kissat_sweep_add_imported_clause"])
  , ("kissat_eliminate_variable_score", ["f64s_add"])
  , ("kissat_switch_search_mode", ["kissat_push_heap"])
  , ("kissat_vivify_finish", ["kissat_vivify_reestablish", "kissat_mark_added_literal"])
  , ("kissat_vivify_commit", ["kissat_mark_added_literal"])
  , ("kissat_binary_on_the_fly_strengthen", ["kissat_mark_added_literal"])
  , ("kissat_large_on_the_fly_strengthen", ["kissat_mark_added_literal"])
  , ("kissat_sweep_substitute_arena",
      ["kissat_mark_added_literal", "kissat_forward_mark_removed_clause"])
  ]

/-- Merged FastInterp-only `InlPlan` for `kissatFiMod`: strips `"f64u_add"` from `fullPlan` so
all callers emit direct `call f64u_add` into whole-function `op 130 float64.add`, then merges
`kissatFiExtraPlan`. -/
@[expose] public def kissatFiPlan : InlPlan :=
  mergeInlPlan (stripCalleeFromPlan "f64u_add" fullPlan) kissatFiExtraPlan

/-- Concrete `455`-function base-0 Kissat module optimized by `fiPrepass kissatFiPlan`
(`inlinePlan kissatFiPlan` + flat `Fn.opt` + `tailDup` + cleanup). `kissat_solve_fi` is
preserved as the entry while Kissat internals are inlined per `kissatFiPlan`. -/
@[expose] public def kissatFiOptDualMod : Module :=
  fiPrepass kissatFiPlan kissatFiMod

/-- Concrete runtime-compiled dual SAT+UNSAT `Verified6` bundle from any pre-bound
`M' = fiPrepass plan kissatFiMod`. -/
@[expose] public def kissatFiOptDual_verified6_of_plan (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan kissatFiMod) {prog : Prog}
    (hc : FastInterp.compile M' = .ok prog) : Verified6 :=
  Verified6.ofPrepassEq (M' := M') plan hEq
    (kissatFiModOfDual_moduleOk kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    rfl
    (kissatFiModOf_entry_mem kissatDualPkg.toKissatUnsatPkg)
    (kissatFiDual_spec6At kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    hc

/-- Concrete runtime-compiled dual SAT+UNSAT `Verified6` bundle from any pre-bound
`M' = fiPrepass kissatFiPlan kissatFiMod` (zero recomputation of `fiPrepass`). -/
@[expose] public def kissatFiOptDual_verified6_of {M' : Module}
    (hEq : M' = fiPrepass kissatFiPlan kissatFiMod) {prog : Prog}
    (hc : FastInterp.compile M' = .ok prog) : Verified6 :=
  kissatFiOptDual_verified6_of_plan kissatFiPlan hEq hc

/-- Concrete runtime-compiled dual SAT+UNSAT `Verified6` bundle for `kissatFiOptDualMod`
(opaque `kissatFiMod` / `fullPlan`, zero kernel unfolding, reuses `kissatFiOptDualMod`). -/
@[expose] public def kissatFiOptDual_verified6 {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog) : Verified6 :=
  kissatFiOptDual_verified6_of (M' := kissatFiOptDualMod) rfl hc

/-- Concrete dual SAT+UNSAT soundness of `runFastInterpRc` on `kissatFiOptDualMod`:
`rc ∈ {0, 10, 20}`, `rc = 20 → CNF.Unsat`, and `rc = 10 → CNF.Sat`. -/
public theorem kissatFiOptDual_runFastInterpRc_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDual_verified6 hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpRc_post (kissatFiOptDual_verified6 hc) bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (u64_eq_of_bv64 h0')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h20'))

/-- Zero-copy `runFastInterpWith` dual SAT+UNSAT soundness on `kissatFiOptDualMod`. -/
public theorem kissatFiOptDual_runFastInterpWith_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith (kissatFiOptDual_verified6 hc) bs1 bs2 n trivial hFit
      (fun rc _ =>
        (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
        (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
        (rc = 10 → ∃ cnf α,
          parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α)) := by
  obtain ⟨rc, mem', m', heq, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpWith_sound (kissatFiOptDual_verified6 hc) bs1 bs2 n trivial hFit
      (fun rc _ =>
        (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
        (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
        (rc = 10 → ∃ cnf α,
          parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α))
  rw [heq]
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (u64_eq_of_bv64 h0')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h20'))

/-- Lazy builder for `fiPrepassNoInl kissatFiMod` (avoids eager `runtime_initialize` work). -/
@[expose] public def mkKissatFiOptDualNoInlMod (_ : Unit := ()) : Module :=
  fiPrepassNoInl kissatFiMod

/-- Concrete runtime-compiled dual SAT+UNSAT `Verified6` bundle from any pre-bound
`M' = fiPrepassNoInl kissatFiMod`. -/
@[expose] public def kissatFiOptDualNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl kissatFiMod) {prog : Prog}
    (hc : FastInterp.compile M' = .ok prog) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    (kissatFiModOfDual_moduleOk kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    rfl
    (kissatFiModOf_entry_mem kissatDualPkg.toKissatUnsatPkg)
    (kissatFiDual_spec6At kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    hc

/-- Concrete dual SAT+UNSAT soundness of `runFastInterpRc` on any
`M' = fiPrepassNoInl kissatFiMod`. -/
public theorem kissatFiOptDualNoInl_runFastInterpRc_sound {M' : Module}
    (hEq : M' = fiPrepassNoInl kissatFiMod) {prog : Prog}
    (hc : FastInterp.compile M' = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDualNoInl_verified6 hEq hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpRc_post (kissatFiOptDualNoInl_verified6 hEq hc) bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (u64_eq_of_bv64 h0')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h20'))

/-- `Pack64` dual SAT+UNSAT soundness on `kissatFiOptDualMod`. -/
public theorem kissatFiOptDual_runFastInterpPackedRc_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (pp : PackedProg := (kissatFiOptDual_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc (kissatFiOptDual_verified6 hc) pp bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq (kissatFiOptDual_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact kissatFiOptDual_runFastInterpRc_sound hc bs1 bs2 n hFit

/-- `Pack64` zero-copy `runFastInterpPackedWith` dual SAT+UNSAT soundness on `kissatFiOptDualMod`.
-/
public theorem kissatFiOptDual_runFastInterpPackedWith_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (pp : PackedProg := (kissatFiOptDual_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpPackedWith (kissatFiOptDual_verified6 hc) pp bs1 bs2 n trivial hFit
      (fun rc _ =>
        (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
        (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
        (rc = 10 → ∃ cnf α,
          parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α)) := by
  have heq := runFastInterpPackedWith_eq (kissatFiOptDual_verified6 hc) pp bs1 bs2 n trivial hFit
    (fun rc _ =>
      (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
      (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
      (rc = 10 → ∃ cnf α,
        parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α))
  rw [heq]
  exact kissatFiOptDual_runFastInterpWith_sound hc bs1 bs2 n hFit

/-- Parallel `Task.spawn` `Verified6` constructor for `kissatFiMod` via `fiPrepassPar` +
`compilePar`. -/
@[expose] public def kissatFiOptDual_verified6_par
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    {prog : Prog}
    (hc : compilePar (fiPrepassPar kissatFiPlan kissatFiMod workers threshold) workers threshold =
      .ok prog) : Verified6 :=
  Verified6.ofPrepassPar kissatFiPlan
    (kissatFiModOfDual_moduleOk kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    rfl (kissatFiModOf_entry_mem kissatDualPkg.toKissatUnsatPkg)
    (kissatFiDual_spec6At kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    workers threshold hc

end LeanQbe.T.Examples.FastInterp
