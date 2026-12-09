/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn
public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze_failed_literal
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_restore_bump_analyzed_mode
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze_reason_side_literals
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze_core
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze

/-!
# Canonical Upward-Only Certificate Hub for `Analyze` (`Proofs.Analyze`)

Assembles `SegCert deps Src.Analyze.fns Spec.Analyze.specs` from the `5` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Analyze.*` (`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Analyze

/-- Small-footprint upstream specification table covering all `16` `extern` callees of
`Src.Analyze`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Learn.specs ++ Spec.Minimize.specs ++
    [ ⟨"kissat_reset_analyzed", [i64], [], resetAnalyzedSpec, true⟩
    , ⟨"kissat_bump_analyzed", [i64, .bool], [], bumpAnalyzedSpec, true⟩
    , ⟨"kissat_backtrack_without_updating_phases", [i64, i64], [],
        Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec, true⟩
    , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevel0Spec, true⟩
    , ⟨"kissat_tick_reluctant", [i64], [], hdrScratchVoidSpec [], true⟩
    , ⟨"kissat_update_smooth", [i64, i64], [], hdrScratchVoidSpec [i64], true⟩
    , ⟨"kissat_delaying", [i64, i64], [.bool], m6DelayW2aSpec [i64] [.bool], true⟩
    , ⟨"kissat_decision_rate_allow", [i64], [.bool], m6DelayW2aSpec [] [.bool], true⟩
    , ⟨"kissat_bump_delay", [i64, i64], [], m6DelayW2aSpec [i64] [], true⟩
    , ⟨"kissat_reduce_delay", [i64, i64], [], m6DelayW2aSpec [i64] [], true⟩
    , ⟨"kissat_deduce_first_uip_clause", [i64], [i64], deduce1uipSpec, true⟩
    , ⟨"kissat_update_tier_limits", [i64], [], updateTierLimitsSpec, true⟩
    , ⟨"kissat_decision_rate_update", [i64], [], drUpdateSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Analyze.specs.map SpecEntry.sig = Src.Analyze.fns.map Fn.sig := rfl

public theorem cert : SegCert deps Src.Analyze.fns Spec.Analyze.specs := by
  intro Γ hDeps hOwn
  have hLn : Γ.Sat Spec.Learn.specs := hDeps.left.left
  have hMn : Γ.Sat Spec.Minimize.specs := hDeps.left.right
  have hExt := hDeps.right
  have hOneLit := Spec.Learn.has_kissat_one_literal_on_conflict_level hLn
  have hLearn := Spec.Learn.has_kissat_learn_clause hLn
  have hMinShrink := Spec.Minimize.has_kissat_shrink_and_minimize_impl hMn
  have hReset : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_reset_analyzed", [i64], [], resetAnalyzedSpec, true⟩)
      (List.mem_of_getElem? (i := 0) rfl) resetAnalyzedSpec_xfree
  have hBump : Γ.Has "kissat_bump_analyzed" bumpAnalyzedSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_bump_analyzed", [i64, .bool], [], bumpAnalyzedSpec, true⟩)
      (List.mem_of_getElem? (i := 1) rfl) bumpAnalyzedSpec_xfree
  have hBt : Γ.Has "kissat_backtrack_without_updating_phases"
      Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_backtrack_without_updating_phases", [i64, i64], [],
        Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec, true⟩)
      (List.mem_of_getElem? (i := 2) rfl) btWithoutPhasesSpec_xfree
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevel0Spec, true⟩)
      (List.mem_of_getElem? (i := 3) rfl) assignAtLevel0Spec_xfree
  have hTick : Γ.Has "kissat_tick_reluctant" (hdrScratchVoidSpec []) :=
    Env.Sat.has hExt
      (e := ⟨"kissat_tick_reluctant", [i64], [], hdrScratchVoidSpec [], true⟩)
      (List.mem_of_getElem? (i := 4) rfl) (hdrScratchVoidSpec_xfree [])
  have hEma : Γ.Has "kissat_update_smooth" (hdrScratchVoidSpec [i64]) :=
    Env.Sat.has hExt
      (e := ⟨"kissat_update_smooth", [i64, i64], [], hdrScratchVoidSpec [i64], true⟩)
      (List.mem_of_getElem? (i := 5) rfl) (hdrScratchVoidSpec_xfree [i64])
  have hDelay : Γ.Has "kissat_delaying" (m6DelayW2aSpec [i64] [.bool]) :=
    Env.Sat.has hExt
      (e := ⟨"kissat_delaying", [i64, i64], [.bool], m6DelayW2aSpec [i64] [.bool], true⟩)
      (List.mem_of_getElem? (i := 6) rfl) (m6DelayW2aSpec_xfree [i64] [.bool])
  have hDrAllow : Γ.Has "kissat_decision_rate_allow" (m6DelayW2aSpec [] [.bool]) :=
    Env.Sat.has hExt
      (e := ⟨"kissat_decision_rate_allow", [i64], [.bool], m6DelayW2aSpec [] [.bool], true⟩)
      (List.mem_of_getElem? (i := 7) rfl) (m6DelayW2aSpec_xfree [] [.bool])
  have hBumpDelay : Γ.Has "kissat_bump_delay" (m6DelayW2aSpec [i64] []) :=
    Env.Sat.has hExt
      (e := ⟨"kissat_bump_delay", [i64, i64], [], m6DelayW2aSpec [i64] [], true⟩)
      (List.mem_of_getElem? (i := 8) rfl) (m6DelayW2aSpec_xfree [i64] [])
  have hRedDelay : Γ.Has "kissat_reduce_delay" (m6DelayW2aSpec [i64] []) :=
    Env.Sat.has hExt
      (e := ⟨"kissat_reduce_delay", [i64, i64], [], m6DelayW2aSpec [i64] [], true⟩)
      (List.mem_of_getElem? (i := 9) rfl) (m6DelayW2aSpec_xfree [i64] [])
  have hDeduce : Γ.Has "kissat_deduce_first_uip_clause" deduce1uipSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_deduce_first_uip_clause", [i64], [i64], deduce1uipSpec, true⟩)
      (List.mem_of_getElem? (i := 10) rfl) deduce1uipSpec_xfree
  have hUpdTier : Γ.Has "kissat_update_tier_limits" updateTierLimitsSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_update_tier_limits", [i64], [], updateTierLimitsSpec, true⟩)
      (List.mem_of_getElem? (i := 11) rfl) updateTierLimitsSpec_xfree
  have hDrUpd : Γ.Has "kissat_decision_rate_update" drUpdateSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_decision_rate_update", [i64], [], drUpdateSpec, true⟩)
      (List.mem_of_getElem? (i := 12) rfl) drUpdateSpec_xfree
  have hFailed := Spec.Analyze.has_kissat_analyze_failed_literal hOwn
  have hRestore := Spec.Analyze.has_kissat_restore_bump_analyzed_mode hOwn
  have hReasons := Spec.Analyze.has_kissat_analyze_reason_side_literals hOwn
  have hCore := Spec.Analyze.has_kissat_analyze_core hOwn
  simp only [Src.Analyze.fns, Spec.Analyze.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_analyze_failed_literal_wp Γ hReset hBump hBt hAssign hTick hEma⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_restore_bump_analyzed_mode_wp Γ hBump hReset⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_analyze_reason_side_literals_wp Γ hDelay hDrAllow hBumpDelay hRedDelay⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_analyze_core_wp Γ hOneLit hFailed hDeduce hUpdTier hRestore hMinShrink hReasons
        hTick hEma hLearn hBump hReset⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_analyze_wp Γ hDrUpd hCore⟩

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
