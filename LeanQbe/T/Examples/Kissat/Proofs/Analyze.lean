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
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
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
open LeanQbe.T.Examples.Kissat.Proofs.Lib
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

public theorem specs_noExit :
    Spec.Analyze.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Analyze.fns Spec.Analyze.specs := by
  intro Γ hDeps hOwn
  have hLn : Γ.Sat Spec.Learn.specs := hDeps.left.left
  have hMn : Γ.Sat Spec.Minimize.specs := hDeps.left.right
  have hExt := hDeps.right
  have hOneLit : Γ.Has "kissat_one_literal_on_conflict_level" Spec.Learn.oneLitConflSpec :=
    SpecTable.has_at hLn 1 rfl (by xfree)
  have hLearn : Γ.Has "kissat_learn_clause" Spec.Learn.learnClauseSpec :=
    SpecTable.has_at hLn 3 rfl (by xfree)
  have hMinShrink : Γ.Has "kissat_shrink_and_minimize_impl"
      Spec.Minimize.kissatShrinkAndMinimizeImplSpec :=
    SpecTable.has_at hMn 5 rfl (by xfree)
  have hReset : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec :=
    SpecTable.has_at hExt 0 rfl resetAnalyzedSpec_xfree
  have hBump : Γ.Has "kissat_bump_analyzed" bumpAnalyzedSpec :=
    SpecTable.has_at hExt 1 rfl bumpAnalyzedSpec_xfree
  have hBt : Γ.Has "kissat_backtrack_without_updating_phases"
      Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec :=
    SpecTable.has_at hExt 2 rfl btWithoutPhasesSpec_xfree
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec :=
    SpecTable.has_at hExt 3 rfl assignAtLevel0Spec_xfree
  have hTick : Γ.Has "kissat_tick_reluctant" (hdrScratchVoidSpec []) :=
    SpecTable.has_at hExt 4 rfl (hdrScratchVoidSpec_xfree [])
  have hEma : Γ.Has "kissat_update_smooth" (hdrScratchVoidSpec [i64]) :=
    SpecTable.has_at hExt 5 rfl (hdrScratchVoidSpec_xfree [i64])
  have hDelay : Γ.Has "kissat_delaying" (m6DelayW2aSpec [i64] [.bool]) :=
    SpecTable.has_at hExt 6 rfl (m6DelayW2aSpec_xfree [i64] [.bool])
  have hDrAllow : Γ.Has "kissat_decision_rate_allow" (m6DelayW2aSpec [] [.bool]) :=
    SpecTable.has_at hExt 7 rfl (m6DelayW2aSpec_xfree [] [.bool])
  have hBumpDelay : Γ.Has "kissat_bump_delay" (m6DelayW2aSpec [i64] []) :=
    SpecTable.has_at hExt 8 rfl (m6DelayW2aSpec_xfree [i64] [])
  have hRedDelay : Γ.Has "kissat_reduce_delay" (m6DelayW2aSpec [i64] []) :=
    SpecTable.has_at hExt 9 rfl (m6DelayW2aSpec_xfree [i64] [])
  have hDeduce : Γ.Has "kissat_deduce_first_uip_clause" deduce1uipSpec :=
    SpecTable.has_at hExt 10 rfl deduce1uipSpec_xfree
  have hUpdTier : Γ.Has "kissat_update_tier_limits" updateTierLimitsSpec :=
    SpecTable.has_at hExt 11 rfl updateTierLimitsSpec_xfree
  have hDrUpd : Γ.Has "kissat_decision_rate_update" drUpdateSpec :=
    SpecTable.has_at hExt 12 rfl drUpdateSpec_xfree
  have hFailed : Γ.Has "kissat_analyze_failed_literal" Spec.Analyze.anaFailedLitSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hRestore : Γ.Has "kissat_restore_bump_analyzed_mode" Spec.Analyze.restoreBumpAnaModeSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hReasons : Γ.Has "kissat_analyze_reason_side_literals" Spec.Analyze.analyzeReasonsSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hCore : Γ.Has "kissat_analyze_core" Spec.Analyze.analyzeCoreSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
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

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Analyze.fns, Spec.Analyze.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
