/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Deduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Learn.Spec
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Minimize.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Analyze.Helpers
import LeanQbe.T.Examples.Kissat.Proof.Analyze.WpFailedLit1
import LeanQbe.T.Examples.Kissat.Proof.Analyze.WpRestore
import LeanQbe.T.Examples.Kissat.Proof.Analyze.WpReasons
import LeanQbe.T.Examples.Kissat.Proof.Analyze.WpAnalyzeCore
import LeanQbe.T.Examples.Kissat.Proof.Analyze.WpAnalyze

/-!
# Segment Certificate for `Kissat.Src.Analyze` (`Proof.Analyze.Cert`)

Defines `deps`, `specs_sigs`, `specs_nodup`, `specs_noExit`, and establishes
`cert : SegCert deps Src.Analyze.fns Spec.specs` using `CanonicalEnv`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Analyze

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Kissat.Proof.Lib
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-- Canonical upstream specification dependencies for `Src.Analyze.fns` (`16` externs across
`Backtrack`, `Bump`, `Deduce`, `Learn`, `Limits`, `Minimize`, `Tiers`). -/
@[expose] def deps : List SpecEntry :=
  Backtrack.Spec.specs ++ Bump.Spec.specs ++ Deduce.Spec.specs ++
  Learn.Spec.specs ++ Limits.Spec.specs ++ Minimize.Spec.specs ++
  Tiers.Spec.specs

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Analyze.fns.map Fn.sig := rfl

theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : Spec.specs.all SpecEntry.noExit = true := rfl

/-- Canonical segment certificate for `Kissat.Src.Analyze` (`5` functions). -/
theorem cert : SegCert deps Src.Analyze.fns Spec.specs := fun Γ hDeps hSat => by
  have hBtSpecs := hDeps.left.left.left.left.left.left
  have hBumpSpecs := hDeps.left.left.left.left.left.right
  have hDeduceSpecs := hDeps.left.left.left.left.right
  have hLearnSpecs := hDeps.left.left.left.right
  have hLimitsSpecs := hDeps.left.left.right
  have hMinSpecs := hDeps.left.right
  have hTiersSpecs := hDeps.right
  have hBt := Backtrack.Spec.has_kissat_backtrack_after_conflict hBtSpecs
  have hAsgn := Backtrack.Spec.has_kissat_assign_at_level hBtSpecs
  have hBumpMode : Γ.Has "kissat_bump_analyzed" Bump.Spec.bumpAnalyzedModeSpec :=
    SpecTable.has_at hBumpSpecs 8 rfl
      (by unfold Bump.Spec.bumpAnalyzedModeSpec; exact M6HdrContract.toSpec_xfree _)
  have hClear := Deduce.Spec.has_kissat_reset_analyzed hDeduceSpecs
  have hDeduce := Deduce.Spec.has_kissat_deduce_first_uip_clause hDeduceSpecs
  have hOneLit := SpecTable.has_at hLearnSpecs 1 rfl
    (by unfold Learn.Spec.oneLitConflSpec; exact FullContract.toSpec_xfree _)
  have hLearn := SpecTable.has_at hLearnSpecs 3 rfl
    (by unfold Learn.Spec.learnClauseSpec; exact M6HdrContract.toSpec_xfree _)
  have hTick := Helpers.has_kissat_tick_reluctant hLimitsSpecs
  have hEma := Helpers.has_kissat_update_smooth hLimitsSpecs
  have hMinShrink := Helpers.has_full_min_shrink hMinSpecs
  have hUpdTier := Tiers.Spec.has_kissat_update_tier_limits hTiersSpecs
  have hDrUpd := Tiers.Spec.has_kissat_decision_rate_update hTiersSpecs
  have hDelay := Tiers.Spec.has_kissat_delaying hTiersSpecs
  have hDrAllow := Tiers.Spec.has_kissat_decision_rate_allow hTiersSpecs
  have hBumpDelay := Tiers.Spec.has_kissat_bump_delay hTiersSpecs
  have hRedDelay := Tiers.Spec.has_kissat_reduce_delay hTiersSpecs
  have hFailed := SpecTable.has_at hSat 0 rfl
    (by unfold Spec.anaFailedLitSpec; exact M6HdrContract.toSpec_xfree _)
  have hRestore := SpecTable.has_at hSat 1 rfl
    (by unfold Spec.restoreBumpAnaModeSpec; exact M6HdrContract.toSpec_xfree _)
  have hReasons := SpecTable.has_at hSat 2 rfl
    (by unfold Spec.analyzeReasonsSpec; exact M6HdrContract.toSpec_xfree _)
  have hAnaCore := SpecTable.has_at hSat 3 rfl
    (by unfold Spec.analyzeSpec; exact M6HdrContract.toSpec_xfree _)
  exact
    ⟨ SpecEntry.Impl.of (WpFailedLit.kissat_analyze_failed_literal_wp Γ hClear hBumpMode hBt hAsgn
        hTick hEma)
    , SpecEntry.Impl.of (WpRestore.kissat_restore_bump_analyzed_mode_wp Γ hBumpMode hClear)
    , SpecEntry.Impl.of (WpReasons.kissat_analyze_reason_side_literals_wp Γ hDelay hDrAllow
        hBumpDelay
        hRedDelay)
    , SpecEntry.Impl.of (kissat_analyze_core_wp Γ hOneLit hFailed hDeduce hUpdTier hRestore
        hMinShrink hReasons hTick hEma hLearn hBumpMode hClear)
    , SpecEntry.Impl.of (kissat_analyze_wp Γ hDrUpd hAnaCore)
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Analyze
