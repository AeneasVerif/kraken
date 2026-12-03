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
import LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze_failed_literal
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_restore_bump_analyzed_mode
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze_reason_side_literals
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze_core
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.kissat_analyze

/-! # Stage-2a Segment Certificate Shell for `Kissat.Src.Analyze` (`Proof.Analyze.Cert`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Analyze

open LeanQbe.T LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Kissat.Proof.Lib LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim

@[expose] def deps : List SpecEntry :=
  Backtrack.Spec.specs ++ Bump.Spec.specs ++ Deduce.Spec.specs ++
  Learn.Spec.specs ++ Limits.Spec.specs ++ Minimize.Spec.specs ++ Tiers.Spec.specs

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Analyze.fns.map Fn.sig := rfl
theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := by decide
theorem specs_noExit : Spec.specs.all SpecEntry.noExit = true := rfl

/-- Canonical segment certificate for `Kissat.Src.Analyze` (`5` functions). -/
theorem cert : SegCert deps Src.Analyze.fns Spec.specs := fun Γ hDeps hSat => by
  have hBtS := hDeps.left.left.left.left.left.left
  have hBumpS := hDeps.left.left.left.left.left.right
  have hDedS := hDeps.left.left.left.left.right; have hLrnS := hDeps.left.left.left.right
  have hLimS := hDeps.left.left.right; have hMinS := hDeps.left.right; have hTiersS := hDeps.right
  have hBt := Backtrack.Spec.has_kissat_backtrack_after_conflict hBtS
  have hAsgn := Backtrack.Spec.has_kissat_assign_at_level hBtS
  have hBumpMode : Γ.Has "kissat_bump_analyzed" Bump.Spec.bumpAnalyzedModeSpec :=
    SpecTable.has_at hBumpS 8 rfl (M6HdrContract.toSpec_xfree _)
  have hClear := Deduce.Spec.has_kissat_reset_analyzed hDedS
  have hDeduce := Deduce.Spec.has_kissat_deduce_first_uip_clause hDedS
  have hOneLit := SpecTable.has_at hLrnS 1 rfl (FullContract.toSpec_xfree _)
  have hLearn := SpecTable.has_at hLrnS 3 rfl (M6HdrContract.toSpec_xfree _)
  have hTick : Γ.Has "kissat_tick_reluctant" fullTickRelSpec :=
    SpecTable.has_at hLimS 2 rfl Limits.Spec.fullTickRelSpec_xfree
  have hEma : Γ.Has "kissat_update_smooth" fullEmaUpdateSpec :=
    SpecTable.has_at hLimS 4 rfl Limits.Spec.fullEmaUpdateSpec_xfree
  have hMinShrink := Kissat.Spec.Minimize.has_kissat_shrink_and_minimize_impl hMinS
  have hUpdTier := Tiers.Spec.has_kissat_update_tier_limits hTiersS
  have hDrUpd := Tiers.Spec.has_kissat_decision_rate_update hTiersS
  have hDelay := Tiers.Spec.has_kissat_delaying hTiersS
  have hDrAllow := Tiers.Spec.has_kissat_decision_rate_allow hTiersS
  have hBumpDelay := Tiers.Spec.has_kissat_bump_delay hTiersS
  have hRedDelay := Tiers.Spec.has_kissat_reduce_delay hTiersS
  have hFailed := SpecTable.has_at hSat 0 rfl (M6HdrContract.toSpec_xfree _)
  have hRestore := SpecTable.has_at hSat 1 rfl (M6HdrContract.toSpec_xfree _)
  have hReasons := SpecTable.has_at hSat 2 rfl (M6HdrContract.toSpec_xfree _)
  have hAnaCore := SpecTable.has_at hSat 3 rfl (M6HdrContract.toSpec_xfree _)
  exact
    ⟨ SpecEntry.Impl.of (legacy_failedLit_of_framed fun c s0 =>
        Proofs.Analyze.kissat_analyze_failed_literal_wp_framed Γ
          (ExtRel := ExtFrame.w2aOnly.rel) extFrame_w2aOnly_refl (failedLitExtraFrame_hdr c s0)
          (fun _ _ _ _ _ hcv hal hwl hoom hw =>
            Proofs.Analyze.sparseWatchesInv_congr_hdr hcv hal hwl hoom hw)
          (adapt_fl_reset c s0 hClear) (adapt_fl_bump c s0 hBumpMode)
          (adapt_fl_bt0 c s0 hBt) (adapt_fl_assign0 c s0 hAsgn)
          (adapt_fl_hdrVoid c s0 hTick) (adapt_fl_hdrVoid c s0 hEma))
    , SpecEntry.Impl.of (legacy_restoreBump_of_framed fun c s0 =>
        Proofs.Analyze.kissat_restore_bump_analyzed_mode_wp_framed Γ
          (restoreBumpExtraFrame c s0) (ExtRel := ExtFrame.w2aOnly.rel) extFrame_w2aOnly_refl
          (restoreBumpExtraFrame_hdr c s0)
          (adapt_restore_bump c s0 hBumpMode) (adapt_restore_reset c s0 hClear))
    , SpecEntry.Impl.of (legacy_reasons_of_framed fun c s0 =>
        Proofs.Analyze.kissat_analyze_reason_side_literals_wp_framed Γ false
          (reasonsExtraFrame c s0) (ExtRel := ExtFrame.w2aOnly.rel) extFrame_w2aOnly_refl
          extFrame_w2aOnly_trans (reasonsExtraFrame_hdr c s0)
          (adapt_reasons_w2a c s0 hDelay) (adapt_reasons_drAllow c s0 hDrAllow)
          (adapt_reasons_w2a c s0 hBumpDelay) (adapt_reasons_w2a c s0 hRedDelay))
    , SpecEntry.Impl.of (legacy_analyzeCore_of_framed fun c =>
        Proofs.Analyze.kissat_analyze_core_wp_framed Γ (analyzeExtraFrame_cfgEq c)
          (adapt_ac_oneLit c hOneLit) (adapt_ac_failedLit c hFailed)
          (adapt_ac_deduce1uip c hDeduce) (adapt_ac_tierLimits c hUpdTier)
          (adapt_ac_restoreBump c hRestore) hMinShrink (adapt_ac_reasons c hReasons)
          (adapt_ac_hdrVoid c hTick) (adapt_ac_hdrVoid c hEma) (adapt_ac_learn c hLearn)
          (adapt_ac_bumpFalse c hBumpMode) (adapt_ac_reset c hClear))
    , SpecEntry.Impl.of (legacy_analyze_of_framed fun c =>
        Proofs.Analyze.kissat_analyze_wp_framed Γ (analyzeExtraFrame c)
          (adapt_ac_drUpdate c hDrUpd) (adapt_ac_analyzeCore c hAnaCore))
    , trivial ⟩

end LeanQbe.T.Examples.Kissat.Proof.Analyze
