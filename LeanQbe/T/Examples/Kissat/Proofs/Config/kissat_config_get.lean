/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_get
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Config.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Proof for `kissat_config_get` (`Proofs.Config.kissat_config_get`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open scoped LeanQbe.T.FC

public section

theorem kissat_config_get_wp (Γ : Env)
    (hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec) :
    ∀ a m Q X, configGetSpec a m Q X →
      Func.wp Γ Src.Config.kissat_config_get_body a m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨init, ext, sw, R, hExt, hInitOf, hm, hQ⟩
  unfold Func.wp Src.Config.kissat_config_get_body
  sym =>
  fsteps
  ftactic =>
    c0_hcall hWmGet
    refine ⟨init, ext, sw, R, m6WmCfg_lt_eight, hExt, hInitOf, ?_, ?_⟩
    · framecalc
    · intro r ext' m' hInit' hEq hZero hr hm'
      have hDec : cfgDecodeWm4 r = cfgWordOfExt ext := by
        have := cfgDecodeWm4_of_wmGet hExt hEq hZero
        simpa [hr] using this
      sym =>
      fsteps
      · ftactic =>
          have hc : r &&& cfgFlagInit = 0#64 := by assumption
          have hCond : ((r &&& cfgFlagInit) == 0#64) = true := beq_iff_eq.mpr hc
          unfold cfgDecodeWm4 at hDec
          simp only [hCond, ↓reduceIte] at hDec
          refine Eq.mpr ?_ (hQ ext' m' hInit' hEq (by framecalc))
          congr 2
      · ftactic =>
          have hc : r &&& cfgFlagInit ≠ 0#64 := by assumption
          have hCond : ((r &&& cfgFlagInit) == 0#64) = false := beq_eq_false_iff_ne.mpr hc
          unfold cfgDecodeWm4 at hDec
          simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hDec
          refine Eq.mpr ?_ (hQ ext' m' hInit' hEq (by framecalc))
          congr 2

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
