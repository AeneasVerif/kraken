/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_stable
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_get
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Config.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Proof for `kissat_config_stable` (`Proofs.Config.kissat_config_stable`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open scoped LeanQbe.T.FC

public section

theorem kissat_config_stable_wp (Γ : Env)
    (hGet : Γ.Has "kissat_config_get" configGetSpec) :
    ∀ a m Q X, configStableSpec a m Q X →
      Func.wp Γ Src.Config.kissat_config_stable_body a m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨init, ext, sw, R, hExt, hInitOf, hm, hQ⟩
  unfold Func.wp Src.Config.kissat_config_stable_body
  sym =>
  fsteps
  ftactic =>
    c0_hcall hGet
    refine ⟨init, ext, sw, R, hExt, hInitOf, ?_, ?_⟩
    · framecalc
    · intro ext' m' hInit' hEq hm'
      have hres := cfgStableVal_cfgWordOfExt ext
      sym =>
      fsteps
      · ftactic =>
          have h1 : cfgWordOfExt ext &&& cfgFlagStableOnly ≠ 0#64 := by assumption
          have hb1 : ((cfgWordOfExt ext &&& cfgFlagStableOnly) != 0#64) = true :=
            bne_iff_ne.mpr h1
          rw [hb1] at hres
          simp only [↓reduceIte] at hres
          refine Eq.mpr ?_ (hQ ext' m' hInit' hEq (by framecalc))
          congr 2
          exact hres.symm
      · ftactic =>
          have h1 : cfgWordOfExt ext &&& cfgFlagStableOnly = 0#64 := by assumption
          have h2 : cfgWordOfExt ext &&& cfgFlagFocusedOnly ≠ 0#64 := by assumption
          have hb1 : ((cfgWordOfExt ext &&& cfgFlagStableOnly) != 0#64) = false := by simp [h1]
          have hb2 : ((cfgWordOfExt ext &&& cfgFlagFocusedOnly) != 0#64) = true :=
            bne_iff_ne.mpr h2
          rw [hb1, hb2] at hres
          simp only [Bool.false_eq_true, ↓reduceIte] at hres
          refine Eq.mpr ?_ (hQ ext' m' hInit' hEq (by framecalc))
          congr 2
          exact hres.symm
      · ftactic =>
          have h1 : cfgWordOfExt ext &&& cfgFlagStableOnly = 0#64 := by assumption
          have h2 : cfgWordOfExt ext &&& cfgFlagFocusedOnly = 0#64 := by assumption
          have hb1 : ((cfgWordOfExt ext &&& cfgFlagStableOnly) != 0#64) = false := by simp [h1]
          have hb2 : ((cfgWordOfExt ext &&& cfgFlagFocusedOnly) != 0#64) = false := by simp [h2]
          rw [hb1, hb2] at hres
          simp only [Bool.false_eq_true, ↓reduceIte] at hres
          refine Eq.mpr ?_ (hQ ext' m' hInit' hEq (by framecalc))
          congr 2
          exact hres.symm

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
