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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Proof for `kissat_config_stable` (`Proofs.Config.kissat_config_stable`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

public section

theorem kissat_config_stable_wp (Γ : Env)
    (hGet : Γ.Has "kissat_config_get" configGetSpec) :
    ∀ a m Q X, configStableSpec a m Q X →
      Func.wp Γ Src.Config.kissat_config_stable_body a m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨init, ext, sw, R, hExt, hInitOf, hm, hQ⟩
  unfold Func.wp Src.Config.kissat_config_stable_body
  sym =>
    fsteps
    fcall hGet
    fsteps
    · tactic =>
        have hres := cfgStableVal_cfgWordOfExt ext
        have h1 : cfgWordOfExt ext &&& cfgFlagStableOnly ≠ 0#64 := by assumption
        have hb1 : ((cfgWordOfExt ext &&& cfgFlagStableOnly) != 0#64) = true := bne_iff_ne.mpr h1
        rw [hb1] at hres; simp only [↓reduceIte] at hres
        refine Eq.mpr ?_ (hQ _ _ (by assumption) (by assumption) hm)
        congr 2; exact hres.symm
    · tactic =>
        have hres := cfgStableVal_cfgWordOfExt ext
        have h1 : cfgWordOfExt ext &&& cfgFlagStableOnly = 0#64 := by assumption
        have h2 : cfgWordOfExt ext &&& cfgFlagFocusedOnly ≠ 0#64 := by assumption
        have hb1 : ((cfgWordOfExt ext &&& cfgFlagStableOnly) != 0#64) = false := by simp [h1]
        have hb2 : ((cfgWordOfExt ext &&& cfgFlagFocusedOnly) != 0#64) = true := bne_iff_ne.mpr h2
        rw [hb1, hb2] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
        refine Eq.mpr ?_ (hQ _ _ (by assumption) (by assumption) hm)
        congr 2; exact hres.symm
    · tactic =>
        have hres := cfgStableVal_cfgWordOfExt ext
        have h1 : cfgWordOfExt ext &&& cfgFlagStableOnly = 0#64 := by assumption
        have h2 : cfgWordOfExt ext &&& cfgFlagFocusedOnly = 0#64 := by assumption
        have hb1 : ((cfgWordOfExt ext &&& cfgFlagStableOnly) != 0#64) = false := by simp [h1]
        have hb2 : ((cfgWordOfExt ext &&& cfgFlagFocusedOnly) != 0#64) = false := by simp [h2]
        rw [hb1, hb2] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
        refine Eq.mpr ?_ (hQ _ _ (by assumption) (by assumption) hm)
        congr 2; exact hres.symm

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
