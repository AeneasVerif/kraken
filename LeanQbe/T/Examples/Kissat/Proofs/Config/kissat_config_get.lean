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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Proof for `kissat_config_get` (`Proofs.Config.kissat_config_get`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

public section

theorem kissat_config_get_wp (Γ : Env)
    (hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec) :
    ∀ a m Q X, configGetSpec a m Q X →
      Func.wp Γ Src.Config.kissat_config_get_body a m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨init, ext, sw, R, hExt, hInitOf, hm, hQ⟩
  unfold Func.wp Src.Config.kissat_config_get_body
  sym =>
    fsteps
    fcall hWmGet
    fsteps
    · tactic =>
        rename_i r ext' m' hInit' hEq hZero hr
        have hDec := cfgDecodeWm4_of_wmGet hExt hEq hZero
        rw [show ext'[m6WWmBase + (4#64).toNat]?.getD 0#64 = r from hr.symm] at hDec
        have hc' : r &&& cfgFlagInit = 0#64 := hc
        simp only [cfgDecodeWm4, beq_iff_eq.mpr hc', ↓reduceIte] at hDec
        refine Eq.mpr ?_ (hQ ext' m' hInit' hEq hm)
        congr 2
    · tactic =>
        rename_i r ext' m' hInit' hEq hZero hr
        have hDec := cfgDecodeWm4_of_wmGet hExt hEq hZero
        rw [show ext'[m6WWmBase + (4#64).toNat]?.getD 0#64 = r from hr.symm] at hDec
        have hc' : r &&& cfgFlagInit ≠ 0#64 := hc
        simp only [cfgDecodeWm4, beq_eq_false_iff_ne.mpr hc', Bool.false_eq_true,
          ↓reduceIte] at hDec
        refine Eq.mpr ?_ (hQ ext' m' hInit' hEq hm)
        congr 2

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
