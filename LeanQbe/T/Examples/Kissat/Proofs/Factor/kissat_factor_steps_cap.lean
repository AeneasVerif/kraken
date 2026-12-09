/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_steps_cap`
(`Proofs.Factor.kissat_factor_steps_cap`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

/-- FrameCalc WP soundness proof for `kissat_factor_steps_cap`. -/
public theorem kissat_factor_steps_cap_wp (Γ : Env) :
    ∀ a m Q X, factorStepsCapSpec a m Q X →
      Func.wp Γ kissat_factor_steps_cap_body a m Q X := by
  rintro ⟨cap, ⟨⟩⟩ m Q X hQ
  unfold factorStepsCapSpec at hQ
  unfold Func.wp kissat_factor_steps_cap_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : 131072 ≤ cap.toNat := by assumption
        simpa [factorStepsCap, h0] using hQ
    · ftactic =>
        have h0 : ¬131072 ≤ cap.toNat := by assumption
        have h0b : 32768 ≤ cap.toNat := by assumption
        simpa [factorStepsCap, h0, h0b] using hQ
    · ftactic =>
        have h0 : ¬131072 ≤ cap.toNat := by assumption
        have h0b : ¬32768 ≤ cap.toNat := by assumption
        have h1 : 8192 ≤ cap.toNat := by assumption
        simpa [factorStepsCap, h0, h0b, h1] using hQ
    · ftactic =>
        have h0 : ¬131072 ≤ cap.toNat := by assumption
        have h0b : ¬32768 ≤ cap.toNat := by assumption
        have h1 : ¬8192 ≤ cap.toNat := by assumption
        have h2 : 1024 ≤ cap.toNat := by assumption
        simpa [factorStepsCap, h0, h0b, h1, h2] using hQ
    · ftactic =>
        have h0 : ¬131072 ≤ cap.toNat := by assumption
        have h0b : ¬32768 ≤ cap.toNat := by assumption
        have h1 : ¬8192 ≤ cap.toNat := by assumption
        have h2 : ¬1024 ≤ cap.toNat := by assumption
        have h3 : 256 ≤ cap.toNat := by assumption
        simpa [factorStepsCap, h0, h0b, h1, h2, h3] using hQ
    · ftactic =>
        have h0 : ¬131072 ≤ cap.toNat := by assumption
        have h0b : ¬32768 ≤ cap.toNat := by assumption
        have h1 : ¬8192 ≤ cap.toNat := by assumption
        have h2 : ¬1024 ≤ cap.toNat := by assumption
        have h3 : ¬256 ≤ cap.toNat := by assumption
        have h4 : 64 ≤ cap.toNat := by assumption
        simpa [factorStepsCap, h0, h0b, h1, h2, h3, h4] using hQ
    · ftactic =>
        have h0 : ¬131072 ≤ cap.toNat := by assumption
        have h0b : ¬32768 ≤ cap.toNat := by assumption
        have h1 : ¬8192 ≤ cap.toNat := by assumption
        have h2 : ¬1024 ≤ cap.toNat := by assumption
        have h3 : ¬256 ≤ cap.toNat := by assumption
        have h4 : ¬64 ≤ cap.toNat := by assumption
        simpa [factorStepsCap, h0, h0b, h1, h2, h3, h4] using hQ

end LeanQbe.T.Examples.Kissat.Proofs.Factor
