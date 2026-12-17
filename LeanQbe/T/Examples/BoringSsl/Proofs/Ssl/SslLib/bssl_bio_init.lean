/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_bio_init`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk false
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_bio_init` against `bsslBioInitSpec`. -/
public theorem bssl_bio_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslBioInitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_init_body xs m Q X := by
  rintro ⟨bioPtr, methPtr, ptr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_bio_init_body, bsslBioInitSpec] at hpre ⊢
  by_cases h0 : bioPtr = 0#64 ∨ methPtr = 0#64
  · rw [ite_eq_left h0] at hpre; rcases h0 with rfl | rfl
    · sym => fsteps_nogrp
    · by_cases hb : bioPtr = 0#64
      · subst hb; sym => fsteps_nogrp
      · sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    have hb1 : bioPtr ≠ 0#64 := fun h => h0 (Or.inl h)
    have hb2 : methPtr ≠ 0#64 := fun h => h0 (Or.inr h)
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, hmc⟩ := region_56_to_bsslBio_cells hm
    sym => fsteps_nogrp; ftactic =>
      rename_i m' hm'; rw [bsslBio_At_eq_cells]; fperm hm'

#assert_std3 bssl_bio_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
