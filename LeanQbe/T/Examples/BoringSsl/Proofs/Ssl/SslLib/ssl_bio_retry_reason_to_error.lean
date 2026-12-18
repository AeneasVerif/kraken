/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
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
# FrameCalc V2.9 WP Proof of `ssl_bio_retry_reason_to_error`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open scoped LeanQbe.T.FC

/-- WP soundness proof for `ssl_bio_retry_reason_to_error` against `sslBioRetryReasonToErrorSpec`.
-/
public theorem ssl_bio_retry_reason_to_error_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, sslBioRetryReasonToErrorSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_bio_retry_reason_to_error_body xs m Q X := by
  rintro ⟨reason, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wpRoInd, ssl_bio_retry_reason_to_error_body,
    sslBioRetryReasonToErrorSpec] at hQ ⊢
  by_cases h2 : reason = 2#32
  · subst h2; rw [ite_eq_left rfl] at hQ; sym => fsteps_nogrp
  · rw [ite_eq_right h2] at hQ
    by_cases h3 : reason = 3#32
    · subst h3; rw [ite_eq_left rfl] at hQ; sym => fsteps_nogrp
    · rw [ite_eq_right h3] at hQ; sym => fsteps_nogrp

#assert_std3 ssl_bio_retry_reason_to_error_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
