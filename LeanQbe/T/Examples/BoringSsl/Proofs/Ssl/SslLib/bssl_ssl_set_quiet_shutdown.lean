/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_set_quiet_shutdown`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_ssl_set_quiet_shutdown` against `bsslSslSetQuietShutdownSpec`. -/
public theorem bssl_ssl_set_quiet_shutdown_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslSslSetQuietShutdownSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_set_quiet_shutdown_body xs m Q X := by
  rintro ⟨sslPtr, mode, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_set_quiet_shutdown_body,
    bsslSslSetQuietShutdownSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hQ⟩
    by_cases hm0 : mode = 0#32
    · subst hm0; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hQ
      sym => fsteps; ftactic =>
        rename_i m' hm'; framecalc using hm'
    · simp only [ne_eq, hm0, not_false_eq_true, ↓reduceIte] at hQ
      sym => fsteps; ftactic =>
        rename_i m' hm'; framecalc using hm'

#assert_std3 bssl_ssl_set_quiet_shutdown_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
