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
# FrameCalc V2.9 WP Proof of `bssl_ssl_set_rand` (Retiring `BSSL-DEV-011`)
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

/-- WP soundness proof for `bssl_ssl_set_rand` against `bsslSslSetRandSpec`. -/
public theorem bssl_ssl_set_rand_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslSslSetRandSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_set_rand_body xs m Q X := by
  rintro ⟨sslPtr, fnPtr, ctxPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_set_rand_body, bsslSslSetRandSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64 ∨ fnPtr = 0#64
  · rw [ite_eq_left h0] at hpre; rcases h0 with rfl | rfl
    · sym => fsteps_nogrp
    · by_cases hs : sslPtr = 0#64
      · subst hs; sym => fsteps_nogrp
      · sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hQ⟩
    have hs1 : sslPtr ≠ 0#64 := fun h => h0 (Or.inl h)
    have hf1 : fnPtr ≠ 0#64 := fun h => h0 (Or.inr h)
    sym => fsteps_nogrp; ftactic =>
      rename_i m' hm'; framecalc using hm'

#assert_std3 bssl_ssl_set_rand_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
