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
# FrameCalc V2.9 WP Proof of `bssl_ssl_set_max_send_fragment`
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

/-- WP soundness proof for `bssl_ssl_set_max_send_fragment` against
`bsslSslSetMaxSendFragmentSpec`. -/
public theorem bssl_ssl_set_max_send_fragment_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslSslSetMaxSendFragmentSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_set_max_send_fragment_body xs m Q X := by
  rintro ⟨sslPtr, maxFrag, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_set_max_send_fragment_body,
    bsslSslSetMaxSendFragmentSpec] at hpre ⊢
  by_cases hbad : sslPtr = 0#64 ∨ maxFrag = 0#64 ∨ 16384 < maxFrag.toNat
  · rw [ite_eq_left hbad] at hpre
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        exfalso; rcases hbad with h | h | h
        · exact ‹¬sslPtr = 0#64› h
        · exact ‹¬maxFrag = 0#64› h
        · omega
  · rw [ite_eq_right hbad] at hpre; rcases hpre with ⟨ssl, R, hm, hQ⟩
    have hs1 : sslPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hf1 : maxFrag ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hle : maxFrag.toNat ≤ 16384 := by omega
    sym => fsteps_nogrp; ftactic =>
      rename_i m' hm'; framecalc using hm'

#assert_std3 bssl_ssl_set_max_send_fragment_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
