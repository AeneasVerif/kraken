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
# FrameCalc V2.9 WP Proof of `bssl_ssl_accept`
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

private theorem bv8_zext32_eq_2_iff (b : BitVec 8) :
    (BitVec.setWidth 32 b = 2#32) ↔ (b = 2#8) := by revert b; decide

/-- WP soundness proof for `bssl_ssl_accept` against `bsslSslAcceptSpec`. -/
public theorem bssl_ssl_accept_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {doHsSpec : Spec [i64] [i32]}
    (hDoHs : Γ.Has "bssl_ssl_do_handshake" doHsSpec)
    (hDoHsMono : doHsSpec.Mono) :
    ∀ xs m Q X, bsslSslAcceptSpec doHsSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_accept_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_accept_body, bsslSslAcceptSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hrest⟩
    by_cases hm2 : ssl.mode_set = 2#8
    · rw [ite_eq_right (by simp [hm2])] at hrest
      have hm2' : BitVec.setWidth 32 ssl.mode_set = 2#32 := (bv8_zext32_eq_2_iff _).mpr hm2
      sym => fsteps; ftactic =>
        exact FC.Head.head_wpRoInd_call_ret rfl rfl
          (hDoHs _ m Q X (hDoHsMono _ _ _ _ _ _ (fun _ _ h => h)
            (fun _ _ _ _ hf => False.elim hf) hrest))
    · rw [ite_eq_left hm2] at hrest
      have hm2' : BitVec.setWidth 32 ssl.mode_set ≠ 2#32 :=
        fun h => hm2 ((bv8_zext32_eq_2_iff _).mp h)
      sym => fsteps

#assert_std3 bssl_ssl_accept_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
