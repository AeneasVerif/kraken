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
# FrameCalc V2.9 WP Proof of `bssl_ssl_pending`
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

/-- WP soundness proof for `bssl_ssl_pending` against `bsslSslPendingSpec`. -/
public theorem bssl_ssl_pending_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslSslPendingSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_pending_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_pending_body, bsslSslPendingSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hQ⟩
    by_cases hle : ssl.app_buf_len.ule ssl.app_buf_off = true
    · rw [ite_eq_left hle] at hQ
      have hleN : ssl.app_buf_len.toNat ≤ ssl.app_buf_off.toNat := by simpa [BitVec.ule] using hle
      sym => fsteps
    · rw [ite_eq_right hle] at hQ
      have hltN : ssl.app_buf_off.toNat < ssl.app_buf_len.toNat := by
        simp only [BitVec.ule, decide_eq_true_eq] at hle; omega
      by_cases hbig : (2147483647#64 : BitVec 64).ult (ssl.app_buf_len - ssl.app_buf_off) = true
      · rw [ite_eq_left hbig] at hQ
        have hbigN : 2147483647 < (ssl.app_buf_len - ssl.app_buf_off).toNat := by
          simpa [BitVec.ult] using hbig
        sym => fsteps
      · rw [ite_eq_right hbig] at hQ
        have hsmN : (ssl.app_buf_len - ssl.app_buf_off).toNat ≤ 2147483647 := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hbig; omega
        sym => fsteps

#assert_std3 bssl_ssl_pending_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
