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
# FrameCalc V2.9 WP Proof of `bssl_ssl_get_shutdown`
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

private theorem bv8_zext32_eq_1_sd (b : BitVec 8) :
    (BitVec.setWidth 32 b = 1#32) ↔ (b = 1#8) := by revert b; decide

/-- WP soundness proof for `bssl_ssl_get_shutdown` against `bsslSslGetShutdownSpec`. -/
public theorem bssl_ssl_get_shutdown_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslSslGetShutdownSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_get_shutdown_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_get_shutdown_body, bsslSslGetShutdownSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hQ⟩
    by_cases hw : ssl.write_shutdown = 1#8
    · have hw32 : BitVec.setWidth 32 ssl.write_shutdown = 1#32 := (bv8_zext32_eq_1_sd _).mpr hw
      by_cases hr : ssl.read_shutdown = 1#8
      · have hr32 : BitVec.setWidth 32 ssl.read_shutdown = 1#32 := (bv8_zext32_eq_1_sd _).mpr hr
        simp only [hw, hr, ↓reduceIte] at hQ; sym => fsteps
      · have hr32 : BitVec.setWidth 32 ssl.read_shutdown ≠ 1#32 :=
          fun h => hr ((bv8_zext32_eq_1_sd _).mp h)
        simp only [hw, hr, ↓reduceIte] at hQ; sym => fsteps
    · have hw32 : BitVec.setWidth 32 ssl.write_shutdown ≠ 1#32 :=
        fun h => hw ((bv8_zext32_eq_1_sd _).mp h)
      by_cases hr : ssl.read_shutdown = 1#8
      · have hr32 : BitVec.setWidth 32 ssl.read_shutdown = 1#32 := (bv8_zext32_eq_1_sd _).mpr hr
        simp only [hw, hr, ↓reduceIte] at hQ; sym => fsteps
      · have hr32 : BitVec.setWidth 32 ssl.read_shutdown ≠ 1#32 :=
          fun h => hr ((bv8_zext32_eq_1_sd _).mp h)
        simp only [hw, hr, ↓reduceIte] at hQ; sym => fsteps

#assert_std3 bssl_ssl_get_shutdown_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
