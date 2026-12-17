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
# FrameCalc V2.9 WP Proof of `bssl_ssl_in_init`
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem bv8_zext32_eq_1_iff (b : BitVec 8) :
    (BitVec.setWidth 32 b = 1#32) ↔ (b = 1#8) := by revert b; decide

/-- WP soundness proof for `bssl_ssl_in_init` against `bsslSslInInitSpec`. -/
public theorem bssl_ssl_in_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslSslInInitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_in_init_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_in_init_body, bsslSslInInitSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hQ⟩
    dsimp only [sslInInitVal] at hQ
    by_cases hm0 : ssl.mode_set = 0#8
    · rw [ite_eq_left hm0] at hQ
      have hm0' : BitVec.setWidth 32 ssl.mode_set = 0#32 := by rw [hm0]; decide
      sym => fsteps
    · rw [ite_eq_right hm0] at hQ
      have hm0Ne : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
      by_cases hbuf : ssl.write_buf_off.ult ssl.write_buf_len = true ∧
          ssl.srv.hs.in_handshake ≠ 0#8
      · rw [ite_eq_left hbuf] at hQ
        have hlt : ssl.write_buf_off.toNat < ssl.write_buf_len.toNat := by
          simpa [BitVec.ult] using hbuf.1
        have hih : BitVec.setWidth 32 ssl.srv.hs.in_handshake ≠ 0#32 :=
          (bv8_zext32_ne_zero _).mpr hbuf.2
        sym => fsteps
      · rw [ite_eq_right hbuf] at hQ
        by_cases hltB : ssl.write_buf_off.ult ssl.write_buf_len = true
        · have hlt : ssl.write_buf_off.toNat < ssl.write_buf_len.toNat := by
            simpa [BitVec.ult] using hltB
          have hih0 : ssl.srv.hs.in_handshake = 0#8 :=
            Classical.byContradiction fun hne => hbuf ⟨hltB, hne⟩
          have hihZ : BitVec.setWidth 32 ssl.srv.hs.in_handshake = 0#32 := by rw [hih0]; decide
          by_cases hm1 : ssl.mode_set = 1#8
          · rw [ite_eq_left hm1] at hQ
            have hm1' : BitVec.setWidth 32 ssl.mode_set = 1#32 := (bv8_zext32_eq_1_iff _).mpr hm1
            by_cases hst : ssl.srv.hs.state = 14#32
            · simp only [hst, ne_eq, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
            · simp only [ne_eq, hst, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps
          · rw [ite_eq_right hm1] at hQ
            have hm1' : BitVec.setWidth 32 ssl.mode_set ≠ 1#32 :=
              fun h => hm1 ((bv8_zext32_eq_1_iff _).mp h)
            by_cases hst : ssl.srv.srv_state = 5#32
            · simp only [hst, ne_eq, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
            · simp only [ne_eq, hst, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps
        · have hge : ssl.write_buf_len.toNat ≤ ssl.write_buf_off.toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hltB; omega
          by_cases hm1 : ssl.mode_set = 1#8
          · rw [ite_eq_left hm1] at hQ
            have hm1' : BitVec.setWidth 32 ssl.mode_set = 1#32 := (bv8_zext32_eq_1_iff _).mpr hm1
            by_cases hst : ssl.srv.hs.state = 14#32
            · simp only [hst, ne_eq, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
            · simp only [ne_eq, hst, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps
          · rw [ite_eq_right hm1] at hQ
            have hm1' : BitVec.setWidth 32 ssl.mode_set ≠ 1#32 :=
              fun h => hm1 ((bv8_zext32_eq_1_iff _).mp h)
            by_cases hst : ssl.srv.srv_state = 5#32
            · simp only [hst, ne_eq, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
            · simp only [ne_eq, hst, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps

#assert_std3 bssl_ssl_in_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
