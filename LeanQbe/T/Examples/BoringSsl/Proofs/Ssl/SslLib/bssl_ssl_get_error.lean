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
# FrameCalc V2.9 WP Proof of `bssl_ssl_get_error`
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

set_option maxHeartbeats 400000 in
/-- WP soundness proof for `bssl_ssl_get_error` against `bsslSslGetErrorDirectSpec`. -/
public theorem bssl_ssl_get_error_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRr : Γ.Has "ssl_bio_retry_reason_to_error" sslBioRetryReasonToErrorSpec) :
    ∀ xs m Q X, bsslSslGetErrorDirectSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_get_error_body xs m Q X := by
  rintro ⟨sslPtr, retCode, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_get_error_body, bsslSslGetErrorDirectSpec] at hpre ⊢
  by_cases hpos : (0#32 : BitVec 32).slt retCode = true
  · rw [ite_eq_left hpos] at hpre; sym => fsteps
  · rw [ite_eq_right hpos] at hpre
    by_cases h0 : sslPtr = 0#64
    · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps
    · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hrest⟩
      by_cases herr : ssl.err_code ≠ 0#32 ∨ ssl.srv.hs.dead ≠ 0#8
      · rw [ite_eq_left herr] at hrest
        rcases herr with he | hd
        · sym => fsteps
        · have hd32 : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
          by_cases he : ssl.err_code = 0#32
          · sym => fsteps
          · sym => fsteps
      · rw [ite_eq_right herr] at hrest
        have he0 : ssl.err_code = 0#32 := Classical.byContradiction fun h => herr (Or.inl h)
        have hd0 : ssl.srv.hs.dead = 0#8 := Classical.byContradiction fun h => herr (Or.inr h)
        have hd32 : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd0]; decide
        by_cases hrc0 : retCode = 0#32
        · subst hrc0; rw [ite_eq_left rfl] at hrest
          by_cases hzr : ssl.rwstate = 6#32
          · rw [ite_eq_left hzr] at hrest; sym => fsteps
          · rw [ite_eq_right hzr] at hrest; sym => fsteps
        · rw [ite_eq_right hrc0] at hrest
          by_cases hrw2 : ssl.rwstate = 2#32
          · rw [ite_eq_left hrw2] at hrest
            by_cases hrb0 : ssl.rbio = 0#64
            · rw [ite_eq_left hrb0] at hrest; sym => fsteps
            · rw [ite_eq_right hrb0] at hrest; rcases hrest with ⟨bio, R1, hm1, hQ⟩
              clear hm; rw [bsslBio_At_eq_cells] at hm1
              dsimp only [bioFlagsToSslError] at hQ
              by_cases hsr : (bio.flags &&& 8#32) = 0#32
              · simp only [hsr, ne_eq, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
              · simp only [ne_eq, hsr, not_false_eq_true, ↓reduceIte] at hQ
                by_cases hf1 : (bio.flags &&& 1#32) = 0#32
                · simp only [hf1, not_true_eq_false, ↓reduceIte] at hQ
                  by_cases hf2 : (bio.flags &&& 2#32) = 0#32
                  · simp only [hf2, not_true_eq_false, ↓reduceIte] at hQ
                    by_cases hf4 : (bio.flags &&& 4#32) = 0#32
                    · simp only [hf4, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
                    · simp only [hf4, not_false_eq_true, ↓reduceIte] at hQ
                      sym => fsteps; ftactic =>
                        exact FC.Head.head_wpRoInd_call_ret rfl rfl (hRr _ m Q X hQ)
                  · simp only [hf2, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps
                · simp only [hf1, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps
          · rw [ite_eq_right hrw2] at hrest
            by_cases hrw3 : ssl.rwstate = 3#32
            · rw [ite_eq_left hrw3] at hrest
              by_cases hwb0 : ssl.wbio = 0#64
              · rw [ite_eq_left hwb0] at hrest; sym => fsteps
              · rw [ite_eq_right hwb0] at hrest; rcases hrest with ⟨bio, R1, hm1, hQ⟩
                clear hm; rw [bsslBio_At_eq_cells] at hm1
                dsimp only [bioFlagsToSslError] at hQ
                by_cases hsr : (bio.flags &&& 8#32) = 0#32
                · simp only [hsr, ne_eq, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
                · simp only [ne_eq, hsr, not_false_eq_true, ↓reduceIte] at hQ
                  by_cases hf2 : (bio.flags &&& 2#32) = 0#32
                  · simp only [hf2, not_true_eq_false, ↓reduceIte] at hQ
                    by_cases hf1 : (bio.flags &&& 1#32) = 0#32
                    · simp only [hf1, not_true_eq_false, ↓reduceIte] at hQ
                      by_cases hf4 : (bio.flags &&& 4#32) = 0#32
                      · simp only [hf4, not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
                      · simp only [hf4, not_false_eq_true, ↓reduceIte] at hQ
                        sym => fsteps; ftactic =>
                          exact FC.Head.head_wpRoInd_call_ret rfl rfl (hRr _ m Q X hQ)
                    · simp only [hf1, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps
                  · simp only [hf2, not_false_eq_true, ↓reduceIte] at hQ; sym => fsteps
            · rw [ite_eq_right hrw3] at hrest; sym => fsteps

#assert_std3 bssl_ssl_get_error_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
