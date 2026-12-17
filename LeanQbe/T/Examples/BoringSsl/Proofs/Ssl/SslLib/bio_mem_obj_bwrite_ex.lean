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
# FrameCalc V2.9 WP Proof of `bio_mem_obj_bwrite_ex`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bio_mem_obj_bwrite_ex` against `bioMemObjBwriteExSpec`. -/
public theorem bio_mem_obj_bwrite_ex_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {bwriteSpec : Spec [i64, i64, i32] [i32]}
    (hBwrite : Γ.Has "bio_mem_obj_bwrite" bwriteSpec)
    (hBwriteMono : bwriteSpec.Mono) :
    ∀ xs m Q X, bioMemObjBwriteExSpec bwriteSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bio_mem_obj_bwrite_ex_body xs m Q X := by
  rintro ⟨b, inPtr, len, wrPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bio_mem_obj_bwrite_ex_body, bioMemObjBwriteExSpec] at hpre ⊢
  by_cases hwr : wrPtr = 0#64
  · subst hwr; rw [ite_eq_left rfl] at hpre
    by_cases hbig : (2147483647#64 : BitVec 64).ult len = true
    · rw [ite_eq_left hbig] at hpre
      have hbigN : 2147483647 < len.toNat := by simpa [BitVec.ult] using hbig
      sym => fsteps
    · rw [ite_eq_right hbig] at hpre
      have hsmN : len.toNat ≤ 2147483647 := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hbig; omega
      sym =>
        fsteps; ftactic =>
          refine wpRoInd_call_m hBwrite
            (hBwriteMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hpre)
          rintro ⟨rc, ⟨⟩⟩ m1 h1
          by_cases hneg : rc.slt 0#32 = true
          · rw [ite_eq_left hneg] at h1; sym => fsteps
          · rw [ite_eq_right hneg] at h1; sym => fsteps
  · rw [ite_eq_right hwr] at hpre; rcases hpre with ⟨oldWr, R, hm, hrest⟩
    by_cases hbig : (2147483647#64 : BitVec 64).ult len = true
    · have hbigN : 2147483647 < len.toNat := by simpa [BitVec.ult] using hbig
      sym =>
        fsteps; ftactic =>
          rename_i m0 hm0
          have h0 := hrest m0 (by fperm hm0)
          rw [ite_eq_left hbig] at h0; exact h0
    · have hsmN : len.toNat ≤ 2147483647 := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hbig; omega
      sym =>
        fsteps; ftactic =>
          rename_i m0 hm0
          have h0 := hrest m0 (by fperm hm0)
          rw [ite_eq_right hbig] at h0
          refine wpRoInd_call_m hBwrite
            (hBwriteMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) h0)
          rintro ⟨rc, ⟨⟩⟩ m1 h1
          by_cases hneg : rc.slt 0#32 = true
          · rw [ite_eq_left hneg] at h1; sym => fsteps
          · rw [ite_eq_right hneg] at h1; rcases h1 with ⟨wcur, R1, hm1, hQ⟩
            sym => fsteps; ftactic =>
              rename_i m2 hm2; fperm hm2

#assert_std3 bio_mem_obj_bwrite_ex_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
