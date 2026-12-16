/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.Basic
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
# FrameCalc WP Proof of `bssl_bio_mem_bwrite_ex`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_bio_mem_bwrite_ex` against `bsslBioMemBwriteExSpec`. -/
public theorem bssl_bio_mem_bwrite_ex_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hBwrite : Γ.Has "bssl_bio_mem_bwrite" (bsslBioMemBwriteSpec ro)) :
    ∀ xs m Q X, bsslBioMemBwriteExSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_mem_bwrite_ex_body xs m Q X := by
  rintro ⟨b, inPtr, inl, wrPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_bio_mem_bwrite_ex_body, bsslBioMemBwriteExSpec] at hpre ⊢
  by_cases hw0 : wrPtr = 0#64
  · subst hw0; rw [ite_eq_left rfl] at hpre
    by_cases hbig : 2147483647 < inl.toNat
    · rw [ite_eq_left hbig] at hpre; sym => fsteps
    · rw [ite_eq_right hbig] at hpre; sym => fsteps; tactic =>
        refine wpRoInd_call_m hBwrite (bsslBioMemBwriteSpec_mono hpre fun ⟨rc, ⟨⟩⟩ m1 hq => ?_)
        dsimp only at hq
        by_cases hlt : rc.slt 0#32
        · rw [ite_eq_left hlt] at hq; sym => fsteps
        · rw [ite_eq_right hlt] at hq; sym => fsteps
  · rw [ite_eq_right hw0] at hpre; rcases hpre with ⟨R0, hm0r, hcont⟩
    have hm0c := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf) hm0r
    rw [sep_ex_l] at hm0c; obtain ⟨oldW, hm0⟩ := hm0c
    rw [FC.cell_i64_eq] at hm0; clear hm0r
    by_cases hbig : 2147483647 < inl.toNat
    · sym => fsteps; tactic =>
        rename_i m0 hm0'; have hc := hcont m0 (by fperm hm0'); rw [ite_eq_left hbig] at hc; exact hc
    · sym => fsteps; tactic =>
        rename_i m0 hm0'; have hc := hcont m0 (by fperm hm0'); rw [ite_eq_right hbig] at hc
        refine wpRoInd_call_m hBwrite (bsslBioMemBwriteSpec_mono hc fun ⟨rc, ⟨⟩⟩ m1 hq => ?_)
        dsimp only at hq
        by_cases hlt : rc.slt 0#32
        · rw [ite_eq_left hlt] at hq; sym => fsteps
        · rw [ite_eq_right hlt] at hq; rcases hq with ⟨R1, hm1, hQ2⟩
          sym => fsteps; tactic => rename_i m2 hm2; fperm hm2

#assert_std3 bssl_bio_mem_bwrite_ex_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
