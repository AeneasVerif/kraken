/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.Basic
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
# FrameCalc WP Proof of `bssl_bio_mem_ctrl`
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

/-- WP soundness proof for `bssl_bio_mem_ctrl` against `bsslBioMemCtrlSpec`. -/
public theorem bssl_bio_mem_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslBioMemCtrlSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_mem_ctrl_body xs m Q X := by
  rintro ⟨b, cmd, larg, parg, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_bio_mem_ctrl_body, bsslBioMemCtrlSpec] at hpre ⊢
  by_cases hb : b = 0#64
  · subst hb; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hb] at hpre; rcases hpre with ⟨bio, R, hm, hrest⟩
    rw [bioMem_At_eq_cells] at hm
    by_cases h1 : cmd = 1#32
    · subst h1; rw [ite_eq_left rfl] at hrest; sym => fsteps; tactic =>
        rename_i m' hm'; rw [bioMem_At_eq_cells]; fperm hm'
    · rw [ite_eq_right h1] at hrest
      by_cases h2 : cmd = 2#32
      · subst h2; rw [ite_eq_left rfl] at hrest
        by_cases hw : bio.wr = bio.rd
        · by_cases he : bio.eof = 0#32
          · simp only [hw, he, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hrest
            sym => fsteps
          · simp only [hw, he, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hrest
            sym => fsteps
        · simp only [hw, false_and, ↓reduceIte] at hrest; sym => fsteps
      · rw [ite_eq_right h2] at hrest
        by_cases h9 : cmd = 9#32
        · subst h9; rw [ite_eq_left rfl] at hrest; sym => fsteps; tactic =>
            rename_i m' hm'; rw [bioMem_At_eq_cells]; fperm hm'
        · rw [ite_eq_right h9] at hrest
          by_cases h10 : cmd = 10#32
          · subst h10; rw [ite_eq_left rfl] at hrest
            by_cases hlt : bio.wr.ult bio.rd
            · rw [ite_eq_left hlt] at hrest; sym => fsteps
            · rw [ite_eq_right hlt] at hrest; sym => fsteps
          · rw [ite_eq_right h10] at hrest
            by_cases h11 : cmd = 11#32
            · subst h11; rw [ite_eq_left rfl] at hrest; sym => fsteps
            · rw [ite_eq_right h11] at hrest; sym => fsteps

#assert_std3 bssl_bio_mem_ctrl_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
