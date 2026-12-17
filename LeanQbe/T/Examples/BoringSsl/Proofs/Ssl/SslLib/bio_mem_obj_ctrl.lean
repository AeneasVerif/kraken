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
# FrameCalc V2.9 WP Proof of `bio_mem_obj_ctrl`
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

/-- WP soundness proof for `bio_mem_obj_ctrl` against `bioMemObjCtrlSpec`. -/
public theorem bio_mem_obj_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {memCtrlSpec : Spec [i64, i32, i64, i64] [i64]}
    (hCtrl : Γ.Has "bssl_bio_mem_ctrl" memCtrlSpec)
    (hCtrlMono : memCtrlSpec.Mono) :
    ∀ xs m Q X, bioMemObjCtrlSpec memCtrlSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bio_mem_obj_ctrl_body xs m Q X := by
  rintro ⟨b, cmd, larg, parg, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bio_mem_obj_ctrl_body, bioMemObjCtrlSpec] at hpre ⊢
  by_cases hb : b = 0#64
  · subst hb; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hb] at hpre; rcases hpre with ⟨bio, R, hm, hrest⟩
    rw [bsslBio_At_eq_cells] at hm
    by_cases h8 : cmd = 8#32
    · subst h8; rw [ite_eq_left rfl] at hrest; sym => fsteps
    · rw [ite_eq_right h8] at hrest
      by_cases hp : bio.ptr = 0#64
      · rw [ite_eq_left hp] at hrest; sym => fsteps
      · rw [ite_eq_right hp] at hrest
        by_cases h9 : cmd = 9#32
        · subst h9; rw [ite_eq_left rfl] at hrest
          sym =>
            fsteps; ftactic =>
              rename_i m1 hm1
              have hm1' : (Eq (({ bio with shutdown := BitVec.setWidth 32 larg }).At b) ⋆
                  R) m1 := by
                rw [bsslBio_At_eq_cells]; fperm hm1
              exact FC.Head.head_wpRoInd_call_ret rfl rfl
                (hCtrl _ m1 Q X (hCtrlMono _ _ _ _ _ _ (fun _ _ h => h)
                  (fun _ _ _ _ hf => False.elim hf) (hrest m1 hm1')))
        · rw [ite_eq_right h9] at hrest
          sym =>
            fsteps; ftactic =>
              exact FC.Head.head_wpRoInd_call_ret rfl rfl
                (hCtrl _ m Q X (hCtrlMono _ _ _ _ _ _ (fun _ _ h => h)
                  (fun _ _ _ _ hf => False.elim hf) hrest))

#assert_std3 bio_mem_obj_ctrl_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
