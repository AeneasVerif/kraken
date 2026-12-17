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
# FrameCalc V2.9 WP Proof of `bio_mem_obj_bgets`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

private theorem bmog_clear_0f (x : BitVec 32) :
    (x &&& 4294967280#32) = x &&& ~~~0x0f#32 := rfl

private theorem bmog_or_09 (x : BitVec 32) : (x ||| 1#32 ||| 8#32) = x ||| 0x09#32 := by
  rw [BitVec.or_assoc]; rfl

/-- WP soundness proof for `bio_mem_obj_bgets` against `bioMemObjBgetsSpec`. -/
public theorem bio_mem_obj_bgets_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {memBgetsSpec : Spec [i64, i64, i32] [i32]}
    (hBgets : Γ.Has "bssl_bio_mem_bgets" memBgetsSpec)
    (hBgetsMono : memBgetsSpec.Mono) :
    ∀ xs m Q X, bioMemObjBgetsSpec memBgetsSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bio_mem_obj_bgets_body xs m Q X := by
  rintro ⟨b, outPtr, len, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bio_mem_obj_bgets_body, bioMemObjBgetsSpec] at hpre ⊢
  by_cases hb : b = 0#64
  · subst hb; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hb] at hpre; rcases hpre with ⟨bio, R, hm, hrest⟩
    rw [bsslBio_At_eq_cells] at hm
    by_cases hp : bio.ptr = 0#64
    · sym =>
        fsteps; ftactic =>
          rename_i m0 hm0
          have h0 := hrest m0 (by rw [bsslBio_At_eq_cells]; rw [bmog_clear_0f] at hm0; fperm hm0)
          rw [ite_eq_left hp] at h0; exact h0
    · sym =>
        fsteps; ftactic =>
          rename_i m0 hm0
          have h0 := hrest m0 (by rw [bsslBio_At_eq_cells]; rw [bmog_clear_0f] at hm0; fperm hm0)
          rw [ite_eq_right hp] at h0
          refine wpRoInd_call_m hBgets
            (hBgetsMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) h0)
          rintro ⟨rc, ⟨⟩⟩ m1 h1
          by_cases hneg : rc.slt 0#32 = true
          · rw [ite_eq_left hneg] at h1; rcases h1 with ⟨bio1, bm, R1, hm1, hQ⟩
            rw [bsslBio_At_eq_cells] at hm1
            by_cases heof : bm.eof = 0#32
            · by_cases hbuf : bm.buf = 0#64
              · rw [ite_eq_right (by intro h; exact h.2.1 hbuf)] at hQ; sym => fsteps
              · by_cases hrd : bm.rd = bm.wr
                · rw [ite_eq_left ⟨heof, hbuf, hrd⟩] at hQ
                  sym => fsteps; ftactic =>
                    rename_i m2 hm2
                    rw [bsslBio_At_eq_cells, ← bmog_or_09]; fperm hm2
                · rw [ite_eq_right (by intro h; exact hrd h.2.2)] at hQ; sym => fsteps
            · rw [ite_eq_right (by intro h; exact heof h.1)] at hQ; sym => fsteps
          · rw [ite_eq_right hneg] at h1; sym => fsteps

#assert_std3 bio_mem_obj_bgets_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
