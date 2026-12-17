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
# FrameCalc V2.9 WP Proof of `bio_mem_obj_destroy`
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

/-- WP soundness proof for `bio_mem_obj_destroy` against `bioMemObjDestroySpec`. -/
public theorem bio_mem_obj_destroy_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bioMemObjDestroySpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bio_mem_obj_destroy_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bio_mem_obj_destroy_body, bioMemObjDestroySpec] at hpre ⊢
  by_cases hb : b = 0#64
  · subst hb; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right hb] at hpre; rcases hpre with ⟨bio, R, hm, hQ⟩
    rw [bsslBio_At_eq_cells] at hm
    sym => fsteps_nogrp; ftactic =>
      rename_i m' hm'; rw [bsslBio_At_eq_cells]; fperm hm'

#assert_std3 bio_mem_obj_destroy_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
