/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_enter_dense_mode` (`Proofs.Dense.kissat_enter_dense_mode`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Src.Dense

/-- Framed WP soundness proof for `kissat_enter_dense_mode`. -/
public theorem kissat_enter_dense_mode_wp_framed (Γ : Env)
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hEx : Γ.Has "kissat_enter_dense_mode_extended" (enterDenseExSpecWith HFr ExtRel F)) :
    ∀ a m Q X, enterDenseSpecWith HFr ExtRel F a m Q X →
      Func.wp Γ kissat_enter_dense_mode_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hoom, hm, hQ⟩
  unfold Func.wp kissat_enter_dense_mode_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hEx _ m _ X ?_)
      dsimp only [enterDenseExSpecWith, vals, Arg.val]
      exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hoom, hm, hQ⟩

/-- Unframed small-footprint WP soundness proof for `kissat_enter_dense_mode`. -/
public theorem kissat_enter_dense_mode_wp (Γ : Env)
    (hEx : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec) :
    ∀ a m Q X, enterDenseModeSpec a m Q X →
      Func.wp Γ kissat_enter_dense_mode_body a m Q X :=
  fun a m Q X hs =>
    kissat_enter_dense_mode_wp_framed Γ DenseHdrFrame M6ExtW2aRel denseEmpFrame
      (fun a' m' Q' X' hs' =>
        hEx a' m' Q' X' (enterDenseExSpecWith_le_spec a' m' Q' X' hs'))
      a m Q X (enterDenseSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
