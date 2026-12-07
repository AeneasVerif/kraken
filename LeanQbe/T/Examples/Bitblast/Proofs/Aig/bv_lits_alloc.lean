/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_lits_alloc` (`Proofs.Aig.bv_lits_alloc`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.Aig

attribute [local framecalc] bvHdrMem_eq_bytes

/-- WP soundness proof for `bv_lits_alloc` against `bvLitsAllocSpec`. -/
public theorem bv_lits_alloc_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsAllocSpec xs m Q X → Func.wp Γ bv_lits_alloc_body xs m Q X := by
  rintro ⟨h, count, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  rw [Func.wp]
  delta bv_lits_alloc_body
  sym =>
    fsteps
    · ftactic =>
        have hhdr : { hdr with oom := hdr.oom } = hdr := by cases hdr; rfl
        rw [aig_ite_f (fun ⟨h0, _⟩ => hc h0)] at hQ
        dsimp only at hQ
        rw [aig_ite_t (by bv_omega : hdr.oom ≠ 0#32), hhdr] at hQ
        exact hQ m hm
    · ftactic =>
        rw [aig_ite_f (by bv_omega)] at hQ
        dsimp only at hQ
        rw [aig_ite_f (by bv_omega)] at hQ
        apply hQ
        framecalc
    · ftactic =>
        rw [aig_ite_f (by bv_omega)] at hQ
        dsimp only at hQ
        rw [aig_ite_f (by bv_omega)] at hQ
        apply hQ
        framecalc
    · ftactic =>
        rw [aig_ite_t (by bv_omega)] at hQ
        rw [show (hdr.lits_len.setWidth 64).setWidth 32 = hdr.lits_len by bv_omega]
        apply hQ
        framecalc

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
