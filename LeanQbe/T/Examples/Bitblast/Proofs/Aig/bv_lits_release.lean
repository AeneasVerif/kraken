/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_lits_release` (`Proofs.Aig.bv_lits_release`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.Aig

attribute [local framecalc] bvHdrMem_eq_bytes

private theorem bv_lits_release_hdr_eq (hdr : BVHdrState) :
    { hdr with lits_len := hdr.lits_len } = hdr := by
  cases hdr; rfl

/-- WP soundness proof for `bv_lits_release` against `bvLitsReleaseSpec`. -/
public theorem bv_lits_release_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsReleaseSpec xs m Q X → Func.wp Γ bv_lits_release_body xs m Q X := by
  rintro ⟨h, mark, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  rw [Func.wp]
  delta bv_lits_release_body
  sym =>
    fsteps
    · ftactic =>
        first
        | rw [aig_ite_t hc]
        | rw [aig_ite_f hc, bv_lits_release_hdr_eq hdr]
        framecalc
    · ftactic =>
        first
        | rw [aig_ite_t hc]
        | rw [aig_ite_f hc, bv_lits_release_hdr_eq hdr]
        framecalc

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
