/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_lits_release` (`Proofs.Aig.bv_lits_release`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

open scoped LeanQbe.T.C0Grind

/-- WP soundness proof for `bv_lits_release` against `bvLitsReleaseSpec`. -/
public theorem bv_lits_release_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsReleaseSpec xs m Q X → Func.wp Γ bv_lits_release_body xs m Q X := by
  rintro ⟨h, mark, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  have hhdr : { hdr with lits_len := hdr.lits_len } = hdr := by cases hdr; rfl
  sym =>
    fsteps
    · ftactic =>
        split
        · framecalc
        · exfalso; c0_grind
    · ftactic =>
        split
        · exfalso; c0_grind
        · rw [hhdr]; exact hm

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
