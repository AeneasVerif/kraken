/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_lits_alloc` (`Proofs.Aig.bv_lits_alloc`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

open scoped LeanQbe.T.C0Grind

/-- WP soundness proof for `bv_lits_alloc` against `bvLitsAllocSpec`. -/
public theorem bv_lits_alloc_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsAllocSpec xs m Q X → Func.wp Γ bv_lits_alloc_body xs m Q X := by
  rintro ⟨h, count, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  have hhdr : { hdr with oom := hdr.oom } = hdr := by cases hdr; rfl
  sym =>
    fsteps
    · ftactic =>
        split at hQ
        · exfalso; c0_grind
        · dsimp only at hQ; split at hQ
          · rw [hhdr] at hQ; exact hQ m hm
          · exfalso; c0_grind
    · ftactic =>
        split at hQ
        · exfalso; c0_grind
        · dsimp only at hQ; split at hQ
          · exfalso; c0_grind
          · apply hQ; framecalc
    · ftactic =>
        split at hQ
        · exfalso; c0_grind
        · dsimp only at hQ; split at hQ
          · exfalso; c0_grind
          · apply hQ; framecalc
    · ftactic =>
        split at hQ
        · rw [show (hdr.lits_len.setWidth 64).setWidth 32 = hdr.lits_len by c0_grind]
          apply hQ; framecalc
        · exfalso; c0_grind

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
