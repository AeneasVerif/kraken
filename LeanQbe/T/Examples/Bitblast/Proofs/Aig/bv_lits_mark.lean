/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_lits_mark` (`Proofs.Aig.bv_lits_mark`)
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

/-- WP soundness proof for `bv_lits_mark` against `bvLitsMarkSpec`. -/
public theorem bv_lits_mark_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsMarkSpec xs m Q X → Func.wp Γ bv_lits_mark_body xs m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  rw [Func.wp]; delta bv_lits_mark_body
  sym => fsteps

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
