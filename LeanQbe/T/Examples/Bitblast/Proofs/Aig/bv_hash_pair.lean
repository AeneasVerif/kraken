/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_hash_pair
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_hash_pair` (`Proofs.Aig.bv_hash_pair`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

/-- WP soundness proof for `bv_hash_pair` against `bvHashPairSpec`. -/
public theorem bv_hash_pair_wp (Γ : Env) :
    ∀ xs m Q X, bvHashPairSpec xs m Q X → Func.wp Γ bv_hash_pair_body xs m Q X := by
  rintro ⟨lhs, rhs, ⟨⟩⟩ m Q X hQ
  rw [Func.wp]
  delta bv_hash_pair_body
  sym => fsteps

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
