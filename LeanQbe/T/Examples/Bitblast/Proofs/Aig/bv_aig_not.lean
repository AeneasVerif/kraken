/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_aig_not` (`Proofs.Aig.bv_aig_not`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

/-- WP soundness proof for `bv_aig_not` against `bvAigNotSpec`. -/
public theorem bv_aig_not_wp (Γ : Env) :
    ∀ xs m Q X, bvAigNotSpec xs m Q X → Func.wp Γ bv_aig_not_body xs m Q X := by
  rintro ⟨l, ⟨⟩⟩ m Q X hQ
  rw [Func.wp]
  sym => fsteps; ftactic => exact hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
