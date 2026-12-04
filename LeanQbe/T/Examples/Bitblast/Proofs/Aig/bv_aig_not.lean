/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bv_aig_not` (`Proofs.Aig.bv_aig_not`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

/-- WP soundness proof for `bv_aig_not` against `bvAigNotSpec`. -/
public theorem bv_aig_not_wp (Γ : Env) :
    ∀ xs m Q X, bvAigNotSpec xs m Q X → Func.wp Γ bv_aig_not_body xs m Q X := by
  rintro ⟨l, ⟨⟩⟩ m Q X hQ
  c0_hsteps
  exact hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
