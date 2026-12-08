/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_validate_prob` (`Sundance.Spec.Check.sc_validate_prob`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- FrameCalc contract for `sc_validate_prob(state_ptr, prob_ptr, prob_len)`:
validates the 64B `CPC1` `PROB` header, section bounds, and strict topological DAG
well-formedness (`ProbDagWf`). Leaves `probBytes` untouched; returns `rc ∈ {0, 1}`. -/
def scValidateProbSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨statePtr, probPtr, probLen, ⟨⟩⟩ m Q _X =>
    ∃ (st : SundanceStateView) (probBytes : List UInt8) (R : Mem 64 → Prop),
      probLen.toNat = probBytes.length ∧
      probPtr.toNat + probBytes.length < 2 ^ 64 ∧
      (SundanceStateAt statePtr st ⋆ bytes probPtr probBytes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : SundanceStateView) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt statePtr st' ⋆ bytes probPtr probBytes ⋆ R) m' →
        (rc = 1#64 →
          ∃ prob : SundanceProb,
            decodeProbBytes? probBytes = some prob ∧
            ProbDagWf prob ∧
            st'.probPtr = probPtr ∧
            st'.probLen = probLen ∧
            st'.nProbNodes.toNat = prob.nodes.size) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scValidateProbSpec_xfree : scValidateProbSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
