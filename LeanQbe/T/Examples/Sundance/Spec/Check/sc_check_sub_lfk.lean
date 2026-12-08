/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_check_sub_lfk` (`Sundance.Spec.Check.sc_check_sub_lfk`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- FrameCalc contract for `sc_check_sub_lfk(state_ptr, step_idx)`:
dispatches `StepOp.subLfk` (`0x0084`):
- `flags = 0` (`AuxSubKind.lfk1`): calls verified `lfk_check_bytes` (`LfkUnsatWitness`),
- `flags = 1` (`AuxSubKind.ord1`): calls verified `order_check_unsat_bytes` (`OrderUnsatWitness`),
and establishes `StepConclSound` over `Int` or `M.R`. -/
def scCheckSubLfkSpec : Spec [i64, i64] [i64] :=
  fun ⟨statePtr, stepIdx, ⟨⟩⟩ m Q _X =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32)) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      stepIdx.toNat = st.curStep.toNat ∧
      stepIdx.toNat < cert.steps.size ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
        (rc = 1#64 →
          (∃ (step : DecodedStep) (pws : List (BitVec 64)),
            cert.steps[stepIdx.toNat]? = some step ∧
            ((routeAuxSubKind step.hdr.opc step.hdr.flags = some .lfk1 ∧ LfkUnsatWitness pws) ∨
             (routeAuxSubKind step.hdr.opc step.hdr.flags = some .ord1 ∧
               OrderUnsatWitness pws))) ∧
          StepConclSound prob cert factTerms stepIdx.toNat) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scCheckSubLfkSpec_xfree : scCheckSubLfkSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
