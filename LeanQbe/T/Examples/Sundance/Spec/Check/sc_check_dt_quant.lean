/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_check_dt_quant` (`Sundance.Spec.Check.sc_check_dt_quant`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- FrameCalc contract for `sc_check_dt_quant(state_ptr, step_idx)`:
checks one algebraic datatype axiom (`0x00D0..0x00D8`: `dtSplit`, `dtInjective`, `dtClash`,
`dtCollapseSelector`, `dtCollapseTester`, `dtCycle`, `dtTesterSplit`, `dtConsEq`) OR one
quantifier/Skolem rule (`0x00C0..0x00C2`: `instantiate`, `skolemize`, `skolemIntro`) and
establishes `StepConclSound`. -/
def scCheckDtQuantSpec : Spec [i64, i64] [i64] :=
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
          (∃ step opc, cert.steps[stepIdx.toNat]? = some step ∧
            StepOp.ofUInt16? step.hdr.opc = some opc ∧
            (isDtStepOp opc = true ∨ isQuantStepOp opc = true)) ∧
          StepConclSound prob cert factTerms stepIdx.toNat) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scCheckDtQuantSpec_xfree : scCheckDtQuantSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
