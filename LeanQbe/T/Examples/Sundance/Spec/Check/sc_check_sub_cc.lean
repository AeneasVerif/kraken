/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_check_sub_cc` (`Sundance.Spec.Check.sc_check_sub_cc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.GrindCheckers

@[expose] public section

/-- FrameCalc contract for `sc_check_sub_cc(state_ptr, step_idx)`:
dispatches `StepOp.subCc` (`0x0082`, `AuxSubKind.cc01`), verifies that the `CC01` slice in
`CERT.AUX` corresponds to the negated UF conflict clause, invokes verified `cc_solve_bytes`
with `cert_len = 0`, and establishes `StepConclSound` via `subCc_clause_sound`. -/
def scCheckSubCcSpec : Spec [i64, i64] [i64] :=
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
          (∃ (step : DecodedStep) (ps : List (BitVec 32)),
            cert.steps[stepIdx.toNat]? = some step ∧
            routeAuxSubKind step.hdr.opc step.hdr.flags = some .cc01 ∧
            CC.CcCheckValid ps) ∧
          StepConclSound prob cert factTerms stepIdx.toNat) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scCheckSubCcSpec_xfree : scCheckSubCcSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
