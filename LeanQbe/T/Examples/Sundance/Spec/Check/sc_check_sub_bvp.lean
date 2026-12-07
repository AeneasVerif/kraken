/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_check_sub_bvp` (`Sundance.Spec.Check.sc_check_sub_bvp`)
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

/-- FrameCalc contract for `sc_check_sub_bvp(state_ptr, step_idx)`:
routes STRICTLY by `StepOp.subBvp` (`0x0085`, `AuxSubKind.bvp1_64`, NEVER by `"BVP1"` magic
sniffing!), calls verified `bvpoly_check_bytes` (`BvPolyValid`), and establishes
`StepConclSound` via `subBvp_eq_sound` / `subBvp_unsat_sound`. -/
def scCheckSubBvpSpec : Spec [i64, i64] [i64] :=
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
          (∃ (step : DecodedStep) (p : BvPoly.BvPolyProb),
            cert.steps[stepIdx.toNat]? = some step ∧
            step.hdr.opc = StepOp.subBvp.toUInt16 ∧
            routeAuxSubKind step.hdr.opc step.hdr.flags = some .bvp1_64 ∧
            BvPoly.BvPolyValid p) ∧
          StepConclSound prob cert factTerms stepIdx.toNat) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scCheckSubBvpSpec_xfree : scCheckSubBvpSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
