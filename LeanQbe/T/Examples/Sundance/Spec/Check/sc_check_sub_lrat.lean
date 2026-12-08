/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_check_sub_lrat` (`Sundance.Spec.Check.sc_check_sub_lrat`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.LratBytes

@[expose] public section

/-- FrameCalc contract for `sc_check_sub_lrat(state_ptr, step_idx)`:
dispatches `StepOp.subLrat` (`0x0083`, `AuxSubKind.lrat`), checks `LitMap` + DIMACS clause
agreement against the verified premise `FactId`s, invokes verified `lrat_check_bytes`, and
establishes `StepRefutesProb` (hence `SundanceUnsat prob`) via `subLrat_sound`. -/
def scCheckSubLratSpec : Spec [i64, i64] [i64] :=
  fun ⟨statePtr, stepIdx, ⟨⟩⟩ m Q _X =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32)) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      stepIdx.toNat = st.curStep.toNat ∧
      stepIdx.toNat < cert.steps.size ∧
      activeScopesAt cert stepIdx.toNat = [] ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (litMapWs' : List (BitVec 32)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        litMapWs'.length = litMapWs.length →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs' ⋆ R) m' →
        (rc = 1#64 →
          (∃ (step : DecodedStep) (args : SubLratArgs) (cnf : CNF Nat),
            cert.steps[stepIdx.toNat]? = some step ∧
            routeAuxSubKind step.hdr.opc step.hdr.flags = some .lrat ∧
            step.subLratArgs? = some args ∧
            parseDimacs (sliceBytes cert.aux args.dimacsOff args.dimacsLen) = some cnf ∧
            cnf.Unsat) ∧
          StepRefutesProb prob cert factTerms stepIdx.toNat) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scCheckSubLratSpec_xfree : scCheckSubLratSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
