/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_check_array` (`Sundance.Spec.Check.sc_check_array`)

100% theorem-free `[P-Spec]`-pure FrameCalc contract for `sc_check_array(state_ptr, step_idx)`
covering all four Theory-of-Arrays step opcodes (`0x00B0..0x00B3`: `arraysReadOverWrite`,
`arraysReadOverWriteContra`, `arraysReadOverWrite1` including `constArray` read collapse and
`select`/`store`/`constArray` congruence, and `arraysExt`).
`scCheckArraySpec_xfree` is proved in `Sundance.Proofs.Lib.ArrayBridges`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- FrameCalc contract for `sc_check_array(state_ptr, step_idx)`:
verifies one Theory-of-Arrays inference step (`0x00B0..0x00B3`: `arraysReadOverWrite`,
`arraysReadOverWriteContra`, `arraysReadOverWrite1` + `constArray` collapse + array congruence,
or `arraysExt`), leaves `CheckMem` unchanged, and establishes `StepConclSound`. -/
def scCheckArraySpec : Spec [i64, i64] [i64] :=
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
            (opc == .arraysReadOverWrite || opc == .arraysReadOverWriteContra ||
             opc == .arraysReadOverWrite1 || opc == .arraysExt) = true) ∧
          StepConclSound prob cert factTerms stepIdx.toNat) →
        Q (rc, ⟨⟩) m'

end

end LeanQbe.T.Examples.Sundance.Spec.Check
