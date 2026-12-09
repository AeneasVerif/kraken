/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Spec for `sc_check_sub_art` (`Sundance.Spec.Check.sc_check_sub_art`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Bitblast.Ref

@[expose] public section

/-- FrameCalc contract for `sc_check_sub_art(state_ptr, step_idx)`:
routes STRICTLY by `StepOp.subArt` (`0x0088`, `flags = 0`, `AuxSubKind.bvp1_32`, NEVER by
`"BVP1"` magic sniffing!), verifies 1-to-1 structural equivalence between `PROB`'s 47-op BV DAG
and `BVP1(32)`, invokes verified `bbCoreFns` (`bv_validate`, `bv_init_workspace`,
`bv_eval_program`, `bv_coi_mark`, `bv_dimacs_write`) + verified `lrat_check_bytes`, and
establishes `StepConclSound` via `BvArtBridge` + `StepSound.subArt_sound`. -/
def scCheckSubArtSpec : Spec [i64, i64] [i64] :=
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
          (∃ (step : DecodedStep) (args : SubArtArgs) (bvExpr : BVLogicalExpr),
            cert.steps[stepIdx.toNat]? = some step ∧
            step.hdr.opc = StepOp.subArt.toUInt16 ∧
            routeAuxSubKind step.hdr.opc step.hdr.flags = some .bvp1_32 ∧
            step.subArtArgs? = some args ∧
            BVProg.parse (sliceBytes cert.aux args.progOff args.progLen) = some bvExpr ∧
            bvExpr.Unsat) ∧
          StepConclSound prob cert factTerms stepIdx.toNat) →
        Q (rc, ⟨⟩) m'

end

public section

theorem scCheckSubArtSpec_xfree : scCheckSubArtSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Spec.Check
