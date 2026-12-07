/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.StepSound
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem

/-!
# Shared Checker State View & Invariants (`Sundance.Spec.Check.Base`)

Shared definitions for the `10` per-function FrameCalc `Spec` contracts in
`Sundance/Spec/Check/*.lean` (`0` `: Spec` contracts here per `c0_layout.py` R5;
`0` `C0Step`/`ControlComb`/`Proof` imports per `[P-Spec]`):
1. `SundanceStateView` (`16 × u64 = 128` B exact header matching `P1-6` `Check/Header.lean`).
2. `CheckMem` (StateLens-ready heap predicate exposing `prob`, `cert`, state header,
   `factTerms`, `scopeWs`, `litMapWs`, and `subWork` scratch region).
3. `CertDagWf`, `FactsSound`, `StepConclSound`, and `CheckStateInv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec.Check

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-! ## 1. 128-Byte `SundanceCheckState` Header View (`16 × u64`) -/

/-- Exact `16 × u64` (`128` B) logical view of `struct SundanceCheckState` stored at `workPtr`,
aligned 1-to-1 with `P1-6` `Check/Header.lean` (`_Static_assert(sizeof == 128)`). -/
structure SundanceStateView where
  probPtr    : BitVec 64
  probLen    : BitVec 64
  certPtr    : BitVec 64
  certLen    : BitVec 64
  workPtr    : BitVec 64
  workLen    : BitVec 64
  nProbNodes : BitVec 64
  nCertNodes : BitVec 64
  nSteps     : BitVec 64
  maxDepth   : BitVec 64
  factOff    : BitVec 64
  scopeOff   : BitVec 64
  litMapOff  : BitVec 64
  subWorkOff : BitVec 64
  subWorkLen : BitVec 64
  curStep    : BitVec 64
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Serialize `SundanceStateView` into its exact 16-word `i64` memory image. -/
def SundanceStateView.toWords64 (st : SundanceStateView) : List (BitVec 64) :=
  [ st.probPtr, st.probLen, st.certPtr, st.certLen,
    st.workPtr, st.workLen, st.nProbNodes, st.nCertNodes,
    st.nSteps, st.maxDepth, st.factOff, st.scopeOff,
    st.litMapOff, st.subWorkOff, st.subWorkLen, st.curStep ]

/-- Memory predicate for the 128-byte `SundanceCheckState` header at `statePtr`. -/
def SundanceStateAt (statePtr : BitVec 64) (st : SundanceStateView) : Mem 64 → Prop :=
  array (t := i64) statePtr st.toWords64

/-! ## 2. Certificate Structural & DAG Well-Formedness (`CertDagWf`) -/

/-- Structural well-formedness of a `(prob, cert)` pair checked by `sc_validate_prob` and
`sc_validate_cert`:
- `ProbDagWf prob` and `DagWf (extendDag prob cert)`,
- Every step `s < cert.steps.size` has a recognized `StepOp`, an in-bounds `concl` (or
  `noneId`), and strictly earlier premise `FactId`s (`prem < s`). -/
def CertDagWf (prob : SundanceProb) (cert : SundanceCert) : Prop :=
  let totalNodes := prob.nodes.size + cert.nodesX.size
  ProbDagWf prob ∧
  DagWf (extendDag prob cert) ∧
  ∀ i < cert.steps.size,
    ∀ step, cert.steps[i]? = some step →
      (StepOp.ofUInt16? step.hdr.opc).isSome = true ∧
      (step.hdr.concl = noneId ∨ step.hdr.concl.toNat < totalNodes) ∧
      (∀ pid ∈ step.prems.toList, pid.toNat < i)

/-! ## 3. Semantic Fact-Table Invariant & StateLens-Ready Heap Predicate -/

/-- Semantic soundness invariant over recorded fact terms `0 ..< upto`: every live (non-`noneId`)
fact recorded in `factTerms[k]` holds in every model of `evalProb prob`. -/
def FactsSound (prob : SundanceProb) (factTerms : List (BitVec 32)) (upto : Nat) : Prop :=
  ∀ (M : Model (probToSig prob)), evalProb prob M →
    ∀ k < upto,
      let raw := factTerms.getD k 0xFFFFFFFF#32
      raw ≠ 0xFFFFFFFF#32 →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)

/-- Single-step soundness obligation established by a per-rule checker (`rc = 1#64`):
step `stepIdx`'s conclusion `step.hdr.concl` holds in every model of `evalProb prob`
satisfying all previously recorded facts `0 ..< stepIdx`. -/
def StepConclSound (prob : SundanceProb) (cert : SundanceCert)
    (factTerms : List (BitVec 32)) (stepIdx : Nat) : Prop :=
  ∃ step, cert.steps[stepIdx]? = some step ∧
    ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl

/-- Single-step refutation obligation established by `sc_check_sub_lrat` (`rc = 1#64`):
given previously recorded valid facts, no model satisfies `evalProb prob` (`SundanceUnsat`). -/
def StepRefutesProb (prob : SundanceProb) (cert : SundanceCert)
    (factTerms : List (BitVec 32)) (stepIdx : Nat) : Prop :=
  ∃ step, cert.steps[stepIdx]? = some step ∧
    step.hdr.opc = StepOp.subLrat.toUInt16 ∧
    (∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      False)

/-- Opaque StateLens-ready combined heap predicate for `sundance_check_bytes` helpers:
- 128B `SundanceCheckState` at `st.workPtr`,
- read-only `probBytes` at `st.probPtr`,
- read-only `certBytes` at `st.certPtr`,
- carved `factTerms`, `scopeWs`, `litMapWs`, and `subWork` scratch region inside `work`. -/
def CheckMem (st : SundanceStateView) (probBytes certBytes : List UInt8)
    (factTerms scopeWs litMapWs : List (BitVec 32)) : Mem 64 → Prop :=
  SundanceStateAt st.workPtr st ⋆
  bytes st.probPtr probBytes ⋆
  bytes st.certPtr certBytes ⋆
  array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
  array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
  array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
  region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat

/-- Full pure state invariant linking `SundanceStateView`, decoded `(prob, cert)`, buffer
bounds, `SundanceWorkLayout` geometry, and `FactsSound` up to `st.curStep`. -/
def CheckStateInv (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
    (probBytes certBytes : List UInt8)
    (factTerms scopeWs litMapWs : List (BitVec 32)) : Prop :=
  decodeProbBytes? probBytes = some prob ∧
  decodeCertBytes? certBytes = some cert ∧
  CertDagWf prob cert ∧
  st.probLen.toNat = probBytes.length ∧
  st.certLen.toNat = certBytes.length ∧
  st.probPtr.toNat + probBytes.length < 2 ^ 64 ∧
  st.certPtr.toNat + certBytes.length < 2 ^ 64 ∧
  st.workPtr.toNat + st.workLen.toNat < 2 ^ 64 ∧
  st.nProbNodes.toNat = prob.nodes.size ∧
  st.nCertNodes.toNat = cert.nodesX.size ∧
  st.nSteps.toNat = cert.steps.size ∧
  st.maxDepth.toNat = cert.hdr.maxDepth.toNat ∧
  st.curStep.toNat ≤ cert.steps.size ∧
  factTerms.length = cert.steps.size ∧
  scopeWs.length = 2 * cert.hdr.maxDepth.toNat ∧
  litMapWs.length % 2 = 0 ∧
  let lay := computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat
    (litMapWs.length / 2) st.subWorkLen.toNat
  st.factOff.toNat = lay.factOff ∧
  st.scopeOff.toNat = lay.scopeOff ∧
  st.litMapOff.toNat = lay.litMapOff ∧
  st.subWorkOff.toNat = lay.subWorkOff ∧
  lay.totalBytes ≤ st.workLen.toNat ∧
  FactsSound prob factTerms st.curStep.toNat

end -- @[expose] public section

public section

/-- `SundanceStateView.toWords64` has exact length 16 (`128` B). -/
theorem sundanceStateView_toWords64_length (st : SundanceStateView) :
    st.toWords64.length = 16 := rfl

/-- If `StepRefutesProb` holds and `FactsSound` holds up to `stepIdx`, then `SundanceUnsat prob`. -/
theorem sundanceUnsat_of_stepRefutes {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat}
    (hfacts : FactsSound prob factTerms stepIdx)
    (href : StepRefutesProb prob cert factTerms stepIdx) :
    SundanceUnsat prob := by
  rcases href with ⟨_, _, _, hcontra⟩
  intro M hprob
  exact hcontra M hprob (hfacts M hprob)

end

end LeanQbe.T.Examples.Sundance.Spec.Check
