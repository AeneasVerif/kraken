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

/-! ## 2. Certificate Structural & DAG Well-Formedness (`CertOffsetsWf`, `CertDagWf`) -/

/-- Bounds on 0-based `CERT.POOLX` / `CERT.LITX` slices referenced by `cert.symsX` and
`cert.nodesX`, plus `< 2^32` combined table sizes so `extendDag` rebasing never wraps `UInt32`. -/
def CertOffsetsWf (prob : SundanceProb) (cert : SundanceCert) : Prop :=
  prob.pool.size + cert.poolX.size < 2 ^ 32 ∧
  prob.lits.size + cert.litX.size < 2 ^ 32 ∧
  (∀ sr ∈ cert.symsX.toList, sr.argPoolOff.toNat + sr.arity.toNat ≤ cert.poolX.size) ∧
  (∀ n ∈ cert.nodesX.toList,
    ((n.ar == .pooled || n.ar == .symApp) = true → n.a0.toNat + n.a1.toNat ≤ cert.poolX.size) ∧
    ((n.ar == .literal) = true → n.a0.toNat + n.a1.toNat ≤ cert.litX.size))

/-- Structural well-formedness of a `(prob, cert)` pair checked by `sc_validate_prob` and
`sc_validate_cert`:
- `ProbDagWf prob` and `DagWf (extendDag prob cert)`,
- Every step `s < cert.steps.size` has a recognized `StepOp`, an in-bounds `concl` (or
  `noneId`), and strictly earlier premise `FactId`s (`prem < s`),
- All 0-based `CERT.POOLX`/`CERT.LITX` offsets satisfy `CertOffsetsWf prob cert`. -/
def CertDagWf (prob : SundanceProb) (cert : SundanceCert) : Prop :=
  let totalNodes := prob.nodes.size + cert.nodesX.size
  ProbDagWf prob ∧
  DagWf (extendDag prob cert) ∧
  (∀ i < cert.steps.size,
    ∀ step, cert.steps[i]? = some step →
      (StepOp.ofUInt16? step.hdr.opc).isSome = true ∧
      (step.hdr.concl = noneId ∨ step.hdr.concl.toNat < totalNodes) ∧
      (∀ pid ∈ step.prems.toList, pid.toNat < i)) ∧
  CertOffsetsWf prob cert

/-! ## 3. `PUSH`/`POP` Scope Stack, Extended-DAG Fact Soundness & Heap Predicates -/

/-- One open `PUSH` frame `(startStep, hypTid)` on the replay scope stack. -/
structure ScopeFrame where
  startStep : Nat
  hypTid    : TermId
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Transition `(openScopes, closedRanges)` across step `i` (`PUSH`, `POP`, `ASSUME`, or rule). -/
def stepScopeState (maxDepth : Nat) (st : List ScopeFrame × List (Nat × Nat))
    (i : Nat) (s : DecodedStep) : Option (List ScopeFrame × List (Nat × Nat)) :=
  if s.hdr.opc == StepOp.push.toUInt16 then
    if s.prems.size == 0 && s.args.size == 0 && s.hdr.concl != noneId &&
        st.1.length + 1 ≤ maxDepth then
      some (⟨i, s.hdr.concl⟩ :: st.1, st.2)
    else
      none
  else if s.hdr.opc == StepOp.pop.toUInt16 then
    match st.1 with
    | fr :: rest =>
      if s.prems.size == 1 && s.args.size == 0 then
        some (rest, (fr.startStep, i) :: st.2)
      else
        none
    | [] => none
  else if s.hdr.opc == StepOp.assume.toUInt16 then
    if st.1.isEmpty then some st else none
  else
    some st

/-- Replay `PUSH`/`POP`/`ASSUME` scope transitions across `cert.steps[0 ..< upto]`. -/
def replayScopesAux (steps : Array DecodedStep) (maxDepth upto : Nat)
    (i : Nat) (st : List ScopeFrame × List (Nat × Nat)) :
    Option (List ScopeFrame × List (Nat × Nat)) :=
  if _ : i < upto then
    match steps[i]? with
    | none => none
    | some s =>
      match stepScopeState maxDepth st i s with
      | some st' => replayScopesAux steps maxDepth upto (i + 1) st'
      | none     => none
  else
    some st
termination_by upto - i

/-- Deterministic `(openScopes, closedRanges)` active immediately before step `upto`. -/
def replayScopesTo? (cert : SundanceCert) (upto : Nat) :
    Option (List ScopeFrame × List (Nat × Nat)) :=
  replayScopesAux cert.steps cert.hdr.maxDepth.toNat upto 0 ([], [])

/-- Active open scope stack immediately before step `upto` (`[]` if invalid/empty). -/
def activeScopesAt (cert : SundanceCert) (upto : Nat) : List ScopeFrame :=
  match replayScopesTo? cert upto with
  | some (openScopes, _) => openScopes
  | none                 => []

/-- Synchronization between open `ScopeFrame`s (bottom-to-top) and `scopeWs` (`2 × u32`/frame).
Vacuously `True` when `openScopes = []` (depth `0`). -/
def ScopeWsConsistent (openScopes : List ScopeFrame) (scopeWs : List (BitVec 32)) : Prop :=
  let botTop := openScopes.reverse
  2 * botTop.length ≤ scopeWs.length ∧
  ∀ idx (h : idx < botTop.length),
    let fr := botTop[idx]'h
    scopeWs.getD (2 * idx) 0#32 = BitVec.ofNat 32 fr.startStep ∧
    scopeWs.getD (2 * idx + 1) 0#32 = fr.hypTid.toBitVec

/-- Scope-stack & popped-fact invalidation invariant at `upto`:
1. `cert.steps[0 ..< upto]` has a well-nested `PUSH`/`POP` trace within `maxDepth`,
2. `scopeWs` mirrors `openScopes`,
3. Every fact `k ∈ [pushStep, popStep)` from an already-popped scope has been cleared to
   `0xFFFFFFFF#32` (`noneId`). -/
def ScopeStateInv (cert : SundanceCert) (upto : Nat)
    (factTerms scopeWs : List (BitVec 32)) : Prop :=
  ∃ openScopes closedRanges,
    replayScopesTo? cert upto = some (openScopes, closedRanges) ∧
    ScopeWsConsistent openScopes scopeWs ∧
    ∀ r ∈ closedRanges, ∀ k, r.1 ≤ k → k < r.2 →
      factTerms.getD k 0xFFFFFFFF#32 = 0xFFFFFFFF#32

/-- Every open scope hypothesis opened at or before `factIdx` holds in `(dag, M)`. -/
noncomputable def ActiveScopesHold {sig : Sig} (dag : DagTable) (M : Model sig)
    (scopes : List ScopeFrame) (factIdx : Nat) : Prop :=
  ∀ fr ∈ scopes, fr.startStep ≤ factIdx → evalBoolNode dag M (defaultVarEnv M) fr.hypTid

/-- Every currently open scope hypothesis in `scopes` holds in `(dag, M)`. -/
noncomputable def AllOpenScopesHold {sig : Sig} (dag : DagTable) (M : Model sig)
    (scopes : List ScopeFrame) : Prop :=
  ∀ fr ∈ scopes, evalBoolNode dag M (defaultVarEnv M) fr.hypTid

/-- Extended-DAG model satisfaction of `prob`'s datatype axioms and top-level assertions. -/
noncomputable def EvalProbInExt (prob : SundanceProb) (cert : SundanceCert)
    (M : Model (dagToSig (extendDag prob cert))) : Prop :=
  DtModelAxioms (dagToSig (extendDag prob cert)) (probToDtDecls prob) M ∧
  ∀ tid ∈ prob.asserts.toList, evalBoolNode (extendDag prob cert) M (defaultVarEnv M) tid

/-- Semantic soundness invariant over recorded fact terms `0 ..< upto` in `extendDag prob cert`:
every model `M₀` of `evalProb prob` extends to a model `M` of `extendDag prob cert` satisfying
`EvalProbInExt prob cert M` in which every live (non-`noneId`) fact `factTerms[k]` holds
under all open `PUSH` scopes opened at or before `k`. -/
def FactsSound (prob : SundanceProb) (cert : SundanceCert)
    (factTerms : List (BitVec 32)) (upto : Nat) : Prop :=
  let dag := extendDag prob cert
  let scopes := activeScopesAt cert upto
  ∀ (M₀ : Model (probToSig prob)), evalProb prob M₀ →
    ∃ (M : Model (dagToSig dag)),
      EvalProbInExt prob cert M ∧
      ∀ k < upto,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 →
        ActiveScopesHold dag M scopes k →
        evalBoolNode dag M (defaultVarEnv M) (UInt32.ofBitVec raw)

/-- Single-step soundness obligation established by a per-rule checker (`rc = 1#64`):
in `extendDag prob cert`, step `stepIdx`'s conclusion `step.hdr.concl` holds in every extended
model `M` satisfying `EvalProbInExt`, all currently open `PUSH` scope hypotheses, and all
previously recorded live facts `0 ..< stepIdx`. -/
def StepConclSound (prob : SundanceProb) (cert : SundanceCert)
    (factTerms : List (BitVec 32)) (stepIdx : Nat) : Prop :=
  let dag := extendDag prob cert
  let scopes := activeScopesAt cert stepIdx
  ∃ step, cert.steps[stepIdx]? = some step ∧
    ∀ (M : Model (dagToSig dag)),
      EvalProbInExt prob cert M →
      AllOpenScopesHold dag M scopes →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 →
        ActiveScopesHold dag M scopes k →
        evalBoolNode dag M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      evalBoolNode dag M (defaultVarEnv M) step.hdr.concl

/-- Single-step refutation obligation established by `sc_check_sub_lrat` (`rc = 1#64`) at scope
depth `0` (`activeScopesAt cert stepIdx = []`): given previously recorded valid facts in
`extendDag prob cert`, no extended model satisfies `EvalProbInExt prob cert`. -/
def StepRefutesProb (prob : SundanceProb) (cert : SundanceCert)
    (factTerms : List (BitVec 32)) (stepIdx : Nat) : Prop :=
  let dag := extendDag prob cert
  ∃ step, cert.steps[stepIdx]? = some step ∧
    step.hdr.opc = StepOp.subLrat.toUInt16 ∧
    activeScopesAt cert stepIdx = [] ∧
    (∀ (M : Model (dagToSig dag)),
      EvalProbInExt prob cert M →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 →
        evalBoolNode dag M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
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
bounds, `SundanceWorkLayout` geometry, `ScopeStateInv`, and `FactsSound` up to `st.curStep`. -/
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
  ScopeStateInv cert st.curStep.toNat factTerms scopeWs ∧
  FactsSound prob cert factTerms st.curStep.toNat

end -- @[expose] public section

public section

/-- `SundanceStateView.toWords64` has exact length 16 (`128` B). -/
theorem sundanceStateView_toWords64_length (st : SundanceStateView) :
    st.toWords64.length = 16 := rfl

/-- `ActiveScopesHold` is vacuously `True` at scope depth `0` (`scopes = []`). -/
theorem activeScopesHold_nil {sig : Sig} (dag : DagTable) (M : Model sig) (k : Nat) :
    ActiveScopesHold dag M [] k := by
  intro _ hmem
  cases hmem

/-- If `StepRefutesProb` holds at scope depth `0` and `FactsSound` holds up to `stepIdx`,
then `SundanceUnsat prob`. -/
theorem sundanceUnsat_of_stepRefutes {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat}
    (hfacts : FactsSound prob cert factTerms stepIdx)
    (href : StepRefutesProb prob cert factTerms stepIdx) :
    SundanceUnsat prob := by
  rcases href with ⟨_, _, _, hsc0, hcontra⟩
  intro M₀ hprob
  rcases hfacts M₀ hprob with ⟨M, hext, hlive⟩
  refine hcontra M hext fun k hk hne => ?_
  refine hlive k hk hne ?_
  rw [hsc0]
  exact activeScopesHold_nil (extendDag prob cert) M k

end

end LeanQbe.T.Examples.Sundance.Spec.Check
