/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv

/-!
# Shared Mode-Parameterized DAG & Extended Pass-2 Replay Invariants (`Cpc.CheckCore.Spec.Solver`)

100% theorem-free `[P-Spec]`-pure shared leaf (`Solver ∈ PURITY_SPEC_SHARED_LEAVES`) defining
`validateDagTablesMode?`, `RawDagCtx`, `RawStepRuleActiveCtx`, and mode-parameterized Pass-2
replay invariants (`RawStepOkExt`, `RawStepsOkExt`, `RawStepLoopInvExt`, `RawProofOkExt`,
`ReplayWorkInvExt`) shared across `CheckCore.Spec.{Rules,SubDispatch}` and `Sundance.Spec.Core`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src

public section

/-- Total mode-complete resolved `SmtSort` array across `PROB.SORT ‖ CERT.SORTX` (coincides with
`allSorts` under both `WfMode.qfBasic` and `WfMode.fullDtQuant`, including `.dt dtId` sorts). -/
@[expose] def _root_.LeanQbe.T.Examples.Cpc.Dag.DagView.resolvedSortsExt
    (d : DagView) : Array SmtSort :=
  resolveSortsTotalMode .fullDtQuant d.cert.sortsX.toList
    (resolveSortsTotalMode .fullDtQuant d.prob.sorts.toList #[])

/-- Mode-complete resolved `SmtSort` at global `SortId` `sid` (defaults to `.bool` out of bounds).
-/
@[expose] def _root_.LeanQbe.T.Examples.Cpc.Dag.DagView.sortOfExt
    (d : DagView) (sid : Nat) : SmtSort :=
  (d.resolvedSortsExt[sid]?).getD .bool

/-- Mode-complete declared `SmtSort` of global DAG node `nid` (equals `allNodes[nid].sort` under
both `WfMode.qfBasic` and `WfMode.fullDtQuant`). -/
@[expose] def _root_.LeanQbe.T.Examples.Cpc.Dag.DagView.nodeSortExt
    (d : DagView) (nid : Nat) : SmtSort :=
  match d.nodeRec? nid with
  | some r => d.sortOfExt r.sortId.toNat
  | none => .bool

/-- Mode-parameterized combined `PROB ‖ CERT` table validator (`qfBasic` vs `fullDtQuant`). -/
@[expose] def validateDagTablesMode? (wfMode : WfMode) (d : DagView) :
    Option (Array SmtSort × Array (SymKind × FunSig) × Array ValidNodeInfo) :=
  match wfMode with
  | .qfBasic => d.validateTables?
  | .fullDtQuant =>
    if !d.cert.wellFramedB then
      none
    else do
      let (pSorts, pSyms, pNodes) ← validateProbTablesMode? .fullDtQuant d.prob
      let allSorts ← resolveSortTableMode? .fullDtQuant d.cert.sortsX.toList pSorts
      let allSyms  ← resolveSymTableMode? .fullDtQuant d.cert.poolX allSorts
                       d.cert.symsX.toList pSyms
      let allSymRecs := d.prob.syms ++ d.cert.symsX
      let allNodes ← validateNodeTableMode? .fullDtQuant d.cert.poolX d.cert.litsX
                       allSorts allSyms allSymRecs d.cert.nodesX.toList pNodes
      some (allSorts, allSyms, allNodes)

/-- Unified read-only `PROB ‖ CERT` decoded-DAG & table-typing context shared across `qfBasic`
(`CPC_MODE_PHASE1`) and `fullDtQuant` (`CPC_MODE_SUNDANCE`) rule and sub-checker helpers. -/
@[expose] def RawDagCtx (wfMode : WfMode) (in0Ptr certPtr : BitVec 64)
    (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
    (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
    (allNodes : Array ValidNodeInfo) : Prop :=
  RawDagFramed true in0Ptr in0 certPtr cert ∧
  splitIn0 in0 = some (p, rom) ∧
  decodeCert cert = some c ∧
  validateDagTablesMode? wfMode ⟨p, c⟩ = some (allSorts, allSyms, allNodes) ∧
  ({ prob := p, cert := c } : DagView).StrictBinders ∧
  (wfMode = .fullDtQuant →
    Wire.DtDeclsWf p ∧
    ∀ i j (hi : i < allSorts.size) (hj : j < allSorts.size),
      rawSortPack in0 cert p.sorts.size i = rawSortPack in0 cert p.sorts.size j →
      ((rawSortPack in0 cert p.sorts.size i >>> 32) = 4#64 → i = j) →
      allSorts[i]'hi = allSorts[j]'hj)

/-- Active pre-validated step context passed to `cpc_check_tseitin`, `cpc_check_dt_quant`, and
all `0x0081..0x0088` sub-checker dispatchers after `cpc_dispatch_rule` checks `concl` and
`cpc_check_step_prems`. -/
@[expose] def RawStepRuleActiveCtx (wfMode : WfMode)
    (in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64)
    (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
    (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
    (allNodes : Array ValidNodeInfo)
    (stepIdx pos : Nat) (ws : CpcWork) (s : StepRec) (premTerms : List TermId) : Prop :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
  workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
  wl.totalBytes ≤ workLen.toNat ∧
  ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
    p c ws.state.cur_depth ∧
  ws.fact.length = cpcFactCap wl ∧
  ws.scope.length = 2 * c.header.maxDepth.toNat ∧
  ws.mark.length = cpcMarkCap wl ∧
  (∀ j < stepIdx, ws.fact.getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (ws.fact.getD j 0xFFFFFFFF#32).toNat < totNodes) ∧
  stepIdx < c.header.nSteps.toNat ∧
  c.steps[stepIdx]? = some s ∧
  pos + (encodeSteps (c.steps.toList.drop stepIdx)).length = c.header.stepWords.toNat ∧
  RawStepsWalk cert c.header.layout.stepOff pos
    (c.header.nSteps.toNat - stepIdx) c.header.stepWords.toNat ∧
  s.header.concl.toNat < totNodes ∧
  rawResolvePrems? stepIdx (decodeRawFacts ws.fact stepIdx) s.prems.toList = some premTerms

/-- True iff `(opc, flags)` is a valid step header flag combination under `modeFlags`. -/
@[expose] def rawStepFlagsOkMode (modeFlags : BitVec 64) (opc : StepOp) (flags : UInt16) : Bool :=
  flags == stepFlagNone ||
  (modeAllowSubExt modeFlags && flags == 1 &&
    (opc == .subLfk || opc == .subCrp || opc == .subLia))

/-- Mode-parameterized single-step replay transition (`cpc_replay_one_step_ext`), extending
`RawStepOk` with `flags = 1` sub-checker modes when `CPC_MODE_ALLOW_SUB_EXT` is enabled. -/
@[expose] def RawStepOkExt (modeFlags : BitVec 64) (R : RawStepRulePred) (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) (stepIdx : Nat)
    (facts : Array (Option TermId)) (scopes : List (Nat × TermId))
    (step : StepRec) (facts' : Array (Option TermId))
    (scopes' : List (Nat × TermId)) : Prop :=
  step.frameValidB = true ∧
  (∃ hConcl : step.header.concl.toNat < allNodes.size,
    allNodes[step.header.concl.toNat].sort = .bool) ∧
  ∃ opc premTerms,
    StepOp.ofUInt16? step.header.opc = some opc ∧
    rawStepFlagsOkMode modeFlags opc step.header.flags = true ∧
    rawResolvePrems? stepIdx facts step.prems.toList = some premTerms ∧
    match opc with
    | .assume =>
      step.header.flags = stepFlagNone ∧
      scopes = [] ∧ step.prems.size = 0 ∧
      (∃ slot : UInt32, step.args.toList = [slot] ∧
        ∃ hSlot : slot.toNat < p.asserts.size, p.asserts[slot.toNat] = step.header.concl) ∧
      facts' = facts.push (some step.header.concl) ∧ scopes' = scopes
    | .lemma =>
      step.header.flags = stepFlagNone ∧
      step.prems.size = 0 ∧
      (∃ slot : UInt32, step.args.toList = [slot] ∧
        ∃ hSlot : slot.toNat < p.lemmas.size, p.lemmas[slot.toNat] = step.header.concl) ∧
      facts' = facts.push (some step.header.concl) ∧ scopes' = scopes
    | .push =>
      step.header.flags = stepFlagNone ∧
      step.prems.size = 0 ∧ step.args.size = 0 ∧
      scopes.length + 1 ≤ c.header.maxDepth.toNat ∧
      facts' = facts.push (some step.header.concl) ∧
      scopes' = (stepIdx, step.header.concl) :: scopes
    | .pop =>
      step.header.flags = stepFlagNone ∧
      ∃ pushIdx hypTid rest bodyTid,
        scopes = (pushIdx, hypTid) :: rest ∧
        step.prems.size = 1 ∧ step.args.size = 0 ∧
        premTerms = [bodyTid] ∧
        isImpliesNodeB p c step.header.concl hypTid bodyTid = true ∧
        scopes' = rest ∧
        RawPopFactsUpdated facts facts' pushIdx stepIdx step.header.concl
    | _ =>
      R p c step premTerms ∧
      facts' = facts.push (some step.header.concl) ∧ scopes' = scopes

/-- Mode-parameterized multi-step replay derivation across a list of `StepRec`s. -/
@[expose] def RawStepsOkExt (modeFlags : BitVec 64) (R : RawStepRulePred) (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) :
    Nat → Array (Option TermId) → List (Nat × TermId) → List StepRec →
    Nat → Array (Option TermId) → List (Nat × TermId) → Prop
  | idx, fs, scs, [], idxF, fsF, scsF =>
    idx = idxF ∧ fs = fsF ∧ scs = scsF
  | idx, fs, scs, s :: rest, idxF, fsF, scsF =>
    ∃ fs1 scs1,
      RawStepOkExt modeFlags R p c allNodes idx fs scs s fs1 scs1 ∧
      RawStepsOkExt modeFlags R p c allNodes (idx + 1) fs1 scs1 rest idxF fsF scsF

/-- Active mid-loop state invariant during `cpc_replay_loop_ext` at `stepIdx`. -/
@[expose] def RawStepLoopInvExt (in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64)
    (cert : List UInt8) (p : Prob) (c : Cert)
    (stepIdx pos : Nat) (ws : CpcWork) : Prop :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let nSteps := c.header.nSteps.toNat
  let maxDepth := c.header.maxDepth.toNat
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  let curDepth := ws.state.cur_depth.toNat
  stepIdx ≤ nSteps ∧
  curDepth ≤ maxDepth ∧
  ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
    p c ws.state.cur_depth ∧
  ws.fact.length = cpcFactCap wl ∧
  ws.scope.length = 2 * maxDepth ∧
  ws.mark.length = cpcMarkCap wl ∧
  ws.mark.take totNodes = List.replicate totNodes 0#32 ∧
  (∀ j < stepIdx, ws.fact.getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (ws.fact.getD j 0xFFFFFFFF#32).toNat < totNodes) ∧
  (∀ sc ∈ decodeRawScopes ws.scope curDepth, sc.1 < stepIdx) ∧
  pos + (encodeSteps (c.steps.toList.drop stepIdx)).length = c.header.stepWords.toNat ∧
  RawStepsWalk cert c.header.layout.stepOff pos (nSteps - stepIdx) c.header.stepWords.toNat

/-- `[P-Spec]`-pure mode-parameterized replay certificate validity (`cpc_replay_loop_ext`). -/
@[expose] def RawProofOkExt (modeFlags : BitVec 64) (R : RawStepRulePred)
    (p : Prob) (c : Cert) : Prop :=
  ∃ allSorts allSyms allNodes idxFin factsFin lastTid,
    p.WellFramed ∧ c.WellFramed ∧
    validateDagTablesMode? (ModeWf modeFlags) ⟨p, c⟩ = some (allSorts, allSyms, allNodes) ∧
    ({ prob := p, cert := c } : DagView).StrictBinders ∧
    (ModeWf modeFlags = .fullDtQuant → Wire.DtDeclsWf p) ∧
    RawStepsOkExt modeFlags R p c allNodes 0 #[] [] c.steps.toList idxFin factsFin [] ∧
    0 < idxFin ∧
    factsFin[idxFin - 1]? = some (some lastTid) ∧
    (DagView.mk p c).isFalseNodeB lastTid = true

/-- Replay loop invariant relating concrete `CpcWork` to `RawStepsOkExt` across
`steps.take stepIdx`. -/
@[expose] def ReplayWorkInvExt (modeFlags : BitVec 64) (R : RawStepRulePred) (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) (ws : CpcWork) (stepIdx : Nat) : Prop :=
  RawStepsOkExt modeFlags R p c allNodes 0 #[] [] (c.steps.toList.take stepIdx)
    stepIdx (decodeRawFacts ws.fact stepIdx) (decodeRawScopes ws.scope ws.state.cur_depth.toNat)

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec
