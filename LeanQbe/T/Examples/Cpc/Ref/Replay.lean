/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import LeanQbe.T.Examples.Cpc.Wire.WfCore
public import LeanQbe.T.Examples.Cpc.Ref.Validate

/-!
# Pure Computable `CPC1` Reference Control-Opcode Replayer (`Cpc.Ref.Replay`)

100% pure computable (`[P-Ref]` compliant: zero proofs, zero `meta import`, zero C0/Kraken/Spec/
Proof imports) Pass-2 proof replayer matching L3 `Rules.ProofOk`:

1. Amortized-`O(1)`-per-fact scope unwinding (`unwindLiveFacts`) via a strictly ascending
   `liveIndices` stack, clearing every fact index `≥ pushIdx` on `POP`.
2. Exact control-opcode transitions for `ASSUME`, `LEMMA`, `PUSH`, and `POP` (enforcing depth-0
   `ASSUME`, `maxDepth` bounds, strict causality, popped-premise rejection, `isImpliesNodeB`,
   depth-0 termination, and final `boolFalse` conclusion).
3. Extensible `ExtraRuleChecker` hook (`replayWith`) specialized to fail-closed
   `noExtraRuleChecker` (`replayControl`) for Phase 0 PR 0.7. Soundness (`replayControl = true →
   ProofOk → p.Unsat`) is proved in `Cpc.Rules.RefSound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Ref

open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-- One open `PUSH` scope frame `(startStep, hypTid)` during reference replay. -/
structure RefScope where
  startStep : Nat
  hypTid    : TermId
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Live mutable-style functional state of the reference Pass-2 replayer. -/
structure RefState where
  stepIdx     : Nat
  facts       : Array (Option TermId)
  liveIndices : Array Nat
  scopes      : List RefScope
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Initial reference replay state before step `0`. -/
def RefState.init : RefState :=
  { stepIdx := 0, facts := #[], liveIndices := #[], scopes := [] }

/-- Append a newly derived fact `concl` at `st.stepIdx`, updating `facts` and `liveIndices`. -/
def RefState.pushFact (st : RefState) (concl : TermId) (scopes' : List RefScope) : RefState :=
  { stepIdx := st.stepIdx + 1
    facts := st.facts.push (some concl)
    liveIndices := st.liveIndices.push st.stepIdx
    scopes := scopes' }

/-- Amortized `O(1)`-per-fact scope unwinding: clears every live fact slot with index `≥ pushIdx`
to `none` by popping indices from the strictly ascending `live` stack. -/
def unwindLiveFacts (pushIdx : Nat) (facts : Array (Option TermId)) (live : Array Nat) :
    Array (Option TermId) × Array Nat :=
  match _ : live.size with
  | 0 => (facts, live)
  | n + 1 =>
    let top := live[n]'(by omega)
    if pushIdx ≤ top then
      unwindLiveFacts pushIdx (facts.set! top none) live.pop
    else
      (facts, live)
termination_by live.size

/-- Resolve premise `FactId`s against `st.facts`, enforcing `pf < st.stepIdx` and liveness. -/
def resolveRefPrems? (st : RefState) : List FactId → Option (List TermId)
  | [] => some []
  | pf :: rest =>
    if pf.toNat < st.stepIdx then
      match st.facts[pf.toNat]? with
      | some (some tid) =>
        match resolveRefPrems? st rest with
        | some tids => some (tid :: tids)
        | none => none
      | _ => none
    else none

/-- Computable hook for checking non-control proof rules (Phases 1–4 plug in here). -/
abbrev ExtraRuleChecker := ValidatedDag → StepRec → List TermId → Bool

/-- Phase-0 fail-closed extra-rule checker rejecting all non-control opcodes. -/
def noExtraRuleChecker : ExtraRuleChecker :=
  fun _ _ _ => false

/-- Execute a single `StepRec` in `vd`, returning the updated `RefState` or failing closed. -/
def replayStep (checkExtra : ExtraRuleChecker) (vd : ValidatedDag)
    (st : RefState) (step : StepRec) : Option RefState :=
  match StepOp.ofUInt16? step.header.opc with
  | none => none
  | some opc =>
    if step.header.flags != stepFlagNone || !step.frameValidB then
      none
    else if hConcl : step.header.concl.toNat < vd.allNodes.size then
      if vd.allNodes[step.header.concl.toNat].sort != .bool then
        none
      else
        match resolveRefPrems? st step.prems.toList with
        | none => none
        | some premTerms =>
          let concl := step.header.concl
          match opc with
          | .assume =>
            if !st.scopes.isEmpty || step.prems.size != 0 then
              none
            else
              match step.args.toList with
              | [slot] =>
                if hSlot : slot.toNat < vd.prob.asserts.size then
                  if vd.prob.asserts[slot.toNat] == concl then
                    some (st.pushFact concl st.scopes)
                  else none
                else none
              | _ => none
          | .lemma =>
            if step.prems.size != 0 then
              none
            else
              match step.args.toList with
              | [slot] =>
                if hSlot : slot.toNat < vd.prob.lemmas.size then
                  if vd.prob.lemmas[slot.toNat] == concl then
                    some (st.pushFact concl st.scopes)
                  else none
                else none
              | _ => none
          | .push =>
            if step.prems.size != 0 || step.args.size != 0 then
              none
            else if st.scopes.length + 1 ≤ vd.cert.header.maxDepth.toNat then
              some (st.pushFact concl (⟨st.stepIdx, concl⟩ :: st.scopes))
            else
              none
          | .pop =>
            match st.scopes, premTerms with
            | sc :: rest, [bodyTid] =>
              if step.prems.size != 1 || step.args.size != 0 then
                none
              else if vd.isImpliesNode concl sc.hypTid bodyTid then
                let (facts', live') := unwindLiveFacts sc.startStep st.facts st.liveIndices
                some {
                  stepIdx := st.stepIdx + 1
                  facts := facts'.push (some concl)
                  liveIndices := live'.push st.stepIdx
                  scopes := rest
                }
              else
                none
            | _, _ => none
          | _ =>
            if checkExtra vd step premTerms then
              some (st.pushFact concl st.scopes)
            else
              none
    else
      none

/-- Tail-recursive Pass-2 replay loop across a list of `StepRec`s. -/
def replayStepsLoop (checkExtra : ExtraRuleChecker) (vd : ValidatedDag)
    (st : RefState) : List StepRec → Option RefState
  | [] => some st
  | s :: rest =>
    match replayStep checkExtra vd st s with
    | some st' => replayStepsLoop checkExtra vd st' rest
    | none => none

/-- Replay all steps in `vd.cert` under `checkExtra`, requiring scope depth `0` and final
`boolFalse` conclusion. -/
def replayWith (checkExtra : ExtraRuleChecker) (vd : ValidatedDag) : Bool :=
  match replayStepsLoop checkExtra vd RefState.init vd.cert.steps.toList with
  | none => false
  | some stFin =>
    if !stFin.scopes.isEmpty || stFin.stepIdx == 0 then
      false
    else
      match stFin.facts[stFin.stepIdx - 1]? with
      | some (some lastTid) => vd.isFalseNode lastTid
      | _ => false

/-- Phase-0 control-only reference replayer (`ASSUME`, `LEMMA`, `PUSH`, `POP`, final `false`). -/
def replayControl (vd : ValidatedDag) : Bool :=
  replayWith noExtraRuleChecker vd

end

end LeanQbe.T.Examples.Cpc.Ref
