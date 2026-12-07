/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Stage1.HashCons
public import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
public import LeanQbe.T.Examples.Cpc.Stage1.Holes
public import Std.Data.HashMap

/-!
# CPC Stage-1 Control, Scope & Holes Lowering (`Cpc.Stage1.Lower`)

Linear-time (`O(n)`) control and step lowering from `ParsedScript` to `LoweredProof`:
1. Hoists all `ASSUME` (`assert` / `assume`) steps to depth `0` at the beginning of
   `CERT.STEP` (`FactId` `0 .. n_asserts - 1`), matching Ruling 2 (row 26) and `Cpc.hoist`
   while still enforcing lexical visibility so forward premise references fail closed.
2. Tracks lexical hypothesis scoping (`assume-push` / `step-pop`) via an `O(1)` amortized
   undo trail (`hypMap` + `undoTrail` + `scopeStack`), synthesizing `F => G` conclusions on
   `step-pop :rule scope` and rejecting out-of-scope premise citations fail-closed.
3. Lowers uncovered rules in holes mode to `StepOpc.lemma` (`PROB.LEMMA[k]`), tracking exact
   covered-rule and hole counts in `HolesStats`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Sentinel `u32` value (`NONE = 0xFFFFFFFF`) in `CPC1` wire records. -/
public def wireNoneU32 : UInt32 := 0xFFFFFFFF

/-- Typed `u32` argument word of a lowered `CPC1` step, distinguishing raw words (indices,
polarity flags, assert/lemma slots, RARE rule IDs, `NONE`) from `RawTermId`s that `Emit`
permutes into final topological `(PROB, CERT)` `TermId`s. -/
public inductive StepArg where
  | rawWord (w : UInt32)
  | termId (tid : UInt32)
  deriving BEq, Repr, Inhabited

/-- Lowered `CPC1` step record prior to final `TermId` topological remapping. -/
public structure LoweredStep where
  opc : StepOpc
  flags : UInt16 := 0
  concl : UInt32
  premises : Array UInt32 := #[]
  args : Array StepArg := #[]
  deriving BEq, Repr, Inhabited

/-- Complete lowered proof ready for `PROB` / `CERT` partitioning and binary emission. -/
public structure LoweredProof where
  arena : DagArena
  asserts : Array UInt32
  lemmas : Array UInt32
  steps : Array LoweredStep
  maxDepth : Nat
  endsInFalse : Bool
  rareRules : Array String := #[]
  stats : HolesStats := {}
  deriving Inhabited

private structure ScopeFrame where
  pushFactId : UInt32
  asmTid : UInt32
  trailMark : Nat
  deriving Inhabited

private structure LowerState where
  arena : DagArena
  asserts : Array UInt32 := #[]
  lemmas : Array UInt32 := #[]
  steps : Array LoweredStep := #[]
  hypMap : Std.HashMap String (UInt32 × UInt32) := {}
  undoTrail : Array (String × Option (UInt32 × UInt32)) := #[]
  scopeStack : Array ScopeFrame := #[]
  maxDepth : Nat := 0
  rareRuleMap : Std.HashMap String UInt32 := {}
  rareRules : Array String := #[]
  stats : HolesStats := {}
  deriving Inhabited

private def bindHyp (st : LowerState) (name : String) (factId conclTid : UInt32) : LowerState :=
  let prev := st.hypMap[name]?
  { st with
    hypMap := st.hypMap.insert name (factId, conclTid)
    undoTrail := st.undoTrail.push (name, prev) }

private def unwindTo (st : LowerState) (mark : Nat) : LowerState := Id.run do
  let mut hmap := st.hypMap
  let mut trail := st.undoTrail
  while trail.size > mark do
    let (nm, prev?) := trail[trail.size - 1]!
    trail := trail.pop
    match prev? with
    | some val => hmap := hmap.insert nm val
    | none => hmap := hmap.erase nm
  return { st with hypMap := hmap, undoTrail := trail }

private def resolvePremises (st : LowerState) (stepLabel : String)
    (pnames : Array String) : Except String (Array (UInt32 × UInt32)) := do
  let mut out : Array (UInt32 × UInt32) := Array.emptyWithCapacity pnames.size
  for pn in pnames do
    let some entry := st.hypMap[pn]?
      | throw s!"step '{stepLabel}' cites unknown or out-of-scope premise '{pn}'"
    out := out.push entry
  return out

private def expectTermArg (a : ArgItem) (ruleLabel : String) : Except String UInt32 :=
  match a with
  | .term tid => pure tid
  | .termList _ => throw s!"'{ruleLabel}' expected single term argument, got (@list ...)"
  | .emptyBv => throw s!"'{ruleLabel}' expected single term argument, got @bv_empty"

private def expectListArg (a : ArgItem) (ruleLabel : String) : Except String (Array UInt32) :=
  match a with
  | .termList tids => pure tids
  | _ => throw s!"'{ruleLabel}' expected (@list ...) argument"

private def expectU32LitArg (arena : DagArena) (a : ArgItem) (ruleLabel : String) :
    Except String UInt32 := do
  let tid ← expectTermArg a ruleLabel
  let some n := arena.nonNegIntLit? tid
    | throw s!"'{ruleLabel}' expected non-negative integer literal index"
  if n ≥ (1 <<< 32) then
    throw s!"'{ruleLabel}' integer index overflows u32: {n}"
  return n.toUInt32

private def expectBoolPolBit (arena : DagArena) (tid : UInt32) (ruleLabel : String) :
    Except String UInt32 := do
  let some b := arena.boolLit? tid
    | throw s!"'{ruleLabel}' polarity argument must be 'true' or 'false'"
  return if b then 1 else 0

private def eqChildren? (arena : DagArena) (tid : UInt32) : Option (UInt32 × UInt32) :=
  match arena.nodes[tid.toNat]? with
  | some { op := .eq, payload := .inline2 lhs rhs, .. } => some (lhs, rhs)
  | _ => none

/-- Synthesize conclusion `TermId` when omitted on deterministic rules (e.g., proofs emitted
without `--proof-print-conclusion`), or fail closed when explicit conclusion is required. -/
private def synthesizeConcl (arena : DagArena) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) :
    Except String (DagArena × UInt32) := do
  if canonRule == "refl" && premPairs.isEmpty && args.size == 1 then
    let t ← expectTermArg args[0]! "refl"
    arena.internOp .eq #[t, t]
  else if canonRule == "symm" && premPairs.size == 1 && args.isEmpty then
    if let some (lhs, rhs) := eqChildren? arena premPairs[0]!.2 then
      arena.internOp .eq #[rhs, lhs]
    else
      throw s!"step '{stepLabel}': cannot synthesize 'symm' conclusion from non-equality premise"
  else if canonRule == "trans" && premPairs.size ≥ 1 && args.isEmpty then
    let some (firstL, _) := eqChildren? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'trans' premise 0 is not an equality"
    let some (_, lastR) := eqChildren? arena premPairs[premPairs.size - 1]!.2
      | throw s!"step '{stepLabel}': 'trans' last premise is not an equality"
    arena.internOp .eq #[firstL, lastR]
  else if canonRule == "eq_resolve" && premPairs.size == 2 && args.isEmpty then
    let p := premPairs[0]!.2
    let some (lhs, rhs) := eqChildren? arena premPairs[1]!.2
      | throw s!"step '{stepLabel}': 'eq_resolve' premise 1 is not an equality"
    if lhs == p then
      return (arena, rhs)
    else
      throw s!"step '{stepLabel}': 'eq_resolve' premise mismatch"
  else if canonRule == "and_elim" && premPairs.size == 1 && args.size == 1 then
    let idx ← expectU32LitArg arena args[0]! "and_elim"
    let some node := arena.nodes[premPairs[0]!.2.toNat]?
      | throw "invalid premise node"
    if node.op != .and then throw s!"step '{stepLabel}': 'and_elim' premise is not 'and'"
    let cs := node.payload.children
    if idx.toNat < cs.size then
      return (arena, cs[idx.toNat]!)
    else
      throw s!"step '{stepLabel}': 'and_elim' index {idx} out of bounds"
  else if (canonRule == "reordering" || canonRule == "aci_norm") && args.size == 1 then
    let c ← expectTermArg args[0]! canonRule
    return (arena, c)
  else if canonRule == "chain_m_resolution" && args.size == 3 then
    let c ← expectTermArg args[0]! canonRule
    return (arena, c)
  else if canonRule == "ite_else_false" && args.size == 2 then
    let cond ← expectTermArg args[0]! canonRule
    let br ← expectTermArg args[1]! canonRule
    let (arena, fTid) := arena.internBoolLit false
    let (arena, lhs) ← arena.internOp .ite #[cond, br, fTid]
    let (arena, rhs) ← arena.internOp .and #[cond, br]
    arena.internOp .eq #[lhs, rhs]
  else if canonRule == "cnf_equiv_pos1" && args.size == 1 then
    let eqTid ← expectTermArg args[0]! canonRule
    let some (a, b) := eqChildren? arena eqTid
      | throw s!"step '{stepLabel}': 'cnf_equiv_pos1' arg is not an equality"
    let (arena, notEq) ← arena.internOp .not #[eqTid]
    let (arena, notA) ← arena.internOp .not #[a]
    arena.internOp .or #[notEq, notA, b]
  else if canonRule == "equiv_elim1" && premPairs.size == 1 && args.isEmpty then
    let some (a, b) := eqChildren? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'equiv_elim1' premise is not an equality"
    let (arena, notA) ← arena.internOp .not #[a]
    arena.internOp .or #[notA, b]
  else if (canonRule == "cong" || canonRule == "nary_cong") && args.size == 1 then
    let lhs ← expectTermArg args[0]! canonRule
    let some node := arena.nodes[lhs.toNat]?
      | throw "invalid cong target node"
    let origCs := node.payload.children
    if origCs.size != premPairs.size then
      throw s!"step '{stepLabel}': '{canonRule}' premise count != child count"
    let mut rhsCs : Array UInt32 := Array.emptyWithCapacity origCs.size
    for i in [0:premPairs.size] do
      let some (_, r) := eqChildren? arena premPairs[i]!.2
        | throw s!"step '{stepLabel}': '{canonRule}' premise {i} is not an equality"
      rhsCs := rhsCs.push r
    let (arena, rhsTid) ←
      match node.payload with
      | .symApp symId _ => arena.internSymApp symId rhsCs
      | _ => arena.internOp node.op rhsCs (some node.sortId)
    arena.internOp .eq #[lhs, rhsTid]
  else
    throw (s!"step '{stepLabel}' omits conclusion for rule '{canonRule}' " ++
           "(pass --proof-print-conclusion)")

/-- Lower a rule's `:args` list into typed `StepArg` words matching Ruling 2 / Phase 1–3
step layouts. -/
private def lowerStepArgs (arena : DagArena) (opc : StepOpc) (nPrem : Nat)
    (args : Array ArgItem) : Except String (Array StepArg) := do
  match opc with
  | .andElim | .notOrElim =>
    if args.size != 1 then throw s!"'{repr opc}' expects 1 index argument, got {args.size}"
    let idx ← expectU32LitArg arena args[0]! "and_elim/not_or_elim"
    return #[.rawWord idx]
  | .cnfAndPos | .cnfOrNeg =>
    if args.size != 2 then throw s!"'{repr opc}' expects (term, index) arguments"
    let t ← expectTermArg args[0]! "cnf_and_pos/cnf_or_neg"
    let idx ← expectU32LitArg arena args[1]! "cnf_and_pos/cnf_or_neg"
    return #[.termId t, .rawWord idx]
  | .resolution =>
    if args.size != 2 then throw "'resolution' expects (polarity, pivot) arguments"
    let polTid ← expectTermArg args[0]! "resolution"
    let polBit ← expectBoolPolBit arena polTid "resolution"
    let pivTid ← expectTermArg args[1]! "resolution"
    return #[.rawWord polBit, .termId pivTid]
  | .chainResolution | .chainMResolution =>
    if args.size != 3 then
      throw "'chain_m_resolution' expects (concl, (@list pol...), (@list piv...)) arguments"
    let polTids ← expectListArg args[1]! "chain_m_resolution"
    let pivTids ← expectListArg args[2]! "chain_m_resolution"
    if nPrem == 0 || polTids.size != nPrem - 1 || pivTids.size != nPrem - 1 then
      throw "'chain_m_resolution' polarity/pivot list length does not match (n_prem - 1)"
    let mut out : Array StepArg := Array.emptyWithCapacity (2 * polTids.size)
    for i in [0:polTids.size] do
      let polBit ← expectBoolPolBit arena polTids[i]! "chain_m_resolution"
      out := out.push (.rawWord polBit)
      out := out.push (.termId pivTids[i]!)
    return out
  | _ =>
    let mut out : Array StepArg := Array.emptyWithCapacity args.size
    for a in args do
      match a with
      | .term tid => out := out.push (.termId tid)
      | .emptyBv => out := out.push (.rawWord wireNoneU32)
      | .termList tids =>
        for tid in tids do
          out := out.push (.termId tid)
    return out

private def internRareRuleId (st : LowerState) (canonName : String) : LowerState × UInt32 :=
  match st.rareRuleMap[canonName]? with
  | some rid => (st, rid)
  | none =>
    let rid := st.rareRules.size.toUInt32
    ({ st with
       rareRuleMap := st.rareRuleMap.insert canonName rid
       rareRules := st.rareRules.push canonName }, rid)

/-- Lower a `ParsedScript` under `mode` into a `LoweredProof`. -/
public def lowerScript (mode : HolesMode := .phase1Holes) (script : ParsedScript) :
    Except String LoweredProof := do
  -- Pass A: Hoist all `assume` / `assert` commands to depth 0 at the front of `steps`
  -- (`FactId` `0 .. n_asserts - 1`), recording each command's hoisted `FactId`.
  let mut asserts : Array UInt32 := #[]
  let mut steps : Array LoweredStep := #[]
  let mut assumeSlotByCmd : Array UInt32 := Array.emptyWithCapacity script.cmds.size
  for cmd in script.cmds do
    match cmd with
    | .assume _ fTid =>
      let k := asserts.size.toUInt32
      asserts := asserts.push fTid
      steps := steps.push
        { opc := .assume, concl := fTid, premises := #[], args := #[.rawWord k] }
      assumeSlotByCmd := assumeSlotByCmd.push k
    | _ =>
      assumeSlotByCmd := assumeSlotByCmd.push wireNoneU32

  -- Pass B: Walk commands in lexical order, binding hoisted `assume`s as they come into
  -- lexical scope and lowering `assume-push`, `step-pop`, and `step` commands.
  let mut st : LowerState := { arena := script.arena, asserts, steps }
  for cmdIdx in [0:script.cmds.size] do
    match script.cmds[cmdIdx]! with
    | .assume hypName? fTid =>
      let factId := assumeSlotByCmd[cmdIdx]!
      if let some hname := hypName? then
        st := bindHyp st hname factId fTid
    | .assumePush hypName fTid =>
      let factId := st.steps.size.toUInt32
      let frame : ScopeFrame :=
        { pushFactId := factId, asmTid := fTid, trailMark := st.undoTrail.size }
      let newStack := st.scopeStack.push frame
      let newMax := max st.maxDepth newStack.size
      st :=
        { st with
          steps := st.steps.push { opc := .push, concl := fTid }
          scopeStack := newStack
          maxDepth := newMax }
      st := bindHyp st hypName factId fTid
    | .step true hypName concl? ruleName prems args =>
      -- `step-pop`
      if st.scopeStack.isEmpty then
        throw s!"'step-pop' '{hypName}' without an open 'assume-push' scope"
      let canon := canonRuleName ruleName
      if canon != "scope" then
        throw s!"'step-pop' '{hypName}' requires ':rule scope', got '{ruleName}'"
      if !args.isEmpty then
        throw s!"'step-pop' '{hypName}' with ':rule scope' cannot take ':args'"
      if prems.size != 1 then
        throw s!"'step-pop' '{hypName}' with ':rule scope' requires exactly 1 premise"
      let premPairs ← resolvePremises st hypName prems
      let bodyFactId := premPairs[0]!.1
      let bodyConclTid := premPairs[0]!.2
      let frame := st.scopeStack[st.scopeStack.size - 1]!
      let (arena', impTid) ← st.arena.internOp .implies #[frame.asmTid, bodyConclTid]
      if let some explicitConcl := concl? then
        if explicitConcl != impTid then
          throw s!"'step-pop' '{hypName}' declared conclusion does not match (=> F G)"
      st := { st with arena := arena', scopeStack := st.scopeStack.pop }
      st := unwindTo st frame.trailMark
      let popFactId := st.steps.size.toUInt32
      let popStep : LoweredStep :=
        { opc := .pop, concl := impTid, premises := #[bodyFactId], args := #[] }
      st :=
        { st with
          steps := st.steps.push popStep
          stats := st.stats.recordCovered "scope" }
      st := bindHyp st hypName popFactId impTid
    | .step false hypName concl? ruleName prems args =>
      -- ordinary `step`
      let canon := canonRuleName ruleName
      let premPairs ← resolvePremises st hypName prems
      let premFactIds := premPairs.map (·.1)
      let (arena', conclTid) ←
        match concl? with
        | some c => pure (st.arena, c)
        | none => synthesizeConcl st.arena canon hypName premPairs args
      st := { st with arena := arena' }
      let factId := st.steps.size.toUInt32
      match resolveRulePolicy mode ruleName with
      | .reject reason =>
        throw s!"step '{hypName}': {reason}"
      | .holeLemma =>
        let lemmaIdx := st.lemmas.size.toUInt32
        let holeStep : LoweredStep :=
          { opc := .lemma
            concl := conclTid
            premises := #[]
            args := #[.rawWord lemmaIdx] }
        st :=
          { st with
            lemmas := st.lemmas.push conclTid
            steps := st.steps.push holeStep
            stats := st.stats.recordHole canon }
        st := bindHyp st hypName factId conclTid
      | .native opc =>
        let loweredArgs ← lowerStepArgs st.arena opc premFactIds.size args
        let stepRec : LoweredStep :=
          { opc, concl := conclTid, premises := premFactIds, args := loweredArgs }
        st :=
          { st with
            steps := st.steps.push stepRec
            stats := st.stats.recordCovered canon }
        st := bindHyp st hypName factId conclTid
      | .rareCall cname =>
        let (st', rid) := internRareRuleId st cname
        st := st'
        let tailArgs ← lowerStepArgs st.arena .rare premFactIds.size args
        let stepRec : LoweredStep :=
          { opc := .rare
            concl := conclTid
            premises := premFactIds
            args := #[.rawWord rid] ++ tailArgs }
        st :=
          { st with
            steps := st.steps.push stepRec
            stats := st.stats.recordCovered canon }
        st := bindHyp st hypName factId conclTid

  if !st.scopeStack.isEmpty then
    throw s!"unclosed 'assume-push' scope at end of lowering (depth = {st.scopeStack.size})"
  if st.steps.isEmpty then
    throw "proof script contains zero proof/assumption steps"

  let lastConcl := st.steps[st.steps.size - 1]!.concl
  let endsInFalse := (st.arena.boolLit? lastConcl == some false)
  return {
    arena := st.arena
    asserts := st.asserts
    lemmas := st.lemmas
    steps := st.steps
    maxDepth := st.maxDepth
    endsInFalse
    rareRules := st.rareRules
    stats := st.stats
  }

end LeanQbe.T.Examples.Cpc.Stage1
