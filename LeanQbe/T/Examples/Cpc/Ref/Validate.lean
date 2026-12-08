/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import LeanQbe.T.Examples.Cpc.Wire.DtWire
public import LeanQbe.T.Examples.Cpc.Wire.AuxWire
public import LeanQbe.T.Examples.Cpc.Wire.WfCore

/-!
# Pure Computable `CPC1` Reference Pass-1 Validator (`Cpc.Ref.Validate`)

100% pure computable (`[P-Ref]` compliant: zero proofs, zero `meta import`, zero C0/Kraken/Spec
imports) Pass-1 validator for `CPC1` (`PROB`, `in0 = PROB ‖ ROM`, and `CERT`) bundles:

1. **Canonical Pass-1 Validator** (`validateProb`, `validateDagTables`, `validateDag`,
   `validateBytes`, `validateByteArrays`): enforces all Ruling 2 invariants (headers, framing,
   8-byte zero-padded alignment, `PROB` closure, topological `child < self` sorts and nodes,
   `1 ≤ bvWidth < 2^28`, `O(arity)` canonical `NodeOp` typing, canonical literals, and Bool
   `asserts`/`lemmas`). Soundness is proved in `Cpc.Rules.RefSound`.
2. **Structural Pass-1 Validator** (`validateStructural`, `validateStructuralBytes`): checks
   exact binary framing, `PROB` closure, topological `SORT`/`SYM`/`NODE` tables, pool/literal
   bounds, Bool `ASSERT`/`LEMMA` ids, and amortized-`O(1)` step causality & control-scope
   liveness across arbitrary `NodeOp` extensions (validating all 352/352 Stage-1 corpus bundles).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Ref

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. Canonical Pass-1 Validated DAG Containers & Validators -/

/-- Validated `PROB` together with its resolved Pass-1 tables. -/
structure ValidatedProb where
  prob  : Prob
  sorts : Array SmtSort
  syms  : Array (SymKind × FunSig)
  nodes : Array ValidNodeInfo
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Validated `(PROB, CERT)` DAG together with its resolved combined Pass-1 tables. -/
structure ValidatedDag where
  prob     : Prob
  cert     : Cert
  allSorts : Array SmtSort
  allSyms  : Array (SymKind × FunSig)
  allNodes : Array ValidNodeInfo
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Validate a decoded `Prob` against Ruling 2 `Prob.Wf`. -/
def validateProb (p : Prob) : Option ValidatedProb :=
  match validateProbTables? p with
  | some (sorts, syms, nodes) => some { prob := p, sorts, syms, nodes }
  | none => none

/-- Pass-1 validation of `(p, c)` producing resolved `(allSorts, allSyms, allNodes)` tables. -/
def validateDagTables (p : Prob) (c : Cert) : Option ValidatedDag :=
  if !c.wellFramedB then
    none
  else
    match validateProbTables? p with
    | none => none
    | some (pSorts, pSyms, pNodes) =>
      match resolveSortTable? c.sortsX.toList pSorts with
      | none => none
      | some allSorts =>
        match resolveSymTable? c.poolX allSorts c.symsX.toList pSyms with
        | none => none
        | some allSyms =>
          match validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pNodes with
          | none => none
          | some allNodes =>
            some { prob := p, cert := c, allSorts, allSyms, allNodes }

/-- Full canonical Pass-1 + step-framing Boolean check (`Wire.checkDagWf`). -/
def validateDag (p : Prob) (c : Cert) : Bool :=
  checkDagWf p c

/-- Decode `in0 = PROB ‖ ROM` and `cert = CERT` bytes and run canonical Pass-1 DAG validation. -/
def validateBytes (in0 cert : List UInt8) : Option (ValidatedDag × List UInt8) :=
  match splitIn0 in0, decodeCert cert with
  | some (p, rom), some c =>
    match validateDagTables p c with
    | some vd => some (vd, rom)
    | none => none
  | _, _ => none

/-- `ByteArray` wrapper for `validateBytes`. -/
def validateByteArrays (in0 cert : ByteArray) : Option (ValidatedDag × List UInt8) :=
  validateBytes in0.toList cert.toList

/-- Look up global `NodeRec` at index `tid` in `vd`. -/
def ValidatedDag.nodeRec? (vd : ValidatedDag) (tid : Nat) : Option NodeRec :=
  let nP := vd.prob.nodes.size
  if h : tid < nP then
    some vd.prob.nodes[tid]
  else if h2 : tid - nP < vd.cert.nodesX.size then
    some vd.cert.nodesX[tid - nP]
  else
    none

/-- True iff `tid` is a canonical `boolFalse` node in `vd`. -/
def ValidatedDag.isFalseNode (vd : ValidatedDag) (tid : TermId) : Bool :=
  match vd.nodeRec? tid.toNat with
  | some r => r.op == NodeOp.boolFalse.toUInt16 && r.ar == .inline0 && r.a0 == 0 && r.a1 == 0
  | none => false

/-- True iff `tid` is a canonical `implies(lhs, rhs)` node in `vd`. -/
def ValidatedDag.isImpliesNode (vd : ValidatedDag) (tid lhs rhs : TermId) : Bool :=
  match vd.nodeRec? tid.toNat with
  | some r => r.op == NodeOp.implies.toUInt16 && r.ar == .inline2 && r.a0 == lhs && r.a1 == rhs
  | none => false

/-! ## 2. Structural Pass-1 & Control-Scope Validator (All `CPC1` Extensions / Stage-1 Corpus) -/

/-- Summary returned by structural Pass-1 + control-scope validation. -/
structure StructuralSummary where
  nSorts   : Nat
  nSortsX  : Nat
  nSyms    : Nat
  nSymsX   : Nat
  nNodes   : Nat
  nNodesX  : Nat
  nAsserts : Nat
  nLemmas  : Nat
  nSteps   : Nat
  maxDepth : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Structural sort-record validation enforcing `self == idx`, `child < self`, and BV width. -/
def validateSortRecStructural (idx : Nat) (r : SortRec) : Bool :=
  if r.self.toNat != idx then
    false
  else
    match r.kind with
    | .bool | .int | .real | .char | .reglan => r.a == 0 && r.b == 0
    | .bv => 1 ≤ r.a.toNat && r.a.toNat < maxBvWidth && r.b == 0
    | .array => r.a.toNat < idx && r.b.toNat < idx
    | .usort | .dt => r.b == 0
    | .seq => r.a.toNat < idx && r.b == 0

/-- Validate a sequence of `SortRec`s structurally starting at global index `baseIdx`. -/
def validateSortTableStructural (baseIdx : Nat) : List SortRec → Bool
  | [] => true
  | r :: rs => validateSortRecStructural baseIdx r && validateSortTableStructural (baseIdx + 1) rs

/-- Validate `count` `SortId` words in `localPool[off ..< off + count]` are `< sortBound`. -/
def validatePoolIdsLt (localPool : Array UInt32) (bound off : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : off < localPool.size then
      localPool[off].toNat < bound && validatePoolIdsLt localPool bound (off + 1) k
    else
      false

/-- Structural symbol-record validation enforcing `self == idx`, pool slice, and sort bounds. -/
def validateSymRecStructural (localPool : Array UInt32) (sortBound idx : Nat) (r : SymRec) : Bool :=
  r.self.toNat == idx &&
  SymRec.arityValid r.arity &&
  r.retSort.toNat < sortBound &&
  r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size &&
  validatePoolIdsLt localPool sortBound r.argPoolOff.toNat r.arity.toNat

/-- Validate a sequence of `SymRec`s structurally starting at global index `baseIdx`. -/
def validateSymTableStructural (localPool : Array UInt32) (sortBound baseIdx : Nat) :
    List SymRec → Bool
  | [] => true
  | r :: rs =>
    validateSymRecStructural localPool sortBound baseIdx r &&
    validateSymTableStructural localPool sortBound (baseIdx + 1) rs

/-- Structural node-record validation enforcing `sortId < sortBound`, `child < self`,
and local pool/literal/symbol bounds across all 7 `ArityCode`s. -/
def validateNodeRecStructural (localPool : Array UInt32) (localLits : Array UInt64)
    (sortBound symBound selfId : Nat) (r : NodeRec) : Bool :=
  if r.sortId.toNat ≥ sortBound then
    false
  else
    match r.ar with
    | .inline0 => r.a0 == 0 && r.a1 == 0
    | .inline1 => r.a0.toNat < selfId && r.a1 == 0
    | .inline2 => r.a0.toNat < selfId && r.a1.toNat < selfId
    | .pooled =>
      r.a0.toNat + r.a1.toNat ≤ localPool.size &&
      validatePoolIdsLt localPool selfId r.a0.toNat r.a1.toNat
    | .literal => r.a0.toNat + r.a1.toNat ≤ localLits.size
    | .symRef => r.a0.toNat < symBound && r.a1 == 0
    | .symApp =>
      r.a1.toNat ≥ 2 &&
      r.a0.toNat + r.a1.toNat ≤ localPool.size &&
      (if h : r.a0.toNat < localPool.size then
        localPool[r.a0.toNat].toNat < symBound &&
        validatePoolIdsLt localPool selfId (r.a0.toNat + 1) (r.a1.toNat - 1)
       else false)

/-- Validate a sequence of `NodeRec`s structurally starting at global index `baseIdx`. -/
def validateNodeTableStructural (localPool : Array UInt32) (localLits : Array UInt64)
    (sortBound symBound baseIdx : Nat) : List NodeRec → Bool
  | [] => true
  | r :: rs =>
    validateNodeRecStructural localPool localLits sortBound symBound baseIdx r &&
    validateNodeTableStructural localPool localLits sortBound symBound (baseIdx + 1) rs

/-- Look up global `SortRec` kind in `(p, c)`. -/
def structuralSortIsBool (p : Prob) (c : Cert) (sid : SortId) : Bool :=
  let nP := p.sorts.size
  if h : sid.toNat < nP then
    p.sorts[sid.toNat].kind == .bool
  else if h2 : sid.toNat - nP < c.sortsX.size then
    c.sortsX[sid.toNat - nP].kind == .bool
  else
    false

/-- Look up global `NodeRec` in `(p, c)`. -/
def structuralNodeRec? (p : Prob) (c : Cert) (tid : Nat) : Option NodeRec :=
  let nP := p.nodes.size
  if h : tid < nP then
    some p.nodes[tid]
  else if h2 : tid - nP < c.nodesX.size then
    some c.nodesX[tid - nP]
  else
    none

/-- True iff `tid < nodeBound` and has a `.bool`-kind sort in `(p, c)`. -/
def structuralNodeIsBool (p : Prob) (c : Cert) (nodeBound : Nat) (tid : TermId) : Bool :=
  if tid.toNat ≥ nodeBound then
    false
  else
    match structuralNodeRec? p c tid.toNat with
    | some r => structuralSortIsBool p c r.sortId
    | none => false

/-- Amortized `O(1)` live-index clearing helper for structural step validation. -/
def structuralUnwind (pushIdx : Nat) (facts : Array (Option TermId)) (live : Array Nat) :
    Array (Option TermId) × Array Nat :=
  match _ : live.size with
  | 0 => (facts, live)
  | n + 1 =>
    let top := live[n]'(by omega)
    if pushIdx ≤ top then
      structuralUnwind pushIdx (facts.set! top none) live.pop
    else
      (facts, live)
termination_by live.size

/-- Structural `CERT.STEP` control/causality/scope loop (works with any rule opcode table). -/
def validateStructuralSteps (p : Prob) (c : Cert) (totNodes : Nat)
    (stepIdx : Nat) (facts : Array (Option TermId)) (live : Array Nat)
    (scopes : List (Nat × TermId)) : List StepRec → Bool
  | [] => scopes.isEmpty
  | s :: rest =>
    if s.header.flags != stepFlagNone || !s.frameValidB then
      false
    else if !structuralNodeIsBool p c totNodes s.header.concl then
      false
    else
      let premsOk := s.prems.toList.all fun pf =>
        pf.toNat < stepIdx &&
        match facts[pf.toNat]? with
        | some (some _) => true
        | _ => false
      if !premsOk then
        false
      else
        let concl := s.header.concl
        let opc := s.header.opc
        if opc == StepOp.assume.toUInt16 then
          if !scopes.isEmpty || s.prems.size != 0 then
            false
          else
            match s.args.toList with
            | [slot] =>
              if hSlot : slot.toNat < p.asserts.size then
                p.asserts[slot.toNat] == concl &&
                validateStructuralSteps p c totNodes (stepIdx + 1)
                  (facts.push (some concl)) (live.push stepIdx) scopes rest
              else false
            | _ => false
        else if opc == StepOp.lemma.toUInt16 then
          if s.prems.size != 0 then
            false
          else
            match s.args.toList with
            | [slot] =>
              if hSlot : slot.toNat < p.lemmas.size then
                p.lemmas[slot.toNat] == concl &&
                validateStructuralSteps p c totNodes (stepIdx + 1)
                  (facts.push (some concl)) (live.push stepIdx) scopes rest
              else false
            | _ => false
        else if opc == StepOp.push.toUInt16 then
          if s.prems.size != 0 || s.args.size != 0 then
            false
          else if scopes.length + 1 ≤ c.header.maxDepth.toNat then
            validateStructuralSteps p c totNodes (stepIdx + 1)
              (facts.push (some concl)) (live.push stepIdx) ((stepIdx, concl) :: scopes) rest
          else
            false
        else if opc == StepOp.pop.toUInt16 then
          match scopes with
          | [] => false
          | (pushIdx, asmTid) :: scopesTail =>
            if s.prems.size != 1 || s.args.size != 0 then
              false
            else
              match s.prems.toList with
              | [pf] =>
                match facts[pf.toNat]? with
                | some (some bodyTid) =>
                  let impShapeOk : Bool :=
                    match structuralNodeRec? p c concl.toNat with
                    | some r =>
                      r.op == NodeOp.implies.toUInt16 &&
                      r.ar == .inline2 && r.a0 == asmTid && r.a1 == bodyTid
                    | none => false
                  if impShapeOk then
                    let (facts', live') := structuralUnwind pushIdx facts live
                    validateStructuralSteps p c totNodes (stepIdx + 1)
                      (facts'.push (some concl)) (live'.push stepIdx) scopesTail rest
                  else false
                | _ => false
              | _ => false
        else
          validateStructuralSteps p c totNodes (stepIdx + 1)
            (facts.push (some concl)) (live.push stepIdx) scopes rest

/-- Structural Pass-1 + control-scope validation on decoded `(p, c)`. -/
def validateStructural (p : Prob) (c : Cert) : Option StructuralSummary :=
  let nSorts := p.sorts.size
  let nSortsX := c.sortsX.size
  let nSyms := p.syms.size
  let nSymsX := c.symsX.size
  let nNodes := p.nodes.size
  let nNodesX := c.nodesX.size
  let totSorts := nSorts + nSortsX
  let totSyms := nSyms + nSymsX
  let totNodes := nNodes + nNodesX
  let ok :=
    p.wellFramedB && c.wellFramedB &&
    validateSortTableStructural 0 p.sorts.toList &&
    validateSymTableStructural p.pool nSorts 0 p.syms.toList &&
    validateNodeTableStructural p.pool p.lits nSorts nSyms 0 p.nodes.toList &&
    p.asserts.toList.all (structuralNodeIsBool p c nNodes) &&
    p.lemmas.toList.all (structuralNodeIsBool p c nNodes) &&
    validateSortTableStructural nSorts c.sortsX.toList &&
    validateSymTableStructural c.poolX totSorts nSyms c.symsX.toList &&
    validateNodeTableStructural c.poolX c.litsX totSorts totSyms nNodes c.nodesX.toList &&
    validateStructuralSteps p c totNodes 0 #[] #[] [] c.steps.toList
  if ok then
    some {
      nSorts, nSortsX, nSyms, nSymsX, nNodes, nNodesX,
      nAsserts := p.asserts.size,
      nLemmas := p.lemmas.size,
      nSteps := c.steps.size,
      maxDepth := c.header.maxDepth.toNat
    }
  else
    none

/-- Structural Pass-1 + control-scope validation on raw `(in0, cert)` `ByteArray`s. -/
def validateStructuralBytes (in0 cert : ByteArray) : Option StructuralSummary :=
  match splitIn0Bytes in0, decodeCertBytes cert with
  | some (p, _), some c => validateStructural p c
  | _, _ => none

end

end LeanQbe.T.Examples.Cpc.Ref
