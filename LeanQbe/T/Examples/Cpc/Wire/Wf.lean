/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import Std.Data.HashMap
import Init.Omega

/-!
# `CPC1` DAG Well-Formedness (`Prob.Wf`, `DagWf`) & Problem Semantics (`Cpc.Wire.Wf`)

Implements Pass-1 `CPC1` DAG well-formedness and problem denotational semantics per Ruling 2 of
`final_cpc_phased_plan_fable.md`:
1. Canonical `u64` literal limb codecs (`natToLimbsLE` / `limbsToNat`, `bvNatToLimbsLE`,
   `ratToLimbsLE?` / `limbsToRat?`, `strToLimbsLE` / `limbsToSmtString?`) with `<= std3`
   round-trip and canonical-range theorems.
2. In-place `O(|PROB| + |CERT|)` DAG validation (`Prob.checkWf` / `Prob.Wf` and
   `checkDagWf` / `DagWf`), checking header/section framing, topological `child < self` ordering
   on sorts and nodes, `1 ≤ bvWidth < 2^28`, symbol arity/pool bounds, `O(arity)` `NodeOp` sort
   checking, canonical literals, `PROB` closure, Bool-sorted `asserts`/`lemmas`, and `CERT.STEP`
   causality & scope balance.
3. Problem signature `Prob.sig : SmtLib2.Sig`, well-founded DAG evaluation `Prob.evalNode`,
   `Prob.Holds`, and `Prob.Unsat`, plus validated fail-closed byte decoders `decodeProbWf`,
   `splitIn0Wf`, and `decodeCertWf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

/-! ## 1. Canonical `STR_LIT` `u64` Limb Codec (`SmtString`) -/

/-- Encode an `SmtString` (`List SmtChar`) as `u64` code-point limbs (`< 0x30000`). -/
def strToLimbsLE (cs : SmtString) : List UInt64 :=
  cs.map fun c => UInt64.ofNat c.val

/-- Decode `STR_LIT` `u64` limbs into `SmtString`, rejecting any limb `≥ 0x30000`. -/
def limbsToSmtString? : List UInt64 → Option SmtString
  | [] => some []
  | l :: ls =>
    match SmtChar.ofNat? l.toNat with
    | none => none
    | some c =>
      match limbsToSmtString? ls with
      | none => none
      | some rest => some (c :: rest)

/-! ## 2. Sort, Symbol, and Node Table Validation (`Prob.Wf` & `DagWf`) -/

/-- Validate one `SortRec` at global index `acc.size`, enforcing `self == acc.size`, topological
`child < self`, and `1 ≤ bvWidth < 2^28` (disallowing Phase-3 `.dt`/`.reglan` while `nDt == 0`). -/
def resolveSortRec? (acc : Array SmtSort) (r : SortRec) : Option SmtSort :=
  if r.self.toNat != acc.size then
    none
  else
    match r.kind with
    | .bool => if r.a == 0 && r.b == 0 then some .bool else none
    | .int  => if r.a == 0 && r.b == 0 then some .int else none
    | .real => if r.a == 0 && r.b == 0 then some .real else none
    | .bv   =>
      if 1 ≤ r.a.toNat && r.a.toNat < maxBvWidth && r.b == 0 then
        some (.bv r.a.toNat)
      else
        none
    | .array =>
      if h1 : r.a.toNat < acc.size then
        if h2 : r.b.toNat < acc.size then
          some (.array acc[r.a.toNat] acc[r.b.toNat])
        else none
      else none
    | .usort => if r.b == 0 then some (.usort r.a.toNat) else none
    | .seq =>
      if h1 : r.a.toNat < acc.size then
        if r.b == 0 then some (.seq acc[r.a.toNat]) else none
      else none
    | .char => if r.a == 0 && r.b == 0 then some .char else none
    | .reglan | .dt => none

/-- Validate a sequence of `SortRec`s starting from `acc`. -/
def resolveSortTable? (sorts : List SortRec) (acc : Array SmtSort := #[]) :
    Option (Array SmtSort) :=
  match sorts with
  | [] => some acc
  | r :: rs =>
    match resolveSortRec? acc r with
    | none => none
    | some s => resolveSortTable? rs (acc.push s)

/-- Total fallback sort resolver used to define `Prob.sig` and `Prob.nodeSort` totally on all
`Prob` values (agrees with `resolveSortTable?` whenever `resolveSortTable?` succeeds). -/
def resolveSortRecTotal (acc : Array SmtSort) (r : SortRec) : SmtSort :=
  (resolveSortRec? acc r).getD .bool

/-- Total sort-table resolver (`(resolveSortsTotal rs acc).size = acc.size + rs.length`). -/
def resolveSortsTotal : List SortRec → Array SmtSort → Array SmtSort
  | [], acc => acc
  | r :: rs, acc => resolveSortsTotal rs (acc.push (resolveSortRecTotal acc r))

/-- Read `count` `u32` `SortId`s from `localPool` starting at `off`, failing if out of bounds or
any `SortId ≥ sorts.size`. -/
def resolvePoolSorts? (localPool : Array UInt32) (sorts : Array SmtSort)
    (off : Nat) : Nat → Option (List SmtSort)
  | 0 => some []
  | k + 1 =>
    if h1 : off < localPool.size then
      let sid := localPool[off]
      if h2 : sid.toNat < sorts.size then
        match resolvePoolSorts? localPool sorts (off + 1) k with
        | some rest => some (sorts[sid.toNat] :: rest)
        | none => none
      else none
    else none

/-- Validate one `SymRec` at global index `acc.size`. -/
def resolveSymRec? (localPool : Array UInt32) (sorts : Array SmtSort)
    (acc : Array (SymKind × FunSig)) (r : SymRec) : Option (SymKind × FunSig) :=
  if r.self.toNat != acc.size || !SymRec.arityValid r.arity then
    none
  else if !((r.kind == .funSym) || (r.kind == .varSym && r.arity == 0)) then
    none
  else if hret : r.retSort.toNat < sorts.size then
    if r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size then
      match resolvePoolSorts? localPool sorts r.argPoolOff.toNat r.arity.toNat with
      | some argSorts => some (r.kind, { args := argSorts, ret := sorts[r.retSort.toNat] })
      | none => none
    else none
  else none

/-- Validate a sequence of `SymRec`s starting from `acc`. -/
def resolveSymTable? (localPool : Array UInt32) (sorts : Array SmtSort)
    (syms : List SymRec) (acc : Array (SymKind × FunSig) := #[]) :
    Option (Array (SymKind × FunSig)) :=
  match syms with
  | [] => some acc
  | r :: rs =>
    match resolveSymRec? localPool sorts acc r with
    | none => none
    | some entry => resolveSymTable? localPool sorts rs (acc.push entry)

/-- Per-node static summary cached during Pass-1 DAG validation (`O(1)` lookup by parent nodes). -/
structure ValidNodeInfo where
  sort      : SmtSort
  natLit?   : Option Nat := none
  varSymId? : Option Nat := none
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Check that every element in `xs` equals `s0`. -/
def allEqSort (s0 : SmtSort) : List SmtSort → Bool
  | [] => true
  | s :: ss => s == s0 && allEqSort s0 ss

/-- Extract widths of a non-empty list of `.bv` sorts and fold `(w0 :: ws)` left with `+`. -/
def sumBvWidths? : List SmtSort → Option Nat
  | [] => none
  | .bv w0 :: rest =>
    let rec loop (acc : Nat) : List SmtSort → Option Nat
      | [] => some acc
      | .bv w :: ss => loop (acc + w) ss
      | _ => none
    loop w0 rest
  | _ => none

/-- Validate that every node index in `varNodes` is a `.varSym` `symRef` node in `acc`. -/
def allVarSymNodesB (acc : Array ValidNodeInfo) : List Nat → Bool
  | [] => true
  | c :: cs =>
    if h : c < acc.size then
      acc[c].varSymId?.isSome && allVarSymNodesB acc cs
    else
      false

/-- Check `O(arity)` operator typing `typeOf(op, childInfos, declSort)` on an operator node
(`ar ∈ {inline0, inline1, inline2, pooled}`), returning `true` iff well-sorted. -/
def checkOpTypingB (acc : Array ValidNodeInfo) (op : NodeOp)
    (children : List Nat) (declSort : SmtSort) : Bool :=
  let childSorts := children.map fun c => if h : c < acc.size then acc[c].sort else .bool
  let natAt? (c : Nat) : Option Nat := if h : c < acc.size then acc[c].natLit? else none
  match op with
  | .boolTrue | .boolFalse => children.isEmpty && declSort == .bool
  | .not                   => childSorts == [.bool] && declSort == .bool
  | .and | .or | .xor      => children.length ≥ 2 && allEqSort .bool childSorts && declSort == .bool
  | .implies               => childSorts == [.bool, .bool] && declSort == .bool
  | .eq | .distinct =>
    match childSorts with
    | s0 :: s1 :: rs => allEqSort s0 (s1 :: rs) && declSort == .bool
    | _ => false
  | .ite =>
    match childSorts with | [.bool, s1, s2] => s1 == s2 && declSort == s1 | _ => false
  | .intNegOp | .intAbs | .intPow2 | .intLog2 | .intDivByZero | .modByZero =>
    childSorts == [.int] && declSort == .int
  | .intIsPow2 => childSorts == [.int] && declSort == .bool
  | .intAdd | .intMul => children.length ≥ 2 && allEqSort .int childSorts && declSort == .int
  | .intSub | .intDiv | .intMod | .intDivTotal | .intModTotal =>
    childSorts == [.int, .int] && declSort == .int
  | .intLe | .intLt | .intGe | .intGt => childSorts == [.int, .int] && declSort == .bool
  | .toReal => childSorts == [.int] && declSort == .real
  | .toInt  => childSorts == [.real] && declSort == .int
  | .isInt  => childSorts == [.real] && declSort == .bool
  | .realNegOp | .realAbs | .realDivByZero => childSorts == [.real] && declSort == .real
  | .realAdd | .realMul => children.length ≥ 2 && allEqSort .real childSorts && declSort == .real
  | .realSub | .realDiv | .realDivTotal => childSorts == [.real, .real] && declSort == .real
  | .realLe | .realLt | .realGe | .realGt => childSorts == [.real, .real] && declSort == .bool
  | .bvnot | .bvneg => match childSorts with | [.bv w] => declSort == .bv w | _ => false
  | .bvnego         => match childSorts with | [.bv _] => declSort == .bool | _ => false
  | .ubvToInt | .sbvToInt | .bvSize =>
    match childSorts with | [.bv _] => declSort == .int | _ => false
  | .bvand | .bvor | .bvxor | .bvadd | .bvmul =>
    match childSorts with
    | .bv w :: s1 :: rest => allEqSort (.bv w) (s1 :: rest) && declSort == .bv w
    | _ => false
  | .bvnand | .bvnor | .bvxnor | .bvsub | .bvudiv | .bvurem | .bvsdiv | .bvsrem | .bvsmod
  | .bvshl | .bvlshr | .bvashr =>
    match childSorts with | [.bv w1, .bv w2] => w1 == w2 && declSort == .bv w1 | _ => false
  | .bvcomp =>
    match childSorts with | [.bv w1, .bv w2] => w1 == w2 && declSort == .bv 1 | _ => false
  | .bvconcat =>
    if children.length < 2 then false
    else match sumBvWidths? childSorts with
      | some tw => 1 ≤ tw && tw < maxBvWidth && declSort == .bv tw
      | none => false
  | .bvextract =>
    match children, childSorts with
    | [cHi, cLo, _], [.int, .int, .bv w] =>
      match natAt? cHi, natAt? cLo with
      | some hi, some lo => lo ≤ hi && hi < w && declSort == .bv (hi - lo + 1)
      | _, _ => false
    | _, _ => false
  | .bvZeroExtend | .bvSignExtend =>
    match children, childSorts with
    | [cK, _], [.int, .bv w] =>
      match natAt? cK with
      | some k => w + k < maxBvWidth && declSort == .bv (w + k)
      | none => false
    | _, _ => false
  | .bvRepeat =>
    match children, childSorts with
    | [cK, _], [.int, .bv w] =>
      match natAt? cK with
      | some k => 1 ≤ k && w * k < maxBvWidth && declSort == .bv (w * k)
      | none => false
    | _, _ => false
  | .bvRotateLeft | .bvRotateRight =>
    match children, childSorts with
    | [cK, _], [.int, .bv w] => (natAt? cK).isSome && declSort == .bv w
    | _, _ => false
  | .bvult | .bvule | .bvugt | .bvuge | .bvslt | .bvsle | .bvsgt | .bvsge
  | .bvuaddo | .bvsaddo | .bvumulo | .bvsmulo | .bvusubo | .bvssubo | .bvsdivo =>
    match childSorts with | [.bv w1, .bv w2] => w1 == w2 && declSort == .bool | _ => false
  | .intToBv =>
    match children, childSorts with
    | [cW, _], [.int, .int] =>
      match natAt? cW with
      | some w => 1 ≤ w && w < maxBvWidth && declSort == .bv w
      | none => false
    | _, _ => false
  | .arraySelect =>
    match childSorts with | [.array idx elem, sI] => sI == idx && declSort == elem | _ => false
  | .arrayStore =>
    match childSorts with
    | [.array idx elem, sI, sE] => sI == idx && sE == elem && declSort == .array idx elem
    | _ => false
  | .arrayConst =>
    match childSorts, declSort with | [sE], .array _ elem => sE == elem | _, _ => false
  | .purify => match childSorts with | [s] => declSort == s | _ => false
  | .arrayDeqDiff =>
    match childSorts with
    | [.array i1 e1, .array i2 e2] => i1 == i2 && e1 == e2 && declSort == i1
    | _ => false
  | .forallOp | .existsOp =>
    if children.length < 2 then false
    else match splitInitLast? children with
      | some (varNodes, bodyNode) =>
        !varNodes.isEmpty && allVarSymNodesB acc varNodes &&
        (if h : bodyNode < acc.size then acc[bodyNode].sort == .bool else false) &&
        declSort == .bool
      | none => false
  | .seqEmpty => children.isEmpty && declSort.isSeq
  | .seqUnit  => match childSorts with | [elem] => declSort == .seq elem | _ => false
  | .seqConcat =>
    match childSorts with
    | .seq elem :: s1 :: rest => allEqSort (.seq elem) (s1 :: rest) && declSort == .seq elem
    | _ => false
  | .seqLen => match childSorts with | [.seq _] => declSort == .int | _ => false
  | _ => false

/-- Check argument sorts of a `symApp` against `dom : List SmtSort`. -/
def symAppArgsMatchB (acc : Array ValidNodeInfo) : List Nat → List SmtSort → Bool
  | [], [] => true
  | c :: cs, s :: ss =>
    if h : c < acc.size then
      acc[c].sort == s && symAppArgsMatchB acc cs ss
    else
      false
  | _, _ => false

/-- True iff `op` is a binder opcode (`forallOp`/`existsOp`/`lambdaOp`), pooled for `k ≥ 2`. -/
def isBinderNodeOp : NodeOp → Bool
  | .forallOp | .existsOp | .lambdaOp => true
  | _ => false

/-- True iff `op` is a literal or symbol tag that must NOT appear under `ar ∈ {0..3}`. -/
def isNonOpNodeTag : NodeOp → Bool
  | .symRef | .symApp | .intPos | .intNeg | .realLit | .bvLit | .strLit => true
  | _ => false

/-- Validate one `NodeRec` at global `selfId = acc.size`, enforcing `child < self`, slice bounds,
canonical literals, and `O(arity)` sort checking. -/
def validateNodeRec? (localPool : Array UInt32) (localLits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (acc : Array ValidNodeInfo) (r : NodeRec) : Option ValidNodeInfo := do
  if hSort : r.sortId.toNat < sorts.size then
    let declSort := sorts[r.sortId.toNat]
    let op ← NodeOp.ofUInt16? r.op
    let selfId := acc.size
    match r.ar with
    | .symRef =>
      if op != .symRef || r.a1 != 0 then none
      else if hSym : r.a0.toNat < syms.size then
        let (skind, fsig) := syms[r.a0.toNat]
        if fsig.args.isEmpty && fsig.ret == declSort then
          let vId? := if skind == .varSym then some r.a0.toNat else none
          some { sort := declSort, varSymId? := vId? }
        else none
      else none
    | .symApp =>
      if op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > localPool.size then
        none
      else if hOff : r.a0.toNat < localPool.size then
        let symId := localPool[r.a0.toNat].toNat
        if hSym : symId < syms.size then
          let (skind, fsig) := syms[symId]
          let argCnt := r.a1.toNat - 1
          if skind != .funSym || fsig.args.length != argCnt || fsig.ret != declSort then
            none
          else do
            let argIds ← extractPoolChildren? localPool selfId (r.a0.toNat + 1) argCnt
            if symAppArgsMatchB acc argIds fsig.args then
              some { sort := declSort }
            else none
        else none
      else none
    | .literal =>
      if r.a0.toNat + r.a1.toNat > localLits.size then none
      else do
        let limbs ← extractLitLimbs? localLits r.a0.toNat r.a1.toNat
        match op with
        | .intPos =>
          if declSort == .int && nonZeroTopLimbB limbs then
            some { sort := .int, natLit? := some (limbsToNat limbs) }
          else none
        | .intNeg =>
          if declSort == .int && !limbs.isEmpty && nonZeroTopLimbB limbs then
            some { sort := .int }
          else none
        | .realLit =>
          if declSort == .real && (limbsToRat? limbs).isSome then
            some { sort := .real }
          else none
        | .bvLit =>
          match declSort with
          | .bv w => if bvLitCanonicalB w limbs then some { sort := .bv w } else none
          | _ => none
        | .strLit =>
          if declSort == .seq .char && (limbsToSmtString? limbs).isSome then
            some { sort := .seq .char }
          else none
        | _ => none
    | .inline0 =>
      if isNonOpNodeTag op || isBinderNodeOp op || r.a0 != 0 || r.a1 != 0 then none
      else if checkOpTypingB acc op [] declSort then some { sort := declSort }
      else none
    | .inline1 =>
      if isNonOpNodeTag op || isBinderNodeOp op || r.a0.toNat ≥ selfId || r.a1 != 0 then none
      else if checkOpTypingB acc op [r.a0.toNat] declSort then some { sort := declSort }
      else none
    | .inline2 =>
      if isNonOpNodeTag op || isBinderNodeOp op ||
          r.a0.toNat ≥ selfId || r.a1.toNat ≥ selfId then
        none
      else if checkOpTypingB acc op [r.a0.toNat, r.a1.toNat] declSort then
        some { sort := declSort }
      else none
    | .pooled =>
      let cnt := r.a1.toNat
      let cntOk := if isBinderNodeOp op then cnt ≥ 2 else cnt ≥ 3
      if isNonOpNodeTag op || !cntOk || r.a0.toNat + cnt > localPool.size then
        none
      else do
        let children ← extractPoolChildren? localPool selfId r.a0.toNat cnt
        if checkOpTypingB acc op children declSort then
          some { sort := declSort }
        else none
  else
    none

/-- Validate a sequence of `NodeRec`s starting from `acc`. -/
def validateNodeTable? (localPool : Array UInt32) (localLits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (nodes : List NodeRec) (acc : Array ValidNodeInfo := #[]) :
    Option (Array ValidNodeInfo) :=
  match nodes with
  | [] => some acc
  | r :: rs =>
    match validateNodeRec? localPool localLits sorts syms acc r with
    | none => none
    | some info => validateNodeTable? localPool localLits sorts syms rs (acc.push info)

/-- Check that every `TermId` in `ids` lies in `[0 ..< nodeInfos.size)` and has `Bool` sort. -/
def allBoolNodeIdsB (nodeInfos : Array ValidNodeInfo) (ids : List TermId) : Bool :=
  ids.all fun tid =>
    if h : tid.toNat < nodeInfos.size then
      nodeInfos[tid.toNat].sort == .bool
    else
      false

/-- Validate `PROB` against all Ruling 2 `DagWf` invariants, returning the resolved
`(sorts, syms, nodeInfos)` tables on success. -/
def validateProbTables? (p : Prob) :
    Option (Array SmtSort × Array (SymKind × FunSig) × Array ValidNodeInfo) := do
  if !p.wellFramedB || p.header.nDt != 0 then
    none
  else do
    let sorts ← resolveSortTable? p.sorts.toList #[]
    let syms  ← resolveSymTable? p.pool sorts p.syms.toList #[]
    let nodes ← validateNodeTable? p.pool p.lits sorts syms p.nodes.toList #[]
    if allBoolNodeIdsB nodes p.asserts.toList && allBoolNodeIdsB nodes p.lemmas.toList then
      some (sorts, syms, nodes)
    else
      none

/-- Computable Boolean decision procedure for Ruling 2 `Prob.Wf`. -/
def Prob.checkWf (p : Prob) : Bool :=
  (validateProbTables? p).isSome

/-- Ruling 2 `DagWf` restricted to `PROB`: headers, framing, topological sorts/nodes, `typeOf`,
canonical literals, `PROB` closure, and Bool-sorted `asserts`/`lemmas`. -/
def Prob.Wf (p : Prob) : Prop :=
  p.checkWf = true

instance Prob.instDecidableWf (p : Prob) : Decidable p.Wf :=
  inferInstanceAs (Decidable (p.checkWf = true))

/-! ### Full `(Prob, Cert)` Pass-1 & Control-Scope `DagWf` Validator -/

/-- Overwrite `facts[startIdx ..< facts.size]` with `none` when closing a `PUSH` scope. -/
def clearPoppedFacts (facts : Array (Option TermId)) (startIdx : Nat) :
    Array (Option TermId) :=
  let rec loop (i : Nat) (cur : Array (Option TermId)) : Array (Option TermId) :=
    if i < cur.size then
      loop (i + 1) (cur.set! i none)
    else
      cur
  termination_by cur.size - i
  loop startIdx facts

/-- Check whether node `tid` in the combined `(PROB, CERT)` DAG is `(implies lhs rhs)`. -/
def isImpliesNodeB (p : Prob) (c : Cert) (tid lhs rhs : TermId) : Bool :=
  let nP := p.nodes.size
  let rec? : Option NodeRec :=
    if h : tid.toNat < nP then
      some p.nodes[tid.toNat]
    else if h2 : tid.toNat - nP < c.nodesX.size then
      some c.nodesX[tid.toNat - nP]
    else
      none
  match rec? with
  | some r =>
    r.op == NodeOp.implies.toUInt16 && r.ar == .inline2 && r.a0 == lhs && r.a1 == rhs
  | none => false

/-- Validate `CERT.STEP` opcodes, flags, Bool conclusions, causal/live premise citations,
and `ASSUME`/`LEMMA`/`PUSH`/`POP` control discipline. -/
def validateCertStepsLoop (p : Prob) (c : Cert) (allNodes : Array ValidNodeInfo)
    (stepIdx : Nat) (facts : Array (Option TermId))
    (scopes : List (Nat × TermId)) : List StepRec → Bool
  | [] => scopes.isEmpty
  | s :: rest =>
    match StepOp.ofUInt16? s.header.opc with
    | none => false
    | some opc =>
      if s.header.flags != stepFlagNone then false
      else if !s.frameValidB then false
      else if hConcl : s.header.concl.toNat < allNodes.size then
        if allNodes[s.header.concl.toNat].sort != .bool then false
        else
          let premsOk := s.prems.toList.all fun pf =>
            pf.toNat < stepIdx &&
            match facts[pf.toNat]? with
            | some (some _) => true
            | _ => false
          if !premsOk then false
          else
            let concl := s.header.concl
            match opc with
            | .assume =>
              if !scopes.isEmpty || s.prems.size != 0 || s.args.size != 1 then false
              else
                let slot := s.args[0]!.toNat
                if hSlot : slot < p.asserts.size then
                  p.asserts[slot] == concl &&
                  validateCertStepsLoop p c allNodes (stepIdx + 1)
                    (facts.push (some concl)) scopes rest
                else false
            | .lemma =>
              if s.prems.size != 0 || s.args.size != 1 then false
              else
                let slot := s.args[0]!.toNat
                if hSlot : slot < p.lemmas.size then
                  p.lemmas[slot] == concl &&
                  validateCertStepsLoop p c allNodes (stepIdx + 1)
                    (facts.push (some concl)) scopes rest
                else false
            | .push =>
              if s.prems.size != 0 || s.args.size != 0 then false
              else
                let scopes' := (stepIdx, concl) :: scopes
                scopes'.length ≤ c.header.maxDepth.toNat &&
                validateCertStepsLoop p c allNodes (stepIdx + 1)
                  (facts.push (some concl)) scopes' rest
            | .pop =>
              match scopes with
              | [] => false
              | (pushIdx, asmTid) :: scopesTail =>
                if s.prems.size != 1 || s.args.size != 0 then false
                else
                  let bodyFact := s.prems[0]!.toNat
                  match facts[bodyFact]? with
                  | some (some bodyTid) =>
                    isImpliesNodeB p c concl asmTid bodyTid &&
                    let cleared := clearPoppedFacts facts pushIdx
                    validateCertStepsLoop p c allNodes (stepIdx + 1)
                      (cleared.push (some concl)) scopesTail rest
                  | _ => false
            | _ =>
              validateCertStepsLoop p c allNodes (stepIdx + 1)
                (facts.push (some concl)) scopes rest
      else false

/-- Computable Boolean decision procedure for full `(Prob, Cert)` Ruling 2 `DagWf`. -/
def checkDagWf (p : Prob) (c : Cert) : Bool :=
  if !c.wellFramedB then
    false
  else
    match validateProbTables? p with
    | none => false
    | some (pSorts, pSyms, pNodes) =>
      match resolveSortTable? c.sortsX.toList pSorts with
      | none => false
      | some allSorts =>
        match resolveSymTable? c.poolX allSorts c.symsX.toList pSyms with
        | none => false
        | some allSyms =>
          match validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pNodes with
          | none => false
          | some allNodes =>
            validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList

/-- Full Ruling 2 Pass-1 + step-framing `DagWf(PROB, CERT)` predicate. -/
def DagWf (p : Prob) (c : Cert) : Prop :=
  checkDagWf p c = true

instance instDecidableDagWf (p : Prob) (c : Cert) : Decidable (DagWf p c) :=
  inferInstanceAs (Decidable (checkDagWf p c = true))

/-- Fail-closed `PROB` byte decoder enforcing both binary framing and `Prob.Wf`. -/
def decodeProbWf (bs : List UInt8) : Option Prob := do
  let p ← decodeProb bs
  if p.checkWf then some p else none

/-- `ByteArray` wrapper for `decodeProbWf`. -/
def decodeProbWfBytes (bs : ByteArray) : Option Prob :=
  decodeProbWf bs.toList

/-- Fail-closed `in0 = PROB ‖ ROM` splitter enforcing `Prob.Wf`. -/
def splitIn0Wf (in0 : List UInt8) : Option (Prob × List UInt8) := do
  let (p, rom) ← splitIn0 in0
  if p.checkWf then some (p, rom) else none

/-- Fail-closed `CERT` byte decoder enforcing both binary framing and `DagWf p c`. -/
def decodeCertWf (p : Prob) (bs : List UInt8) : Option Cert := do
  let c ← decodeCert bs
  if checkDagWf p c then some c else none

/-- `ByteArray` wrapper for `decodeCertWf`. -/
def decodeCertWfBytes (p : Prob) (bs : ByteArray) : Option Cert :=
  decodeCertWf p bs.toList

/-! ## 3. `Prob.sig`, DAG Denotational Evaluation, `Prob.Holds`, and `Prob.Unsat` -/

/-- Resolved `SmtSort` array for `p : Prob` (total; coincides with `resolveSortTable?` on `Wf`). -/
def Prob.resolvedSorts (p : Prob) : Array SmtSort :=
  resolveSortsTotal p.sorts.toList #[]

/-- Sort denoted by `PROB.SORT[sid]` (defaults to `.bool` out of bounds). -/
def Prob.sortOf (p : Prob) (sid : Nat) : SmtSort :=
  (p.resolvedSorts[sid]?).getD .bool

/-- Declared sort of `PROB.NODE[nid]` (defaults to `.bool` out of bounds). -/
def Prob.nodeSort (p : Prob) (nid : Nat) : SmtSort :=
  match p.nodes[nid]? with
  | some r => p.sortOf r.sortId.toNat
  | none => .bool

/-- Exclusive upper bound on uninterpreted sort ordinals referenced in a single `SmtSort`. -/
def sortUsortBound : SmtSort → Nat
  | .usort id  => id + 1
  | .array i e => max (sortUsortBound i) (sortUsortBound e)
  | .seq e     => sortUsortBound e
  | .bool | .int | .real | .bv _ | .char | .regLan | .dt _ => 0

/-- Exclusive upper bound on uninterpreted sort ordinals referenced in `sorts`. -/
def maxUsortBound (sorts : List SmtSort) : Nat :=
  sorts.foldl (fun acc s => max acc (sortUsortBound s)) 0

/-- Total `FunSig` resolver for a `PROB.SYM` record `r`. -/
def Prob.symFunSig (p : Prob) (r : SymRec) : FunSig :=
  let sorts := p.resolvedSorts
  let getS (sid : Nat) : SmtSort := (sorts[sid]?).getD .bool
  let args := (List.range r.arity.toNat).map fun j =>
    getS ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat
  { args, ret := getS r.retSort.toNat }

/-- Canonical SMT-LIB 2.6 first-order signature `p.sig : SmtLib2.Sig` of `p : Prob` (Ruling 2). -/
def Prob.sig (p : Prob) : Sig :=
  let sorts := p.resolvedSorts.toList
  { usorts := maxUsortBound sorts
    dts    := 0
    funs   := p.syms.toList.map p.symFunSig }

/-- Sort-tagged semantic value `(Σ σ : SmtSort, Value R U D σ)`. Homogeneous across all DAG nodes
and arena extensions so evaluation and simulation proofs require zero dependent casts. -/
abbrev DynVal (R : Type) (U D : Nat → Type) : Type :=
  Σ σ : SmtSort, Value R U D σ

/-- Extract a `Prop` from a `DynVal` (`False` if non-Boolean). -/
def dynHolds {R : Type} {U D : Nat → Type} : DynVal R U D → Prop
  | ⟨.bool, P⟩ => P
  | _ => False

/-- Cast a `DynVal` to `Value R U D σ` when its tag equals `σ`. -/
def castDynVal? {R : Type} {U D : Nat → Type} (σ : SmtSort) :
    DynVal R U D → Option (Value R U D σ)
  | ⟨σ', v⟩ => if h : σ' = σ then some (h ▸ v) else none

/-- Cast a list of `DynVal`s to uniform sort `σ`. -/
def castDynList? {R : Type} {U D : Nat → Type} (σ : SmtSort) :
    List (DynVal R U D) → Option (List (Value R U D σ))
  | [] => some []
  | dv :: dvs => do
    let x ← castDynVal? σ dv
    let xs ← castDynList? σ dvs
    some (x :: xs)

/-- Cast a list of `DynVal`s to a heterogeneous `ArgsVal` matching `dom`. -/
def castDynArgs? {R : Type} {U D : Nat → Type} :
    (dom : List SmtSort) → List (DynVal R U D) → Option (ArgsVal R U D dom)
  | [], [] => some .nil
  | σ :: σs, dv :: dvs => do
    let x ← castDynVal? σ dv
    let xs ← castDynArgs? σs dvs
    some (.cons x xs)
  | _, _ => none

/-- Non-empty left-associative binary fold (`[x, y] ↦ op x y`, `[x, y, z] ↦ op (op x y) z`),
matching SMT-LIB 2.6 `:left-assoc` operator semantics identically. -/
def foldLeft1 {α : Type} (op : α → α → α) (unit : α) : List α → α
  | [] => unit
  | [x] => x
  | x :: y :: rest => foldLeft1 op unit (op x y :: rest)

/-- Left-associated `BitVec` concatenation over a list of `DynVal`s. -/
def evalBvConcatLoop {R : Type} {U D : Nat → Type} (wAcc : Nat) (acc : BitVec wAcc) :
    List (DynVal R U D) → Option (Σ w : Nat, BitVec w)
  | [] => some ⟨wAcc, acc⟩
  | ⟨.bv w, x⟩ :: rest => evalBvConcatLoop (wAcc + w) (Ops.Bv.bvconcat acc x) rest
  | _ => none

/-- Evaluate `bvconcat` over `2+` bit-vector `DynVal`s. -/
def evalBvConcat? {R : Type} {U D : Nat → Type} :
    List (DynVal R U D) → Option (Σ w : Nat, BitVec w)
  | ⟨.bv w0, x0⟩ :: rest => evalBvConcatLoop w0 x0 rest
  | _ => none

/-- Local variable assignment mapping `(varSymId, σ)` to a bound value in `Value R U D σ`. -/
def VarEnv (R : Type) (U D : Nat → Type) : Type :=
  Nat → (σ : SmtSort) → Option (Value R U D σ)

/-- Empty variable assignment (top-level closed formulas). -/
def VarEnv.empty {R : Type} {U D : Nat → Type} : VarEnv R U D :=
  fun _ _ => none

/-- Extend `env` by binding variable symbol `vid` at sort `σ` to `val`. -/
def VarEnv.bind {R : Type} {U D : Nat → Type}
    (env : VarEnv R U D) (vid : Nat) (σ : SmtSort) (val : Value R U D σ) : VarEnv R U D :=
  fun vid' σ' =>
    if vid' == vid then
      if h : σ = σ' then some (h ▸ val) else env vid' σ'
    else
      env vid' σ'

/-- Universally quantify a list of `(varSymId, sort)` pairs around `bodyPred`. -/
def evalForallVars {R : Type} {U D : Nat → Type} :
    List (Nat × SmtSort) → (VarEnv R U D → Prop) → VarEnv R U D → Prop
  | [], k, env => k env
  | (vid, σ) :: rest, k, env =>
    ∀ val : Value R U D σ, evalForallVars rest k (env.bind vid σ val)

/-- Existentially quantify a list of `(varSymId, sort)` pairs around `bodyPred`. -/
def evalExistsVars {R : Type} {U D : Nat → Type} :
    List (Nat × SmtSort) → (VarEnv R U D → Prop) → VarEnv R U D → Prop
  | [], k, env => k env
  | (vid, σ) :: rest, k, env =>
    ∃ val : Value R U D σ, evalExistsVars rest k (env.bind vid σ val)

/-- Extract the static non-negative `Nat` value of an `intPos` literal node `tid` in `p`. -/
def Prob.natLitAt? (p : Prob) (tid : Nat) : Option Nat := do
  let r ← p.nodes[tid]?
  if r.ar != .literal || r.op != NodeOp.intPos.toUInt16 then none
  else if p.sortOf r.sortId.toNat != .int || r.a0.toNat + r.a1.toNat > p.lits.size then none
  else do
    let limbs ← extractLitLimbs? p.lits r.a0.toNat r.a1.toNat
    if nonZeroTopLimbB limbs then some (limbsToNat limbs) else none

/-- Extract `(varSymId, sort)` from a `.varSym` `symRef` node `tid` in `p`. -/
def Prob.varBinderAt? (p : Prob) (tid : Nat) : Option (Nat × SmtSort) := do
  let r ← p.nodes[tid]?
  if r.ar != .symRef || r.op != NodeOp.symRef.toUInt16 || r.a1 != 0 then none
  else
    let sym ← p.syms[r.a0.toNat]?
    if sym.kind == .varSym && sym.arity == 0 && sym.retSort == r.sortId then
      some (r.a0.toNat, p.sortOf r.sortId.toNat)
    else none

/-- Resolve a list of binder variable node indices into `(varSymId, sort)` pairs. -/
def Prob.resolveBinderVars? (p : Prob) : List Nat → Option (List (Nat × SmtSort))
  | [] => some []
  | c :: cs => do
    let v ← p.varBinderAt? c
    let vs ← p.resolveBinderVars? cs
    some (v :: vs)

/-- Signature-independent carrier & underspecified-division part of an `SmtLib2.Model`. -/
structure TheoryModel : Type 1 where
  R         : Type
  realField : RealField R
  U         : Nat → Type
  uNonempty : ∀ id, Nonempty (U id)
  D         : Nat → Type
  dNonempty : ∀ id, Nonempty (D id)
  divZ      : Int → Int
  modZ      : Int → Int
  divR      : R → R

/-- Forget declared `FUN` symbol interpretations from `M : Model sig` to obtain `TheoryModel`. -/
def toTheoryModel {sig : Sig} (M : Model sig) : TheoryModel :=
  { R := M.R
    realField := M.realField
    U := M.U
    uNonempty := M.uNonempty
    D := M.D
    dNonempty := M.dNonempty
    divZ := M.divZ
    modZ := M.modZ
    divR := M.divR }

/-- Evaluate any non-indexed, non-binder first-order theory operator `op` at declared sort
`declSort` on `vals` (completely independent of `Prob` and `Sig`). -/
noncomputable def evalTheoryOp? (tm : TheoryModel)
    (op : NodeOp) (declSort : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  letI : RealField tm.R := tm.realField
  let m0 : Model Sig.empty :=
    { R := tm.R, realField := tm.realField, U := tm.U, uNonempty := tm.uNonempty,
      D := tm.D, dNonempty := tm.dNonempty, sym := fun i => Fin.elim0 i,
      divZ := tm.divZ, modZ := tm.modZ, divR := tm.divR }
  let unInt (f : Int → Int) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynList? .int vals with | some [a] => some ⟨.int, f a⟩ | _ => none
  let unIntP (f : Int → Prop) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynList? .int vals with | some [a] => some ⟨.bool, f a⟩ | _ => none
  let binInt (f : Int → Int → Int) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynList? .int vals with | some [a, b] => some ⟨.int, f a b⟩ | _ => none
  let cmpInt (f : Int → Int → Prop) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynList? .int vals with | some [a, b] => some ⟨.bool, f a b⟩ | _ => none
  let unReal (f : tm.R → tm.R) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynList? .real vals with | some [x] => some ⟨.real, f x⟩ | _ => none
  let binReal (f : tm.R → tm.R → tm.R) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynList? .real vals with | some [x, y] => some ⟨.real, f x y⟩ | _ => none
  let cmpReal (f : tm.R → tm.R → Prop) : Option (DynVal tm.R tm.U tm.D) :=
    match castDynList? .real vals with | some [x, y] => some ⟨.bool, f x y⟩ | _ => none
  let binBv (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bv w, f x y⟩
    | _ => none
  let cmpBv (f : ∀ {w : Nat}, BitVec w → BitVec w → Prop) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bool, f x y⟩
    | _ => none
  let naryBv (u : ∀ w : Nat, BitVec w) (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | ⟨.bv w, _⟩ :: _ => do let xs ← castDynList? (.bv w) vals; some ⟨.bv w, foldLeft1 f (u w) xs⟩
    | _ => none
  match op with
  | .boolTrue  => some ⟨.bool, True⟩
  | .boolFalse => some ⟨.bool, False⟩
  | .not =>
    match castDynList? .bool vals with | some [P] => some ⟨.bool, Ops.Core.smtNot P⟩ | _ => none
  | .and =>
    do let ps ← castDynList? .bool vals; some ⟨.bool, foldLeft1 Ops.Core.smtAnd True ps⟩
  | .or =>
    do let ps ← castDynList? .bool vals; some ⟨.bool, foldLeft1 Ops.Core.smtOr False ps⟩
  | .xor =>
    do let ps ← castDynList? .bool vals; some ⟨.bool, foldLeft1 Ops.Core.smtXor False ps⟩
  | .implies =>
    match castDynList? .bool vals with
    | some [P, Q] => some ⟨.bool, Ops.Core.smtImp P Q⟩ | _ => none
  | .eq =>
    match vals with
    | ⟨σ, _⟩ :: _ => do
      let xs ← castDynList? σ vals
      match xs with
      | [a, b] => some ⟨.bool, a = b⟩
      | _      => some ⟨.bool, Ops.Core.smtEqChain xs⟩
    | [] => none
  | .distinct =>
    match vals with
    | ⟨σ, _⟩ :: _ => do let xs ← castDynList? σ vals; some ⟨.bool, Ops.Core.smtDistinct xs⟩
    | [] => none
  | .ite =>
    match vals with
    | [dvC, ⟨σ, t⟩, dvE] => do
      let c ← castDynVal? .bool dvC; let e ← castDynVal? σ dvE; some ⟨σ, Ops.Core.smtIte c t e⟩
    | _ => none
  | .intNegOp     => unInt Ops.Ints.intNeg
  | .intAbs       => unInt Ops.Ints.intAbs
  | .intPow2      => unInt Ops.Ints.intPow2
  | .intLog2      => unInt Ops.Ints.intLog2
  | .intDivByZero => unInt tm.divZ
  | .modByZero    => unInt tm.modZ
  | .intIsPow2    => unIntP Ops.Ints.intIsPow2
  | .intAdd       => do let ns ← castDynList? .int vals; some ⟨.int, foldLeft1 Ops.Ints.intAdd 0 ns⟩
  | .intMul       => do let ns ← castDynList? .int vals; some ⟨.int, foldLeft1 Ops.Ints.intMul 1 ns⟩
  | .intSub       => binInt Ops.Ints.intSub
  | .intDiv       => binInt (Ops.Ints.intDiv m0)
  | .intMod       => binInt (Ops.Ints.intMod m0)
  | .intDivTotal  => binInt Ops.Ints.intDivTotal
  | .intModTotal  => binInt Ops.Ints.intModTotal
  | .intLe        => cmpInt Ops.Ints.intLe
  | .intLt        => cmpInt Ops.Ints.intLt
  | .intGe        => cmpInt Ops.Ints.intGe
  | .intGt        => cmpInt Ops.Ints.intGt
  | .toReal =>
    match castDynList? .int vals with
    | some [a] => some ⟨.real, Ops.Reals.toReal (R := tm.R) a⟩ | _ => none
  | .toInt =>
    match castDynList? .real vals with | some [x] => some ⟨.int, Ops.Reals.toInt x⟩ | _ => none
  | .isInt =>
    match castDynList? .real vals with | some [x] => some ⟨.bool, Ops.Reals.isInt x⟩ | _ => none
  | .realNegOp     => unReal Ops.Reals.realNeg
  | .realAbs       => unReal Ops.Reals.realAbs
  | .realDivByZero => unReal tm.divR
  | .realAdd => do
    let xs ← castDynList? .real vals; some ⟨.real, foldLeft1 Ops.Reals.realAdd 0 xs⟩
  | .realMul => do
    let xs ← castDynList? .real vals; some ⟨.real, foldLeft1 Ops.Reals.realMul 1 xs⟩
  | .realSub      => binReal Ops.Reals.realSub
  | .realDiv      => binReal (Ops.Reals.realDiv m0)
  | .realDivTotal => binReal Ops.Reals.realDivTotal
  | .realLe       => cmpReal Ops.Reals.realLe
  | .realLt       => cmpReal Ops.Reals.realLt
  | .realGe       => cmpReal Ops.Reals.realGe
  | .realGt       => cmpReal Ops.Reals.realGt
  | .bvnot  => match vals with | [⟨.bv w, x⟩] => some ⟨.bv w, Ops.Bv.bvnot x⟩  | _ => none
  | .bvneg  => match vals with | [⟨.bv w, x⟩] => some ⟨.bv w, Ops.Bv.bvneg x⟩  | _ => none
  | .bvnego => match vals with | [⟨.bv _, x⟩] => some ⟨.bool, Ops.Bv.bvnego x⟩ | _ => none
  | .ubvToInt => match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.ubvToInt x⟩ | _ => none
  | .sbvToInt => match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.sbvToInt x⟩ | _ => none
  | .bvSize   => match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.bvsize x⟩   | _ => none
  | .bvand    => naryBv BitVec.allOnes Ops.Bv.bvand
  | .bvor     => naryBv (fun w => 0#w) Ops.Bv.bvor
  | .bvxor    => naryBv (fun w => 0#w) Ops.Bv.bvxor
  | .bvadd    => naryBv (fun w => 0#w) Ops.Bv.bvadd
  | .bvmul    => naryBv (fun w => BitVec.ofNat w 1) Ops.Bv.bvmul
  | .bvnand   => binBv Ops.Bv.bvnand
  | .bvnor    => binBv Ops.Bv.bvnor
  | .bvxnor   => binBv Ops.Bv.bvxnor
  | .bvsub    => binBv Ops.Bv.bvsub
  | .bvudiv   => binBv Ops.Bv.bvudiv
  | .bvurem   => binBv Ops.Bv.bvurem
  | .bvsdiv   => binBv Ops.Bv.bvsdiv
  | .bvsrem   => binBv Ops.Bv.bvsrem
  | .bvsmod   => binBv Ops.Bv.bvsmod
  | .bvshl    => binBv Ops.Bv.bvshl
  | .bvlshr   => binBv Ops.Bv.bvlshr
  | .bvashr   => binBv Ops.Bv.bvashr
  | .bvcomp   =>
    match vals with
    | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bv 1, Ops.Bv.bvcomp x y⟩
    | _ => none
  | .bvconcat => do let ⟨w, x⟩ ← evalBvConcat? vals; some ⟨.bv w, x⟩
  | .bvult    => cmpBv Ops.Bv.bvult
  | .bvule    => cmpBv Ops.Bv.bvule
  | .bvugt    => cmpBv Ops.Bv.bvugt
  | .bvuge    => cmpBv Ops.Bv.bvuge
  | .bvslt    => cmpBv Ops.Bv.bvslt
  | .bvsle    => cmpBv Ops.Bv.bvsle
  | .bvsgt    => cmpBv Ops.Bv.bvsgt
  | .bvsge    => cmpBv Ops.Bv.bvsge
  | .bvuaddo  => cmpBv Ops.Bv.bvuaddo
  | .bvsaddo  => cmpBv Ops.Bv.bvsaddo
  | .bvumulo  => cmpBv Ops.Bv.bvumulo
  | .bvsmulo  => cmpBv Ops.Bv.bvsmulo
  | .bvusubo  => cmpBv Ops.Bv.bvusubo
  | .bvssubo  => cmpBv Ops.Bv.bvssubo
  | .bvsdivo  => cmpBv Ops.Bv.bvsdivo
  | .arraySelect =>
    match vals with
    | [⟨.array idx elem, arr⟩, dvIdx] => do
      let i ← castDynVal? idx dvIdx; some ⟨elem, Ops.Arrays.select arr i⟩
    | _ => none
  | .arrayStore =>
    match vals with
    | [⟨.array idx elem, arr⟩, dvIdx, dvElem] => do
      let i ← castDynVal? idx dvIdx; let e ← castDynVal? elem dvElem
      some ⟨.array idx elem, Ops.Arrays.store arr i e⟩
    | _ => none
  | .arrayConst =>
    match declSort, vals with
    | .array idx elem, [dvElem] => do
      let e ← castDynVal? elem dvElem
      some ⟨.array idx elem, Ops.Arrays.constArray (α := Value tm.R tm.U tm.D idx) e⟩
    | _, _ => none
  | .purify => match vals with | [⟨σ, x⟩] => some ⟨σ, Ops.Core.smtPurify x⟩ | _ => none
  | .arrayDeqDiff =>
    match vals with
    | [⟨.array idx elem, a⟩, dvB] => do
      let b ← castDynVal? (.array idx elem) dvB
      some ⟨idx, Ops.Arrays.deqDiff (m0.valNonempty idx) a b⟩
    | _ => none
  | .seqEmpty =>
    match declSort with
    | .seq elem => some ⟨.seq elem, ([] : List (Value tm.R tm.U tm.D elem))⟩
    | _ => none
  | .seqUnit => match vals with | [⟨elem, x⟩] => some ⟨.seq elem, [x]⟩ | _ => none
  | .seqConcat =>
    match vals with
    | ⟨.seq elem, _⟩ :: _ => do
      let xss ← castDynList? (.seq elem) vals; some ⟨.seq elem, xss.flatten⟩
    | _ => none
  | .seqLen => match vals with | [⟨.seq _, xs⟩] => some ⟨.int, (xs.length : Int)⟩ | _ => none
  | _ => none

/-- Evaluate a non-binder operator `op` at declared sort `declSort` given static child ids
`children` (for numeral indices) and evaluated child `DynVal`s `vals`. -/
noncomputable def evalPureOp? {sig : Sig} (p : Prob) (M : Model sig)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal M.R M.U M.D)) : Option (DynVal M.R M.U M.D) :=
  match op with
  | .bvextract =>
    match children, vals with
    | [cHi, cLo, _], [_, _, ⟨.bv _, x⟩] => do
      let hi ← p.natLitAt? cHi
      let lo ← p.natLitAt? cLo
      some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
    | _, _ => none
  | .bvZeroExtend =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← p.natLitAt? cK
      some ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩
    | _, _ => none
  | .bvSignExtend =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← p.natLitAt? cK
      some ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩
    | _, _ => none
  | .bvRepeat =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← p.natLitAt? cK
      some ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩
    | _, _ => none
  | .bvRotateLeft =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← p.natLitAt? cK
      some ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩
    | _, _ => none
  | .bvRotateRight =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← p.natLitAt? cK
      some ⟨.bv w, Ops.Bv.bvrotateRight k x⟩
    | _, _ => none
  | .intToBv =>
    match children, vals with
    | [cW, _], [_, ⟨.int, n⟩] => do
      let w ← p.natLitAt? cW
      some ⟨.bv w, Ops.Bv.intToBv w n⟩
    | _, _ => none
  | _ => evalTheoryOp? (toTheoryModel M) op declSort vals

/-- Single well-founded step for `Prob.evalNode` at node index `i`. -/
noncomputable def evalNodeStep (p : Prob) (M : Model p.sig) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  let declSort := p.nodeSort i
  let fallback : DynVal M.R M.U M.D := ⟨declSort, M.defaultVal declSort⟩
  let opt : Option (DynVal M.R M.U M.D) := do
    let r ← p.nodes[i]?
    let op ← NodeOp.ofUInt16? r.op
    match r.ar with
    | .symRef =>
      if op != .symRef || r.a1 != 0 then none
      else if hSym : r.a0.toNat < p.syms.size then
        let sym := p.syms[r.a0.toNat]
        if sym.arity != 0 then none
        else if sym.kind == .varSym then
          some ⟨declSort, (env r.a0.toNat declSort).getD (M.defaultVal declSort)⟩
        else if sym.kind == .funSym then
          have hFin : r.a0.toNat < p.sig.funs.length := by
            simp [Prob.sig, hSym]
          let fIdx : Fin p.sig.funs.length := ⟨r.a0.toNat, hFin⟩
          let dom := (p.sig.funs.get fIdx).args
          let argsVal ← castDynArgs? dom []
          some ⟨(p.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
        else none
      else none
    | .symApp =>
      if op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > p.pool.size then none
      else if hOff : r.a0.toNat < p.pool.size then
        let symId := p.pool[r.a0.toNat].toNat
        if hSym : symId < p.syms.size then
          let argCnt := r.a1.toNat - 1
          let bArgs ← extractBoundedPoolChildren? p.pool i (r.a0.toNat + 1) argCnt
          let vals := bArgs.map fun ⟨c, hc⟩ => ih c hc env
          have hFin : symId < p.sig.funs.length := by
            simp [Prob.sig, hSym]
          let fIdx : Fin p.sig.funs.length := ⟨symId, hFin⟩
          let dom := (p.sig.funs.get fIdx).args
          let argsVal ← castDynArgs? dom vals
          some ⟨(p.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
        else none
      else none
    | .literal => do
      let limbs ← extractLitLimbs? p.lits r.a0.toNat r.a1.toNat
      match op with
      | .intPos => some ⟨.int, (limbsToNat limbs : Int)⟩
      | .intNeg => some ⟨.int, -(limbsToNat limbs : Int)⟩
      | .realLit => do
        let q ← limbsToRat? limbs
        letI : RealField M.R := M.realField
        some ⟨.real, RealField.ofRat (R := M.R) q⟩
      | .bvLit =>
        match declSort with
        | .bv w => some ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩
        | _ => none
      | .strLit => do
        let cs ← limbsToSmtString? limbs
        some ⟨.seq .char, cs⟩
      | _ => none
    | .inline0 =>
      evalPureOp? p M op declSort [] []
    | .inline1 =>
      if hc0 : r.a0.toNat < i then
        let v0 := ih r.a0.toNat hc0 env
        evalPureOp? p M op declSort [r.a0.toNat] [v0]
      else none
    | .inline2 =>
      if hc0 : r.a0.toNat < i then
        if hc1 : r.a1.toNat < i then
          let v0 := ih r.a0.toNat hc0 env
          let v1 := ih r.a1.toNat hc1 env
          evalPureOp? p M op declSort [r.a0.toNat, r.a1.toNat] [v0, v1]
        else none
      else none
    | .pooled => do
      let bChildren ← extractBoundedPoolChildren? p.pool i r.a0.toNat r.a1.toNat
      if op == .forallOp then do
        let (bVars, bBody) ← splitBoundedInitLast? bChildren
        let vars ← p.resolveBinderVars? (bVars.map Subtype.val)
        some ⟨.bool, evalForallVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
      else if op == .existsOp then do
        let (bVars, bBody) ← splitBoundedInitLast? bChildren
        let vars ← p.resolveBinderVars? (bVars.map Subtype.val)
        some ⟨.bool, evalExistsVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
      else
        let rawIds := bChildren.map Subtype.val
        let vals := bChildren.map fun ⟨c, hc⟩ => ih c hc env
        evalPureOp? p M op declSort rawIds vals
  opt.getD fallback

/-- Denotational value of DAG node `i` in `p : Prob` under model `M` and variable assignment `env`,
defined by well-founded recursion on `child < i` (`WellFounded.fix`). -/
noncomputable def Prob.evalNode (p : Prob) (M : Model p.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  WellFounded.fix Nat.lt_wfRel.wf (evalNodeStep p M) i env

/-- Closed top-level denotation of `TermId` `tid` in `p` under model `M`. -/
noncomputable def Prob.evalTerm (p : Prob) (M : Model p.sig) (tid : TermId) :
    DynVal M.R M.U M.D :=
  p.evalNode M tid.toNat VarEnv.empty

/-- Ruling 2 `Prob.Holds`: every `TermId` in `ids` is in bounds of `p.nodes` and evaluates to a
true proposition in `M`. -/
def Prob.Holds (p : Prob) (M : Model p.sig) (ids : Array TermId) : Prop :=
  ∀ tid ∈ ids.toList, tid.toNat < p.nodes.size ∧ dynHolds (p.evalTerm M tid)

/-- Ruling 2 `Prob.Unsat`: no `SmtLib2.Model p.sig` simultaneously satisfies `p.asserts` and
`p.lemmas`. -/
def Prob.Unsat (p : Prob) : Prop :=
  ∀ M : Model p.sig, ¬ (p.Holds M p.asserts ∧ p.Holds M p.lemmas)

end

/-! ## 4. Canonical Limb, `Wf`, and `evalNode` Specification Theorems (`<= std3`) -/

public section

theorem Prob.checkWf_iff_wf (p : Prob) : p.checkWf = true ↔ p.Wf :=
  Iff.rfl

theorem checkDagWf_iff (p : Prob) (c : Cert) : checkDagWf p c = true ↔ DagWf p c :=
  Iff.rfl

theorem Prob.wellFramed_of_wf {p : Prob} (hwf : p.Wf) : p.WellFramed := by
  unfold Prob.Wf Prob.checkWf validateProbTables? at hwf
  by_cases hbad : !p.wellFramedB || p.header.nDt != 0
  · simp [hbad] at hwf
  · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
      Bool.not_eq_false] at hbad
    exact hbad.1

theorem dagWf_imp_probWf {p : Prob} {c : Cert} (hdag : DagWf p c) :
    p.Wf ∧ c.WellFramed := by
  unfold DagWf checkDagWf at hdag
  by_cases hc : !c.wellFramedB
  · simp [hc] at hdag
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdag
    cases hvp : validateProbTables? p with
    | none => simp [hvp] at hdag
    | some _ =>
      have hcw : c.WellFramed := by
        simpa [Cert.WellFramed, Bool.not_eq_true'] using hc
      exact ⟨by simp [Prob.Wf, Prob.checkWf, hvp], hcw⟩

theorem decodeProbWf_eq_some_iff {bs : List UInt8} {p : Prob} :
    decodeProbWf bs = some p ↔ decodeProb bs = some p ∧ p.Wf := by
  unfold decodeProbWf
  cases hd : decodeProb bs with
  | none => simp
  | some p' =>
    by_cases hw : p'.checkWf
    · simp only [bind, Option.bind, hw, ↓reduceIte, Option.some.injEq]
      constructor
      · intro heq; subst heq; exact ⟨rfl, hw⟩
      · rintro ⟨heq, _⟩; exact heq
    · simp only [bind, Option.bind, hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Option.some.injEq, false_iff, not_and]
      intro heq
      subst heq
      exact fun h => hw h

theorem splitIn0Wf_eq_some_iff {in0 : List UInt8} {p : Prob} {rom : List UInt8} :
    splitIn0Wf in0 = some (p, rom) ↔ splitIn0 in0 = some (p, rom) ∧ p.Wf := by
  unfold splitIn0Wf
  cases hd : splitIn0 in0 with
  | none => simp
  | some pair =>
    rcases pair with ⟨p', rom'⟩
    by_cases hw : p'.checkWf
    · simp only [bind, Option.bind, hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hw⟩
      · rintro ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
    · simp only [bind, Option.bind, hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq, false_iff, not_and]
      rintro ⟨rfl, rfl⟩ h
      exact hw h

theorem decodeCertWf_eq_some_iff {p : Prob} {bs : List UInt8} {c : Cert} :
    decodeCertWf p bs = some c ↔ decodeCert bs = some c ∧ DagWf p c := by
  unfold decodeCertWf
  cases hd : decodeCert bs with
  | none => simp
  | some c' =>
    by_cases hw : checkDagWf p c'
    · simp only [bind, Option.bind, hw, ↓reduceIte, Option.some.injEq]
      constructor
      · intro heq; subst heq; exact ⟨rfl, hw⟩
      · rintro ⟨heq, _⟩; exact heq
    · simp only [bind, Option.bind, hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Option.some.injEq, false_iff, not_and]
      intro heq
      subst heq
      exact fun h => hw h

/-! ### `STR_LIT` Round-Trip & `Prob.evalNode` Unfolding Theorems -/

theorem limbsToSmtString?_strToLimbsLE (cs : SmtString) :
    limbsToSmtString? (strToLimbsLE cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc64 : c.val < 2 ^ 64 := Nat.lt_trans c.isLt (by decide)
    have htn : (UInt64.ofNat c.val).toNat = c.val := Nat.mod_eq_of_lt hc64
    have hchar : SmtChar.ofNat? (UInt64.ofNat c.val).toNat = some c :=
      SmtChar.ofNat?_eq_some_iff.mpr htn.symm
    change limbsToSmtString? (UInt64.ofNat c.val :: strToLimbsLE cs) = some (c :: cs)
    dsimp only [limbsToSmtString?]
    rw [hchar, ih]

/-- One-step unfolding equation for `Prob.evalNode` (via `WellFounded.fix_eq`). -/
theorem Prob.evalNode_eq (p : Prob) (M : Model p.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) :
    p.evalNode M i env =
      evalNodeStep p M i (fun y _ env' => p.evalNode M y env') env := by
  unfold Prob.evalNode
  exact congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (evalNodeStep p M) i) env

theorem funs_len_le_of_take {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs) :
    spSig.funs.length ≤ pSig.funs.length := by
  have hlen := congrArg List.length hPfx
  rw [List.length_take] at hlen
  omega

theorem funs_get_eq_of_take {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs)
    {k : Nat} (hk : k < spSig.funs.length) :
    pSig.funs.get ⟨k, Nat.lt_of_lt_of_le hk (funs_len_le_of_take hPfx)⟩ =
      spSig.funs.get ⟨k, hk⟩ := by
  have hopt := congrArg (fun l : List FunSig => l[k]?) hPfx
  have hk' : k < pSig.funs.length := Nat.lt_of_lt_of_le hk (funs_len_le_of_take hPfx)
  have htakeLen : k < (pSig.funs.take spSig.funs.length).length := by
    rw [List.length_take]; omega
  rw [List.getElem?_eq_getElem htakeLen, List.getElem?_eq_getElem hk, List.getElem_take] at hopt
  exact Option.some.inj hopt

end

@[expose] public section

/-- Every `.symRef` node at index `< nodeLim` in `p` references a symbol index `< symLim`. -/
def NoVarGe (p : Prob) (nodeLim symLim : Nat) : Prop :=
  ∀ j < nodeLim, ∀ r : NodeRec, p.nodes[j]? = some r → r.ar = .symRef → r.a0.toNat < symLim

/-- Two `VarEnv`s agree on all symbol indices `< symLim`. -/
def EnvAgreeBelow {R : Type} {U D : Nat → Type} (symLim : Nat)
    (env₁ env₂ : VarEnv R U D) : Prop :=
  ∀ vid < symLim, ∀ σ, env₁ vid σ = env₂ vid σ

/-- Lift a model `M : Model spSig` along a signature prefix `pSig.funs.take ... = spSig.funs`
(assigning default constant interpretations to any extra `.varSym` slots in `pSig`). -/
noncomputable abbrev liftModel {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs)
    (M : Model spSig) : Model pSig where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    if h : i.1 < spSig.funs.length then
      have heq : spSig.funs.get ⟨i.1, h⟩ = pSig.funs.get i :=
        (funs_get_eq_of_take hPfx h).symm
      heq ▸ M.sym ⟨i.1, h⟩
    else
      let fs := pSig.funs.get i
      FunVal.const fs.args (Classical.choice (M.valNonempty fs.ret))
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

/-- Restrict a model `M : Model pSig` back to a signature prefix `spSig`. -/
abbrev restrictModel {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs)
    (M : Model pSig) : Model spSig where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun k =>
    have hk' : k.1 < pSig.funs.length := Nat.lt_of_lt_of_le k.2 (funs_len_le_of_take hPfx)
    have heq : pSig.funs.get ⟨k.1, hk'⟩ = spSig.funs.get k :=
      funs_get_eq_of_take hPfx k.2
    heq ▸ M.sym ⟨k.1, hk'⟩
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

end

public section

theorem envAgreeBelow_bind {R : Type} {U D : Nat → Type} {symLim : Nat}
    {env₁ env₂ : VarEnv R U D} (hag : EnvAgreeBelow symLim env₁ env₂)
    (vid : Nat) (σ : SmtSort) (val : Value R U D σ) :
    EnvAgreeBelow symLim (env₁.bind vid σ val) (env₂.bind vid σ val) := by
  intro vid' hlt σ'
  unfold VarEnv.bind
  by_cases hv : vid' == vid
  · by_cases hs : σ = σ'
    · subst hs; simp [hv]
    · simp [hv, hs, hag vid' hlt σ']
  · simp [hv, hag vid' hlt σ']

theorem evalForallVars_congr {R : Type} {U D : Nat → Type} {symLim : Nat}
    (vars : List (Nat × SmtSort)) {k₁ k₂ : VarEnv R U D → Prop}
    {env₁ env₂ : VarEnv R U D}
    (hag : EnvAgreeBelow symLim env₁ env₂)
    (hk : ∀ e₁ e₂, EnvAgreeBelow symLim e₁ e₂ → (k₁ e₁ ↔ k₂ e₂)) :
    evalForallVars vars k₁ env₁ = evalForallVars vars k₂ env₂ := by
  induction vars generalizing env₁ env₂ with
  | nil => exact propext (hk env₁ env₂ hag)
  | cons vp rest ih =>
    rcases vp with ⟨vid, σ⟩
    apply propext
    simp only [evalForallVars]
    constructor
    · intro h val
      have heq := ih (envAgreeBelow_bind hag vid σ val)
      exact Eq.mp heq (h val)
    · intro h val
      have heq := ih (envAgreeBelow_bind hag vid σ val)
      exact Eq.mpr heq (h val)

theorem evalExistsVars_congr {R : Type} {U D : Nat → Type} {symLim : Nat}
    (vars : List (Nat × SmtSort)) {k₁ k₂ : VarEnv R U D → Prop}
    {env₁ env₂ : VarEnv R U D}
    (hag : EnvAgreeBelow symLim env₁ env₂)
    (hk : ∀ e₁ e₂, EnvAgreeBelow symLim e₁ e₂ → (k₁ e₁ ↔ k₂ e₂)) :
    evalExistsVars vars k₁ env₁ = evalExistsVars vars k₂ env₂ := by
  induction vars generalizing env₁ env₂ with
  | nil => exact propext (hk env₁ env₂ hag)
  | cons vp rest ih =>
    rcases vp with ⟨vid, σ⟩
    apply propext
    simp only [evalExistsVars]
    constructor
    · rintro ⟨val, hval⟩
      have heq := ih (envAgreeBelow_bind hag vid σ val)
      exact ⟨val, Eq.mp heq hval⟩
    · rintro ⟨val, hval⟩
      have heq := ih (envAgreeBelow_bind hag vid σ val)
      exact ⟨val, Eq.mpr heq hval⟩

/-- Nodes `< nodeLim` referencing only symbols `< symLim` evaluate identically under any two
`VarEnv`s that agree below `symLim` (even across inner `forallOp`/`existsOp` binders). -/
theorem Prob.evalNode_env_agree {p : Prob} {M : Model p.sig} {nodeLim symLim : Nat}
    (hno : NoVarGe p nodeLim symLim) :
    ∀ {i : Nat}, i < nodeLim → ∀ {env₁ env₂ : VarEnv M.R M.U M.D},
      EnvAgreeBelow symLim env₁ env₂ →
      p.evalNode M i env₁ = p.evalNode M i env₂ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hiLim env₁ env₂ hag
    rw [Prob.evalNode_eq p M i env₁, Prob.evalNode_eq p M i env₂]
    unfold evalNodeStep
    cases hr : p.nodes[i]? with
    | none => rfl
    | some r =>
      simp only [bind, Option.bind]
      cases hop : NodeOp.ofUInt16? r.op with
      | none => rfl
      | some op =>
        dsimp only
        cases har : r.ar with
        | symRef =>
          by_cases h1 : op != .symRef || r.a1 != 0
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases hSym : r.a0.toNat < p.syms.size
            · simp only [hSym, ↓reduceDIte]
              by_cases har0 : p.syms[r.a0.toNat].arity != 0
              · simp [har0]
              · simp only [har0, Bool.false_eq_true, ↓reduceIte]
                by_cases hvk : p.syms[r.a0.toNat].kind == .varSym
                · have ha0Lt : r.a0.toNat < symLim := hno i hiLim r hr har
                  simp [hvk, hag r.a0.toNat ha0Lt]
                · simp [hvk]
            · simp [hSym]
        | symApp =>
          by_cases h1 : op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > p.pool.size
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases hOff : r.a0.toNat < p.pool.size
            · simp only [hOff, ↓reduceDIte]
              by_cases hSym : p.pool[r.a0.toNat].toNat < p.syms.size
              · simp only [hSym, ↓reduceDIte]
                cases hb : extractBoundedPoolChildren? p.pool i (r.a0.toNat + 1)
                    (r.a1.toNat - 1) with
                | none => rfl
                | some bArgs =>
                  have hmap : (bArgs.map fun ⟨c, hc⟩ => p.evalNode M c env₁) =
                      (bArgs.map fun ⟨c, hc⟩ => p.evalNode M c env₂) := by
                    apply List.map_congr_left
                    rintro ⟨c, hc⟩ _
                    exact ih c hc (Nat.lt_trans hc hiLim) hag
                  dsimp only
                  rw [hmap]
              · simp [hSym]
            · simp [hOff]
        | literal => rfl
        | inline0 => rfl
        | inline1 =>
          by_cases hc0 : r.a0.toNat < i
          · simp only [hc0, ↓reduceDIte]
            rw [ih r.a0.toNat hc0 (Nat.lt_trans hc0 hiLim) hag]
          · simp [hc0]
        | inline2 =>
          by_cases hc0 : r.a0.toNat < i
          · by_cases hc1 : r.a1.toNat < i
            · simp only [hc0, hc1, ↓reduceDIte]
              rw [ih r.a0.toNat hc0 (Nat.lt_trans hc0 hiLim) hag,
                  ih r.a1.toNat hc1 (Nat.lt_trans hc1 hiLim) hag]
            · simp [hc0, hc1]
          · simp [hc0]
        | pooled =>
          cases hb : extractBoundedPoolChildren? p.pool i r.a0.toNat r.a1.toNat with
          | none => rfl
          | some bChildren =>
            dsimp only
            by_cases hfa : op == .forallOp
            · simp only [hfa, ↓reduceIte]
              cases hsp : splitBoundedInitLast? bChildren with
              | none => rfl
              | some sp =>
                rcases sp with ⟨bVars, bBody⟩
                dsimp only
                cases hrv : p.resolveBinderVars? (bVars.map Subtype.val) with
                | none => rfl
                | some vars =>
                  dsimp only
                  have hbodyEq : evalForallVars vars
                      (fun env' => dynHolds (p.evalNode M bBody.1 env')) env₁ =
                      evalForallVars vars
                        (fun env' => dynHolds (p.evalNode M bBody.1 env')) env₂ := by
                    apply evalForallVars_congr vars hag
                    intro e₁ e₂ he
                    rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hiLim) he]
                  rw [hbodyEq]
            · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
              by_cases hex : op == .existsOp
              · simp only [hex, ↓reduceIte]
                cases hsp : splitBoundedInitLast? bChildren with
                | none => rfl
                | some sp =>
                  rcases sp with ⟨bVars, bBody⟩
                  dsimp only
                  cases hrv : p.resolveBinderVars? (bVars.map Subtype.val) with
                  | none => rfl
                  | some vars =>
                    dsimp only
                    have hbodyEq : evalExistsVars vars
                        (fun env' => dynHolds (p.evalNode M bBody.1 env')) env₁ =
                        evalExistsVars vars
                          (fun env' => dynHolds (p.evalNode M bBody.1 env')) env₂ := by
                      apply evalExistsVars_congr vars hag
                      intro e₁ e₂ he
                      rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hiLim) he]
                    rw [hbodyEq]
              · simp only [hex, Bool.false_eq_true, ↓reduceIte]
                have hmap : (bChildren.map fun ⟨c, hc⟩ => p.evalNode M c env₁) =
                    (bChildren.map fun ⟨c, hc⟩ => p.evalNode M c env₂) := by
                  apply List.map_congr_left
                  rintro ⟨c, hc⟩ _
                  exact ih c hc (Nat.lt_trans hc hiLim) hag
                rw [hmap]

theorem funAppDyn_eq_of_funSig_eq {R : Type} {U D : Nat → Type}
    {f₁ f₂ : FunSig} (hf : f₁ = f₂)
    (fn₁ : FunVal R U D f₁.args f₁.ret) (fn₂ : FunVal R U D f₂.args f₂.ret)
    (hfn : hf ▸ fn₁ = fn₂)
    (def₁ : Value R U D f₁.ret) (def₂ : Value R U D f₂.ret)
    (hdef : hf ▸ def₁ = def₂)
    (vals : List (DynVal R U D)) :
    (match castDynArgs? f₁.args vals with
     | some a => (⟨f₁.ret, FunVal.apply fn₁ a⟩ : DynVal R U D) | none => ⟨f₁.ret, def₁⟩) =
    (match castDynArgs? f₂.args vals with
     | some a => (⟨f₂.ret, FunVal.apply fn₂ a⟩ : DynVal R U D) | none => ⟨f₂.ret, def₂⟩) := by
  subst hf; subst hfn; subst hdef; rfl

theorem resolveSortsTotal_step (rs : List SortRec) (acc : Array SmtSort) :
    ArrayPrefix acc (resolveSortsTotal rs acc) ∧
    (resolveSortsTotal rs acc).size = acc.size + rs.length := by
  induction rs generalizing acc with
  | nil => exact ⟨arrayPrefix_refl acc, by simp [resolveSortsTotal]⟩
  | cons r rs ih =>
    rcases ih (acc.push (resolveSortRecTotal acc r)) with ⟨hpfx, hsz⟩
    exact ⟨arrayPrefix_trans (arrayPrefix_push acc _) hpfx,
           by simpa [resolveSortsTotal, Array.size_push, Nat.add_right_comm, Nat.add_assoc]
              using hsz⟩

theorem resolveSortsTotal_append (xs ys : List SortRec) (acc : Array SmtSort) :
    resolveSortsTotal (xs ++ ys) acc = resolveSortsTotal ys (resolveSortsTotal xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [resolveSortsTotal, ih]

end

/-! ## 5. Verified Append-Only `ProbBuilder` Primitives & Specification Lemmas -/

@[expose] public section

/-- Structural hash-cons key for `PROB.NODE` deduplication (every hit is re-verified against
`ProbBuilder` records so soundness never depends on `Std.HashMap`). -/
inductive NodeCacheKey where
  | symRef (symId : UInt32) (sortId : SortId)
  | opNode (op : UInt16) (children : List TermId) (sortId : SortId)
  | raw    (tag : UInt16) (idx : UInt32) (sortId : SortId)
  deriving DecidableEq, Hashable, Repr, BEq

/-- Append-only `PROB` arena builder (`sorts`, `syms`, `nodes`, `pool`, `lits`). -/
structure ProbBuilder where
  sorts   : Array SortRec := #[]
  syms    : Array SymRec := #[]
  nodes   : Array NodeRec := #[]
  pool    : Array UInt32 := #[]
  lits    : Array UInt64 := #[]
  sortMap : Std.HashMap SmtSort SortId := {}
  nodeMap : Std.HashMap NodeCacheKey TermId := {}
  deriving Inhabited

/-- Exclusive `u32` capacity limit (`2^32`). -/
abbrev u32Limit : Nat := 4294967296

/-- Validate a cached `SortId` against `Prob.sortOf`-style table resolution. -/
def checkCachedSortB (b : ProbBuilder) (sid : SortId) (want : SmtSort) : Bool :=
  let resolved := resolveSortsTotal b.sorts.toList #[]
  if _ : sid.toNat < b.sorts.size then (resolved[sid.toNat]?).getD .bool == want else false

/-- Return `some cached` iff `b.sortMap[s]?` hits a verified `SortId` denoting `s`. -/
def tryCachedSort? (b : ProbBuilder) (s : SmtSort) : Option SortId :=
  match b.sortMap[s]? with
  | some sid => if checkCachedSortB b sid s then some sid else none
  | none => none

/-- Append a fresh `SortRec` at `sid = b.sorts.size` and cache `s ↦ sid`. -/
def pushFreshSort (b : ProbBuilder) (s : SmtSort) (kind : SortKind) (a w3 : UInt32) :
    Except String (ProbBuilder × SortId) :=
  if b.sorts.size ≥ u32Limit then .error "CPC1 PROB sort table exceeds u32 capacity"
  else
    let sid := UInt32.ofNat b.sorts.size
    let sr : SortRec := { self := sid, kind, a, b := w3 }
    .ok ({ b with sorts := b.sorts.push sr, sortMap := b.sortMap.insert s sid }, sid)

/-- Intern an atomic sort (`.bool`, `.int`, `.real`, `.char`) with `a = b = 0`. -/
def internAtomicSort (b : ProbBuilder) (s : SmtSort) (kind : SortKind) :
    Except String (ProbBuilder × SortId) :=
  match tryCachedSort? b s with
  | some sid => .ok (b, sid)
  | none => pushFreshSort b s kind 0 0

/-- Intern an `SmtSort` in topological order (`child < self`), returning `(builder', SortId)`. -/
def internSort : SmtSort → ProbBuilder → Except String (ProbBuilder × SortId)
  | .bool, b => internAtomicSort b .bool .bool
  | .int,  b => internAtomicSort b .int .int
  | .real, b => internAtomicSort b .real .real
  | .char, b => internAtomicSort b .char .char
  | .bv w, b =>
    match tryCachedSort? b (.bv w) with
    | some sid => .ok (b, sid)
    | none =>
      if 1 ≤ w && w < maxBvWidth then pushFreshSort b (.bv w) .bv (UInt32.ofNat w) 0
      else .error s!"invalid BitVec sort width {w}"
  | .usort uid, b =>
    match tryCachedSort? b (.usort uid) with
    | some sid => .ok (b, sid)
    | none =>
      if uid < u32Limit then pushFreshSort b (.usort uid) .usort (UInt32.ofNat uid) 0
      else .error "USORT ordinal exceeds u32 capacity"
  | .array iS eS, b =>
    match tryCachedSort? b (.array iS eS) with
    | some sid => .ok (b, sid)
    | none => do
      let (b1, iId) ← internSort iS b
      let (b2, eId) ← internSort eS b1
      pushFreshSort b2 (.array iS eS) .array iId eId
  | .seq eS, b =>
    match tryCachedSort? b (.seq eS) with
    | some sid => .ok (b, sid)
    | none => do let (b1, eId) ← internSort eS b; pushFreshSort b1 (.seq eS) .seq eId 0
  | .regLan, _ => .error "RegLan sort is outside Phase 0 PROB fragment"
  | .dt _, _   => .error "Datatype sort is outside Phase 0 PROB fragment"

/-- Intern a list of `SmtSort`s sequentially. -/
def internSortList (b : ProbBuilder) : List SmtSort → Except String (ProbBuilder × List SortId)
  | [] => .ok (b, [])
  | s :: ss => do
    let (b1, id1) ← internSort s b
    let (b2, ids) ← internSortList b1 ss
    .ok (b2, id1 :: ids)

/-- Intern uninterpreted sorts `0 ..< total` into `PROB.SORT`. -/
def internDeclaredUsorts (b : ProbBuilder) (cur total : Nat) : Except String ProbBuilder :=
  if cur < total then do
    let (b1, _) ← internSort (.usort cur) b
    internDeclaredUsorts b1 (cur + 1) total
  else
    .ok b
termination_by total - cur

/-- Push a list of `UInt32` words into `b.pool`, returning `(b', startOffset)`. -/
def pushPoolWords (b : ProbBuilder) (ws : List UInt32) : Except String (ProbBuilder × UInt32) :=
  let off := b.pool.size
  if off + ws.length ≥ u32Limit then .error "CPC1 PROB pool exceeds u32 capacity"
  else .ok ({ b with pool := ws.foldl Array.push b.pool }, UInt32.ofNat off)

/-- Push a list of `UInt64` limbs into `b.lits`, returning `(b', startOffset)`. -/
def pushLitLimbs (b : ProbBuilder) (ls : List UInt64) : Except String (ProbBuilder × UInt32) :=
  let off := b.lits.size
  if off + ls.length ≥ u32Limit then .error "CPC1 PROB literal table exceeds u32 capacity"
  else .ok ({ b with lits := ls.foldl Array.push b.lits }, UInt32.ofNat off)

/-- Append one `NodeRec` at `tid = b.nodes.size` and cache `key ↦ tid`. -/
def pushNodeRec (b : ProbBuilder) (key : NodeCacheKey) (nr : NodeRec) :
    Except String (ProbBuilder × TermId) :=
  if b.nodes.size ≥ u32Limit then .error "CPC1 PROB node table exceeds u32 capacity"
  else
    let tid := UInt32.ofNat b.nodes.size
    .ok ({ b with nodes := b.nodes.push nr, nodeMap := b.nodeMap.insert key tid }, tid)

/-- Validate a cached inline/symRef `NodeRec` against `want` and topological child bounds. -/
def checkCachedInlineB (want : NodeRec) (tid : TermId) (r : NodeRec) : Bool :=
  decide (r = want) &&
  match want.ar with
  | .inline1 => want.a0.toNat < tid.toNat
  | .inline2 => want.a0.toNat < tid.toNat && want.a1.toNat < tid.toNat
  | _ => true

/-- Probe `b.nodeMap[key]?` and validate the cached record via `checkCachedInlineB`. -/
def tryCachedInline? (b : ProbBuilder) (key : NodeCacheKey) (want : NodeRec) : Option TermId :=
  match b.nodeMap[key]? with
  | some tid =>
    if h : tid.toNat < b.nodes.size then
      if checkCachedInlineB want tid b.nodes[tid.toNat] then some tid else none
    else none
  | none => none

/-- Emit or reuse a verified cached inline/symRef `NodeRec`. -/
def emitInlineCached (b : ProbBuilder) (key : NodeCacheKey) (want : NodeRec) :
    Except String (ProbBuilder × TermId) :=
  match tryCachedInline? b key want with
  | some tid => .ok (b, tid)
  | none => pushNodeRec b key want

/-- Append all declared `FUN` symbols in `funs` at `SymId` `0 ..< funs.length`. -/
def internDeclaredFuns (b : ProbBuilder) : List FunSig → Except String ProbBuilder
  | [] => .ok b
  | f :: fs => do
    if b.syms.size ≥ u32Limit || f.args.length ≥ 0x01000000 then
      .error "CPC1 PROB symbol table or arity exceeds limit"
    else
      let (b1, argSids) ← internSortList b f.args
      let (b2, retSid)  ← internSort f.ret b1
      let (b3, poolOff) ←
        if argSids.isEmpty then .ok (b2, (0 : UInt32))
        else pushPoolWords b2 argSids
      let symId := UInt32.ofNat b3.syms.size
      let sr : SymRec :=
        { self := symId, kind := .funSym, arity := UInt32.ofNat f.args.length,
          retSort := retSid, argPoolOff := poolOff }
      internDeclaredFuns { b3 with syms := b3.syms.push sr } fs

/-- Emit a literal node (`ar = .literal`). -/
def emitLitNode (b : ProbBuilder) (op : NodeOp) (limbs : List UInt64) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  if limbs.length ≥ u32Limit then
    .error "literal limb count exceeds u32"
  else do
    let (b1, off) ← pushLitLimbs b limbs
    let nr : NodeRec :=
      { a0 := off, a1 := UInt32.ofNat limbs.length, op := op.toUInt16, ar := .literal, sortId }
    pushNodeRec b1 (.raw op.toUInt16 off sortId) nr

/-- Emit (or reuse a verified cached) 0-arity `.funSym` reference node (`ar = .symRef`). -/
def emitFunRefNode (b : ProbBuilder) (symId : SymId) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  if symId.toNat ≥ b.syms.size then
    .error "symbol id out of bounds"
  else
    emitInlineCached b (.symRef symId sortId)
      { a0 := symId, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId }

/-- Emit a `k`-ary (`k ≥ 1`) `.funSym` application (`ar = .symApp`). -/
def emitFunAppNode (b : ProbBuilder) (symId : SymId) (args : List TermId) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  if symId.toNat ≥ b.syms.size || args.isEmpty ||
      !(args.all (fun c => c.toNat < b.nodes.size)) || (symId :: args).length ≥ u32Limit then
    .error "invalid or non-topological symApp node"
  else do
    let (b1, off) ← pushPoolWords b (symId :: args)
    let nr : NodeRec :=
      { a0 := off, a1 := UInt32.ofNat (symId :: args).length,
        op := NodeOp.symApp.toUInt16, ar := .symApp, sortId }
    pushNodeRec b1 (.raw NodeOp.symApp.toUInt16 off sortId) nr

/-- Emit (or reuse a verified cached inline) non-binder operator node (`ar ∈ {0..3}`). -/
def emitOpNode (b : ProbBuilder) (op : NodeOp) (children : List TermId) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  let key := NodeCacheKey.opNode op.toUInt16 children sortId
  match children with
  | [] =>
    emitInlineCached b key { a0 := 0, a1 := 0, op := op.toUInt16, ar := .inline0, sortId }
  | [c0] =>
    if c0.toNat ≥ b.nodes.size then .error "non-topological inline1 child"
    else emitInlineCached b key { a0 := c0, a1 := 0, op := op.toUInt16, ar := .inline1, sortId }
  | [c0, c1] =>
    if c0.toNat ≥ b.nodes.size || c1.toNat ≥ b.nodes.size then
      .error "non-topological inline2 child"
    else emitInlineCached b key { a0 := c0, a1 := c1, op := op.toUInt16, ar := .inline2, sortId }
  | _ :: _ :: _ :: _ =>
    if !(children.all (fun c => c.toNat < b.nodes.size)) || children.length ≥ u32Limit then
      .error "non-topological pooled child or arity overflow"
    else do
      let (b1, off) ← pushPoolWords b children
      let nr : NodeRec :=
        { a0 := off, a1 := UInt32.ofNat children.length,
          op := op.toUInt16, ar := .pooled, sortId }
      pushNodeRec b1 key nr

/-- Emit an `Int` literal node (`intPos` for `z ≥ 0`, `intNeg` for `z < 0`). -/
def emitIntConstant (b : ProbBuilder) (z : Int) : Except String (ProbBuilder × TermId) := do
  let (b1, intSid) ← internSort .int b
  match z with
  | .ofNat n => emitLitNode b1 .intPos (natToLimbsLE n) intSid
  | .negSucc k => emitLitNode b1 .intNeg (natToLimbsLE (k + 1)) intSid

/-- `b₁` extends monotonically into `b₂` across all five `PROB` tables. -/
def BuilderExtends (b₁ b₂ : ProbBuilder) : Prop :=
  ArrayPrefix b₁.sorts b₂.sorts ∧ ArrayPrefix b₁.syms b₂.syms ∧
  ArrayPrefix b₁.nodes b₂.nodes ∧ ArrayPrefix b₁.pool b₂.pool ∧ ArrayPrefix b₁.lits b₂.lits

/-- `b`'s tables are prefixes of the finalized `p : Prob`. -/
def MatchesFinal (b : ProbBuilder) (p : Prob) : Prop :=
  ArrayPrefix b.sorts p.sorts ∧ ArrayPrefix b.syms p.syms ∧
  ArrayPrefix b.nodes p.nodes ∧ ArrayPrefix b.pool p.pool ∧ ArrayPrefix b.lits p.lits

/-- Non-dependent symbol-bound invariant: `.symRef` nodes `< b.nodes.size` have `a0 < b.syms`. -/
def BuilderSymBound (b : ProbBuilder) : Prop :=
  ∀ j < b.nodes.size, ∀ r : NodeRec,
    b.nodes[j]? = some r → r.ar = .symRef → r.a0.toNat < b.syms.size

end

public section

theorem nodeOp_not_forall_of_nobind {op : NodeOp} (h : isBinderNodeOp op = false) :
    (op == .forallOp) = false := by
  cases op <;> first | rfl | simp [isBinderNodeOp] at h

theorem nodeOp_not_exists_of_nobind {op : NodeOp} (h : isBinderNodeOp op = false) :
    (op == .existsOp) = false := by
  cases op <;> first | rfl | simp [isBinderNodeOp] at h

theorem builderExtends_refl (b : ProbBuilder) : BuilderExtends b b :=
  ⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _,
   arrayPrefix_refl _, arrayPrefix_refl _⟩

theorem builderExtends_trans {b₁ b₂ b₃ : ProbBuilder}
    (h12 : BuilderExtends b₁ b₂) (h23 : BuilderExtends b₂ b₃) : BuilderExtends b₁ b₃ :=
  ⟨arrayPrefix_trans h12.1 h23.1, arrayPrefix_trans h12.2.1 h23.2.1,
   arrayPrefix_trans h12.2.2.1 h23.2.2.1, arrayPrefix_trans h12.2.2.2.1 h23.2.2.2.1,
   arrayPrefix_trans h12.2.2.2.2 h23.2.2.2.2⟩

theorem matchesFinal_of_extends {b₁ b₂ : ProbBuilder} {p : Prob}
    (hext : BuilderExtends b₁ b₂) (hm : MatchesFinal b₂ p) : MatchesFinal b₁ p :=
  ⟨arrayPrefix_trans hext.1 hm.1, arrayPrefix_trans hext.2.1 hm.2.1,
   arrayPrefix_trans hext.2.2.1 hm.2.2.1, arrayPrefix_trans hext.2.2.2.1 hm.2.2.2.1,
   arrayPrefix_trans hext.2.2.2.2 hm.2.2.2.2⟩

theorem symBound_of_eq_nodes_syms {b b1 : ProbBuilder}
    (hsb : BuilderSymBound b) (hsym : b1.syms = b.syms) (hnod : b1.nodes = b.nodes) :
    BuilderSymBound b1 := by
  unfold BuilderSymBound; rw [hnod, hsym]; exact hsb

theorem noVarGe_of_symBound {b : ProbBuilder} {p : Prob}
    (hsb : BuilderSymBound b) (hm : MatchesFinal b p) :
    NoVarGe p b.nodes.size b.syms.size := by
  intro j hj r hr har
  have hbOpt : b.nodes[j]? = some r := by
    rw [Array.getElem?_eq_getElem hj]
    have hpj := hm.2.2.1.2 j hj
    rw [hpj] at hr; exact hr
  exact hsb j hj r hbOpt har

theorem resolveSortsTotal_mono {s1 s2 : Array SortRec} (hp : ArrayPrefix s1 s2) :
    ArrayPrefix (resolveSortsTotal s1.toList #[]) (resolveSortsTotal s2.toList #[]) := by
  rcases arrayPrefix_toList_append hp with ⟨tl, htl⟩
  rw [htl, resolveSortsTotal_append]
  exact (resolveSortsTotal_step tl (resolveSortsTotal s1.toList #[])).1

theorem sortOf_eq_of_matchesFinal {b : ProbBuilder} {p : Prob}
    (hm : MatchesFinal b p) {sid : Nat} (hsid : sid < b.sorts.size) :
    p.sortOf sid = ((resolveSortsTotal b.sorts.toList #[])[sid]?).getD .bool := by
  have hpfx := resolveSortsTotal_mono hm.1
  have hsz : (resolveSortsTotal b.sorts.toList #[]).size = b.sorts.size := by
    simpa using (resolveSortsTotal_step b.sorts.toList #[]).2
  have hsid' : sid < (resolveSortsTotal b.sorts.toList #[]).size := by omega
  unfold Prob.sortOf Prob.resolvedSorts
  rw [hpfx.2 sid hsid', Array.getElem?_eq_getElem hsid']

private theorem tryCachedSort?_spec {b : ProbBuilder} {s : SmtSort} {sid : SortId}
    (h : tryCachedSort? b s = some sid) :
    sid.toNat < b.sorts.size ∧
    ((resolveSortsTotal b.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  unfold tryCachedSort? at h
  cases hm : b.sortMap[s]? with
  | none => simp [hm] at h
  | some c =>
    simp only [hm] at h
    by_cases hc : checkCachedSortB b c s = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      unfold checkCachedSortB at hc
      split at hc
      · rename_i hlt; exact ⟨hlt, beq_iff_eq.mp hc⟩
      · simp at hc
    · simp [hc] at h

private theorem pushFreshSort_spec {b b' : ProbBuilder} {s : SmtSort} {kind : SortKind}
    {a w3 : UInt32} {sid : SortId}
    (hres : b.sorts.size < u32Limit →
      resolveSortRec? (resolveSortsTotal b.sorts.toList #[])
        { self := UInt32.ofNat b.sorts.size, kind, a, b := w3 } = some s)
    (h : pushFreshSort b s kind a w3 = .ok (b', sid)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧
    sid.toNat < b'.sorts.size ∧
    ((resolveSortsTotal b'.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  unfold pushFreshSort at h
  by_cases hcap : b.sorts.size ≥ u32Limit
  · simp [hcap] at h
  · simp only [hcap, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hltCap : b.sorts.size < u32Limit := Nat.lt_of_not_le hcap
    have hsidNat : (UInt32.ofNat b.sorts.size).toNat = b.sorts.size := Nat.mod_eq_of_lt hltCap
    let acc := resolveSortsTotal b.sorts.toList #[]
    have haccSz : acc.size = b.sorts.size := by
      simpa [acc] using (resolveSortsTotal_step b.sorts.toList #[]).2
    refine ⟨⟨arrayPrefix_push _ _, arrayPrefix_refl _, arrayPrefix_refl _,
             arrayPrefix_refl _, arrayPrefix_refl _⟩,
            rfl, rfl, by simp [hsidNat], ?_⟩
    dsimp only
    rw [Array.toList_push, resolveSortsTotal_append]
    change ((acc.push (resolveSortRecTotal acc _))[(UInt32.ofNat b.sorts.size).toNat]?).getD
      .bool = s
    rw [hsidNat, ← haccSz, Array.getElem?_push]
    simp only [↓reduceIte, Option.getD, acc, resolveSortRecTotal]
    dsimp only [acc] at haccSz
    rw [haccSz, hres hltCap]

private theorem internAtomicSort_spec {b b' : ProbBuilder} {s : SmtSort} {kind : SortKind}
    {sid : SortId}
    (hkind : ∀ acc : Array SmtSort, acc.size < u32Limit →
      resolveSortRec? acc { self := UInt32.ofNat acc.size, kind, a := 0, b := 0 } = some s)
    (h : internAtomicSort b s kind = .ok (b', sid)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧
    sid.toNat < b'.sorts.size ∧
    ((resolveSortsTotal b'.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  unfold internAtomicSort at h
  cases hc : tryCachedSort? b s with
  | some c =>
    simp only [hc, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rcases tryCachedSort?_spec hc with ⟨hlt, hval⟩
    exact ⟨builderExtends_refl b, rfl, rfl, hlt, hval⟩
  | none =>
    simp only [hc] at h
    apply pushFreshSort_spec _ h
    intro hlt
    have haccSz : (resolveSortsTotal b.sorts.toList #[]).size = b.sorts.size := by
      simpa using (resolveSortsTotal_step b.sorts.toList #[]).2
    rw [← haccSz] at hlt ⊢
    exact hkind _ hlt

theorem internSort_spec (s : SmtSort) (b : ProbBuilder) {b' : ProbBuilder} {sid : SortId}
    (h : internSort s b = .ok (b', sid)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧
    sid.toNat < b'.sorts.size ∧
    ((resolveSortsTotal b'.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  induction s generalizing b b' sid with
  | bool =>
    exact internAtomicSort_spec (fun _ hlt => by simp [resolveSortRec?, Nat.mod_eq_of_lt hlt]) h
  | int =>
    exact internAtomicSort_spec (fun _ hlt => by simp [resolveSortRec?, Nat.mod_eq_of_lt hlt]) h
  | real =>
    exact internAtomicSort_spec (fun _ hlt => by simp [resolveSortRec?, Nat.mod_eq_of_lt hlt]) h
  | char =>
    exact internAtomicSort_spec (fun _ hlt => by simp [resolveSortRec?, Nat.mod_eq_of_lt hlt]) h
  | bv w =>
    simp only [internSort] at h
    cases hc : tryCachedSort? b (.bv w) with
    | some c =>
      simp only [hc, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases tryCachedSort?_spec hc with ⟨hlt, hval⟩
      exact ⟨builderExtends_refl b, rfl, rfl, hlt, hval⟩
    | none =>
      simp only [hc] at h
      by_cases hw : 1 ≤ w && w < maxBvWidth
      · simp only [hw, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        apply pushFreshSort_spec _ h
        intro hlt
        have hsz : (resolveSortsTotal b.sorts.toList #[]).size = b.sorts.size := by
          simpa using (resolveSortsTotal_step b.sorts.toList #[]).2
        have hwNat : (UInt32.ofNat w).toNat = w :=
          Nat.mod_eq_of_lt (Nat.lt_trans hw.2 (by decide))
        simp [resolveSortRec?, hsz, Nat.mod_eq_of_lt hlt, hwNat, hw.1, hw.2]
      · simp [hw] at h
  | usort uid =>
    simp only [internSort] at h
    cases hc : tryCachedSort? b (.usort uid) with
    | some c =>
      simp only [hc, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases tryCachedSort?_spec hc with ⟨hlt, hval⟩
      exact ⟨builderExtends_refl b, rfl, rfl, hlt, hval⟩
    | none =>
      simp only [hc] at h
      by_cases hu : uid < u32Limit
      · simp only [hu, ↓reduceIte] at h
        apply pushFreshSort_spec _ h
        intro hlt
        have hsz : (resolveSortsTotal b.sorts.toList #[]).size = b.sorts.size := by
          simpa using (resolveSortsTotal_step b.sorts.toList #[]).2
        simp [resolveSortRec?, hsz, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hu]
      · simp [hu] at h
  | array iS eS ihI ihE =>
    simp only [internSort] at h
    cases hc : tryCachedSort? b (.array iS eS) with
    | some c =>
      simp only [hc, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases tryCachedSort?_spec hc with ⟨hlt, hval⟩
      exact ⟨builderExtends_refl b, rfl, rfl, hlt, hval⟩
    | none =>
      simp only [hc, bind, Except.bind] at h
      cases hi : internSort iS b with
      | error _ => simp [hi] at h
      | ok p1 =>
        rcases p1 with ⟨b1, iId⟩; simp only [hi] at h
        cases he : internSort eS b1 with
        | error _ => simp [he] at h
        | ok p2 =>
          rcases p2 with ⟨b2, eId⟩; simp only [he] at h
          rcases ihI b hi with ⟨hext1, hsym1, hnod1, hiLt, hiVal⟩
          rcases ihE b1 he with ⟨hext2, hsym2, hnod2, heLt, heVal⟩
          have hsz1 : (resolveSortsTotal b1.sorts.toList #[]).size = b1.sorts.size := by
            simpa using (resolveSortsTotal_step b1.sorts.toList #[]).2
          have hsz2 : (resolveSortsTotal b2.sorts.toList #[]).size = b2.sorts.size := by
            simpa using (resolveSortsTotal_step b2.sorts.toList #[]).2
          have hiLt1' : iId.toNat < (resolveSortsTotal b1.sorts.toList #[]).size := by omega
          have hiLt2 : iId.toNat < (resolveSortsTotal b2.sorts.toList #[]).size := by
            have := hext2.1.1; omega
          have heLt2 : eId.toNat < (resolveSortsTotal b2.sorts.toList #[]).size := by omega
          have hiInB2 : (resolveSortsTotal b2.sorts.toList #[])[iId.toNat] = iS := by
            have hpfx := resolveSortsTotal_mono hext2.1
            have h1 := hpfx.2 iId.toNat hiLt1'
            have h2 := Array.getElem?_eq_getElem hiLt2
            rw [Option.some.inj (h2.symm.trans h1)]
            simpa [Array.getElem?_eq_getElem hiLt1'] using hiVal
          have heInB2 : (resolveSortsTotal b2.sorts.toList #[])[eId.toNat] = eS := by
            simpa [Array.getElem?_eq_getElem heLt2] using heVal
          have hres : b2.sorts.size < u32Limit →
              resolveSortRec? (resolveSortsTotal b2.sorts.toList #[])
                { self := UInt32.ofNat b2.sorts.size, kind := .array, a := iId, b := eId } =
                some (.array iS eS) := by
            intro hlt; unfold resolveSortRec?
            have hself : (UInt32.ofNat b2.sorts.size).toNat =
                (resolveSortsTotal b2.sorts.toList #[]).size := by
              rw [hsz2]; exact Nat.mod_eq_of_lt hlt
            simp only [hself, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              hiLt2, heLt2, ↓reduceDIte, hiInB2, heInB2]
          rcases pushFreshSort_spec hres h with ⟨hext3, hsym3, hnod3, hlt3, hval3⟩
          exact ⟨builderExtends_trans hext1 (builderExtends_trans hext2 hext3),
                 by rw [hsym3, hsym2, hsym1], by rw [hnod3, hnod2, hnod1], hlt3, hval3⟩
  | seq eS ihE =>
    simp only [internSort] at h
    cases hc : tryCachedSort? b (.seq eS) with
    | some c =>
      simp only [hc, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases tryCachedSort?_spec hc with ⟨hlt, hval⟩
      exact ⟨builderExtends_refl b, rfl, rfl, hlt, hval⟩
    | none =>
      simp only [hc, bind, Except.bind] at h
      cases he : internSort eS b with
      | error _ => simp [he] at h
      | ok p1 =>
        rcases p1 with ⟨b1, eId⟩; simp only [he] at h
        rcases ihE b he with ⟨hext1, hsym1, hnod1, heLt, heVal⟩
        have hsz1 : (resolveSortsTotal b1.sorts.toList #[]).size = b1.sorts.size := by
          simpa using (resolveSortsTotal_step b1.sorts.toList #[]).2
        have heLt1 : eId.toNat < (resolveSortsTotal b1.sorts.toList #[]).size := by omega
        have heInB1 : (resolveSortsTotal b1.sorts.toList #[])[eId.toNat] = eS := by
          simpa [Array.getElem?_eq_getElem heLt1] using heVal
        have hres : b1.sorts.size < u32Limit →
            resolveSortRec? (resolveSortsTotal b1.sorts.toList #[])
              { self := UInt32.ofNat b1.sorts.size, kind := .seq, a := eId, b := 0 } =
              some (.seq eS) := by
          intro hlt; unfold resolveSortRec?
          have hself : (UInt32.ofNat b1.sorts.size).toNat =
              (resolveSortsTotal b1.sorts.toList #[]).size := by
            rw [hsz1]; exact Nat.mod_eq_of_lt hlt
          simp only [hself, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            heLt1, ↓reduceDIte, beq_self_eq_true, heInB1]
        rcases pushFreshSort_spec hres h with ⟨hext2, hsym2, hnod2, hlt2, hval2⟩
        exact ⟨builderExtends_trans hext1 hext2,
               by rw [hsym2, hsym1], by rw [hnod2, hnod1], hlt2, hval2⟩
  | regLan => simp [internSort] at h
  | dt _   => simp [internSort] at h

theorem internSortList_nodes_eq (ss : List SmtSort) :
    ∀ {b b' : ProbBuilder} {ids : List SortId},
      internSortList b ss = .ok (b', ids) → b'.nodes = b.nodes := by
  induction ss with
  | nil =>
    intro b b' ids h
    simp only [internSortList, Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.1]
  | cons s tail ih =>
    intro b b' ids h
    simp only [internSortList, bind, Except.bind] at h
    cases h1 : internSort s b with
    | error _ => simp [h1] at h
    | ok p1 =>
      rcases p1 with ⟨b1, id1⟩; simp only [h1] at h
      cases h2 : internSortList b1 tail with
      | error _ => simp [h2] at h
      | ok p2 =>
        rcases p2 with ⟨b2, ids2⟩
        simp only [h2, Prod.mk.injEq, Except.ok.injEq] at h
        rw [← h.1, ih h2, (internSort_spec s b h1).2.2.1]

theorem internDeclaredUsorts_nodes_eq (cur total : Nat) :
    ∀ {b b' : ProbBuilder},
      internDeclaredUsorts b cur total = .ok b' → b'.nodes = b.nodes := by
  intro b b' h
  rw [internDeclaredUsorts] at h
  by_cases hlt : cur < total
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    cases h1 : internSort (.usort cur) b with
    | error _ => simp [h1] at h
    | ok p1 =>
      rcases p1 with ⟨b1, _⟩; simp only [h1] at h
      rw [internDeclaredUsorts_nodes_eq (cur + 1) total h,
          (internSort_spec (.usort cur) b h1).2.2.1]
  · simp only [hlt, ↓reduceIte, Except.ok.injEq] at h; rw [← h]
termination_by total - cur

theorem pushLitLimbs_spec {b b' : ProbBuilder} {ls : List UInt64} {off : UInt32}
    (h : pushLitLimbs b ls = .ok (b', off)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧
    off.toNat = b.lits.size ∧
    off.toNat + ls.length ≤ b'.lits.size ∧
    ∀ j < ls.length, b'.lits[off.toNat + j]? = ls[j]? := by
  unfold pushLitLimbs at h
  by_cases hcap : b.lits.size + ls.length ≥ u32Limit
  · simp [hcap] at h
  · simp only [hcap, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hltCap : b.lits.size < u32Limit :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_not_le hcap)
    have hoffNat : (UInt32.ofNat b.lits.size).toNat = b.lits.size := Nat.mod_eq_of_lt hltCap
    rcases arrayPrefix_foldl_push b.lits ls with ⟨hpfx, _, hget⟩
    refine ⟨⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _,
             arrayPrefix_refl _, hpfx⟩, rfl, rfl, hoffNat, by simp; omega, ?_⟩
    intro j hj; rw [hoffNat]; exact hget j hj

theorem pushPoolWords_spec {b b' : ProbBuilder} {ws : List UInt32} {off : UInt32}
    (h : pushPoolWords b ws = .ok (b', off)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧
    off.toNat = b.pool.size ∧
    off.toNat + ws.length ≤ b'.pool.size ∧
    ∀ j < ws.length, b'.pool[off.toNat + j]? = ws[j]? := by
  unfold pushPoolWords at h
  by_cases hcap : b.pool.size + ws.length ≥ u32Limit
  · simp [hcap] at h
  · simp only [hcap, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hltCap : b.pool.size < u32Limit :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_not_le hcap)
    have hoffNat : (UInt32.ofNat b.pool.size).toNat = b.pool.size := Nat.mod_eq_of_lt hltCap
    rcases arrayPrefix_foldl_push b.pool ws with ⟨hpfx, _, hget⟩
    refine ⟨⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _,
             hpfx, arrayPrefix_refl _⟩, rfl, rfl, hoffNat, by simp; omega, ?_⟩
    intro j hj; rw [hoffNat]; exact hget j hj

theorem internDeclaredFuns_nodes_eq (fs : List FunSig) :
    ∀ {b b' : ProbBuilder},
      internDeclaredFuns b fs = .ok b' → b'.nodes = b.nodes := by
  induction fs with
  | nil =>
    intro b b' h
    simp only [internDeclaredFuns, Except.ok.injEq] at h; rw [← h]
  | cons f tail ih =>
    intro b b' h
    simp only [internDeclaredFuns, bind, Except.bind] at h
    by_cases hcap : b.syms.size ≥ u32Limit || f.args.length ≥ 0x01000000
    · simp [hcap] at h
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : internSortList b f.args with
      | error _ => simp [h1] at h
      | ok p1 =>
        rcases p1 with ⟨b1, argSids⟩; simp only [h1] at h
        cases h2 : internSort f.ret b1 with
        | error _ => simp [h2] at h
        | ok p2 =>
          rcases p2 with ⟨b2, retSid⟩; simp only [h2] at h
          by_cases hemp : argSids.isEmpty
          · simp only [hemp, ↓reduceIte] at h
            rw [ih h]; dsimp only
            rw [(internSort_spec f.ret b1 h2).2.2.1, internSortList_nodes_eq f.args h1]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
            cases h3 : pushPoolWords b2 argSids with
            | error _ => simp [h3] at h
            | ok p3 =>
              rcases p3 with ⟨b3, off⟩; simp only [h3] at h
              rw [ih h]; dsimp only
              rw [(pushPoolWords_spec h3).2.2.1, (internSort_spec f.ret b1 h2).2.2.1,
                  internSortList_nodes_eq f.args h1]

theorem pushNodeRec_spec {b b' : ProbBuilder} {key : NodeCacheKey} {nr : NodeRec}
    {tid : TermId} (hsb : BuilderSymBound b)
    (hrecSym : nr.ar = .symRef → nr.a0.toNat < b.syms.size)
    (h : pushNodeRec b key nr = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ b'.syms = b.syms ∧
    tid.toNat = b.nodes.size ∧ tid.toNat < b'.nodes.size ∧ b'.nodes[tid.toNat]? = some nr := by
  unfold pushNodeRec at h
  by_cases hcap : b.nodes.size ≥ u32Limit
  · simp [hcap] at h
  · simp only [hcap, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have htid : (UInt32.ofNat b.nodes.size).toNat = b.nodes.size :=
      Nat.mod_eq_of_lt (Nat.lt_of_not_le hcap)
    let tidVal := UInt32.ofNat b.nodes.size
    have hsb' : BuilderSymBound { b with nodes := b.nodes.push nr,
                                         nodeMap := b.nodeMap.insert key tidVal } := by
      intro j hj r hr
      dsimp only at hj hr ⊢
      rw [Array.size_push] at hj
      by_cases hlt : j < b.nodes.size
      · have hne : j ≠ b.nodes.size := Nat.ne_of_lt hlt
        simp only [Array.getElem?_push, hne, ↓reduceIte] at hr
        exact hsb j hlt r hr
      · have heq : j = b.nodes.size := by omega
        subst heq
        simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hr
        subst hr; exact hrecSym
    refine ⟨⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_push _ _,
             arrayPrefix_refl _, arrayPrefix_refl _⟩,
            hsb', rfl, htid, by simp [htid], ?_⟩
    dsimp only; rw [htid]; simp

private theorem emitInlineCached_spec {b b' : ProbBuilder} {key : NodeCacheKey} {want : NodeRec}
    {tid : TermId} (hsb : BuilderSymBound b)
    (hrecSym : want.ar = .symRef → want.a0.toNat < b.syms.size)
    (hc0 : want.ar = .inline1 → want.a0.toNat < b.nodes.size)
    (hc12 : want.ar = .inline2 → want.a0.toNat < b.nodes.size ∧ want.a1.toNat < b.nodes.size)
    (h : emitInlineCached b key want = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    (want.ar = .inline1 → want.a0.toNat < tid.toNat) ∧
    (want.ar = .inline2 → want.a0.toNat < tid.toNat ∧ want.a1.toNat < tid.toNat) ∧
    ∀ p : Prob, MatchesFinal b' p → p.nodes[tid.toNat]? = some want := by
  unfold emitInlineCached at h
  cases hhit : tryCachedInline? b key want with
  | some cTid =>
    simp only [hhit, Prod.mk.injEq, Except.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    unfold tryCachedInline? at hhit
    cases hm : b.nodeMap[key]? with
    | none => simp [hm] at hhit
    | some mTid =>
      simp only [hm] at hhit
      by_cases hlt : mTid.toNat < b.nodes.size
      · simp only [hlt, ↓reduceDIte] at hhit
        by_cases hok : checkCachedInlineB want mTid b.nodes[mTid.toNat] = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hhit
          subst hhit
          unfold checkCachedInlineB at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          refine ⟨builderExtends_refl b, hsb, hlt, ?_, ?_, fun p hmf => by
            rw [hmf.2.2.1.2 mTid.toNat hlt, hok.1]⟩
          · intro har; rw [har] at hok; exact of_decide_eq_true hok.2
          · intro har; rw [har] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
        · simp [hok] at hhit
      · simp [hlt] at hhit
  | none =>
    simp only [hhit] at h
    rcases pushNodeRec_spec hsb hrecSym h with ⟨hext, hsb', _, htidEq, hlt, hrec⟩
    refine ⟨hext, hsb', hlt,
            fun har => by rw [htidEq]; exact hc0 har,
            fun har => by rw [htidEq]; exact hc12 har,
            fun p hmf => ?_⟩
    have hb := Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hrec)
    have hp := hmf.2.2.1.2 tid.toNat hlt; rwa [hb] at hp

theorem emitLitNode_spec {b b' : ProbBuilder} {op : NodeOp} {limbs : List UInt64}
    {sortId : SortId} {tid : TermId} (hsb : BuilderSymBound b)
    (h : emitLitNode b op limbs sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ p : Prob, MatchesFinal b' p →
      ∃ r : NodeRec,
        p.nodes[tid.toNat]? = some r ∧
        r.ar = .literal ∧ r.op = op.toUInt16 ∧ r.sortId = sortId ∧
        r.a0.toNat + r.a1.toNat ≤ p.lits.size ∧
        extractLitLimbs? p.lits r.a0.toNat r.a1.toNat = some limbs := by
  unfold emitLitNode at h
  by_cases hlen : limbs.length ≥ u32Limit
  · simp [hlen] at h
  · simp only [hlen, ↓reduceIte, bind, Except.bind] at h
    cases hp1 : pushLitLimbs b limbs with
    | error _ => simp [hp1] at h
    | ok p1 =>
      rcases p1 with ⟨b1, off⟩; simp only [hp1] at h
      rcases pushLitLimbs_spec hp1 with ⟨hext1, hsym1, hnod1, _, hoffLim, hget1⟩
      have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
      rcases pushNodeRec_spec hsb1 (fun har => by simp at har) h with
        ⟨hext2, hsb2, _, _, htidLt, hrecOpt⟩
      have ha1Nat : (UInt32.ofNat limbs.length).toNat = limbs.length :=
        Nat.mod_eq_of_lt (Nat.lt_of_not_le hlen)
      refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hmf => ?_⟩
      have hmf1 : MatchesFinal b1 p := matchesFinal_of_extends hext2 hmf
      have hbNode := Option.some.inj ((Array.getElem?_eq_getElem htidLt).symm.trans hrecOpt)
      have hpNode := hmf.2.2.1.2 tid.toNat htidLt; rw [hbNode] at hpNode
      have hextr : extractLitLimbs? p.lits off.toNat limbs.length = some limbs := by
        apply extractLitLimbs?_of_getElem
        intro j hj
        have hjB1 : off.toNat + j < b1.lits.size := by omega
        have h1 := hget1 j hj; rw [Array.getElem?_eq_getElem hjB1] at h1
        rw [hmf1.2.2.2.2.2 _ hjB1, h1]
      refine ⟨{ a0 := off, a1 := UInt32.ofNat limbs.length,
                op := op.toUInt16, ar := .literal, sortId },
              hpNode, rfl, rfl, rfl, ?_, ?_⟩
      · dsimp only; rw [ha1Nat]; exact Nat.le_trans hoffLim hmf1.2.2.2.2.1
      · dsimp only; rwa [ha1Nat]

theorem emitIntConstant_spec {b b' : ProbBuilder} {z : Int} {tid : TermId}
    (hsb : BuilderSymBound b)
    (h : emitIntConstant b z = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ {spSig : Sig} (p : Prob) (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
      (M : Model spSig) (env : VarEnv M.R M.U M.D),
      MatchesFinal b' p →
      p.evalNode (liftModel hPfx M) tid.toNat env = ⟨.int, z⟩ ∧
      (∀ n : Nat, z = Int.ofNat n → p.natLitAt? tid.toNat = some n) := by
  unfold emitIntConstant at h
  simp only [bind, Except.bind] at h
  cases hs : internSort .int b with
  | error _ => simp [hs] at h
  | ok p1 =>
    rcases p1 with ⟨b1, intSid⟩; simp only [hs] at h
    rcases internSort_spec .int b hs with ⟨hext1, hsym1, hnod1, hsidLt1, hsidVal1⟩
    have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
    cases z with
    | ofNat n =>
      rcases emitLitNode_spec hsb1 h with ⟨hext2, hsb2, htidLt, hnode⟩
      refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, ?_⟩
      intro spSig p hPfx M env hmf
      rcases hnode p hmf with ⟨r, hr, har, hop, hsid, hlim, hextr⟩
      have hpSort : p.sortOf intSid.toNat = .int := by
        rw [sortOf_eq_of_matchesFinal (matchesFinal_of_extends hext2 hmf) hsidLt1, hsidVal1]
      constructor
      · rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]; unfold evalNodeStep
        simp [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hextr, limbsToNat_natToLimbsLE]
      · intro n' hn'
        have heqN : n' = n := Int.ofNat.inj hn'.symm; subst heqN
        unfold Prob.natLitAt?
        rw [hr]; simp only [bind, Option.bind, har, hop, hsid, hpSort]
        have harF : (ArityCode.literal != .literal ||
            NodeOp.intPos.toUInt16 != NodeOp.intPos.toUInt16) = false := rfl
        have hsF : (SmtSort.int != .int ||
            decide (r.a0.toNat + r.a1.toNat > p.lits.size)) = false := by
          simp [Nat.not_lt.mpr hlim]
        rw [harF, hsF]
        simp [hextr, nonZeroTopLimbB_natToLimbsLE, limbsToNat_natToLimbsLE]
    | negSucc k =>
      rcases emitLitNode_spec hsb1 h with ⟨hext2, hsb2, htidLt, hnode⟩
      refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, ?_⟩
      intro spSig p hPfx M env hmf
      rcases hnode p hmf with ⟨r, hr, har, hop, _, _, hextr⟩
      constructor
      · rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]; unfold evalNodeStep
        simp only [hr, bind, Option.bind, hop, NodeOp.ofUInt16?_toUInt16, har, hextr,
          limbsToNat_natToLimbsLE, Option.getD_some]
        have hnegEq : -((k + 1 : Nat) : Int) = Int.negSucc k := rfl
        rw [hnegEq]
      · intro n' hn'; cases hn'

theorem emitFunRefNode_spec {b b' : ProbBuilder} {symId : SymId} {sortId : SortId}
    {tid : TermId} (hsb : BuilderSymBound b)
    (h : emitFunRefNode b symId sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ symId.toNat < b.syms.size ∧
    tid.toNat < b'.nodes.size ∧
    ∀ p : Prob, MatchesFinal b' p →
      p.nodes[tid.toNat]? =
        some { a0 := symId, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId } := by
  unfold emitFunRefNode at h
  by_cases hbad : symId.toNat ≥ b.syms.size
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte] at h
    have hsymLt : symId.toNat < b.syms.size := Nat.lt_of_not_le hbad
    rcases emitInlineCached_spec hsb (fun _ => hsymLt)
      (fun har => by simp at har) (fun har => by simp at har) h with
      ⟨hext, hsb', hlt, _, _, hrP⟩
    exact ⟨hext, hsb', hsymLt, hlt, hrP⟩

theorem emitFunAppNode_spec {b b' : ProbBuilder} {symId : SymId} {args : List TermId}
    {sortId : SortId} {tid : TermId} (hsb : BuilderSymBound b)
    (h : emitFunAppNode b symId args sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ p : Prob, MatchesFinal b' p →
      ∃ r : NodeRec,
        p.nodes[tid.toNat]? = some r ∧
        r.ar = .symApp ∧ r.op = NodeOp.symApp.toUInt16 ∧ r.sortId = sortId ∧
        r.a1.toNat = 1 + args.length ∧ r.a0.toNat + r.a1.toNat ≤ p.pool.size ∧
        r.a0.toNat < p.pool.size ∧ p.pool[r.a0.toNat]? = some symId ∧
        (∀ c ∈ args, c.toNat < tid.toNat) ∧
        (∀ j < args.length, p.pool[(r.a0.toNat + 1) + j]? = args[j]?) := by
  unfold emitFunAppNode at h
  by_cases hbad : (decide (symId.toNat ≥ b.syms.size) || args.isEmpty ||
      !(args.all (fun c => c.toNat < b.nodes.size)) ||
      decide ((symId :: args).length ≥ u32Limit)) = true
  · rw [hbad] at h; simp at h
  · simp only [Bool.not_eq_true] at hbad
    rw [hbad] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hbad
    have hallLt : ∀ c ∈ args, c.toNat < b.nodes.size := by
      simpa [List.all_eq_true] using hbad.1.2
    have hlenLt : (symId :: args).length < u32Limit := Nat.lt_of_not_le hbad.2
    cases hp1 : pushPoolWords b (symId :: args) with
    | error _ => simp [hp1] at h
    | ok p1 =>
      rcases p1 with ⟨b1, off⟩; simp only [hp1] at h
      rcases pushPoolWords_spec hp1 with ⟨hext1, hsym1, hnod1, _, hoffLim, hget1⟩
      have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
      rcases pushNodeRec_spec hsb1 (fun har => by simp at har) h with
        ⟨hext2, hsb2, _, htidEq, htidLt, hrecOpt⟩
      have ha1Nat : (UInt32.ofNat (symId :: args).length).toNat = 1 + args.length := by
        change (symId :: args).length % 4294967296 = 1 + args.length
        rw [Nat.mod_eq_of_lt hlenLt]; simp [Nat.add_comm]
      refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hmf => ?_⟩
      have hmf1 : MatchesFinal b1 p := matchesFinal_of_extends hext2 hmf
      have hbNode := Option.some.inj ((Array.getElem?_eq_getElem htidLt).symm.trans hrecOpt)
      have hpNode := hmf.2.2.1.2 tid.toNat htidLt; rw [hbNode] at hpNode
      have hoffB1 : off.toNat < b1.pool.size := by simp at hoffLim; omega
      have h0 := hget1 0 (by simp)
      rw [Nat.add_zero, Array.getElem?_eq_getElem hoffB1] at h0
      refine ⟨{ a0 := off, a1 := UInt32.ofNat (symId :: args).length,
                op := NodeOp.symApp.toUInt16, ar := .symApp, sortId },
              hpNode, rfl, rfl, rfl, ha1Nat, ?_, Nat.lt_of_lt_of_le hoffB1 hmf1.2.2.2.1.1,
              by dsimp only; rw [hmf1.2.2.2.1.2 _ hoffB1]; simpa using h0,
              fun c hc => by rw [htidEq, hnod1]; exact hallLt c hc, ?_⟩
      · dsimp only; rw [ha1Nat]; simp at hoffLim
        have : off.toNat + (1 + args.length) ≤ b1.pool.size := by omega
        exact Nat.le_trans this hmf1.2.2.2.1.1
      · intro j hj; dsimp only
        have hj1 : j + 1 < (symId :: args).length := by simp; omega
        have hjB1 : off.toNat + (j + 1) < b1.pool.size := by omega
        have h1 := hget1 (j + 1) hj1; rw [Array.getElem?_eq_getElem hjB1] at h1
        have hidx : (off.toNat + 1) + j = off.toNat + (j + 1) := by omega
        rw [hidx, hmf1.2.2.2.1.2 _ hjB1]; simpa using h1

theorem emitOpNode_spec {b b' : ProbBuilder} {op : NodeOp} {children : List TermId}
    {sortId : SortId} {tid : TermId} (hsb : BuilderSymBound b)
    (hnobind : isBinderNodeOp op = false)
    (h : emitOpNode b op children sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ {spSig : Sig} (p : Prob) (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
      (M : Model spSig) (env : VarEnv M.R M.U M.D),
      MatchesFinal b' p →
      p.nodeSort tid.toNat = p.sortOf sortId.toNat ∧
      p.evalNode (liftModel hPfx M) tid.toNat env =
        (evalPureOp? p (liftModel hPfx M) op (p.sortOf sortId.toNat)
          (children.map UInt32.toNat)
          (children.map fun c => p.evalNode (liftModel hPfx M) c.toNat env)).getD
          ⟨p.sortOf sortId.toNat, M.defaultVal (p.sortOf sortId.toNat)⟩ := by
  have hnotFa := nodeOp_not_forall_of_nobind hnobind
  have hnotEx := nodeOp_not_exists_of_nobind hnobind
  unfold emitOpNode at h
  match children with
  | [] =>
    rcases emitInlineCached_spec hsb (fun har => by simp at har)
      (fun har => by simp at har) (fun har => by simp at har) h with
      ⟨hext, hsb', hlt, _, _, hrP⟩
    refine ⟨hext, hsb', hlt, fun p hPfx M env hmf => ?_⟩
    have hr := hrP p hmf
    have hns : p.nodeSort tid.toNat = p.sortOf sortId.toNat := by simp [Prob.nodeSort, hr]
    refine ⟨hns, ?_⟩
    rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]; unfold evalNodeStep
    dsimp only; rw [hns]; simp [hr, NodeOp.ofUInt16?_toUInt16]; rfl
  | [c0] =>
    by_cases hge : c0.toNat ≥ b.nodes.size
    · simp [hge] at h
    · simp only [hge, ↓reduceIte] at h
      rcases emitInlineCached_spec hsb (fun har => by simp at har)
        (fun _ => Nat.lt_of_not_le hge) (fun har => by simp at har) h with
        ⟨hext, hsb', hlt, hc0F, _, hrP⟩
      have hc0 := hc0F rfl
      refine ⟨hext, hsb', hlt, fun p hPfx M env hmf => ?_⟩
      have hr := hrP p hmf
      have hns : p.nodeSort tid.toNat = p.sortOf sortId.toNat := by simp [Prob.nodeSort, hr]
      refine ⟨hns, ?_⟩
      rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]; unfold evalNodeStep
      dsimp only; rw [hns]; simp [hr, NodeOp.ofUInt16?_toUInt16, hc0]; rfl
  | [c0, c1] =>
    by_cases hge : c0.toNat ≥ b.nodes.size || c1.toNat ≥ b.nodes.size
    · simp [hge] at h
    · simp only [hge, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hge
      rcases emitInlineCached_spec hsb (fun har => by simp at har)
        (fun har => by simp at har)
        (fun _ => ⟨Nat.lt_of_not_le hge.1, Nat.lt_of_not_le hge.2⟩) h with
        ⟨hext, hsb', hlt, _, hc12F, hrP⟩
      rcases hc12F rfl with ⟨hc0, hc1⟩
      refine ⟨hext, hsb', hlt, fun p hPfx M env hmf => ?_⟩
      have hr := hrP p hmf
      have hns : p.nodeSort tid.toNat = p.sortOf sortId.toNat := by simp [Prob.nodeSort, hr]
      refine ⟨hns, ?_⟩
      rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]; unfold evalNodeStep
      dsimp only; rw [hns]; simp [hr, NodeOp.ofUInt16?_toUInt16, hc0, hc1]; rfl
  | c0 :: c1 :: c2 :: csRest =>
    dsimp only at h
    by_cases hchk : (!((c0 :: c1 :: c2 :: csRest).all (fun c => c.toNat < b.nodes.size)) ||
        decide ((c0 :: c1 :: c2 :: csRest).length ≥ u32Limit)) = true
    · rw [hchk] at h; simp at h
    · simp only [Bool.not_eq_true] at hchk
      rw [hchk] at h
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hchk
      let cs := c0 :: c1 :: c2 :: csRest
      have hallB : ∀ c ∈ cs, c.toNat < b.nodes.size := by simpa [cs, List.all_eq_true] using hchk.1
      have hlenLt : cs.length < u32Limit := Nat.lt_of_not_le hchk.2
      cases hp1 : pushPoolWords b (c0 :: c1 :: c2 :: csRest) with
      | error _ => simp [hp1] at h
      | ok p1 =>
        rcases p1 with ⟨b1, off⟩; simp only [hp1] at h
        rcases pushPoolWords_spec hp1 with ⟨hext1, hsym1, hnod1, _, hoffLim, hget1⟩
        have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
        rcases pushNodeRec_spec hsb1 (fun har => by simp at har) h with
          ⟨hext2, hsb2, _, htidEq, htidLt, hrecOpt⟩
        have ha1Nat : (UInt32.ofNat cs.length).toNat = cs.length := Nat.mod_eq_of_lt hlenLt
        refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hPfx M env hmf => ?_⟩
        have hmf1 : MatchesFinal b1 p := matchesFinal_of_extends hext2 hmf
        have hbNode := Option.some.inj ((Array.getElem?_eq_getElem htidLt).symm.trans hrecOpt)
        have hpNode := hmf.2.2.1.2 tid.toNat htidLt; rw [hbNode] at hpNode
        have hns : p.nodeSort tid.toNat = p.sortOf sortId.toNat := by simp [Prob.nodeSort, hpNode]
        refine ⟨hns, ?_⟩
        have hpool : ∀ j < cs.length, p.pool[off.toNat + j]? = cs[j]? := by
          intro j hj
          have hjB1 : off.toNat + j < b1.pool.size := by dsimp only [cs] at hj; omega
          have h1 := hget1 j hj; rw [Array.getElem?_eq_getElem hjB1] at h1
          rw [hmf1.2.2.2.1.2 _ hjB1, h1]
        have hallLt : ∀ c ∈ cs, c.toNat < tid.toNat := by
          intro c hc; rw [htidEq, hnod1]; exact hallB c hc
        rcases extractBoundedPoolChildren?_of_getElem hpool hallLt with ⟨bcs, hbcs, hmapVal⟩
        rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]; unfold evalNodeStep
        dsimp only; rw [hns]
        rw [← ha1Nat] at hbcs; dsimp only [cs] at hbcs
        simp only [hpNode, bind, Option.bind, NodeOp.ofUInt16?_toUInt16, hbcs,
          hnotFa, hnotEx, Bool.false_eq_true, ↓reduceIte]
        have hvalsEq : (bcs.map fun ⟨c, _⟩ => p.evalNode (liftModel hPfx M) c env) =
            (cs.map fun c => p.evalNode (liftModel hPfx M) c.toNat env) := by
          have hcomp : (bcs.map fun x => p.evalNode (liftModel hPfx M) x.1 env) =
              (bcs.map Subtype.val).map (fun n => p.evalNode (liftModel hPfx M) n env) := by
            rw [List.map_map]; rfl
          rw [hcomp, hmapVal, List.map_map]; rfl
        rw [hmapVal, hvalsEq]; rfl

end

end LeanQbe.T.Examples.Cpc.Wire
