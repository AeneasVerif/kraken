/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import LeanQbe.T.Examples.Cpc.Wire.DtWire

/-!
# Pure `[P-Ref]` Computable Pass-1 DAG Validator (`Cpc.Wire.WfCore`)

100% pure computable (`0` theorems, `0` `meta import`, `0` C0/Kraken/Spec/Proof imports)
Pass-1 `CPC1` DAG well-formedness checker split from `Cpc.Wire.Wf` so both `Cpc.Ref/*` and
`Sundance.Ref/*` satisfy `[P-Ref]` purity.

Supports two explicit validation modes via `WfMode`:
- `WfMode.qfBasic`: Ruling 2 Phase 0–2 profile (`nDt == 0`, `.funSym`/`.varSym`).
- `WfMode.fullDtQuant`: Extended Sundance + CPC Phase 3 profile allowing `PROB.DT` with
  SMT-LIB 2.6 §4.2.3 `dtDeclsWfWithTablesB` (`S4-04`), `.dt`/`.ctorSym`/`.selSym`,
  `NodeOp.dtTester` (`.inline2 [ctorSymRef, scrut]`, `S4-09`), `NodeOp.dtUpdater`, and
  strict `sym.retSort == r.sortId` on `.varSym` (`S4-20`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

/-- Dispatch over the 5 literal `NodeOp` constructors without generating `_sparseCasesOn`. -/
abbrev NodeOp.casesLit {α : Sort _} (op : NodeOp) (iP iN bL sL rL d : α) : α :=
  NodeOp.casesOn op
    d d d d iP iN bL sL d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
    rL
    d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
    d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
    d d d

/-- Dispatch over the 4 control `StepOp` constructors without generating `_sparseCasesOn`. -/
abbrev StepOp.casesCtrl {α : Sort _} (opc : StepOp) (a l pu po d : α) : α :=
  StepOp.casesOn opc
    a l pu po
    d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
    d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
    d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d

/-! ## 1. Validation Mode & Canonical `STR_LIT` `u64` Limb Codec -/

/-- Pass-1 DAG validation profile (`qfBasic` = CPC Phase 0–2; `fullDtQuant` = Sundance/Phase 3). -/
inductive WfMode where
  | qfBasic
  | fullDtQuant
  deriving DecidableEq, BEq, Inhabited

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

/-! ## 2. Sort & Symbol Table Validation (`qfBasic` and `WfMode`-Parameterized) -/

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

/-- Mode-parameterized `SortRec` validation (`.fullDtQuant` additionally accepts `.dt`). -/
def resolveSortRecMode? (mode : WfMode) (acc : Array SmtSort) (r : SortRec) : Option SmtSort :=
  match mode with
  | .qfBasic => resolveSortRec? acc r
  | .fullDtQuant =>
    if r.self.toNat != acc.size then
      none
    else
      match r.kind with
      | .dt => if r.b == 0 then some (.dt r.a.toNat) else none
      | _   => resolveSortRec? acc r

/-- Validate a sequence of `SortRec`s starting from `acc` (`qfBasic`). -/
def resolveSortTable? (sorts : List SortRec) (acc : Array SmtSort := #[]) :
    Option (Array SmtSort) :=
  match sorts with
  | [] => some acc
  | r :: rs =>
    match resolveSortRec? acc r with
    | none => none
    | some s => resolveSortTable? rs (acc.push s)

/-- Mode-parameterized `SortRec` table validation. -/
def resolveSortTableMode? (mode : WfMode) (sorts : List SortRec) (acc : Array SmtSort := #[]) :
    Option (Array SmtSort) :=
  match mode with
  | .qfBasic => resolveSortTable? sorts acc
  | .fullDtQuant =>
    match sorts with
    | [] => some acc
    | r :: rs =>
      match resolveSortRecMode? .fullDtQuant acc r with
      | none => none
      | some s => resolveSortTableMode? .fullDtQuant rs (acc.push s)

/-- Total fallback sort resolver used to define `Prob.sig` and `Prob.nodeSort` totally on all
`Prob` values (agrees with `resolveSortTable?` whenever `resolveSortTable?` succeeds). -/
def resolveSortRecTotal (acc : Array SmtSort) (r : SortRec) : SmtSort :=
  (resolveSortRec? acc r).getD .bool

/-- Total sort-table resolver (`(resolveSortsTotal rs acc).size = acc.size + rs.length`). -/
def resolveSortsTotal : List SortRec → Array SmtSort → Array SmtSort
  | [], acc => acc
  | r :: rs, acc => resolveSortsTotal rs (acc.push (resolveSortRecTotal acc r))

/-- Total sort-table resolver parameterized by `WfMode` (accepting `.dt` under `.fullDtQuant`). -/
def resolveSortsTotalMode (mode : WfMode) : List SortRec → Array SmtSort → Array SmtSort
  | [], acc => acc
  | r :: rs, acc =>
    resolveSortsTotalMode mode rs (acc.push ((resolveSortRecMode? mode acc r).getD .bool))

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

/-- Validate one `SymRec` at global index `acc.size` (`qfBasic`). -/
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

/-- Mode-parameterized `SymRec` validation (`.fullDtQuant` accepts `.ctorSym` & `.selSym`). -/
def resolveSymRecMode? (mode : WfMode) (localPool : Array UInt32) (sorts : Array SmtSort)
    (acc : Array (SymKind × FunSig)) (r : SymRec) : Option (SymKind × FunSig) :=
  match mode with
  | .qfBasic => resolveSymRec? localPool sorts acc r
  | .fullDtQuant =>
    if r.self.toNat != acc.size || !SymRec.arityValid r.arity then
      none
    else if r.kind == .varSym && r.arity != 0 then
      none
    else if hret : r.retSort.toNat < sorts.size then
      if r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size then
        match resolvePoolSorts? localPool sorts r.argPoolOff.toNat r.arity.toNat with
        | some argSorts => some (r.kind, { args := argSorts, ret := sorts[r.retSort.toNat] })
        | none => none
      else none
    else none

/-- Validate a sequence of `SymRec`s starting from `acc` (`qfBasic`). -/
def resolveSymTable? (localPool : Array UInt32) (sorts : Array SmtSort)
    (syms : List SymRec) (acc : Array (SymKind × FunSig) := #[]) :
    Option (Array (SymKind × FunSig)) :=
  match syms with
  | [] => some acc
  | r :: rs =>
    match resolveSymRec? localPool sorts acc r with
    | none => none
    | some entry => resolveSymTable? localPool sorts rs (acc.push entry)

/-- Mode-parameterized `SymRec` table validation. -/
def resolveSymTableMode? (mode : WfMode) (localPool : Array UInt32) (sorts : Array SmtSort)
    (syms : List SymRec) (acc : Array (SymKind × FunSig) := #[]) :
    Option (Array (SymKind × FunSig)) :=
  match mode with
  | .qfBasic => resolveSymTable? localPool sorts syms acc
  | .fullDtQuant =>
    match syms with
    | [] => some acc
    | r :: rs =>
      match resolveSymRecMode? .fullDtQuant localPool sorts acc r with
      | none => none
      | some entry => resolveSymTableMode? .fullDtQuant localPool sorts rs (acc.push entry)

/-! ## 3. Node Typing & Table Validation (`ValidNodeInfo`, `checkOpTypingB`, `validateNodeRec?`) -/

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
  let boolConst := children.isEmpty && declSort == .bool
  let boolNary  := children.length ≥ 2 && allEqSort .bool childSorts && declSort == .bool
  let eqLike    := match childSorts with
    | s0 :: s1 :: rs => allEqSort s0 (s1 :: rs) && declSort == .bool | _ => false
  let intUnary  := childSorts == [.int] && declSort == .int
  let intNary   := children.length ≥ 2 && allEqSort .int childSorts && declSort == .int
  let intBin    := childSorts == [.int, .int] && declSort == .int
  let intCmp    := childSorts == [.int, .int] && declSort == .bool
  let realUnary := childSorts == [.real] && declSort == .real
  let realNary  := children.length ≥ 2 && allEqSort .real childSorts && declSort == .real
  let realBin   := childSorts == [.real, .real] && declSort == .real
  let realCmp   := childSorts == [.real, .real] && declSort == .bool
  let bvUnary   := match childSorts with | [.bv w] => declSort == .bv w | _ => false
  let bvToInt   := match childSorts with | [.bv _] => declSort == .int | _ => false
  let bvNary    := match childSorts with
    | .bv w :: s1 :: rest => allEqSort (.bv w) (s1 :: rest) && declSort == .bv w | _ => false
  let bvBin     := match childSorts with
    | [.bv w1, .bv w2] => w1 == w2 && declSort == .bv w1 | _ => false
  let bvExtend  := match children, childSorts with
    | [cK, _], [.int, .bv w] =>
      match natAt? cK with
      | some k => w + k < maxBvWidth && declSort == .bv (w + k) | none => false
    | _, _ => false
  let bvRotate  := match children, childSorts with
    | [cK, _], [.int, .bv w] => (natAt? cK).isSome && declSort == .bv w | _, _ => false
  let bvCmp     := match childSorts with
    | [.bv w1, .bv w2] => w1 == w2 && declSort == .bool | _ => false
  let binder    := if children.length < 2 then false
    else match splitInitLast? children with
      | some (varNodes, bodyNode) =>
        !varNodes.isEmpty && allVarSymNodesB acc varNodes &&
        (if h : bodyNode < acc.size then acc[bodyNode].sort == .bool else false) &&
        declSort == .bool
      | none => false
  NodeOp.casesOn op
    false false boolConst boolConst false false false false
    (childSorts == [.bool] && declSort == .bool)
    boolNary boolNary boolNary
    (childSorts == [.bool, .bool] && declSort == .bool)
    eqLike eqLike
    (match childSorts with | [.bool, s1, s2] => s1 == s2 && declSort == s1 | _ => false)
    intUnary intUnary intNary intBin intNary intBin intBin intBin intBin
    intCmp intCmp intCmp intCmp intUnary intUnary
    (childSorts == [.int] && declSort == .bool)
    (childSorts == [.int] && declSort == .real)
    (childSorts == [.real] && declSort == .int)
    (childSorts == [.real] && declSort == .bool)
    realUnary realUnary realNary realBin realNary realBin realBin
    realCmp realCmp realCmp realCmp false
    bvUnary bvUnary
    (match childSorts with | [.bv _] => declSort == .bool | _ => false)
    bvNary bvNary bvNary bvBin bvBin bvBin bvNary bvBin bvNary
    bvBin bvBin bvBin bvBin bvBin bvBin bvBin bvBin
    (match childSorts with | [.bv w1, .bv w2] => w1 == w2 && declSort == .bv 1 | _ => false)
    (if children.length < 2 then false
     else
       match sumBvWidths? childSorts with
       | some tw => 1 ≤ tw && tw < maxBvWidth && declSort == .bv tw
       | none => false)
    (match children, childSorts with
       | [cHi, cLo, _], [.int, .int, .bv w] =>
         match natAt? cHi, natAt? cLo with
         | some hi, some lo => lo ≤ hi && hi < w && declSort == .bv (hi - lo + 1)
         | _, _ => false
       | _, _ => false)
    bvExtend bvExtend
    (match children, childSorts with
       | [cK, _], [.int, .bv w] =>
         match natAt? cK with
         | some k => 1 ≤ k && w * k < maxBvWidth && declSort == .bv (w * k)
         | none => false
       | _, _ => false)
    bvRotate bvRotate
    bvCmp bvCmp bvCmp bvCmp bvCmp bvCmp bvCmp bvCmp
    bvCmp bvCmp bvCmp bvCmp bvCmp bvCmp bvCmp
    (match children, childSorts with
       | [cW, _], [.int, .int] =>
         match natAt? cW with
         | some w => 1 ≤ w && w < maxBvWidth && declSort == .bv w
         | none => false
       | _, _ => false)
    bvToInt bvToInt bvToInt
    (match childSorts with | [.array idx elem, sI] => sI == idx && declSort == elem | _ => false)
    (match childSorts with
       | [.array idx elem, sI, sE] => sI == idx && sE == elem && declSort == .array idx elem
       | _ => false)
    (match childSorts, declSort with | [sE], .array _ elem => sE == elem | _, _ => false)
    (match childSorts with | [s] => declSort == s | _ => false)
    intUnary intUnary realUnary
    (match childSorts with
       | [.array i1 e1, .array i2 e2] => i1 == i2 && e1 == e2 && declSort == i1
       | _ => false)
    false
    binder binder false false false
    (children.isEmpty && declSort.isSeq)
    (match childSorts with | [elem] => declSort == .seq elem | _ => false)
    (match childSorts with
       | .seq elem :: s1 :: rest => allEqSort (.seq elem) (s1 :: rest) && declSort == .seq elem
       | _ => false)
    (match childSorts with | [.seq _] => declSort == .int | _ => false)
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false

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
def isBinderNodeOp (op : NodeOp) : Bool :=
  NodeOp.casesOn op
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false true true true
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false

/-- True iff `op` is a literal or symbol tag that must NOT appear under `ar ∈ {0..3}`. -/
def isNonOpNodeTag (op : NodeOp) : Bool :=
  NodeOp.casesOn op
    true true false false true true true true false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false true
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false false false false false false false
    false false false false false false false false false

/-- Validate one `NodeRec` at global `selfId = acc.size`, enforcing `child < self`, slice bounds,
canonical literals, and `O(arity)` sort checking (`qfBasic`). -/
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
        let d : Unit → Option ValidNodeInfo := fun _ => none
        (NodeOp.casesOn (motive := fun _ => Unit → Option ValidNodeInfo) op
          d d d d
          (fun _ => if declSort == .int && nonZeroTopLimbB limbs then
            some { sort := .int, natLit? := some (limbsToNat limbs) } else none)
          (fun _ => if declSort == .int && !limbs.isEmpty && nonZeroTopLimbB limbs then
            some { sort := .int } else none)
          (fun _ => match declSort with
           | .bv w => if bvLitCanonicalB w limbs then some { sort := .bv w } else none
           | _ => none)
          (fun _ => if declSort == .seq .char && (limbsToSmtString? limbs).isSome then
            some { sort := .seq .char } else none)
          d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
          (fun _ => if declSort == .real && (limbsToRat? limbs).isSome then
            some { sort := .real } else none)
          d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
          d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
          d d d d d d d d d) ()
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

/-- Mode-parameterized `NodeRec` validator:
- Under `.qfBasic`, equals `validateNodeRec?`.
- Under `.fullDtQuant`, additionally:
  1. Enforces `symRec.retSort == r.sortId` on `.varSym` `symRef` nodes (`S4-20`),
  2. Accepts `.ctorSym`/`.selSym` in `symRef` and `symApp`,
  3. Validates `NodeOp.dtTester` (`.inline2 [ctorSymId, scrut]` with `ctorSym : .ctorSym`
     returning `.dt dtId` and `scrut : .dt dtId`, `S4-09`) and `NodeOp.dtUpdater`
     (`.pooled [selSymId, scrut, newVal]` with `selSym : .selSym` mapping `.dt dtId → sVal`). -/
def validateNodeRecMode? (mode : WfMode) (localPool : Array UInt32) (localLits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) (acc : Array ValidNodeInfo) (r : NodeRec) : Option ValidNodeInfo :=
  match mode with
  | .qfBasic => validateNodeRec? localPool localLits sorts syms acc r
  | .fullDtQuant => do
    if hSort : r.sortId.toNat < sorts.size then
      let declSort := sorts[r.sortId.toNat]
      let op ← NodeOp.ofUInt16? r.op
      let selfId := acc.size
      match r.ar with
      | .symRef =>
        if op != .symRef || r.a1 != 0 then none
        else if hSym : r.a0.toNat < syms.size then
          let (skind, fsig) := syms[r.a0.toNat]
          let varSortIdOk :=
            if skind == .varSym then
              match symRecs[r.a0.toNat]? with
              | some sr => sr.retSort == r.sortId
              | none => false
            else true
          if varSortIdOk && fsig.args.isEmpty && fsig.ret == declSort then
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
            let kindOk := skind == .funSym || skind == .ctorSym || skind == .selSym
            if !kindOk || fsig.args.length != argCnt || fsig.ret != declSort then
              none
            else do
              let argIds ← extractPoolChildren? localPool selfId (r.a0.toNat + 1) argCnt
              if symAppArgsMatchB acc argIds fsig.args then
                some { sort := declSort }
              else none
          else none
        else none
      | .inline2 =>
        if op == .dtTester then
          -- Canonical `.inline2 [ctorSymId, scrut]` (`S4-09`, matching `Sundance/Src/Parser.lean`).
          if hScrut : r.a1.toNat < selfId then
            match syms[r.a0.toNat]?, acc[r.a1.toNat].sort with
            | some (.ctorSym, ctorSig), .dt dtId =>
              if ctorSig.ret == .dt dtId && declSort == .bool then
                some { sort := .bool }
              else none
            | _, _ => none
          else none
        else
          validateNodeRec? localPool localLits sorts syms acc r
      | .pooled =>
        if op == .dtUpdater then
          if r.a1.toNat != 3 || r.a0.toNat + 3 > localPool.size then none
          else if h0 : r.a0.toNat + 2 < localPool.size then
            let selSymId := localPool[r.a0.toNat].toNat
            let scrutId := localPool[r.a0.toNat + 1].toNat
            let valId := localPool[r.a0.toNat + 2].toNat
            if hS : scrutId < selfId then
              if hV : valId < selfId then
                match syms[selSymId]?, acc[scrutId].sort with
                | some (.selSym, selSig), .dt dtId =>
                  if selSig.args == [.dt dtId] && selSig.ret == acc[valId].sort &&
                      declSort == .dt dtId then
                    some { sort := declSort }
                  else none
                | _, _ => none
              else none
            else none
          else none
        else
          validateNodeRec? localPool localLits sorts syms acc r
      | _ => validateNodeRec? localPool localLits sorts syms acc r
    else
      none

/-- Validate a sequence of `NodeRec`s starting from `acc` (`qfBasic`). -/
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

/-- Mode-parameterized `NodeRec` table validation. -/
def validateNodeTableMode? (mode : WfMode) (localPool : Array UInt32) (localLits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) (nodes : List NodeRec) (acc : Array ValidNodeInfo := #[]) :
    Option (Array ValidNodeInfo) :=
  match mode with
  | .qfBasic => validateNodeTable? localPool localLits sorts syms nodes acc
  | .fullDtQuant =>
    match nodes with
    | [] => some acc
    | r :: rs =>
      match validateNodeRecMode? .fullDtQuant localPool localLits sorts syms symRecs acc r with
      | none => none
      | some info =>
        validateNodeTableMode? .fullDtQuant localPool localLits sorts syms symRecs rs
          (acc.push info)

/-- Check that every `TermId` in `ids` lies in `[0 ..< nodeInfos.size)` and has `Bool` sort. -/
def allBoolNodeIdsB (nodeInfos : Array ValidNodeInfo) (ids : List TermId) : Bool :=
  ids.all fun tid =>
    if h : tid.toNat < nodeInfos.size then
      nodeInfos[tid.toNat].sort == .bool
    else
      false

/-- Validate `PROB` against all Ruling 2 `DagWf` invariants (`qfBasic`), returning the resolved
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

/-- Mode-parameterized `PROB` table validator (`qfBasic` vs `fullDtQuant` with `PROB.DT`
SMT-LIB 2.6 §4.2.3 well-foundedness `dtDeclsWfWithTablesB`). -/
def validateProbTablesMode? (mode : WfMode) (p : Prob) :
    Option (Array SmtSort × Array (SymKind × FunSig) × Array ValidNodeInfo) :=
  match mode with
  | .qfBasic => validateProbTables? p
  | .fullDtQuant => do
    if !p.wellFramedB then
      none
    else do
      let sorts ← resolveSortTableMode? .fullDtQuant p.sorts.toList #[]
      let syms  ← resolveSymTableMode? .fullDtQuant p.pool sorts p.syms.toList #[]
      if !dtDeclsWfWithTablesB sorts syms p.dt then
        none
      else do
        let nodes ← validateNodeTableMode? .fullDtQuant p.pool p.lits sorts syms p.syms
          p.nodes.toList #[]
        if allBoolNodeIdsB nodes p.asserts.toList && allBoolNodeIdsB nodes p.lemmas.toList then
          some (sorts, syms, nodes)
        else
          none

/-- Computable Boolean decision procedure for Ruling 2 `Prob.Wf` (`qfBasic`). -/
def Prob.checkWf (p : Prob) : Bool :=
  (validateProbTables? p).isSome

/-- Mode-parameterized computable `Prob` well-formedness check. -/
def Prob.checkWfMode (mode : WfMode) (p : Prob) : Bool :=
  (validateProbTablesMode? mode p).isSome

/-- Ruling 2 `DagWf` restricted to `PROB`: headers, framing, topological sorts/nodes, `typeOf`,
canonical literals, `PROB` closure, and Bool-sorted `asserts`/`lemmas`. -/
def Prob.Wf (p : Prob) : Prop :=
  p.checkWf = true

instance Prob.instDecidableWf (p : Prob) : Decidable p.Wf :=
  inferInstanceAs (Decidable (p.checkWf = true))

/-! ## 4. Full `(Prob, Cert)` Pass-1 & Control-Scope `DagWf` Validator -/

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
            let d : Unit → Bool := fun _ =>
              validateCertStepsLoop p c allNodes (stepIdx + 1) (facts.push (some concl)) scopes rest
            (StepOp.casesOn (motive := fun _ => Unit → Bool) opc
              (fun _ =>
                if !scopes.isEmpty || s.prems.size != 0 || s.args.size != 1 then false
                else
                  let slot := s.args[0]!.toNat
                  if hSlot : slot < p.asserts.size then p.asserts[slot] == concl && d ()
                  else false)
              (fun _ =>
                if s.prems.size != 0 || s.args.size != 1 then false
                else
                  let slot := s.args[0]!.toNat
                  if hSlot : slot < p.lemmas.size then p.lemmas[slot] == concl && d ()
                  else false)
              (fun _ =>
                if s.prems.size != 0 || s.args.size != 0 then false
                else
                  let scopes' := (stepIdx, concl) :: scopes
                  scopes'.length ≤ c.header.maxDepth.toNat &&
                  validateCertStepsLoop p c allNodes (stepIdx + 1)
                    (facts.push (some concl)) scopes' rest)
              (fun _ =>
                match scopes with
                | [] => false
                | (pushIdx, asmTid) :: scopesTail =>
                  if s.prems.size != 1 || s.args.size != 0 then false
                  else
                    match facts[s.prems[0]!.toNat]? with
                    | some (some bodyTid) =>
                      isImpliesNodeB p c concl asmTid bodyTid &&
                      validateCertStepsLoop p c allNodes (stepIdx + 1)
                        ((clearPoppedFacts facts pushIdx).push (some concl)) scopesTail rest
                    | _ => false)
              d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
              d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
              d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d d
              d d d d d d d d d d d d) ()
      else false

/-- Computable Boolean decision procedure for full `(Prob, Cert)` Ruling 2 `DagWf` (`qfBasic`). -/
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

/-- Mode-parameterized `(Prob, Cert)` DAG validator (`qfBasic` vs `fullDtQuant`). -/
def checkDagWfMode (mode : WfMode) (p : Prob) (c : Cert) : Bool :=
  match mode with
  | .qfBasic => checkDagWf p c
  | .fullDtQuant =>
    if !c.wellFramedB then
      false
    else
      match validateProbTablesMode? .fullDtQuant p with
      | none => false
      | some (pSorts, pSyms, pNodes) =>
        match resolveSortTableMode? .fullDtQuant c.sortsX.toList pSorts with
        | none => false
        | some allSorts =>
          match resolveSymTableMode? .fullDtQuant c.poolX allSorts c.symsX.toList pSyms with
          | none => false
          | some allSyms =>
            let allSymRecs := p.syms ++ c.symsX
            match validateNodeTableMode? .fullDtQuant c.poolX c.litsX allSorts allSyms
                allSymRecs c.nodesX.toList pNodes with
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

end

end LeanQbe.T.Examples.Cpc.Wire
