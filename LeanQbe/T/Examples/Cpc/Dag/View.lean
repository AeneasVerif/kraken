/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
import Init.Omega

/-!
# Unified Read-Only `PROB ‖ CERT` DAG View (`Cpc.Dag.View`)

Zero-copy unified view over a paired `(prob : Wire.Prob, cert : Wire.Cert)` `CPC1` DAG
per Ruling 2 of `final_cpc_phased_plan_fable.md`:

1. Split id spaces across `PROB` and `CERT`:
   - `SortId s`: `prob.sorts[s]` if `s < n_sorts`, else `cert.sortsX[s - n_sorts]`.
   - `SymId s`: `prob.syms[s]` if `s < n_syms`, else `cert.symsX[s - n_syms]`.
   - `TermId t`: `prob.nodes[t]` if `t < n_nodes`, else `cert.nodesX[t - n_nodes]`.
   - Buffer-local pools and literal limb tables (`poolForSym`, `poolForNode`, `litsForNode`),
     preserving `PROB` closure by construction.
2. Combined sort table (`DagView.resolvedSorts`), combined signature (`DagView.sig`), and
   definitionally carrier-preserving model lifting (`DagView.liftModel`) / restriction
   (`DagView.restrictModel`) between `Model d.prob.sig` and `Model d.sig`.
3. Uniform static node accessors (`nodeOp?`, `nodeChildren?`, `nodeLitLimbs?`, `natLitAt?`,
   `intLitAt?`, `varBinderAt?`, `resolveBinderVars?`) shared by typing, evaluation, rules,
   the RARE VM adapter, and the reference checker.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Dag

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. Canonical Empty `Cert` & Unified `DagView` Structure -/

/-- Canonical well-framed empty `CPCP` certificate (zero extensions, zero steps, zero aux). -/
def emptyCert : Cert :=
  { header := { magic := certMagic, version := formatVersion,
                nSortsX := 0, nSymsX := 0, nNodesX := 0,
                nPoolX := 0, nLitX := 0, nSteps := 0, stepWords := 0,
                maxDepth := 0, scratchBytes := 0, auxBytes := 0 }
    sortsX := #[]
    symsX  := #[]
    nodesX := #[]
    poolX  := #[]
    litsX  := #[]
    steps  := #[]
    aux    := [] }

/-- Unified read-only view over the combined `PROB ‖ CERT` `CPC1` term DAG. -/
structure DagView where
  prob : Prob
  cert : Cert
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wrap a standalone `Prob` as a `DagView` paired with `emptyCert`. -/
def DagView.ofProb (p : Prob) : DagView :=
  { prob := p, cert := emptyCert }

/-! ## 2. Combined Table Sizes, Region Predicates, and Zero-Copy Lookups -/

/-- Number of sorts in `PROB.SORT`. -/
def DagView.nProbSorts (d : DagView) : Nat := d.prob.sorts.size

/-- Total number of sorts across `PROB.SORT ‖ CERT.SORTX`. -/
def DagView.nSorts (d : DagView) : Nat := d.prob.sorts.size + d.cert.sortsX.size

/-- Number of symbols in `PROB.SYM`. -/
def DagView.nProbSyms (d : DagView) : Nat := d.prob.syms.size

/-- Total number of symbols across `PROB.SYM ‖ CERT.SYMX`. -/
def DagView.nSyms (d : DagView) : Nat := d.prob.syms.size + d.cert.symsX.size

/-- Number of DAG nodes in `PROB.NODE`. -/
def DagView.nProbNodes (d : DagView) : Nat := d.prob.nodes.size

/-- Total number of DAG nodes across `PROB.NODE ‖ CERT.NODEX`. -/
def DagView.nNodes (d : DagView) : Nat := d.prob.nodes.size + d.cert.nodesX.size

/-- Number of proof steps in `CERT.STEP`. -/
def DagView.nSteps (d : DagView) : Nat := d.cert.steps.size

/-- True iff `sid` belongs to `PROB.SORT`. -/
def DagView.isProbSort (d : DagView) (sid : Nat) : Bool := sid < d.prob.sorts.size

/-- True iff `symId` belongs to `PROB.SYM`. -/
def DagView.isProbSym (d : DagView) (symId : Nat) : Bool := symId < d.prob.syms.size

/-- True iff `nid` belongs to `PROB.NODE`. -/
def DagView.isProbNode (d : DagView) (nid : Nat) : Bool := nid < d.prob.nodes.size

/-- Look up `SortRec` at global index `sid` across `PROB.SORT ‖ CERT.SORTX`. -/
def DagView.sortRec? (d : DagView) (sid : Nat) : Option SortRec :=
  if h1 : sid < d.prob.sorts.size then
    some d.prob.sorts[sid]
  else if h2 : sid - d.prob.sorts.size < d.cert.sortsX.size then
    some d.cert.sortsX[sid - d.prob.sorts.size]
  else
    none

/-- Look up `SymRec` at global index `symId` across `PROB.SYM ‖ CERT.SYMX`. -/
def DagView.symRec? (d : DagView) (symId : Nat) : Option SymRec :=
  if h1 : symId < d.prob.syms.size then
    some d.prob.syms[symId]
  else if h2 : symId - d.prob.syms.size < d.cert.symsX.size then
    some d.cert.symsX[symId - d.prob.syms.size]
  else
    none

/-- Look up `NodeRec` at global index `nid` across `PROB.NODE ‖ CERT.NODEX`. -/
def DagView.nodeRec? (d : DagView) (nid : Nat) : Option NodeRec :=
  if h1 : nid < d.prob.nodes.size then
    some d.prob.nodes[nid]
  else if h2 : nid - d.prob.nodes.size < d.cert.nodesX.size then
    some d.cert.nodesX[nid - d.prob.nodes.size]
  else
    none

/-- Look up `StepRec` at index `stepIdx` in `CERT.STEP`. -/
def DagView.stepRec? (d : DagView) (stepIdx : Nat) : Option StepRec :=
  d.cert.steps[stepIdx]?

/-- Buffer-local `u32` pool owning symbol `symId` (`PROB.POOL` vs `CERT.POOLX`). -/
def DagView.poolForSym (d : DagView) (symId : Nat) : Array UInt32 :=
  if symId < d.prob.syms.size then d.prob.pool else d.cert.poolX

/-- Buffer-local `u32` pool owning node `nid` (`PROB.POOL` vs `CERT.POOLX`). -/
def DagView.poolForNode (d : DagView) (nid : Nat) : Array UInt32 :=
  if nid < d.prob.nodes.size then d.prob.pool else d.cert.poolX

/-- Buffer-local `u64` literal limb table owning node `nid` (`PROB.LIT` vs `CERT.LITX`). -/
def DagView.litsForNode (d : DagView) (nid : Nat) : Array UInt64 :=
  if nid < d.prob.nodes.size then d.prob.lits else d.cert.litsX

/-! ## 3. Combined Resolved Sort Table & Combined Signature `DagView.sig` -/

/-- Total resolved `SmtSort` array across `PROB.SORT ‖ CERT.SORTX`
(extends `d.prob.resolvedSorts` monotonically; equals `allSorts` whenever `DagWf`). -/
def DagView.resolvedSorts (d : DagView) : Array SmtSort :=
  resolveSortsTotal d.cert.sortsX.toList d.prob.resolvedSorts

/-- Resolved `SmtSort` at global `SortId` `sid` (defaults to `.bool` out of bounds). -/
def DagView.sortOf (d : DagView) (sid : Nat) : SmtSort :=
  (d.resolvedSorts[sid]?).getD .bool

/-- Declared `SmtSort` of global DAG node `nid` (defaults to `.bool` out of bounds). -/
def DagView.nodeSort (d : DagView) (nid : Nat) : SmtSort :=
  match d.nodeRec? nid with
  | some r => d.sortOf r.sortId.toNat
  | none => .bool

/-- Bit-width of node `nid` (`w` if `d.nodeSort nid = .bv w`, else `0`). -/
def DagView.nodeBitWidth (d : DagView) (nid : Nat) : Nat :=
  match d.nodeSort nid with
  | .bv w => w
  | _ => 0

/-- Total `FunSig` resolver for a `CERT.SYMX` record `r` using `d.resolvedSorts` and
`CERT.POOLX`. -/
def DagView.certSymFunSig (d : DagView) (r : SymRec) : FunSig :=
  let sorts := d.resolvedSorts
  let getS (sid : Nat) : SmtSort := (sorts[sid]?).getD .bool
  let args := (List.range r.arity.toNat).map fun j =>
    getS ((d.cert.poolX[r.argPoolOff.toNat + j]?).getD 0).toNat
  { args, ret := getS r.retSort.toNat }

/-- Total `FunSig` lookup for global symbol index `symId` across `PROB.SYM ‖ CERT.SYMX`. -/
def DagView.symFunSig (d : DagView) (symId : Nat) : FunSig :=
  if h1 : symId < d.prob.syms.size then
    d.prob.symFunSig d.prob.syms[symId]
  else if h2 : symId - d.prob.syms.size < d.cert.symsX.size then
    d.certSymFunSig d.cert.symsX[symId - d.prob.syms.size]
  else
    { args := [], ret := .bool }

/-- Combined SMT-LIB 2.6 first-order signature `d.sig : SmtLib2.Sig` over `PROB ‖ CERT`.
By construction, `d.sig.funs` extends `d.prob.sig.funs` as a literal list prefix. -/
def DagView.sig (d : DagView) : Sig :=
  { usorts := maxUsortBound d.resolvedSorts.toList
    dts    := 0
    funs   := d.prob.syms.toList.map d.prob.symFunSig ++
              d.cert.symsX.toList.map d.certSymFunSig }

end

public section

/-- `d.sig.funs` always has `d.prob.sig.funs` as an exact prefix (unconditionally). -/
theorem DagView.sig_funs_take (d : DagView) :
    d.sig.funs.take d.prob.sig.funs.length = d.prob.sig.funs := by
  simp [DagView.sig, Prob.sig]

end

@[expose] public section

/-! ## 4. Model Lifting/Restriction & Uniform Static Node Accessors -/

/-- Lift a `PROB` model `M : Model d.prob.sig` to the combined DAG signature `d.sig`
(preserving `R`, `realField`, `U`, `D`, `divZ`, `modZ`, `divR` definitionally). -/
noncomputable abbrev DagView.liftModel (d : DagView) (M : Model d.prob.sig) : Model d.sig :=
  Wire.liftModel d.sig_funs_take M

/-- Restrict a combined DAG model `M : Model d.sig` back to `d.prob.sig`
(preserving `R`, `realField`, `U`, `D`, `divZ`, `modZ`, `divR` definitionally). -/
abbrev DagView.restrictModel (d : DagView) (M : Model d.sig) : Model d.prob.sig :=
  Wire.restrictModel d.sig_funs_take M

/-- Decoded `NodeOp` of global DAG node `nid`, if in bounds and valid. -/
def DagView.nodeOp? (d : DagView) (nid : Nat) : Option NodeOp := do
  let r ← d.nodeRec? nid
  NodeOp.ofUInt16? r.op

/-- Raw `u16` operator code of global DAG node `nid` (`0` if out of bounds). -/
def DagView.nodeOpCode (d : DagView) (nid : Nat) : UInt16 :=
  match d.nodeRec? nid with
  | some r => r.op
  | none => 0

/-- Extract the ordered list of immediate child node indices (`< nid`) of node `nid`
across all arity codes (`symRef`/`literal` have `[]`; `symApp` drops the leading `SymId`). -/
def DagView.nodeChildren? (d : DagView) (nid : Nat) : Option (List Nat) := do
  let r ← d.nodeRec? nid
  let localPool := d.poolForNode nid
  match r.ar with
  | .inline0 => if r.a0 == 0 && r.a1 == 0 then some [] else none
  | .inline1 => if r.a0.toNat < nid && r.a1 == 0 then some [r.a0.toNat] else none
  | .inline2 => if r.a0.toNat < nid && r.a1.toNat < nid then some [r.a0.toNat, r.a1.toNat] else none
  | .pooled  => extractPoolChildren? localPool nid r.a0.toNat r.a1.toNat
  | .literal => some []
  | .symRef  => if r.a1 == 0 then some [] else none
  | .symApp  =>
    if r.a1.toNat < 2 then none
    else extractPoolChildren? localPool nid (r.a0.toNat + 1) (r.a1.toNat - 1)

/-- Extract the `u64` literal limb slice of a `.literal` node `nid`. -/
def DagView.nodeLitLimbs? (d : DagView) (nid : Nat) : Option (List UInt64) := do
  let r ← d.nodeRec? nid
  if r.ar != .literal then none
  else
    let localLits := d.litsForNode nid
    if r.a0.toNat + r.a1.toNat > localLits.size then none
    else extractLitLimbs? localLits r.a0.toNat r.a1.toNat

/-- Extract the static non-negative `Nat` value of an `intPos` literal node `nid` in
`PROB ‖ CERT`. -/
def DagView.natLitAt? (d : DagView) (nid : Nat) : Option Nat := do
  let r ← d.nodeRec? nid
  let localLits := d.litsForNode nid
  if r.ar != .literal || r.op != NodeOp.intPos.toUInt16 then none
  else if d.sortOf r.sortId.toNat != .int || r.a0.toNat + r.a1.toNat > localLits.size then none
  else do
    let limbs ← extractLitLimbs? localLits r.a0.toNat r.a1.toNat
    if nonZeroTopLimbB limbs then some (limbsToNat limbs) else none

/-- Extract the mathematical integer value of an `intPos` or `intNeg` literal node `nid`. -/
def DagView.intLitAt? (d : DagView) (nid : Nat) : Option Int := do
  let r ← d.nodeRec? nid
  let localLits := d.litsForNode nid
  if r.ar != .literal then none
  else if d.sortOf r.sortId.toNat != .int || r.a0.toNat + r.a1.toNat > localLits.size then none
  else do
    let limbs ← extractLitLimbs? localLits r.a0.toNat r.a1.toNat
    if r.op == NodeOp.intPos.toUInt16 then
      if nonZeroTopLimbB limbs then some (limbsToNat limbs : Int) else none
    else if r.op == NodeOp.intNeg.toUInt16 then
      if !limbs.isEmpty && nonZeroTopLimbB limbs then some (-(limbsToNat limbs : Int)) else none
    else
      none

/-- Extract `(varSymId, sort)` from a `.varSym` `symRef` node `nid` in `PROB ‖ CERT`
(matches `Wire.Prob.varBinderAt?` identically on `PROB` nodes). -/
def DagView.varBinderAt? (d : DagView) (nid : Nat) : Option (Nat × SmtSort) := do
  let r ← d.nodeRec? nid
  if r.ar != .symRef || r.op != NodeOp.symRef.toUInt16 || r.a1 != 0 then none
  else
    let sym ← d.symRec? r.a0.toNat
    if sym.kind == .varSym && sym.arity == 0 && sym.retSort == r.sortId then
      some (r.a0.toNat, d.sortOf r.sortId.toNat)
    else none

/-- Raw wire `SortId` of global DAG node `nid` (`0` if out of bounds). -/
def DagView.nodeSortId (d : DagView) (nid : Nat) : Nat :=
  match d.nodeRec? nid with
  | some r => r.sortId.toNat
  | none => 0

/-- True iff `tid` is a canonical `boolFalse` node in `d`. -/
protected def DagView.isFalseNodeB (d : DagView) (tid : TermId) : Bool :=
  match d.nodeRec? tid.toNat with
  | some r => r.op == NodeOp.boolFalse.toUInt16 && r.ar == .inline0 && r.a0 == 0 && r.a1 == 0
  | none => false

/-- True iff `tid` is a canonical `(implies lhs rhs)` node in `d`. -/
protected def DagView.isImpliesNodeB (d : DagView) (tid lhs rhs : TermId) : Bool :=
  match d.nodeRec? tid.toNat with
  | some r => r.op == NodeOp.implies.toUInt16 && r.ar == .inline2 && r.a0 == lhs && r.a1 == rhs
  | none => false

/-- Resolve a list of binder variable node indices into `(varSymId, sort)` pairs. -/
def DagView.resolveBinderVars? (d : DagView) : List Nat → Option (List (Nat × SmtSort))
  | [] => some []
  | c :: cs => do
    let v ← d.varBinderAt? c
    let vs ← d.resolveBinderVars? cs
    some (v :: vs)

end

/-! ## 5. Structural Lookup, Prefix, Closure, and Model Lemmas (`<= std3`) -/

public section

theorem emptyCert_wellFramed : emptyCert.WellFramed := rfl

theorem DagView.ofProb_prob (p : Prob) : (DagView.ofProb p).prob = p := rfl

theorem DagView.ofProb_cert (p : Prob) : (DagView.ofProb p).cert = emptyCert := rfl

theorem DagView.ofProb_nSorts (p : Prob) : (DagView.ofProb p).nSorts = p.sorts.size := by
  simp [ofProb, nSorts, emptyCert]

theorem DagView.ofProb_nSyms (p : Prob) : (DagView.ofProb p).nSyms = p.syms.size := by
  simp [ofProb, nSyms, emptyCert]

theorem DagView.ofProb_nNodes (p : Prob) : (DagView.ofProb p).nNodes = p.nodes.size := by
  simp [ofProb, nNodes, emptyCert]

theorem DagView.sortRec?_prob (d : DagView) {sid : Nat} (h : sid < d.prob.sorts.size) :
    d.sortRec? sid = some d.prob.sorts[sid] := by
  simp [sortRec?, h]

theorem DagView.sortRec?_cert (d : DagView) {sid : Nat}
    (hge : d.prob.sorts.size ≤ sid) (hlt : sid < d.nSorts) :
    d.sortRec? sid =
      some (d.cert.sortsX[sid - d.prob.sorts.size]'(by unfold nSorts at hlt; omega)) := by
  have hnot : ¬ sid < d.prob.sorts.size := Nat.not_lt.mpr hge
  have h2 : sid - d.prob.sorts.size < d.cert.sortsX.size := by unfold nSorts at hlt; omega
  simp [sortRec?, hnot, h2]

theorem DagView.sortRec?_none_of_ge (d : DagView) {sid : Nat} (hge : d.nSorts ≤ sid) :
    d.sortRec? sid = none := by
  unfold nSorts at hge
  have h1 : ¬ sid < d.prob.sorts.size := by omega
  have h2 : ¬ sid - d.prob.sorts.size < d.cert.sortsX.size := by omega
  simp [sortRec?, h1, h2]

theorem DagView.symRec?_prob (d : DagView) {symId : Nat} (h : symId < d.prob.syms.size) :
    d.symRec? symId = some d.prob.syms[symId] := by
  simp [symRec?, h]

theorem DagView.symRec?_cert (d : DagView) {symId : Nat}
    (hge : d.prob.syms.size ≤ symId) (hlt : symId < d.nSyms) :
    d.symRec? symId =
      some (d.cert.symsX[symId - d.prob.syms.size]'(by unfold nSyms at hlt; omega)) := by
  have hnot : ¬ symId < d.prob.syms.size := Nat.not_lt.mpr hge
  have h2 : symId - d.prob.syms.size < d.cert.symsX.size := by unfold nSyms at hlt; omega
  simp [symRec?, hnot, h2]

theorem DagView.symRec?_none_of_ge (d : DagView) {symId : Nat} (hge : d.nSyms ≤ symId) :
    d.symRec? symId = none := by
  unfold nSyms at hge
  have h1 : ¬ symId < d.prob.syms.size := by omega
  have h2 : ¬ symId - d.prob.syms.size < d.cert.symsX.size := by omega
  simp [symRec?, h1, h2]

theorem DagView.nodeRec?_prob (d : DagView) {nid : Nat} (h : nid < d.prob.nodes.size) :
    d.nodeRec? nid = some d.prob.nodes[nid] := by
  simp [nodeRec?, h]

theorem DagView.nodeRec?_prob_eq_getElem? (d : DagView) {nid : Nat}
    (h : nid < d.prob.nodes.size) :
    d.nodeRec? nid = d.prob.nodes[nid]? := by
  rw [d.nodeRec?_prob h, Array.getElem?_eq_getElem h]

theorem DagView.nodeRec?_cert (d : DagView) {nid : Nat}
    (hge : d.prob.nodes.size ≤ nid) (hlt : nid < d.nNodes) :
    d.nodeRec? nid =
      some (d.cert.nodesX[nid - d.prob.nodes.size]'(by unfold nNodes at hlt; omega)) := by
  have hnot : ¬ nid < d.prob.nodes.size := Nat.not_lt.mpr hge
  have h2 : nid - d.prob.nodes.size < d.cert.nodesX.size := by unfold nNodes at hlt; omega
  simp [nodeRec?, hnot, h2]

theorem DagView.nodeRec?_none_of_ge (d : DagView) {nid : Nat} (hge : d.nNodes ≤ nid) :
    d.nodeRec? nid = none := by
  unfold nNodes at hge
  have h1 : ¬ nid < d.prob.nodes.size := by omega
  have h2 : ¬ nid - d.prob.nodes.size < d.cert.nodesX.size := by omega
  simp [nodeRec?, h1, h2]

theorem DagView.poolForSym_prob (d : DagView) {symId : Nat} (h : symId < d.prob.syms.size) :
    d.poolForSym symId = d.prob.pool := by
  simp [poolForSym, h]

theorem DagView.poolForSym_cert (d : DagView) {symId : Nat} (h : d.prob.syms.size ≤ symId) :
    d.poolForSym symId = d.cert.poolX := by
  simp [poolForSym, Nat.not_lt.mpr h]

theorem DagView.poolForNode_prob (d : DagView) {nid : Nat} (h : nid < d.prob.nodes.size) :
    d.poolForNode nid = d.prob.pool := by
  simp [poolForNode, h]

theorem DagView.poolForNode_cert (d : DagView) {nid : Nat} (h : d.prob.nodes.size ≤ nid) :
    d.poolForNode nid = d.cert.poolX := by
  simp [poolForNode, Nat.not_lt.mpr h]

theorem DagView.litsForNode_prob (d : DagView) {nid : Nat} (h : nid < d.prob.nodes.size) :
    d.litsForNode nid = d.prob.lits := by
  simp [litsForNode, h]

theorem DagView.litsForNode_cert (d : DagView) {nid : Nat} (h : d.prob.nodes.size ≤ nid) :
    d.litsForNode nid = d.cert.litsX := by
  simp [litsForNode, Nat.not_lt.mpr h]

theorem DagView.prob_resolvedSorts_size (p : Prob) :
    p.resolvedSorts.size = p.sorts.size := by
  simpa [Prob.resolvedSorts] using (resolveSortsTotal_step p.sorts.toList #[]).2

theorem DagView.resolvedSorts_size (d : DagView) :
    d.resolvedSorts.size = d.nSorts := by
  unfold resolvedSorts nSorts
  have hstep := (resolveSortsTotal_step d.cert.sortsX.toList d.prob.resolvedSorts).2
  rw [hstep, prob_resolvedSorts_size, Array.length_toList]

theorem DagView.prob_resolvedSorts_prefix (d : DagView) :
    ArrayPrefix d.prob.resolvedSorts d.resolvedSorts :=
  (resolveSortsTotal_step d.cert.sortsX.toList d.prob.resolvedSorts).1

theorem DagView.sortOf_prob (d : DagView) {sid : Nat} (h : sid < d.prob.sorts.size) :
    d.sortOf sid = d.prob.sortOf sid := by
  unfold sortOf Prob.sortOf
  have hlt : sid < d.prob.resolvedSorts.size := by rw [prob_resolvedSorts_size]; exact h
  rw [(d.prob_resolvedSorts_prefix).2 sid hlt, Array.getElem?_eq_getElem hlt]

theorem DagView.sortOf_eq_getElem (d : DagView) {sid : Nat} (h : sid < d.nSorts) :
    d.sortOf sid = d.resolvedSorts[sid]'(by rw [d.resolvedSorts_size]; exact h) := by
  have hlt : sid < d.resolvedSorts.size := by rw [d.resolvedSorts_size]; exact h
  simp [sortOf, Array.getElem?_eq_getElem hlt]

theorem DagView.nodeSort_prob_of_sortId_lt (d : DagView) {nid : Nat}
    (hn : nid < d.prob.nodes.size)
    (hs : d.prob.nodes[nid].sortId.toNat < d.prob.sorts.size) :
    d.nodeSort nid = d.prob.nodeSort nid := by
  unfold nodeSort Prob.nodeSort
  rw [d.nodeRec?_prob hn, Array.getElem?_eq_getElem hn]
  exact d.sortOf_prob hs

theorem DagView.sig_funs_length (d : DagView) :
    d.sig.funs.length = d.nSyms := by
  simp [sig, nSyms]

theorem DagView.sig_funs_get_prob (d : DagView) {k : Nat} (hk : k < d.prob.syms.size) :
    d.sig.funs.get ⟨k, by rw [d.sig_funs_length]; unfold nSyms; omega⟩ =
      d.prob.sig.funs.get ⟨k, by simp [Prob.sig, hk]⟩ := by
  have hkp : k < d.prob.sig.funs.length := by simp [Prob.sig, hk]
  simpa using funs_get_eq_of_take d.sig_funs_take hkp

theorem DagView.sig_funs_get_cert (d : DagView) {k : Nat}
    (hge : d.prob.syms.size ≤ k) (hlt : k < d.nSyms) :
    d.sig.funs.get ⟨k, by rw [d.sig_funs_length]; exact hlt⟩ =
      d.certSymFunSig (d.cert.symsX[k - d.prob.syms.size]'(by unfold nSyms at hlt; omega)) := by
  have hlen1 : (d.prob.syms.toList.map d.prob.symFunSig).length = d.prob.syms.size := by simp
  have hidx : k - d.prob.syms.size < d.cert.symsX.size := by unfold nSyms at hlt; omega
  change (d.prob.syms.toList.map d.prob.symFunSig ++
    d.cert.symsX.toList.map d.certSymFunSig)[k]'(by simp [nSyms] at hlt ⊢; exact hlt) = _
  rw [List.getElem_append_right (by omega)]
  simp [hlen1]

theorem DagView.sig_funs_get_eq_symFunSig (d : DagView) {k : Nat} (hk : k < d.nSyms) :
    d.sig.funs.get ⟨k, by rw [d.sig_funs_length]; exact hk⟩ = d.symFunSig k := by
  by_cases hp : k < d.prob.syms.size
  · rw [d.sig_funs_get_prob hp]
    simp [symFunSig, hp, Prob.sig]
  · have hge : d.prob.syms.size ≤ k := Nat.le_of_not_lt hp
    rw [d.sig_funs_get_cert hge hk]
    have h2 : k - d.prob.syms.size < d.cert.symsX.size := by unfold nSyms at hk; omega
    simp [symFunSig, hp, h2]

theorem DagView.restrictModel_liftModel (d : DagView) (M : Model d.prob.sig) :
    d.restrictModel (d.liftModel M) = M := by
  cases M with
  | mk R rf U uN D dN sym divZ modZ divR =>
    simp only [restrictModel, liftModel, Wire.restrictModel, Wire.liftModel]
    congr 1
    funext ⟨k, hk⟩
    simp only [hk, ↓reduceDIte]
    exact (fun {a b : FunSig} (h : a = b) (x : FunVal R U D b.args b.ret) =>
      (by cases h; rfl : h ▸ (h.symm ▸ x) = x))
      (funs_get_eq_of_take d.sig_funs_take hk) (sym ⟨k, hk⟩)

theorem DagView.natLitAt?_prob_of_sortId_lt (d : DagView) {nid : Nat}
    (hn : nid < d.prob.nodes.size)
    (hs : d.prob.nodes[nid].sortId.toNat < d.prob.sorts.size) :
    d.natLitAt? nid = d.prob.natLitAt? nid := by
  unfold natLitAt? Prob.natLitAt?
  rw [d.nodeRec?_prob hn, Array.getElem?_eq_getElem hn, d.litsForNode_prob hn]
  simp only [bind, Option.bind, d.sortOf_prob hs]

theorem DagView.varBinderAt?_prob_of_bounds (d : DagView) {nid : Nat}
    (hn : nid < d.prob.nodes.size)
    (hs : d.prob.nodes[nid].sortId.toNat < d.prob.sorts.size)
    (hSym : d.prob.nodes[nid].ar = .symRef → d.prob.nodes[nid].a0.toNat < d.prob.syms.size) :
    d.varBinderAt? nid = d.prob.varBinderAt? nid := by
  unfold varBinderAt? Prob.varBinderAt?
  rw [d.nodeRec?_prob hn, Array.getElem?_eq_getElem hn]
  simp only [bind, Option.bind]
  by_cases hbad : d.prob.nodes[nid].ar != .symRef ||
      d.prob.nodes[nid].op != NodeOp.symRef.toUInt16 || d.prob.nodes[nid].a1 != 0
  · simp [hbad]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have har : d.prob.nodes[nid].ar = .symRef := by
      cases hAr : d.prob.nodes[nid].ar <;>
        first | rfl | (rw [hAr] at hbad; exact (hbad rfl).elim)
    have hlt := hSym har
    rw [d.symRec?_prob hlt, Array.getElem?_eq_getElem hlt, d.sortOf_prob hs]

theorem DagView.resolveBinderVars?_prob (d : DagView) {cs : List Nat}
    (hcs : ∀ c ∈ cs, c < d.prob.nodes.size ∧
      (∀ h : c < d.prob.nodes.size,
        d.prob.nodes[c].sortId.toNat < d.prob.sorts.size ∧
        (d.prob.nodes[c].ar = .symRef → d.prob.nodes[c].a0.toNat < d.prob.syms.size))) :
    d.resolveBinderVars? cs = d.prob.resolveBinderVars? cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases hcs c (List.mem_cons_self ..) with ⟨hcLt, hcB⟩
    rcases hcB hcLt with ⟨hsort, hsym⟩
    simp only [resolveBinderVars?, Prob.resolveBinderVars?,
      d.varBinderAt?_prob_of_bounds hcLt hsort hsym]
    rw [ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))]

end

end LeanQbe.T.Examples.Cpc.Dag
