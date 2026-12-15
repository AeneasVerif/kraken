/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.AigLower

/-!
# Netlist Elaboration, Linear `O(V + E)` Topological Sort & `Aiger19` Lowering (`Cec.Netlist.Lower`)

Elaborates a parsed structural Verilog `NetlistModule` against a `CellLib`, traces clocks,
resets, presets, and DFT scan-enable nets, checks combinational acyclicity via linear
`O(V + E)` Kahn topological sort + `O(N)` witness-checked well-formedness (`checkElabWfFast`),
lowers to `Cec.Seq.SeqCircuit` and `Cec.Seq.Aiger19`, and proves:
- `lower_step_sound`: evaluating the lowered `SeqCircuit` equals direct gate-by-gate
  netlist evaluation (`evalNetlistNext true` and `evalNetlistOut`), and `aig.Wf` holds.
- `lowerNetlistToAiger19_sound`: lowering directly to `Cec.Seq.Aiger19` produces a
  well-formed `Aiger19` (`g19.Wf`) agreeing bit-for-bit with direct netlist semantics.
- `lowerNetlist_scanOff_sound`: when DFT scan-enable (`se = false`) is tied off, scan-mux
  flops lower soundly to their non-scan functional next-state transition.
- `dff_arst_vs_srst_without_clock_edge` & `dff_arst_vs_srst_when_clock_gated`: explicit
  semantic separation between `DFF_ARST` (`ResetKind.async`) and `DFF_SRST` (`ResetKind.sync`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq

/-! ## 1. Elaboration State & Kahn Topological Sort -/

@[expose] public section

structure ElabState where
  netMap : Std.HashMap NetBit NetId := {}
  nextId : NetId := 0
  revNames : Array NetBit := #[]

/-- Convert a `NetSig` into a `CombNetExpr` leaf. -/
def netSigToCombExpr : NetSig → CombNetExpr
  | .const b => .const b
  | .net id => .net id

def substCombExprPins (pinMap : Std.HashMap String NetSig) :
    CombExpr → Except String CombNetExpr
  | .const v => .ok (.const v)
  | .pin p =>
    match pinMap.get? p with
    | some (.const b) => .ok (.const b)
    | some (.net id) => .ok (.net id)
    | none => .error s!"missing input pin `{p}` in cell instantiation"
  | .not e => do .ok (.not (← substCombExprPins pinMap e))
  | .and a b => do
    .ok (.and (← substCombExprPins pinMap a) (← substCombExprPins pinMap b))
  | .or a b => do
    .ok (.or (← substCombExprPins pinMap a) (← substCombExprPins pinMap b))
  | .xor a b => do
    .ok (.xor (← substCombExprPins pinMap a) (← substCombExprPins pinMap b))
  | .ite c t f => do
    .ok (.ite (← substCombExprPins pinMap c)
      (← substCombExprPins pinMap t) (← substCombExprPins pinMap f))

end

public section

def checkSingleRootClockErr (modName : String) (f0 fBad : TracedFlop) : String :=
  s!"multi-clock netlist `{modName}` has multiple root clocks \
({f0.rootClock.describe} on `{f0.instName}` vs {fBad.rootClock.describe} on `{fBad.instName}`); \
use multi-clock domain lowering (`lowerNetlistDomains`)"

def checkSingleClockDomainErr (modName : String) (f0 fBad : TracedFlop) : String :=
  s!"multi-clock-domain netlist `{modName}` has mismatched (rootClock, pol) \
({f0.rootClock.describe}/{f0.polarity.describe} on `{f0.instName}` vs \
{fBad.rootClock.describe}/{fBad.polarity.describe} on `{fBad.instName}`); \
use `lowerNetlistDomains`"

end

@[expose] public section

/-- Verify that all traced flops in `report` share a single root clock signal. -/
def checkSingleRootClock (report : ClockTraceReport) : Except String Unit :=
  match report.flops with
  | [] => .ok ()
  | f0 :: rest =>
    match rest.find? (fun f => f.rootClock != f0.rootClock) with
    | none => .ok ()
    | some fBad => .error (checkSingleRootClockErr report.moduleName f0 fBad)

/-- Strictly verify that all traced flops in `report` share a single `(rootClock, polarity)`
clock domain (rejecting both multiple root clocks and mixed posedge/negedge domains). -/
def checkSingleClockDomain (report : ClockTraceReport) : Except String Unit :=
  match report.flops with
  | [] => .ok ()
  | f0 :: rest =>
    match rest.find? (fun f => f.rootClock != f0.rootClock || f.polarity != f0.polarity) with
    | none => .ok ()
    | some fBad => .error (checkSingleClockDomainErr report.moduleName f0 fBad)

/-- Decidable specification that every net `id < nl.numNets` in an `ElabNetlist` is either
a primary input (`piIds`), a flip-flop state output (`flops.map qId`), or driven by a
combinational driver (`drivers`), ruling out silent-`false` floating nets. -/
def checkAllNetsDriven (nl : ElabNetlist) : Bool :=
  let piList := nl.piIds.toList
  let qList := nl.flops.toList.map (·.qId)
  let drvList := nl.drivers.map (·.outId)
  (List.range nl.numNets).all fun id =>
    piList.contains id || qList.contains id || drvList.contains id

end

public section

instance : Inhabited ElabState := ⟨{}⟩

namespace Detail

@[noinline] def foldList {α σ : Type} (xs : List α) (init : σ) (f : σ → α → σ) : σ :=
  xs.foldl f init

@[noinline] def foldListE {α σ : Type} (xs : List α) (init : σ)
    (f : σ → α → Except String σ) : Except String σ :=
  xs.foldlM f init

@[noinline] def foldNat {σ : Type} (n : Nat) (init : σ)
    (f : (i : Nat) → i < n → σ → σ) : σ :=
  Nat.fold n f init

@[noinline] def foldNatE {σ : Type} (n : Nat) (init : σ)
    (f : (i : Nat) → i < n → σ → Except String σ) : Except String σ :=
  Nat.foldM n f init

@[noinline] def loopFuel {σ α : Type} (fuel : Nat) (init : σ)
    (step : σ → Except α σ) (onExhaust : σ → α) : α :=
  match Nat.foldRevM (m := Except α) fuel (fun _ _ st => step st) init with
  | .error res => res
  | .ok st => onExhaust st

@[noinline] def hmStrIns {α : Type} (m : Std.HashMap String α) (k : String) (v : α) :
    Std.HashMap String α :=
  m.insert k v

@[noinline] def hmStrGet? {α : Type} (m : Std.HashMap String α) (k : String) : Option α :=
  m.get? k

@[noinline] def hmNbIns {α : Type} (m : Std.HashMap NetBit α) (k : NetBit) (v : α) :
    Std.HashMap NetBit α :=
  m.insert k v

@[noinline] def hmNbGet? {α : Type} (m : Std.HashMap NetBit α) (k : NetBit) : Option α :=
  m.get? k

end Detail

def ElabState.internBit (st : ElabState) (nb : NetBit) : NetId × ElabState :=
  match Detail.hmNbGet? st.netMap nb with
  | some id => (id, st)
  | none =>
    let id := st.nextId
    (id, { netMap := Detail.hmNbIns st.netMap nb id
         , nextId := id + 1
         , revNames := st.revNames.push nb })

def ElabState.internSignal (st : ElabState) : Signal → NetSig × ElabState
  | .const b => (.const b, st)
  | .net nb =>
    let (id, st') := st.internBit nb
    (.net id, st')

/-- Allocate a fresh internal `NetId` disjoint from all previously interned nets. -/
def ElabState.allocFresh (st : ElabState) : NetId × ElabState :=
  let id := st.nextId
  (id, { st with nextId := id + 1
               , revNames := st.revNames.push { name := "__internal_" ++ toString id, bit := 0 } })

private def topoStepDeps (users : List Nat) (ig qu : Array Nat) : Array Nat × Array Nat :=
  Detail.foldList users (ig, qu) fun (ig, qu) userIdx =>
    let cur := ig.getD userIdx 0
    if cur > 0 then
      let deg' := cur - 1
      let ig' := ig.set! userIdx deg'
      (ig', if deg' == 0 then qu.push userIdx else qu)
    else (ig, qu)

private def topoWorklistLoop (drvArr : Array CombNetDriver) (dependents : Array (List Nat))
    (rem qHead : Nat) (indeg queue : Array Nat) (out : Array CombNetDriver) :
    Array CombNetDriver :=
  Detail.loopFuel rem (qHead, indeg, queue, out)
    (fun s =>
      let (qh, ig, qu, o) := s
      if hq : qh < qu.size then
        let i := qu[qh]
        if hi : i < drvArr.size then
          let d := drvArr[i]
          let (ig', qu') := topoStepDeps (dependents.getD d.outId []) ig qu
          .ok (qh + 1, ig', qu', o.push d)
        else .ok (qh + 1, ig, qu, o)
      else .error o)
    (fun s => s.2.2.2)

private def addDrvDeps (numNets nDrv i : Nat) (driverOf : Array Nat) (deps : List Nat)
    (acc : Array (List Nat) × Nat) : Array (List Nat) × Nat :=
  Detail.foldList deps acc fun p dep =>
    if dep < numNets && driverOf.getD dep nDrv < nDrv then
      (p.1.set! dep (i :: p.1.getD dep []), p.2 + 1)
    else p

/-- Total, linear `O(numNets + |drivers| + |edges|)` Kahn topological sort of
combinational drivers using array-indexed adjacency lists and an explicit worklist queue.
Rejects duplicate drivers, source overwrites, out-of-bounds targets, and cycles. -/
def topoSortDrivers (numNets : Nat) (sources : List NetId)
    (drivers : List CombNetDriver) : Except String (List CombNetDriver) := do
  let drvArr := drivers.toArray
  let nDrv := drvArr.size
  let isSource := Detail.foldList sources (Array.replicate numNets false)
    fun arr s => if h : s < arr.size then arr.set s true h else arr
  let driverOf ← Detail.foldNatE nDrv (Array.replicate numNets nDrv) fun i hi driverOf =>
    let outId := drvArr[i].outId
    if outId < numNets then
      if isSource.getD outId false then
        .error s!"combinational driver cannot overwrite source net id {outId}"
      else if driverOf.getD outId nDrv != nDrv then
        .error s!"multiple combinational drivers on net id {outId}"
      else .ok (driverOf.set! outId i)
    else .error s!"combinational driver output net id {outId} out of bounds ({numNets})"
  let (dependents, indeg) := Detail.foldNat nDrv
    (Array.replicate numNets [], Array.replicate nDrv 0) fun i hi acc =>
      let (deps', deg) := addDrvDeps numNets nDrv i driverOf drvArr[i].expr.deps (acc.1, 0)
      (deps', acc.2.set! i deg)
  let queue := Detail.foldNat nDrv (Array.mkEmpty nDrv)
    fun i _ q => if indeg.getD i 0 == 0 then q.push i else q
  let out := topoWorklistLoop drvArr dependents (nDrv + 1) 0 indeg queue (Array.mkEmpty nDrv)
  if out.size < nDrv then .error "combinational cycle detected in netlist"
  else .ok out.toList

def collectModulePorts (m : NetlistModule) (decls : NetDeclTable)
    (st0 : ElabState) : Except String (Array NetId × Array NetSig × ElabState) :=
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else m.ports
  Detail.foldListE portNames (#[], #[], st0) fun acc pName =>
    let (piIds, poSigs, st) := acc
    match Detail.hmStrGet? decls pName with
    | none => .error s!"port `{pName}` in header has no direction declaration"
    | some d =>
      match d.dir with
      | none => .error s!"port `{pName}` lacks input/output direction"
      | some .inout => .error s!"inout port `{pName}` is not supported in 2-valued lowering"
      | some .input =>
        let (piIds', st') := Detail.foldList d.indices (piIds, st) fun p b =>
          let (id, s') := p.2.internBit { name := pName, bit := b }
          (p.1.push id, s')
        .ok (piIds', poSigs, st')
      | some .output =>
        let (poSigs', st') := Detail.foldList d.indices (poSigs, st) fun p b =>
          let (id, s') := p.2.internBit { name := pName, bit := b }
          (p.1.push (.net id), s')
        .ok (piIds, poSigs', st')

/-- Verify in linear `O(numNets + |sources| + |drivers|)` time that every interned net
`0 .. st.nextId - 1` has either a primary-input / flop-`Q` source or a combinational driver,
reporting the exact `wireName[bit]` on any floating/undriven net. -/
def checkAllInternedDriven (st : ElabState) (sources : List NetId)
    (drivers : List CombNetDriver) : Except String Unit :=
  let n := st.nextId
  let cov0 := Detail.foldList sources (Array.replicate n false)
    fun arr s => if h : s < arr.size then arr.set s true h else arr
  let covered := Detail.foldList drivers cov0
    fun arr d => if h : d.outId < arr.size then arr.set d.outId true h else arr
  Detail.foldNatE n () fun id _ _ =>
    if !covered.getD id false then
      let nb := st.revNames.getD id { name := "__net_" ++ toString id, bit := 0 }
      .error s!"undriven or floating net `{nb.name}[{nb.bit}]`"
    else .ok ()

private def computeDrivenWitness (nl : ElabNetlist) (drvArr : Array CombNetDriver) : Array Nat :=
  let nPi := nl.piIds.size
  let nFl := nl.flops.size
  let nDrv := drvArr.size
  let o0 := Array.replicate nl.numNets (nPi + nFl + nDrv)
  let o1 := Detail.foldNat nPi o0 fun i hi arr =>
    let id := nl.piIds[i]
    if h : id < arr.size then arr.set id i h else arr
  let o2 := Detail.foldNat nFl o1 fun j hj arr =>
    let id := nl.flops[j].qId
    if h : id < arr.size then arr.set id (nPi + j) h else arr
  Detail.foldNat nDrv o2 fun k hk arr =>
    let id := drvArr[k].outId
    if h : id < arr.size then arr.set id (nPi + nFl + k) h else arr

private def checkDrivenWitnessAt (nl : ElabNetlist) (drvArr : Array CombNetDriver)
    (owners : Array Nat) (id : Nat) : Bool :=
  let w := owners.getD id (nl.piIds.size + nl.flops.size + drvArr.size)
  if h1 : w < nl.piIds.size then nl.piIds[w] == id
  else if h2 : w - nl.piIds.size < nl.flops.size then nl.flops[w - nl.piIds.size].qId == id
  else if h3 : w - nl.piIds.size - nl.flops.size < drvArr.size then
    drvArr[w - nl.piIds.size - nl.flops.size].outId == id
  else false

/-- Linear `O(numNets + |piIds| + |flops| + |drivers|)` witness-checked drop-in
for `checkAllNetsDriven`. -/
def checkAllNetsDrivenFast (nl : ElabNetlist) : Bool :=
  let drvArr := nl.drivers.toArray
  let owners := computeDrivenWitness nl drvArr
  (List.range nl.numNets).all (checkDrivenWitnessAt nl drvArr owners)

/-- Validate a level-sensitive latch cell for synchronous cycle lowering:
1. Non-transparent latches (`spec.transparent = false`) are always rejected.
2. If `enSig` traces through `assign`/`BUF`/`INV` to a constant `b`, it is accepted iff
   `enPol` is active at `b` (permanently transparent); tied-inactive (permanently opaque)
   latches are rejected.
3. Otherwise, `enSig` is accepted only as a DFT scan lockup latch gated by an ungated clock
   matching the module's active `rootClock` (requiring `!report.flops.isEmpty`). -/
def validateTransparentLatchEnable (drvMap : Std.HashMap NetBit TraceDriver)
    (report : ClockTraceReport) (cellType instName : String)
    (spec : LatchCellSpec) (enSig : Signal)
    (allowMultiClock : Bool := false) : Except String Unit := do
  let pfx := "latch `" ++ instName ++ "` (`" ++ cellType ++ "`) enable `." ++ spec.enPin ++ "` "
  if !spec.transparent then
    .error s!"non-transparent latch `{cellType}` (`{instName}`) not supported"
  let fuel := drvMap.size + 2
  let enOrig ← traceResetSignalFast drvMap fuel {} enSig spec.enPol
  match enOrig.rootReset with
  | .const b =>
    if enOrig.pol.isActive b then .ok ()
    else .error (pfx ++ "is tied inactive; opaque latches cannot lower to " ++
      "combinational pass-through")
  | .net _ =>
    match report.flops with
    | [] => .error (pfx ++ "has dynamic enable in an unclocked module; synchronous lowering " ++
        "requires constant-active enable or an active root clock")
    | f0 :: rest =>
      match traceClockSignalFast drvMap fuel {} enSig .posedge [] with
      | .error _ => .error (pfx ++ "is neither constant-active nor a valid clock signal")
      | .ok clkOrig =>
        let isNetClk := match clkOrig.rootClock with | .net _ => true | .const _ => false
        let clkMatches :=
          if allowMultiClock then (f0 :: rest).any (fun tf => tf.rootClock == clkOrig.rootClock)
          else (f0 :: rest).all (fun tf => tf.rootClock == clkOrig.rootClock)
        if isNetClk && clkOrig.enables.isEmpty && clkMatches then .ok ()
        else .error (pfx ++ "must be constant-active or match the module's ungated root clock")

namespace Detail

private def internOutputPin (decls : NetDeclTable) (conns : List PortConn) (pin : String)
    (errMsg : String) (st : ElabState) (drivers : Array CombNetDriver) (expr : CombNetExpr) :
    Except String (ElabState × Array CombNetDriver) := do
  match ← findPortSignal? decls conns pin with
  | none => .ok (st, drivers)
  | some (.const _) => .error errMsg
  | some (.net nb) =>
    let (oid, st') := st.internBit nb
    .ok (st', drivers.push { outId := oid, expr := expr })

private def elabAssignOne (decls : NetDeclTable) (acc : ElabState × Array CombNetDriver)
    (a : AssignStmt) : Except String (ElabState × Array CombNetDriver) := do
  let lhsSigs ← flattenExpr decls a.lhs
  let rhsSigs ← flattenExpr decls a.rhs
  if lhsSigs.length != rhsSigs.length then
    .error s!"assign width mismatch: LHS {lhsSigs.length} vs RHS {rhsSigs.length}"
  foldListE (lhsSigs.zip rhsSigs) acc fun p lr =>
    match lr.1 with
    | .const _ => .error "cannot assign to constant"
    | .net lnb =>
      let (lid, st1) := p.1.internBit lnb
      let (rsig, st2) := st1.internSignal lr.2
      .ok (st2, p.2.push { outId := lid, expr := netSigToCombExpr rsig })

def elabAssigns (decls : NetDeclTable) (assigns : List AssignStmt)
    (st0 : ElabState) (drvs0 : Array CombNetDriver) :
    Except String (ElabState × Array CombNetDriver) :=
  foldListE assigns (st0, drvs0) (elabAssignOne decls)

private def elabCombInst (decls : NetDeclTable) (inst : CellInst) (spec : CombCellSpec)
    (st : ElabState) (drivers : Array CombNetDriver) :
    Except String (ElabState × Array CombNetDriver) := do
  let (st1, pinMap) ← foldListE spec.inputs (st, ({} : Std.HashMap String NetSig)) fun p inPin => do
    let sig ← requirePortSignal decls inst.instName inst.conns inPin
    let (nsig, st') := p.1.internSignal sig
    .ok (st', hmStrIns p.2 inPin nsig)
  foldListE spec.outputs (st1, drivers) fun p oc => do
    match ← findPortSignal? decls inst.conns oc.1 with
    | none => .ok p
    | some (.const _) => .error s!"output port `.{oc.1}` of `{inst.instName}` cannot drive constant"
    | some (.net outNb) =>
      let (oid, st') := p.1.internBit outNb
      let netExpr ← substCombExprPins pinMap oc.2
      .ok (st', p.2.push { outId := oid, expr := netExpr })

private def elabLatchInst (decls : NetDeclTable) (drvMap : Std.HashMap NetBit TraceDriver)
    (report : ClockTraceReport) (inst : CellInst) (spec : LatchCellSpec)
    (allowMultiClock : Bool) (st : ElabState) (drivers : Array CombNetDriver) :
    Except String (ElabState × Array CombNetDriver) := do
  if !spec.transparent then
    .error s!"non-transparent latch `{inst.cellType}` (`{inst.instName}`) not supported"
  let dSig ← requirePortSignal decls inst.instName inst.conns spec.dPin
  let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
  validateTransparentLatchEnable drvMap report inst.cellType inst.instName spec enSig
    allowMultiClock
  let (dNSig, st1) := st.internSignal dSig
  let st1b := (st1.internSignal enSig).2
  let dExpr := netSigToCombExpr dNSig
  let (st2, drvs2) ← internOutputPin decls inst.conns spec.qPin
    s!"latch `{inst.instName}` `.{spec.qPin}` cannot drive constant" st1b drivers dExpr
  match spec.qnPin with
  | none => .ok (st2, drvs2)
  | some qnP =>
    internOutputPin decls inst.conns qnP
      s!"latch `{inst.instName}` `.{qnP}` cannot drive constant" st2 drvs2 (.not dExpr)

private def elabIcgInst (decls : NetDeclTable) (drvMap : Std.HashMap NetBit TraceDriver)
    (inst : CellInst) (spec : IcgCellSpec) (st : ElabState) (drivers : Array CombNetDriver) :
    Except String (ElabState × Array CombNetDriver) := do
  let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
  let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
  let teSig? ← match spec.tePin with
    | some tp => findPortSignal? decls inst.conns tp
    | none => .ok none
  let clkOrig ← traceClockSignalFast drvMap (drvMap.size + 2) {} clkSig spec.edgePol []
  let (rcNSig, st1) := st.internSignal clkOrig.rootClock
  let st2 := (st1.internSignal enSig).2
  let st3 := match teSig? with | none => st2 | some ts => (st2.internSignal ts).2
  internOutputPin decls inst.conns spec.gclkPin
    s!"ICG `{inst.instName}` output `.{spec.gclkPin}` cannot drive constant"
    st3 drivers (netSigToCombExpr rcNSig)

private def elabBlackboxPort (decls : NetDeclTable) (inst : CellInst)
    (allowBlackboxOracle : Bool) (acc : ElabState × Array NetId) (p : BlackboxPortSpec) :
    Except String (ElabState × Array NetId) :=
  if p.dir == .input then
    foldNatE p.width acc fun b _ s => do
      let inSig ← requirePortSignal decls inst.instName inst.conns p.name b p.width
      .ok ((s.1.internSignal inSig).2, s.2)
  else if p.dir == .output then
    foldNatE p.width acc fun b _ s => do
      match ← findPortSignal? decls inst.conns p.name b p.width with
      | none => .ok s
      | some (.const _) =>
        .error s!"blackbox `{inst.instName}` `.{p.name}[{b}]` cannot drive constant"
      | some (.net outNb) =>
        if allowBlackboxOracle then
          let (oid, st') := s.1.internBit outNb
          if s.2.contains oid then
            .error s!"blackbox `{inst.instName}` `.{p.name}[{b}]` collides with \
primary input or another blackbox output `{outNb.name}[{outNb.bit}]`"
          else .ok (st', s.2.push oid)
        else
          .error s!"blackbox `{inst.instName}` (`{inst.cellType}`) drives connected \
output `.{p.name}[{b}]` on `{outNb.name}[{outNb.bit}]`; flat lowering rejects silent-false \
blackbox outputs (use RModule blackbox composition or oracle-PI lifting)"
  else .ok acc

private def elabBlackboxInst (decls : NetDeclTable) (inst : CellInst) (spec : BlackboxCellSpec)
    (allowBlackboxOracle : Bool) (st0 : ElabState) (piIds0 : Array NetId)
    (bbs0 : Array BlackboxIface) :
    Except String (ElabState × Array NetId × Array BlackboxIface) := do
  let (st1, piIds1) ← foldListE spec.ports (st0, piIds0)
    (elabBlackboxPort decls inst allowBlackboxOracle)
  let nIn := foldList spec.ports 0 fun a p => if p.dir == .input then a + p.width else a
  let nOut := foldList spec.ports 0 fun a p => if p.dir == .output then a + p.width else a
  .ok (st1, piIds1, bbs0.push { nIn := nIn, nOut := nOut })

def elabInsts (decls : NetDeclTable) (drvMap : Std.HashMap NetBit TraceDriver)
    (report : ClockTraceReport) (lib : CellLib) (insts : List CellInst)
    (bbMode : Option Bool) (allowMultiClock : Bool) (unknownLabel : String)
    (st0 : ElabState) (piIds0 : Array NetId) (drvs0 : Array CombNetDriver)
    (bbs0 : Array BlackboxIface) :
    Except String (ElabState × Array NetId × Array CombNetDriver × Array BlackboxIface) :=
  foldListE insts (st0, piIds0, drvs0, bbs0) fun acc inst => do
    let (st, piIds, drivers, blackboxes) := acc
    match lib.lookup inst.cellType with
    | none => .error s!"unknown {unknownLabel} `{inst.cellType}` on `{inst.instName}`"
    | some (.comb spec) =>
      let (st', drvs') ← elabCombInst decls inst spec st drivers
      .ok (st', piIds, drvs', blackboxes)
    | some (.latch spec) =>
      let (st', drvs') ← elabLatchInst decls drvMap report inst spec allowMultiClock st drivers
      .ok (st', piIds, drvs', blackboxes)
    | some (.icg spec) =>
      let (st', drvs') ← elabIcgInst decls drvMap inst spec st drivers
      .ok (st', piIds, drvs', blackboxes)
    | some (.dff _) => .ok acc
    | some (.blackbox spec) =>
      match bbMode with
      | none => .error s!"blackbox `{inst.cellType}` not supported in glue"
      | some allowOracle =>
        let (st1, piIds1, bbs1) ← elabBlackboxInst decls inst spec allowOracle st piIds blackboxes
        .ok (st1, piIds1, drivers, bbs1)

private def internOptPin (st : ElabState) (o : Option (Signal × ActivePol × Bool)) :
    Option (NetSig × Bool × Bool) × ElabState :=
  match o with
  | none => (none, st)
  | some (sig, pol, val) =>
    let (nsig, s') := st.internSignal sig
    (some (nsig, pol.activeBool, val), s')

private def elabOneFlop (acc : ElabState × Array CombNetDriver × Array ElabFlop)
    (tf : TracedFlop) : ElabState × Array CombNetDriver × Array ElabFlop :=
  let (st, drivers, flops) := acc
  let (qId, st1) := st.internBit tf.qBit
  let (dSig, st2) := st1.internSignal tf.dSig
  let (rcSig, st3) := st2.internSignal tf.rootClock
  let (effDSig, st4, drvs1) :=
    match tf.scanNet with
    | none => (dSig, st3, drivers)
    | some (seSig, sePol, siSig) =>
      let (seNSig, s1) := st3.internSignal seSig
      let (siNSig, s2) := s1.internSignal siSig
      let seActive := sePol.activeBool
      match seNSig with
      | .const b => (if b == seActive then siNSig else dSig, s2, drivers)
      | .net seId =>
        let (muxId, s3) := s2.allocFresh
        let seExpr : CombNetExpr := if seActive then .net seId else .not (.net seId)
        (.net muxId, s3, drivers.push
          { outId := muxId
          , expr := .ite seExpr (netSigToCombExpr siNSig) (netSigToCombExpr dSig) })
  let (st5, enConds) := foldList tf.effEnables (st4, #[]) fun p ec =>
    let (eSig, s1) := p.1.internSignal ec.enSig
    let (teSig?, s2) := match ec.teSig? with
      | none => (none, s1)
      | some ts => let (ts', s') := s1.internSignal ts; (some ts', s')
    (s2, p.2.push { enSig := eSig, enActive := ec.enPol.activeBool, teSig? := teSig? })
  let (rstInfo, st6) := internOptPin st5 tf.resetNet
  let (setInfo, st7) := internOptPin st6 tf.presetNet
  let (rSig?, rAct, rVal) := match rstInfo with
    | none => (none, true, false)
    | some (s, a, v) => (some s, a, v)
  let (sSig?, sAct, sVal) := match setInfo with
    | none => (none, true, true)
    | some (s, a, v) => (some s, a, v)
  let rst : ElabReset :=
    { kind := tf.resetKind, sig? := rSig?, active := rAct, resetVal := rVal
    , setKind := tf.presetKind, setSig? := sSig?, setActive := sAct, setVal := sVal }
  let (st8, drvs2) :=
    match tf.qnBit with
    | none => (st7, drvs1)
    | some qnNb =>
      let (qnId, s') := st7.internBit qnNb
      (s', drvs1.push { outId := qnId, expr := .not (.net qId) })
  let ef : ElabFlop :=
    { instName := tf.instName, laneIdx := tf.laneIdx, qId := qId, dSig := effDSig
    , enConds := enConds.toList, rst := rst, rootClock := rcSig, clkPol := tf.polarity }
  (st8, drvs2, flops.push ef)

def elabTracedFlops (tflops : List TracedFlop) (st0 : ElabState)
    (drvs0 : Array CombNetDriver) : ElabState × Array CombNetDriver × Array ElabFlop :=
  foldList tflops (st0, drvs0, #[]) elabOneFlop

end Detail

private def buildRawElabPre (m : NetlistModule) (lib : CellLib) :
    Except String (NetDeclTable × Std.HashMap NetBit TraceDriver) := do
  if m.isBlackbox then
    .error s!"cannot lower blackbox module `{m.name}` directly as a top-level circuit"
  let decls ← validateModuleDecls m
  let drvMap ← buildTraceDriverMap m lib
  .ok (decls, drvMap)

private def buildRawElabBody (m : NetlistModule) (lib : CellLib) (decls : NetDeclTable)
    (drvMap : Std.HashMap NetBit TraceDriver) (report : ClockTraceReport)
    (allowBlackboxOracle allowMultiClock : Bool) : Except String ElabNetlist := do
  let (piIds0, poSigs, st0) ← collectModulePorts m decls {}
  let (st1, drvs1) ← Detail.elabAssigns decls m.assigns st0 #[]
  let (st2, piIds, drvs2, blackboxes) ← Detail.elabInsts decls drvMap report lib m.insts
    (some allowBlackboxOracle) allowMultiClock "cell" st1 piIds0 drvs1 #[]
  let (st3, drvs3, flops) := Detail.elabTracedFlops report.flops st2 drvs2
  let sources := piIds.toList ++ flops.toList.map (·.qId)
  checkAllInternedDriven st3 sources drvs3.toList
  let sortedDrivers ← topoSortDrivers st3.nextId sources drvs3.toList
  .ok
    { numNets := st3.nextId, piIds := piIds, poSigs := poSigs
    , flops := flops, drivers := sortedDrivers, blackboxes := blackboxes.toList }

/-- Core raw elaboration parameterized by blackbox-oracle lifting and multi-clock mode.
When `allowBlackboxOracle = false`, any `.blackbox` instance with a connected output net is
rejected (eliminating silent-`false` default outputs); when `allowBlackboxOracle = true`, any
`.blackbox` output net colliding with a module primary input or another blackbox output in `piIds`
is rejected. When `allowMultiClock = false`, flops with distinct `(rootClock, polarity)` clock
domains (including mixed `posedge` + `negedge` on the same `rootClock`) are rejected. -/
def buildRawElabCore (m : NetlistModule) (lib : CellLib)
    (allowBlackboxOracle : Bool := false) (allowMultiClock : Bool := false) :
    Except String (ElabNetlist × ClockTraceReport) := do
  let (decls, drvMap) ← buildRawElabPre m lib
  let report ← traceModuleClocks m lib
  if !allowMultiClock then checkSingleClockDomain report
  let nl ← buildRawElabBody m lib decls drvMap report allowBlackboxOracle allowMultiClock
  .ok (nl, report)

/-- Elaborate raw netlist data before the final structural well-formedness check
(rejecting connected `.blackbox` outputs and multi-clock-domain `(rootClock, polarity)` mixes). -/
def buildRawElab (m : NetlistModule) (lib : CellLib) :
    Except String (ElabNetlist × ClockTraceReport) :=
  buildRawElabCore m lib false false

/-- Elaborate a single-clock-domain module lifting connected `.blackbox` outputs to fresh,
non-colliding oracle PIs in `piIds` (rejecting collisions with module primary inputs or other
blackbox outputs). -/
def elaborateModuleWithBlackboxOracle (m : NetlistModule) (lib : CellLib) :
    Except String (ElabNetlist × ClockTraceReport) :=
  match buildRawElabCore m lib true false with
  | .error e => .error e
  | .ok (nl, report) =>
    if checkElabWfFast nl && checkAllNetsDrivenFast nl then .ok (nl, report)
    else .error s!"netlist `{m.name}` failed structural well-formedness check"

end

@[expose] public section

/-- Elaborate a multi-clock module (allowing distinct `(rootClock, clkPol)` domains for
`lowerNetlistDomains`). -/
def elaborateModuleMultiClock (m : NetlistModule) (lib : CellLib)
    (allowBlackboxOracle : Bool := false) :
    Except String (ElabNetlist × ClockTraceReport) :=
  match buildRawElabCore m lib allowBlackboxOracle true with
  | .error e => .error e
  | .ok (nl, report) =>
    if checkElabWfFast nl && checkAllNetsDrivenFast nl then .ok (nl, report)
    else .error s!"netlist `{m.name}` failed structural well-formedness check"

/-- Elaborate a single-clock-domain structural Verilog `NetlistModule` against `lib` into a
verified, topologically sorted `ElabNetlist` plus `ClockTraceReport` in linear `O(N)` time
(enforcing `checkSingleClockDomain` so mixed `posedge`/`negedge` flops cannot collapse). -/
def elaborateModule (m : NetlistModule) (lib : CellLib) :
    Except String (ElabNetlist × ClockTraceReport) :=
  match buildRawElab m lib with
  | .error e => .error e
  | .ok (nl, report) =>
    if checkElabWfFast nl && checkAllNetsDrivenFast nl then .ok (nl, report)
    else .error s!"netlist `{m.name}` failed structural well-formedness check"

end

public section

private theorem checkDrivenWitnessAt_sound (nl : ElabNetlist) (owners : Array Nat) (id : Nat)
    (hw : checkDrivenWitnessAt nl nl.drivers.toArray owners id = true) :
    (nl.piIds.toList.contains id || (nl.flops.toList.map (·.qId)).contains id ||
      (nl.drivers.map (·.outId)).contains id) = true := by
  unfold checkDrivenWitnessAt at hw
  generalize owners.getD id (nl.piIds.size + nl.flops.size + nl.drivers.toArray.size) = w at hw
  by_cases h1 : w < nl.piIds.size
  · rw [dite_eq_left_of_eq_true (eq_true h1)] at hw
    rw [List.contains_iff_mem.mpr (beq_iff_eq.mp hw ▸ Array.getElem_mem_toList h1)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false h1)] at hw
    by_cases h2 : w - nl.piIds.size < nl.flops.size
    · rw [dite_eq_left_of_eq_true (eq_true h2)] at hw
      have hMem : id ∈ nl.flops.toList.map (·.qId) :=
        beq_iff_eq.mp hw ▸ List.mem_map_of_mem (Array.getElem_mem_toList h2)
      rw [List.contains_iff_mem.mpr hMem]
      cases nl.piIds.toList.contains id <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false h2)] at hw
      by_cases h3 : w - nl.piIds.size - nl.flops.size < nl.drivers.toArray.size
      · rw [dite_eq_left_of_eq_true (eq_true h3)] at hw
        have hMemD : (nl.drivers.toArray[w - nl.piIds.size - nl.flops.size]'h3) ∈ nl.drivers :=
          List.getElem_mem (l := nl.drivers) (n := w - nl.piIds.size - nl.flops.size) h3
        have hMem : id ∈ nl.drivers.map (·.outId) := beq_iff_eq.mp hw ▸ List.mem_map_of_mem hMemD
        rw [List.contains_iff_mem.mpr hMem]
        cases nl.piIds.toList.contains id <;>
          cases (nl.flops.toList.map (·.qId)).contains id <;> rfl
      · rw [dite_eq_right_of_eq_false (eq_false h3)] at hw
        exact False.elim (Bool.false_ne_true hw)

/-- Witness-checked linear `checkAllNetsDrivenFast` implies `checkAllNetsDriven` (`<= std3`). -/
theorem checkAllNetsDrivenFast_implies_checkAllNetsDriven (nl : ElabNetlist)
    (h : checkAllNetsDrivenFast nl = true) : checkAllNetsDriven nl = true := by
  unfold checkAllNetsDrivenFast at h; unfold checkAllNetsDriven
  rw [List.all_eq_true] at h ⊢
  exact fun id hid => checkDrivenWitnessAt_sound nl _ id (h id hid)

/-- Every in-bounds net of a `checkAllNetsDriven` netlist is explicitly owned by a primary
input, a flip-flop `Q`, or a combinational driver (zero silent-`false` floating nets). -/
theorem allNetsDriven_no_floating {nl : ElabNetlist}
    (h : checkAllNetsDriven nl = true) (id : NetId) (hid : id < nl.numNets) :
    id ∈ nl.piIds.toList ∨ id ∈ nl.flops.toList.map (·.qId) ∨
      id ∈ nl.drivers.map (·.outId) := by
  unfold checkAllNetsDriven at h
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h id (List.mem_range.mpr hid))
    with h1 | hDrv
  · rcases (Bool.or_eq_true _ _).mp h1 with hPi | hQ
    · exact Or.inl (List.contains_iff_mem.mp hPi)
    · exact Or.inr (Or.inl (List.contains_iff_mem.mp hQ))
  · exact Or.inr (Or.inr (List.contains_iff_mem.mp hDrv))

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem check_pair_ok {α : Type} {p : ElabNetlist × α} {err : String}
    {nl : ElabNetlist} {r : α}
    (h : (if checkElabWfFast p.1 && checkAllNetsDrivenFast p.1 then Except.ok p
      else Except.error err) = Except.ok (nl, r)) :
    p = (nl, r) ∧ checkElabWf nl = true ∧ checkAllNetsDriven nl = true := by
  by_cases hc : (checkElabWfFast p.1 && checkAllNetsDrivenFast p.1) = true
  · simp only [hc, ↓reduceIte] at h
    have hp : p = (nl, r) := Except.ok.inj h
    have hAnd := (Bool.and_eq_true _ _).mp hc
    rw [hp] at hAnd
    exact ⟨hp, checkElabWfFast_implies_checkElabWf nl hAnd.1,
      checkAllNetsDrivenFast_implies_checkAllNetsDriven nl hAnd.2⟩
  · simp only [hc] at h; cases h

private theorem elaborateModule_checks {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModule m lib = .ok (nl, report)) :
    buildRawElab m lib = .ok (nl, report) ∧
      checkElabWf nl = true ∧ checkAllNetsDriven nl = true := by
  unfold elaborateModule at h
  cases hraw : buildRawElab m lib with
  | error _ => rw [hraw] at h; cases h
  | ok p =>
    rw [hraw] at h
    obtain ⟨rfl, hwf, hdr⟩ := check_pair_ok h
    exact ⟨rfl, hwf, hdr⟩

end

/-! ## 2. Lowered Circuit & Soundness Theorem -/

@[expose] public section

/-- Complete lowered representation of a parsed structural Verilog module. -/
structure LoweredCircuit where
  elabNet : ElabNetlist
  trace : ClockTraceReport
  aig : Aig
  nextLits : Array UInt32
  outLits : Array UInt32

namespace LoweredCircuit

/-- Convert a `LoweredCircuit` into a `Cec.Seq.SeqCircuit`. -/
def toSeqCircuit (lc : LoweredCircuit) : SeqCircuit where
  nIn := lc.elabNet.piIds.size
  nOut := lc.elabNet.poSigs.size
  nReg := lc.elabNet.flops.size
  nextState := fun inp st i =>
    let ρ := encodeEnv lc.elabNet inp st
    lc.aig.evalLit ρ (lc.nextLits.getD i.val 0)
  outFn := fun inp st j =>
    let ρ := encodeEnv lc.elabNet inp st
    lc.aig.evalLit ρ (lc.outLits.getD j.val 0)
  blackboxes := lc.elabNet.blackboxes

end LoweredCircuit

/-- Elaborate, trace clocks/resets, enforce a single `(rootClock, polarity)` clock domain,
topologically sort, and lower a parsed module `m` under cell library `lib` into a
`LoweredCircuit` in linear `O(N)` time. -/
def lowerNetlist (m : NetlistModule) (lib : CellLib) : Except String LoweredCircuit := do
  let (nl, report) ← elaborateModule m lib
  let (aig, nextLits, outLits) ← lowerElabToAigFast nl
  .ok { elabNet := nl, trace := report, aig := aig, nextLits := nextLits, outLits := outLits }

/-- Canonicalize an AND gate operand pair so `l ≤ r` (required by `AigerSeq.Wf`). -/
def normalizeAndPair (p : UInt32 × UInt32) : UInt32 × UInt32 :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Default `LatchReset` array (`.undef` for every flop, matching unconstrained initial
state in `LoweredCircuit.toSeqCircuit`). -/
def ElabNetlist.defaultLatchResets (nl : ElabNetlist) : Array LatchReset :=
  Array.replicate nl.flops.size .undef

/-- Convert a `LoweredCircuit` to a well-formed `AigerSeq`, normalizing AND operand order
(`l ≤ r`) and checking `M ≤ aigerMaxM`. -/
def LoweredCircuit.toAigerSeq (lc : LoweredCircuit)
    (resets : Array LatchReset := lc.elabNet.defaultLatchResets) :
    Except String AigerSeq :=
  let I := lc.elabNet.piIds.size
  let L := lc.elabNet.flops.size
  let O := lc.elabNet.poSigs.size
  let A := lc.aig.nodes.size
  if !(I + L + A ≤ aigerMaxM) then
    .error s!"AIGER variable capacity exceeded (M = {I + L + A} > {aigerMaxM})"
  else if resets.size != L then
    .error s!"latch reset count {resets.size} does not match flop count {L}"
  else
    .ok
      { I := I, L := L, O := O, A := A
      , latchNext := lc.nextLits, latchReset := resets
      , outs := lc.outLits, ands := lc.aig.nodes.map normalizeAndPair }

/-- Convert a `LoweredCircuit` directly to a 5-field `Aiger19` model. -/
def LoweredCircuit.toAiger19 (lc : LoweredCircuit)
    (resets : Array LatchReset := lc.elabNet.defaultLatchResets) :
    Except String Aiger19 :=
  (lc.toAigerSeq resets).map Aiger19.ofSeq

/-- Complete lowered multi-clock-domain representation parameterized by `domains`
(distinct `(rootClock, clkPol)` pairs extracted from `elabNet`). -/
structure LoweredDomainCircuit where
  elabNet : ElabNetlist
  trace : ClockTraceReport
  domains : Array ClockDomain
  aig : Aig
  nextLits : Array UInt32
  outLits : Array UInt32

namespace LoweredDomainCircuit

/-- Split an input vector of width `domains.size + piIds.size` into `(clkTicks, inp)`. -/
def splitTicksIn (ldc : LoweredDomainCircuit)
    (v : Bits (ldc.domains.size + ldc.elabNet.piIds.size)) :
    Bits ldc.domains.size × Bits ldc.elabNet.piIds.size :=
  (fun d => v ⟨d.val, Nat.lt_of_lt_of_le d.isLt (Nat.le_add_right _ _)⟩,
   fun i => v ⟨ldc.domains.size + i.val, Nat.add_lt_add_left i.isLt _⟩)

/-- Convert a `LoweredDomainCircuit` into a `Cec.Seq.SeqCircuit` whose first `domains.size`
primary inputs are the per-domain clock-tick signals `clkTicks`. -/
def toSeqCircuit (ldc : LoweredDomainCircuit) : SeqCircuit where
  nIn := ldc.domains.size + ldc.elabNet.piIds.size
  nOut := ldc.elabNet.poSigs.size
  nReg := ldc.elabNet.flops.size
  nextState := fun allIn st i =>
    let (clkTicks, inp) := ldc.splitTicksIn allIn
    let ρ := encodeEnvDomains ldc.elabNet ldc.domains.size clkTicks inp st
    ldc.aig.evalLit ρ (ldc.nextLits.getD i.val 0)
  outFn := fun allIn st j =>
    let (clkTicks, inp) := ldc.splitTicksIn allIn
    let ρ := encodeEnvDomains ldc.elabNet ldc.domains.size clkTicks inp st
    ldc.aig.evalLit ρ (ldc.outLits.getD j.val 0)
  blackboxes := ldc.elabNet.blackboxes

end LoweredDomainCircuit

/-- Elaborate and lower a multi-clock structural `NetlistModule` into a `LoweredDomainCircuit`
parameterized by explicit per-domain clock-tick inputs derived from distinct `(rootClock, clkPol)`
pairs. -/
def lowerNetlistDomains (m : NetlistModule) (lib : CellLib)
    (allowBlackboxOracle : Bool := false) : Except String LoweredDomainCircuit := do
  let (nl, report) ← elaborateModuleMultiClock m lib allowBlackboxOracle
  let domains := nl.clockDomains
  let (aig, nextLits, outLits) ← lowerElabToAigDomains nl domains
  .ok
    { elabNet := nl, trace := report, domains := domains
    , aig := aig, nextLits := nextLits, outLits := outLits }

end

public section

/-- Infer `LatchReset` values from asynchronous reset/preset specifications (`.undef`
when a flop has no asynchronous reset or preset). -/
def ElabNetlist.inferredLatchResets (nl : ElabNetlist) : Array LatchReset :=
  nl.flops.map fun f =>
    match f.rst.kind with
    | .async => LatchReset.ofBool f.rst.resetVal
    | _ =>
      match f.rst.setKind with
      | .async => LatchReset.ofBool f.rst.setVal
      | _ => .undef

/-- Parse-elaborate-lower a `NetlistModule` directly to a well-formed `Aiger19` model. -/
def lowerNetlistToAiger19 (m : NetlistModule) (lib : CellLib) :
    Except String Aiger19 := do
  let lc ← lowerNetlist m lib
  lc.toAiger19

private theorem lowerNetlist_decompose {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc) :
    elaborateModule m lib = .ok (lc.elabNet, lc.trace) ∧
      lowerElabToAig lc.elabNet = .ok (lc.aig, lc.nextLits, lc.outLits) := by
  unfold lowerNetlist at h
  obtain ⟨⟨nl, report⟩, helab, h2⟩ := except_bind_ok h
  obtain ⟨⟨aig, nextLits, outLits⟩, hlow, h3⟩ := except_bind_ok h2
  rcases Except.ok.inj h3 with rfl
  rw [lowerElabToAigFast_eq] at hlow
  exact ⟨helab, hlow⟩

/-- Extract the underlying `checkElabWf` and `lowerElabToAig` witnesses from `lowerNetlist`. -/
theorem lowerNetlist_wf_parts {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc) :
    checkElabWf lc.elabNet = true ∧
      lowerElabToAig lc.elabNet = .ok (lc.aig, lc.nextLits, lc.outLits) :=
  let ⟨helab, hlow⟩ := lowerNetlist_decompose h
  ⟨(elaborateModule_checks helab).2.1, hlow⟩

/-- Soundness theorem for netlist lowering:
whenever `lowerNetlist m lib = .ok lc`, the lowered `Aig` is well-formed and evaluating
`lc.toSeqCircuit.nextState` and `lc.toSeqCircuit.outFn` agrees bit-for-bit with direct
gate-by-gate netlist evaluation (`evalNetlistNext true` and `evalNetlistOut`) for all
primary inputs and flop states. -/
theorem lower_step_sound (m : NetlistModule) (lib : CellLib) (lc : LoweredCircuit)
    (h : lowerNetlist m lib = .ok lc) :
    lc.aig.Wf ∧
    (∀ inp st, lc.toSeqCircuit.nextState inp st = evalNetlistNext true lc.elabNet inp st) ∧
    (∀ inp st, lc.toSeqCircuit.outFn inp st = evalNetlistOut lc.elabNet inp st) := by
  obtain ⟨hwf, hlow⟩ := lowerNetlist_wf_parts h
  have hs := lowerElabToAig_sound hwf hlow
  exact ⟨hs.1, fun inp st => funext (hs.2.1 inp st), fun inp st => funext (hs.2.2 inp st)⟩

private theorem stepVal_normalizeAndPair (acc : Array Bool) (p : UInt32 × UInt32) :
    Aig.stepVal acc (normalizeAndPair p) = Aig.stepVal acc p := by
  unfold normalizeAndPair Aig.stepVal
  by_cases h : p.1 ≤ p.2
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact congrArg acc.push (Bool.and_comm _ _)

private theorem foldl_stepVal_normalize (gs : List (UInt32 × UInt32)) (acc : Array Bool) :
    (gs.map normalizeAndPair).foldl Aig.stepVal acc = gs.foldl Aig.stepVal acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    change ((gs.map normalizeAndPair).foldl Aig.stepVal (Aig.stepVal acc (normalizeAndPair g))) = _
    rw [stepVal_normalizeAndPair]; exact ih _

private theorem aig_evalLit_congr_atoms {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (h : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l := by
  have hi : Aig.initVals g.A ρ1 = Aig.initVals g.A ρ2 := by
    unfold Aig.initVals
    congr 1; funext i
    by_cases h0 : i.val = 0
    · simp only [beq_iff_eq.mpr h0, ↓reduceIte]
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact h i.val (Nat.pos_of_ne_zero h0) (Nat.le_of_lt_succ i.isLt)
  unfold Aig.evalLit Aig.evalNode Aig.evalNodes; rw [hi]

private theorem encodeEnv_eq_aigEnv (nl : ElabNetlist)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ nl.piIds.size + nl.flops.size) :
    encodeEnv nl inp st n = AigerSeq.aigEnv inp st n := by
  unfold encodeEnv AigerSeq.aigEnv
  simp only [beq_false_of_ne (Nat.ne_of_gt h1), Bool.false_eq_true, ↓reduceIte]
  by_cases hpi : n - 1 < nl.piIds.size
  · have hpi2 : 1 ≤ n ∧ n ≤ nl.piIds.size := ⟨h1, Nat.le_of_pred_lt hpi⟩
    rw [dite_eq_left_of_eq_true (eq_true hpi), dite_eq_left_of_eq_true (eq_true hpi2)]
  · have hpiLt : nl.piIds.size + 1 ≤ n :=
      Nat.sub_add_cancel h1 ▸ Nat.add_le_add_right (Nat.le_of_not_lt hpi) 1
    have hpi2 : ¬ (1 ≤ n ∧ n ≤ nl.piIds.size) :=
      fun h => Nat.not_lt_of_ge h.2 (Nat.lt_of_succ_le hpiLt)
    have hfl1 : n - 1 - nl.piIds.size < nl.flops.size := by
      rw [Nat.sub_sub, Nat.add_comm 1]
      exact Nat.sub_lt_left_of_lt_add hpiLt (Nat.add_right_comm _ _ _ ▸ Nat.lt_succ_of_le h2)
    have hfl2 : nl.piIds.size + 1 ≤ n ∧ n ≤ nl.piIds.size + nl.flops.size := ⟨hpiLt, h2⟩
    rw [dite_eq_right_of_eq_false (eq_false hpi), dite_eq_right_of_eq_false (eq_false hpi2),
      dite_eq_left_of_eq_true (eq_true hfl1), dite_eq_left_of_eq_true (eq_true hfl2)]
    exact congrArg st (Fin.ext (by dsimp only; rw [Nat.sub_sub, Nat.add_comm 1]))

private theorem normalizeAndPair_le (p : UInt32 × UInt32) :
    (normalizeAndPair p).1.toNat ≤ (normalizeAndPair p).2.toNat := by
  unfold normalizeAndPair
  by_cases h : p.1 ≤ p.2
  · simp only [h, ↓reduceIte]; exact UInt32.le_iff_toNat_le.mp h
  · simp only [h, ↓reduceIte]
    exact Nat.le_of_not_le (fun hle => h (UInt32.le_iff_toNat_le.mpr hle))

private theorem normalizeAndPair_lsr1_lt {p : UInt32 × UInt32} {lim : Nat}
    (h1 : (p.1 >>> 1).toNat < lim) (h2 : (p.2 >>> 1).toNat < lim) :
    ((normalizeAndPair p).1 >>> 1).toNat < lim ∧ ((normalizeAndPair p).2 >>> 1).toNat < lim := by
  unfold normalizeAndPair
  by_cases h : p.1 ≤ p.2
  · simp only [h, ↓reduceIte]; exact ⟨h1, h2⟩
  · simp only [h, ↓reduceIte]; exact ⟨h2, h1⟩

private theorem nat_le_two_mul_add_one_of_div_lt {x M : Nat} (h : x / 2 < M + 1) :
    x ≤ 2 * M + 1 := by
  rw [← Nat.div_add_mod x 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h))
    (Nat.le_of_lt_succ (Nat.mod_lt x (by decide)))

private theorem toAiger19_ok_inv {lc : LoweredCircuit} {resets : Array LatchReset} {g19 : Aiger19}
    (h19 : lc.toAiger19 resets = .ok g19) :
    lc.elabNet.piIds.size + lc.elabNet.flops.size + lc.aig.nodes.size ≤ aigerMaxM ∧
    resets.size = lc.elabNet.flops.size ∧
    g19 = Aiger19.ofSeq
      { I := lc.elabNet.piIds.size, L := lc.elabNet.flops.size
      , O := lc.elabNet.poSigs.size, A := lc.aig.nodes.size
      , latchNext := lc.nextLits, latchReset := resets
      , outs := lc.outLits, ands := lc.aig.nodes.map normalizeAndPair } := by
  unfold LoweredCircuit.toAiger19 LoweredCircuit.toAigerSeq at h19
  dsimp only at h19
  by_cases hM : lc.elabNet.piIds.size + lc.elabNet.flops.size + lc.aig.nodes.size ≤ aigerMaxM
  · simp only [hM, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h19
    by_cases hRst : resets.size = lc.elabNet.flops.size
    · have hBne : (resets.size != lc.elabNet.flops.size) = false := by
        change (! (resets.size == lc.elabNet.flops.size)) = false
        rw [beq_iff_eq.mpr hRst]; rfl
      simp only [hBne, Bool.false_eq_true, ↓reduceIte, Except.map] at h19
      exact ⟨hM, hRst, (Except.ok.inj h19).symm⟩
    · have hBne : (resets.size != lc.elabNet.flops.size) = true := bne_iff_ne.mpr hRst
      simp only [hBne, ↓reduceIte, Except.map] at h19; cases h19
  · simp only [hM, decide_false, Bool.not_false, ↓reduceIte, Except.map] at h19; cases h19

private theorem aigerSeq_evalLit_eq_aig (nl : ElabNetlist) (g : Aig)
    (hAeq : g.A = nl.piIds.size + nl.flops.size)
    (resets : Array LatchReset) (nextLits outLits : Array UInt32)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) (l : UInt32) :
    let seq : AigerSeq :=
      { I := nl.piIds.size, L := nl.flops.size, O := nl.poSigs.size, A := g.nodes.size
      , latchNext := nextLits, latchReset := resets
      , outs := outLits, ands := g.nodes.map normalizeAndPair }
    seq.evalLit inp st l = g.evalLit (encodeEnv nl inp st) l := by
  have hEqNodes :
      ({ A := nl.piIds.size + nl.flops.size
       , nodes := g.nodes.map normalizeAndPair } : Aig).evalNodes (AigerSeq.aigEnv inp st) =
      g.evalNodes (AigerSeq.aigEnv inp st) := by
    unfold Aig.evalNodes
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map,
      foldl_stepVal_normalize, hAeq]
  change ({ A := nl.piIds.size + nl.flops.size
          , nodes := g.nodes.map normalizeAndPair } : Aig).evalLit (AigerSeq.aigEnv inp st) l = _
  have hEv : ({ A := nl.piIds.size + nl.flops.size
              , nodes := g.nodes.map normalizeAndPair } : Aig).evalLit (AigerSeq.aigEnv inp st) l =
      g.evalLit (AigerSeq.aigEnv inp st) l := by
    unfold Aig.evalLit Aig.evalNode; rw [hEqNodes]
  rw [hEv]
  exact (aig_evalLit_congr_atoms (fun n hn1 hn2 =>
    encodeEnv_eq_aigEnv nl inp st n hn1 (hAeq ▸ hn2)) l).symm

/-- Soundness of converting any verified `LoweredCircuit` to `Aiger19`. -/
theorem loweredCircuit_toAiger19_sound {lc : LoweredCircuit}
    (hwf : checkElabWf lc.elabNet = true)
    (hlow : lowerElabToAig lc.elabNet = .ok (lc.aig, lc.nextLits, lc.outLits))
    {resets : Array LatchReset} {g19 : Aiger19}
    (h19 : lc.toAiger19 resets = .ok g19) :
    g19.Wf ∧ g19.cons.size = 0 ∧
    g19.base.I = lc.elabNet.piIds.size ∧
    g19.base.L = lc.elabNet.flops.size ∧
    g19.base.O = lc.elabNet.poSigs.size ∧
    (∀ (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size)
        (hI : lc.elabNet.piIds.size = g19.base.I) (hL : lc.elabNet.flops.size = g19.base.L),
      (∀ i : Fin lc.elabNet.flops.size,
        g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
          (g19.base.latchNext.getD i.val 0) = evalNetlistNext true lc.elabNet inp st i) ∧
      (∀ j : Fin lc.elabNet.poSigs.size,
        g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
          (g19.base.outs.getD j.val 0) = evalNetlistOut lc.elabNet inp st j)) := by
  obtain ⟨hMle, hRstSz, rfl⟩ := toAiger19_ok_inv h19
  have hSnd := lowerElabToAig_sound hwf hlow
  have hLits := lowerElabToAig_lits_wf hwf hlow
  have hAeq := hLits.1
  let seq : AigerSeq :=
    { I := lc.elabNet.piIds.size, L := lc.elabNet.flops.size
    , O := lc.elabNet.poSigs.size, A := lc.aig.nodes.size
    , latchNext := lc.nextLits, latchReset := resets
    , outs := lc.outLits, ands := lc.aig.nodes.map normalizeAndPair }
  have hBaseWf : seq.Wf :=
    { m_le := hMle, latchNext_sz := hLits.2.1, latchReset_sz := hRstSz
    , outs_sz := hLits.2.2.1, ands_sz := Array.size_map
    , latchNext_bd := fun i hi => by
        have hlt := hLits.2.2.2.1 i hi
        rw [u32_lsr1_toNat, hAeq, Nat.add_right_comm] at hlt
        exact nat_le_two_mul_add_one_of_div_lt hlt
    , outs_bd := fun j hj => by
        have hlt := hLits.2.2.2.2 j hj
        rw [u32_lsr1_toNat, hAeq, Nat.add_right_comm] at hlt
        exact nat_le_two_mul_add_one_of_div_lt hlt
    , ands_wf := fun j hj => by
        have hj' : j < lc.aig.nodes.size := Array.size_map (f := normalizeAndPair) ▸ hj
        have hw := hSnd.1 j hj'
        rw [hAeq] at hw
        change (((lc.aig.nodes.map normalizeAndPair)[j]'hj).1 >>> 1).toNat < _ ∧
          (((lc.aig.nodes.map normalizeAndPair)[j]'hj).2 >>> 1).toNat < _ ∧ _
        rw [Array.getElem_map]
        have hlr := normalizeAndPair_lsr1_lt hw.1 hw.2
        exact ⟨hlr.1, hlr.2, normalizeAndPair_le lc.aig.nodes[j]⟩ }
  have hWf19 : (Aiger19.ofSeq seq).Wf :=
    { base_wf := hBaseWf
    , bad_bd := fun _ hi => absurd hi (Nat.not_lt_zero _)
    , cons_bd := fun _ hi => absurd hi (Nat.not_lt_zero _)
    , justice_bd := fun _ hi => absurd hi (Nat.not_lt_zero _)
    , fair_bd := fun _ hi => absurd hi (Nat.not_lt_zero _) }
  exact ⟨hWf19, rfl, rfl, rfl, rfl, fun inp st _ _ =>
    ⟨fun i => (aigerSeq_evalLit_eq_aig lc.elabNet lc.aig hAeq resets lc.nextLits lc.outLits
        inp st _).trans (hSnd.2.1 inp st i),
     fun j => (aigerSeq_evalLit_eq_aig lc.elabNet lc.aig hAeq resets lc.nextLits lc.outLits
        inp st _).trans (hSnd.2.2 inp st j)⟩⟩

/-- End-to-end soundness of `lowerNetlistToAiger19`: produces a well-formed `Aiger19` model
agreeing bit-for-bit with direct gate-by-gate netlist evaluation (`<= std3`). -/
theorem lowerNetlistToAiger19_sound (m : NetlistModule) (lib : CellLib) (g19 : Aiger19)
    (h : lowerNetlistToAiger19 m lib = .ok g19) :
    g19.Wf ∧ g19.cons.size = 0 ∧
    ∃ lc : LoweredCircuit, lowerNetlist m lib = .ok lc ∧
      g19.base.I = lc.elabNet.piIds.size ∧
      g19.base.L = lc.elabNet.flops.size ∧
      g19.base.O = lc.elabNet.poSigs.size ∧
      (∀ (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size)
          (hI : lc.elabNet.piIds.size = g19.base.I) (hL : lc.elabNet.flops.size = g19.base.L),
        (∀ i : Fin lc.elabNet.flops.size,
          g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
            (g19.base.latchNext.getD i.val 0) = evalNetlistNext true lc.elabNet inp st i) ∧
        (∀ j : Fin lc.elabNet.poSigs.size,
          g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
            (g19.base.outs.getD j.val 0) = evalNetlistOut lc.elabNet inp st j)) := by
  unfold lowerNetlistToAiger19 at h
  obtain ⟨lc, hlc, h19⟩ := except_bind_ok h
  obtain ⟨hwf, hlow⟩ := lowerNetlist_wf_parts hlc
  have hs := loweredCircuit_toAiger19_sound hwf hlow h19
  exact ⟨hs.1, hs.2.1, lc, hlc, hs.2.2⟩

/-- End-to-end scan-mux soundness under `se = false` tie-off: whenever `lowerNetlist m lib = .ok lc`
and flop `i` is fed by a scan-mux driver whose scan-enable evaluates to `false`, the lowered
`SeqCircuit.nextState` equals the exact non-scan flop transition reading `dSig` directly. -/
theorem lowerNetlist_scanOff_sound {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc)
    (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size)
    (i : Fin lc.elabNet.flops.size)
    (muxId : NetId) (seExpr siExpr : CombNetExpr) (dSig : NetSig)
    (hd : lc.elabNet.flops[i].dSig = .net muxId)
    (hDrv : { outId := muxId
            , expr := .ite seExpr siExpr (netSigToCombExpr dSig) } ∈ lc.elabNet.drivers)
    (hSeOff : seExpr.eval (evalDrivers (initEnv lc.elabNet inp st) lc.elabNet.drivers) = false) :
    lc.toSeqCircuit.nextState inp st i =
      evalFlopNext true (evalDrivers (initEnv lc.elabNet inp st) lc.elabNet.drivers)
        { lc.elabNet.flops[i] with dSig := dSig } (st i) := by
  have hs := lower_step_sound m lib lc h
  have htopo := (checkElabWf_parts (lowerNetlist_wf_parts h).1).2.2.2.2.2
  rw [congrFun (hs.2.1 inp st) i]
  exact evalFlopNext_scanMux_se_off true lc.elabNet htopo inp st muxId seExpr siExpr dSig
    lc.elabNet.flops[i] (st i) hd hDrv hSeOff

/-! ## 3. Explicit Async vs Sync Reset Distinction Theorems -/

/-- Under direct step evaluation when no active clock edge occurs (`clkActive = false`),
an asynchronous reset (`ResetKind.async`) overrides `curQ` while a synchronous reset
(`ResetKind.sync`) holds `curQ`. -/
theorem dff_arst_vs_srst_without_clock_edge (env : NetId → Bool)
    (dSig rstSig : NetSig) (qId : NetId) (enConds : List ElabEnable)
    (curQ rstVal activePol : Bool) (rc : NetSig) (pol : ClockPolarity)
    (hRst : rstSig.eval env = activePol) :
    let fArst : ElabFlop :=
      { instName := "u_arst", laneIdx := 0, qId := qId, dSig := dSig, enConds := enConds
      , rst := { kind := .async, sig? := some rstSig, active := activePol, resetVal := rstVal }
      , rootClock := rc, clkPol := pol }
    let fSrst : ElabFlop :=
      { fArst with instName := "u_srst", rst := { fArst.rst with kind := .sync } }
    evalFlopNext false env fArst curQ = rstVal ∧
      evalFlopNext false env fSrst curQ = curQ := by
  dsimp only [evalFlopNext]
  simp only [hRst, beq_self_eq_true, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
  exact ⟨trivial, trivial⟩

/-- When a flop sits behind a gated clock (`effEn = false`, e.g. `ICG_POS` with `EN = 0`)
and reset fires (`rstSig.eval env = activePol`), `ResetKind.async` (`DFF_ARST`) transitions
to `rstVal` whereas `ResetKind.sync` (`DFF_SRST`) retains `curQ` even on an active root
clock tick (`clkActive = true`). -/
theorem dff_arst_vs_srst_when_clock_gated (env : NetId → Bool)
    (dSig rstSig enSig : NetSig) (qId : NetId)
    (curQ rstVal activePol : Bool) (rc : NetSig) (pol : ClockPolarity)
    (hGated : enSig.eval env = false)
    (hRst : rstSig.eval env = activePol) :
    let gatedEn : ElabEnable := { enSig := enSig, enActive := true, teSig? := none }
    let fArst : ElabFlop :=
      { instName := "u_arst", laneIdx := 0, qId := qId, dSig := dSig, enConds := [gatedEn]
      , rst := { kind := .async, sig? := some rstSig, active := activePol, resetVal := rstVal }
      , rootClock := rc, clkPol := pol }
    let fSrst : ElabFlop :=
      { fArst with instName := "u_srst", rst := { fArst.rst with kind := .sync } }
    evalFlopNext true env fArst curQ = rstVal ∧
      evalFlopNext true env fSrst curQ = curQ := by
  dsimp only [evalFlopNext, List.all, ElabEnable.eval]
  simp only [hGated, hRst, beq_self_eq_true, ↓reduceIte,
    Bool.true_and, Bool.and_true, Bool.or_false]
  exact ⟨trivial, rfl⟩

/-- Strict single-clock-domain lowering: validates that all flops share one exact
`(rootClock, polarity)` pair (rejecting both multi-clock and mixed posedge/negedge modules). -/
def lowerNetlistSingleDomain (m : NetlistModule) (lib : CellLib) :
    Except String LoweredCircuit := do
  let (nl, report) ← elaborateModule m lib
  checkSingleClockDomain report
  let (aig, nextLits, outLits) ← lowerElabToAigFast nl
  .ok { elabNet := nl, trace := report, aig := aig, nextLits := nextLits, outLits := outLits }

/-- Every net in a lowered `LoweredCircuit` produced by `lowerNetlist` is guaranteed to be
explicitly driven (primary input, flop `Q`, or combinational driver — zero floating nets). -/
theorem lowerNetlist_allNetsDriven {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc) : checkAllNetsDriven lc.elabNet = true :=
  (elaborateModule_checks (lowerNetlist_decompose h).1).2.2

private theorem buildRawElabCore_trace_and_domain {m : NetlistModule} {lib : CellLib}
    {allowBB : Bool} {nl : ElabNetlist} {report : ClockTraceReport}
    (h : buildRawElabCore m lib allowBB false = .ok (nl, report)) :
    traceModuleClocks m lib = .ok report ∧ checkSingleClockDomain report = .ok () := by
  unfold buildRawElabCore at h
  obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h
  obtain ⟨rpt, h3, h⟩ := except_bind_ok h
  obtain ⟨_, hDom, h⟩ := except_bind_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨_, rfl⟩
  exact ⟨h3, hDom⟩

/-- Whenever `checkSingleClockDomain report = .ok ()`, every pair of traced flops in
`report.flops` shares the exact same `(rootClock, polarity)` clock domain. -/
theorem checkSingleClockDomain_pairwise {report : ClockTraceReport}
    (h : checkSingleClockDomain report = .ok ()) :
    ∀ f₁ ∈ report.flops, ∀ f₂ ∈ report.flops,
      f₁.rootClock = f₂.rootClock ∧ f₁.polarity = f₂.polarity := by
  unfold checkSingleClockDomain at h
  cases hFl : report.flops with
  | nil => intro _ hf; cases hf
  | cons f0 rest =>
    rw [hFl] at h; dsimp only at h
    cases hFind : rest.find? (fun f => f.rootClock != f0.rootClock || f.polarity != f0.polarity)
      with
    | some _ => rw [hFind] at h; cases h
    | none =>
      have hEq0 : ∀ f ∈ f0 :: rest, f.rootClock = f0.rootClock ∧ f.polarity = f0.polarity := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hRest
        · exact ⟨rfl, rfl⟩
        · have hFalse := List.find?_eq_none.mp hFind f hRest
          exact ⟨Classical.byContradiction fun hne =>
              hFalse ((Bool.or_eq_true _ _).mpr (Or.inl (bne_iff_ne.mpr hne))),
            Classical.byContradiction fun hne =>
              hFalse ((Bool.or_eq_true _ _).mpr (Or.inr (bne_iff_ne.mpr hne)))⟩
      intro f₁ hf₁ f₂ hf₂
      obtain ⟨r1, p1⟩ := hEq0 f₁ hf₁
      obtain ⟨r2, p2⟩ := hEq0 f₂ hf₂
      exact ⟨r1.trans r2.symm, p1.trans p2.symm⟩

/-- Every module accepted by `elaborateModule` produces `traceModuleClocks m lib = .ok report`
satisfying `checkSingleClockDomain report = .ok ()` (`<= std3`). -/
theorem elaborateModule_singleClockDomain {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModule m lib = .ok (nl, report)) :
    traceModuleClocks m lib = .ok report ∧ checkSingleClockDomain report = .ok () :=
  buildRawElabCore_trace_and_domain (elaborateModule_checks h).1

/-- Every module accepted by `lowerNetlist` satisfies `checkSingleClockDomain` (no mixed
`posedge` + `negedge` or multi-root clock collapse, `<= std3`). -/
theorem lowerNetlist_singleClockDomain {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc) : checkSingleClockDomain lc.trace = .ok () :=
  (elaborateModule_singleClockDomain (lowerNetlist_decompose h).1).2

private theorem elaborateModuleMultiClock_wf {m : NetlistModule} {lib : CellLib}
    {allowBB : Bool} {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModuleMultiClock m lib allowBB = .ok (nl, report)) :
    checkElabWf nl = true := by
  unfold elaborateModuleMultiClock at h
  cases hraw : buildRawElabCore m lib allowBB true with
  | error _ => rw [hraw] at h; cases h
  | ok p => rw [hraw] at h; exact (check_pair_ok h).2.1

/-- Soundness of strict single-clock-domain lowering `lowerNetlistSingleDomain` (`<= std3`). -/
theorem lowerNetlistSingleDomain_sound (m : NetlistModule) (lib : CellLib) (lc : LoweredCircuit)
    (h : lowerNetlistSingleDomain m lib = .ok lc) :
    checkSingleClockDomain lc.trace = .ok () ∧
    lc.aig.Wf ∧
    (∀ inp st, lc.toSeqCircuit.nextState inp st = evalNetlistNext true lc.elabNet inp st) ∧
    (∀ inp st, lc.toSeqCircuit.outFn inp st = evalNetlistOut lc.elabNet inp st) := by
  unfold lowerNetlistSingleDomain at h
  obtain ⟨⟨nl, report⟩, helab, h2⟩ := except_bind_ok h
  obtain ⟨_, hdom, h3⟩ := except_bind_ok h2
  obtain ⟨⟨aig, nextLits, outLits⟩, hlow, h4⟩ := except_bind_ok h3
  rcases Except.ok.inj h4 with rfl
  rw [lowerElabToAigFast_eq] at hlow
  have hs := lowerElabToAig_sound (elaborateModule_checks helab).2.1 hlow
  exact ⟨hdom, hs.1, fun inp st => funext (hs.2.1 inp st), fun inp st => funext (hs.2.2 inp st)⟩

/-- **Soundness of multi-clock domain lowering `lowerNetlistDomains` (`<= std3`):**
whenever `lowerNetlistDomains m lib allowBB = .ok ldc`, `ldc.aig.Wf` holds and `ldc.toSeqCircuit`
agrees bit-for-bit with `evalNetlistNextDomains` and `evalNetlistOut` across all domain tick
vectors `clkTicks`, primary inputs `inp`, and flop states `st`. -/
theorem lowerNetlistDomains_sound (m : NetlistModule) (lib : CellLib) (allowBB : Bool)
    (ldc : LoweredDomainCircuit) (h : lowerNetlistDomains m lib allowBB = .ok ldc) :
    ldc.aig.Wf ∧
    (∀ allIn st,
      let (clkTicks, inp) := ldc.splitTicksIn allIn
      ldc.toSeqCircuit.nextState allIn st =
        evalNetlistNextDomains ldc.elabNet ldc.domains clkTicks inp st) ∧
    (∀ allIn st,
      let (_, inp) := ldc.splitTicksIn allIn
      ldc.toSeqCircuit.outFn allIn st = evalNetlistOut ldc.elabNet inp st) := by
  unfold lowerNetlistDomains at h
  obtain ⟨⟨nl, report⟩, helab, h2⟩ := except_bind_ok h
  obtain ⟨⟨aig, nextLits, outLits⟩, hlow, h3⟩ := except_bind_ok h2
  rcases Except.ok.inj h3 with rfl
  have hs := lowerElabToAigDomains_sound (elaborateModuleMultiClock_wf helab) hlow
  exact ⟨hs.1,
    fun allIn st => funext (hs.2.1 (LoweredDomainCircuit.splitTicksIn _ allIn).1
      (LoweredDomainCircuit.splitTicksIn _ allIn).2 st),
    fun allIn st => funext (hs.2.2 (LoweredDomainCircuit.splitTicksIn _ allIn).1
      (LoweredDomainCircuit.splitTicksIn _ allIn).2 st)⟩

end

end LeanQbe.T.Examples.Cec.Netlist
