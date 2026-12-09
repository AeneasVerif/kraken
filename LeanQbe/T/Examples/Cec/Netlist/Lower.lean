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

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Elaboration State & Kahn Topological Sort -/

structure ElabState where
  netMap : Std.HashMap NetBit NetId := {}
  nextId : NetId := 0
  revNames : Array NetBit := #[]
  deriving Inhabited

def ElabState.internBit (st : ElabState) (nb : NetBit) : NetId × ElabState :=
  match st.netMap.get? nb with
  | some id => (id, st)
  | none =>
    let id := st.nextId
    (id, { netMap := st.netMap.insert nb id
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
               , revNames := st.revNames.push { name := s!"__internal_{id}", bit := 0 } })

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

def topoWorklistLoop (drvArr : Array CombNetDriver) (dependents : Array (List Nat)) :
    Nat → Nat → Array Nat → Array Nat → Array CombNetDriver → Array CombNetDriver
  | 0, _, _, _, out => out
  | rem + 1, qHead, indeg, queue, out =>
    if hq : qHead < queue.size then
      let i := queue[qHead]
      if hi : i < drvArr.size then
        let d := drvArr[i]
        let out' := out.push d
        let (indeg', queue') :=
          (dependents.getD d.outId []).foldl
            (fun (ig, qu) userIdx =>
              let cur := ig.getD userIdx 0
              if cur > 0 then
                let deg' := cur - 1
                let ig' := ig.set! userIdx deg'
                let qu' := if deg' == 0 then qu.push userIdx else qu
                (ig', qu')
              else
                (ig, qu))
            (indeg, queue)
        topoWorklistLoop drvArr dependents rem (qHead + 1) indeg' queue' out'
      else
        topoWorklistLoop drvArr dependents rem (qHead + 1) indeg queue out
    else
      out

/-- Total, linear `O(numNets + |drivers| + |edges|)` Kahn topological sort of
combinational drivers using array-indexed adjacency lists and an explicit worklist queue.
Rejects duplicate drivers, source overwrites, out-of-bounds targets, and cycles. -/
def topoSortDrivers (numNets : Nat) (sources : List NetId)
    (drivers : List CombNetDriver) : Except String (List CombNetDriver) := do
  let drvArr := drivers.toArray
  let nDrv := drvArr.size
  let mut isSource : Array Bool := Array.replicate numNets false
  for s in sources do
    if h : s < isSource.size then
      isSource := isSource.set s true h
  let mut driverOf : Array Nat := Array.replicate numNets nDrv
  for i in [0:nDrv] do
    if hi : i < nDrv then
      let outId := drvArr[i].outId
      if outId < numNets then
        if isSource.getD outId false then
          .error s!"combinational driver cannot overwrite source net id {outId}"
        else if driverOf.getD outId nDrv != nDrv then
          .error s!"multiple combinational drivers on net id {outId}"
        else
          driverOf := driverOf.set! outId i
      else
        .error s!"combinational driver output net id {outId} out of bounds ({numNets})"
  let mut dependents : Array (List Nat) := Array.replicate numNets []
  let mut indeg : Array Nat := Array.replicate nDrv 0
  for i in [0:nDrv] do
    if hi : i < nDrv then
      let d := drvArr[i]
      let mut deg := 0
      for dep in d.expr.deps do
        if dep < numNets then
          if driverOf.getD dep nDrv < nDrv then
            deg := deg + 1
            let prev := dependents.getD dep []
            dependents := dependents.set! dep (i :: prev)
      indeg := indeg.set! i deg
  let mut queue : Array Nat := Array.mkEmpty nDrv
  for i in [0:nDrv] do
    if indeg.getD i 0 == 0 then
      queue := queue.push i
  let out := topoWorklistLoop drvArr dependents (nDrv + 1) 0 indeg queue (Array.mkEmpty nDrv)
  if out.size < nDrv then
    .error "combinational cycle detected in netlist"
  else
    .ok out.toList

def collectModulePorts (m : NetlistModule) (decls : NetDeclTable)
    (st0 : ElabState) : Except String (Array NetId × Array NetSig × ElabState) := do
  let mut st := st0
  let mut piIds : Array NetId := #[]
  let mut poSigs : Array NetSig := #[]
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else
      m.ports
  for pName in portNames do
    match decls.get? pName with
    | none => .error s!"port `{pName}` in header has no direction declaration"
    | some d =>
      match d.dir with
      | none => .error s!"port `{pName}` lacks input/output direction"
      | some .inout => .error s!"inout port `{pName}` is not supported in 2-valued lowering"
      | some .input =>
        for b in d.indices do
          let (id, st') := st.internBit { name := pName, bit := b }
          st := st'
          piIds := piIds.push id
      | some .output =>
        for b in d.indices do
          let (id, st') := st.internBit { name := pName, bit := b }
          st := st'
          poSigs := poSigs.push (.net id)
  .ok (piIds, poSigs, st)

/-- Verify that all traced flops in `report` share a single root clock signal. -/
def checkSingleRootClock (report : ClockTraceReport) : Except String Unit :=
  match report.flops with
  | [] => .ok ()
  | f0 :: rest =>
    match rest.find? (fun f => f.rootClock != f0.rootClock) with
    | none => .ok ()
    | some fBad =>
      .error s!"multi-clock netlist `{report.moduleName}` has multiple root clocks \
({f0.rootClock.describe} on `{f0.instName}` vs {fBad.rootClock.describe} on `{fBad.instName}`); \
use multi-clock domain lowering (`lowerNetlistDomains`)"

/-- Strictly verify that all traced flops in `report` share a single `(rootClock, polarity)`
clock domain (rejecting both multiple root clocks and mixed posedge/negedge domains). -/
def checkSingleClockDomain (report : ClockTraceReport) : Except String Unit :=
  match report.flops with
  | [] => .ok ()
  | f0 :: rest =>
    match rest.find? (fun f => f.rootClock != f0.rootClock || f.polarity != f0.polarity) with
    | none => .ok ()
    | some fBad =>
      .error s!"multi-clock-domain netlist `{report.moduleName}` has mismatched (rootClock, pol) \
({f0.rootClock.describe}/{f0.polarity.describe} on `{f0.instName}` vs \
{fBad.rootClock.describe}/{fBad.polarity.describe} on `{fBad.instName}`); \
use `lowerNetlistDomains`"

/-- Verify in linear `O(numNets + |sources| + |drivers|)` time that every interned net
`0 .. st.nextId - 1` has either a primary-input / flop-`Q` source or a combinational driver,
reporting the exact `wireName[bit]` on any floating/undriven net. -/
def checkAllInternedDriven (st : ElabState) (sources : List NetId)
    (drivers : List CombNetDriver) : Except String Unit := do
  let n := st.nextId
  let mut covered : Array Bool := Array.replicate n false
  for s in sources do
    if h : s < covered.size then
      covered := covered.set s true h
  for d in drivers do
    if h : d.outId < covered.size then
      covered := covered.set d.outId true h
  for id in [0:n] do
    if !covered.getD id false then
      let nb := st.revNames.getD id { name := s!"__net_{id}", bit := 0 }
      .error s!"undriven or floating net `{nb.name}[{nb.bit}]`"

/-- Decidable specification that every net `id < nl.numNets` in an `ElabNetlist` is either
a primary input (`piIds`), a flip-flop state output (`flops.map qId`), or driven by a
combinational driver (`drivers`), ruling out silent-`false` floating nets. -/
def checkAllNetsDriven (nl : ElabNetlist) : Bool :=
  let piList := nl.piIds.toList
  let qList := nl.flops.toList.map (·.qId)
  let drvList := nl.drivers.map (·.outId)
  (List.range nl.numNets).all fun id =>
    piList.contains id || qList.contains id || drvList.contains id

def computeDrivenWitness (nl : ElabNetlist) (drvArr : Array CombNetDriver) : Array Nat :=
  Id.run do
    let nPi := nl.piIds.size
    let nFl := nl.flops.size
    let nDrv := drvArr.size
    let mut owners : Array Nat := Array.replicate nl.numNets (nPi + nFl + nDrv)
    for i in [0:nPi] do
      if hi : i < nPi then
        let id := nl.piIds[i]
        if h : id < owners.size then
          owners := owners.set id i h
    for j in [0:nFl] do
      if hj : j < nFl then
        let id := nl.flops[j].qId
        if h : id < owners.size then
          owners := owners.set id (nPi + j) h
    for k in [0:nDrv] do
      if hk : k < nDrv then
        let id := drvArr[k].outId
        if h : id < owners.size then
          owners := owners.set id (nPi + nFl + k) h
    return owners

def checkDrivenWitnessAt (nl : ElabNetlist) (drvArr : Array CombNetDriver)
    (owners : Array Nat) (id : Nat) : Bool :=
  let w := owners.getD id (nl.piIds.size + nl.flops.size + drvArr.size)
  if h1 : w < nl.piIds.size then
    nl.piIds[w] == id
  else if h2 : w - nl.piIds.size < nl.flops.size then
    nl.flops[w - nl.piIds.size].qId == id
  else if h3 : w - nl.piIds.size - nl.flops.size < drvArr.size then
    drvArr[w - nl.piIds.size - nl.flops.size].outId == id
  else
    false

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
  if !spec.transparent then
    .error s!"non-transparent latch `{cellType}` (`{instName}`) not supported"
  let fuel := drvMap.size + 2
  let enOrig ← traceResetSignalFast drvMap fuel {} enSig spec.enPol
  match enOrig.rootReset with
  | .const b =>
    if enOrig.pol.isActive b then
      .ok ()
    else
      .error s!"latch `{instName}` (`{cellType}`) enable `.{spec.enPin}` is tied inactive; \
opaque latches cannot lower to combinational pass-through"
  | .net _ =>
    match report.flops with
    | [] =>
      .error s!"latch `{instName}` (`{cellType}`) has dynamic enable `.{spec.enPin}` in an \
unclocked module; synchronous lowering requires constant-active enable or an active root clock"
    | f0 :: rest =>
      match traceClockSignalFast drvMap fuel {} enSig .posedge [] with
      | .error _ =>
        .error s!"latch `{instName}` (`{cellType}`) enable `.{spec.enPin}` is neither \
constant-active nor a valid clock signal"
      | .ok clkOrig =>
        let isNetClk := match clkOrig.rootClock with | .net _ => true | .const _ => false
        let clkMatches :=
          if allowMultiClock then
            (f0 :: rest).any (fun tf => tf.rootClock == clkOrig.rootClock)
          else
            (f0 :: rest).all (fun tf => tf.rootClock == clkOrig.rootClock)
        if isNetClk && clkOrig.enables.isEmpty && clkMatches then
          .ok ()
        else
          .error s!"latch `{instName}` (`{cellType}`) enable `.{spec.enPin}` must be \
constant-active or match the module's ungated root clock"

/-- Core raw elaboration parameterized by blackbox-oracle lifting and multi-clock mode.
When `allowBlackboxOracle = false`, any `.blackbox` instance with a connected output net is
rejected (eliminating silent-`false` default outputs); when `allowBlackboxOracle = true`, any
`.blackbox` output net colliding with a module primary input or another blackbox output in `piIds`
is rejected. When `allowMultiClock = false`, flops with distinct `(rootClock, polarity)` clock
domains (including mixed `posedge` + `negedge` on the same `rootClock`) are rejected. -/
def buildRawElabCore (m : NetlistModule) (lib : CellLib)
    (allowBlackboxOracle : Bool := false) (allowMultiClock : Bool := false) :
    Except String (ElabNetlist × ClockTraceReport) := do
  if m.isBlackbox then
    .error s!"cannot lower blackbox module `{m.name}` directly as a top-level circuit"
  let decls ← validateModuleDecls m
  let drvMap ← buildTraceDriverMap m lib
  let report ← traceModuleClocks m lib
  if !allowMultiClock then
    checkSingleClockDomain report
  let (piIds0, poSigs, st0) ← collectModulePorts m decls {}
  let mut piIds := piIds0
  let mut st := st0
  let mut drivers : Array CombNetDriver := #[]
  let mut flops : Array ElabFlop := #[]
  let mut blackboxes : Array BlackboxIface := #[]
  for a in m.assigns do
    let lhsSigs ← flattenExpr decls a.lhs
    let rhsSigs ← flattenExpr decls a.rhs
    if lhsSigs.length != rhsSigs.length then
      .error s!"assign width mismatch: LHS {lhsSigs.length} vs RHS {rhsSigs.length}"
    for (l, r) in lhsSigs.zip rhsSigs do
      match l with
      | .const _ => .error "cannot assign to constant"
      | .net lnb =>
        let (lid, st1) := st.internBit lnb
        let (rsig, st2) := st1.internSignal r
        st := st2
        drivers := drivers.push { outId := lid, expr := netSigToCombExpr rsig }
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | none => .error s!"unknown cell `{inst.cellType}` on `{inst.instName}`"
    | some (.comb spec) =>
      let mut pinMap : Std.HashMap String NetSig := {}
      for inPin in spec.inputs do
        let sig ← requirePortSignal decls inst.instName inst.conns inPin
        let (nsig, st') := st.internSignal sig
        st := st'
        pinMap := pinMap.insert inPin nsig
      for (outPin, cexpr) in spec.outputs do
        match ← findPortSignal? decls inst.conns outPin with
        | none => pure ()
        | some (.const _) =>
          .error s!"output port `.{outPin}` of `{inst.instName}` cannot drive constant"
        | some (.net outNb) =>
          let (oid, st') := st.internBit outNb
          st := st'
          let netExpr ← substCombExprPins pinMap cexpr
          drivers := drivers.push { outId := oid, expr := netExpr }
    | some (.latch spec) =>
      if !spec.transparent then
        .error s!"non-transparent latch `{inst.cellType}` (`{inst.instName}`) not supported"
      let dSig ← requirePortSignal decls inst.instName inst.conns spec.dPin
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
      validateTransparentLatchEnable drvMap report inst.cellType inst.instName spec enSig
        allowMultiClock
      let (dNSig, st1) := st.internSignal dSig
      let (_, st1b) := st1.internSignal enSig
      st := st1b
      let dExpr := netSigToCombExpr dNSig
      match ← findPortSignal? decls inst.conns spec.qPin with
      | none => pure ()
      | some (.const _) =>
        .error s!"latch `{inst.instName}` `.{spec.qPin}` cannot drive constant"
      | some (.net qNb) =>
        let (qId, st2) := st.internBit qNb
        st := st2
        drivers := drivers.push { outId := qId, expr := dExpr }
      match spec.qnPin with
      | none => pure ()
      | some qnP =>
        match ← findPortSignal? decls inst.conns qnP with
        | none => pure ()
        | some (.const _) =>
          .error s!"latch `{inst.instName}` `.{qnP}` cannot drive constant"
        | some (.net qnNb) =>
          let (qnId, st2) := st.internBit qnNb
          st := st2
          drivers := drivers.push { outId := qnId, expr := .not dExpr }
    | some (.icg spec) =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
      let teSig? ←
        match spec.tePin with
        | some tp => findPortSignal? decls inst.conns tp
        | none => .ok none
      let clkOrig ← traceClockSignalFast drvMap (drvMap.size + 2) {} clkSig spec.edgePol []
      let (rcNSig, st1) := st.internSignal clkOrig.rootClock
      let (_, st2) := st1.internSignal enSig
      let st3 := match teSig? with
        | none => st2
        | some ts => (st2.internSignal ts).2
      st := st3
      match ← findPortSignal? decls inst.conns spec.gclkPin with
      | none => pure ()
      | some (.const _) =>
        .error s!"ICG `{inst.instName}` output `.{spec.gclkPin}` cannot drive constant"
      | some (.net gNb) =>
        let (gid, st4) := st.internBit gNb
        st := st4
        drivers := drivers.push { outId := gid, expr := netSigToCombExpr rcNSig }
    | some (.dff _) => pure ()
    | some (.blackbox spec) =>
      for p in spec.ports do
        if p.dir == .input then
          for b in List.range p.width do
            let inSig ← requirePortSignal decls inst.instName inst.conns p.name b p.width
            let (_, st') := st.internSignal inSig
            st := st'
        else if p.dir == .output then
          for b in List.range p.width do
            match ← findPortSignal? decls inst.conns p.name b p.width with
            | none => pure ()
            | some (.const _) =>
              .error s!"blackbox `{inst.instName}` `.{p.name}[{b}]` cannot drive constant"
            | some (.net outNb) =>
              if allowBlackboxOracle then
                let (oid, st') := st.internBit outNb
                st := st'
                if piIds.contains oid then
                  .error s!"blackbox `{inst.instName}` `.{p.name}[{b}]` collides with \
primary input or another blackbox output `{outNb.name}[{outNb.bit}]`"
                else
                  piIds := piIds.push oid
              else
                .error s!"blackbox `{inst.instName}` (`{inst.cellType}`) drives connected \
output `.{p.name}[{b}]` on `{outNb.name}[{outNb.bit}]`; flat lowering rejects silent-false \
blackbox outputs (use RModule blackbox composition or oracle-PI lifting)"
      let nIn := spec.ports.foldl (fun acc p =>
        if p.dir == .input then acc + p.width else acc) 0
      let nOut := spec.ports.foldl (fun acc p =>
        if p.dir == .output then acc + p.width else acc) 0
      blackboxes := blackboxes.push { nIn := nIn, nOut := nOut }
  for tf in report.flops do
    let (qId, st1) := st.internBit tf.qBit
    let (dSig, st2) := st1.internSignal tf.dSig
    let (rcSig, st3) := st2.internSignal tf.rootClock
    st := st3
    let effDSig : NetSig ←
      match tf.scanNet with
      | none => .ok dSig
      | some (seSig, sePol, siSig) =>
        let (seNSig, st4) := st.internSignal seSig
        let (siNSig, st5) := st4.internSignal siSig
        st := st5
        let seActive := sePol.activeBool
        match seNSig with
        | .const b =>
          if b == seActive then .ok siNSig else .ok dSig
        | .net seId =>
          let (muxId, st6) := st.allocFresh
          st := st6
          let seExpr : CombNetExpr := if seActive then .net seId else .not (.net seId)
          drivers := drivers.push
            { outId := muxId
            , expr := .ite seExpr (netSigToCombExpr siNSig) (netSigToCombExpr dSig) }
          .ok (.net muxId)
    let mut enConds : Array ElabEnable := #[]
    for ec in tf.effEnables do
      let (eSig, st4) := st.internSignal ec.enSig
      let (teSig?, st5) ←
        match ec.teSig? with
        | none => .ok (none, st4)
        | some ts =>
          let (ts', st5) := st4.internSignal ts
          .ok (some ts', st5)
      st := st5
      enConds := enConds.push
        { enSig := eSig, enActive := ec.enPol.activeBool, teSig? := teSig? }
    let rstBase : ElabReset ←
      match tf.resetNet with
      | none => .ok { kind := tf.resetKind }
      | some (rSig, rPol, rVal) =>
        let (rnSig, st4) := st.internSignal rSig
        st := st4
        .ok
          { kind := tf.resetKind
          , sig? := some rnSig
          , active := rPol.activeBool
          , resetVal := rVal }
    let rst : ElabReset ←
      match tf.presetNet with
      | none => .ok { rstBase with setKind := tf.presetKind }
      | some (pSig, pPol, pVal) =>
        let (pnSig, st4) := st.internSignal pSig
        st := st4
        .ok
          { rstBase with
            setKind := tf.presetKind
            setSig? := some pnSig
            setActive := pPol.activeBool
            setVal := pVal }
    match tf.qnBit with
    | none => pure ()
    | some qnNb =>
      let (qnId, st4) := st.internBit qnNb
      st := st4
      drivers := drivers.push { outId := qnId, expr := .not (.net qId) }
    let ef : ElabFlop :=
      { instName := tf.instName
      , laneIdx := tf.laneIdx
      , qId := qId
      , dSig := effDSig
      , enConds := enConds.toList
      , rst := rst
      , rootClock := rcSig
      , clkPol := tf.polarity }
    flops := flops.push ef
  let sources := piIds.toList ++ flops.toList.map (·.qId)
  checkAllInternedDriven st sources drivers.toList
  let sortedDrivers ← topoSortDrivers st.nextId sources drivers.toList
  .ok
    ({ numNets := st.nextId
     , piIds := piIds
     , poSigs := poSigs
     , flops := flops
     , drivers := sortedDrivers
     , blackboxes := blackboxes.toList }, report)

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

private theorem checkDrivenWitnessAt_sound (nl : ElabNetlist) (owners : Array Nat) (id : Nat)
    (hw : checkDrivenWitnessAt nl nl.drivers.toArray owners id = true) :
    (nl.piIds.toList.contains id || (nl.flops.toList.map (·.qId)).contains id ||
      (nl.drivers.map (·.outId)).contains id) = true := by
  unfold checkDrivenWitnessAt at hw
  generalize owners.getD id (nl.piIds.size + nl.flops.size + nl.drivers.toArray.size) = w at hw
  dsimp only at hw
  split at hw
  · next h1 =>
    have hEq : nl.piIds[w]'h1 = id := beq_iff_eq.mp hw
    have hMem : id ∈ nl.piIds.toList := hEq ▸ Array.getElem_mem_toList h1
    rw [List.contains_iff_mem.mpr hMem]
    rfl
  · split at hw
    · next h2 =>
      have hEq : (nl.flops[w - nl.piIds.size]'h2).qId = id := beq_iff_eq.mp hw
      have hMemF : (nl.flops[w - nl.piIds.size]'h2) ∈ nl.flops.toList :=
        Array.getElem_mem_toList h2
      have hMem : id ∈ nl.flops.toList.map (·.qId) := hEq ▸ List.mem_map_of_mem hMemF
      rw [List.contains_iff_mem.mpr hMem]
      cases nl.piIds.toList.contains id <;> rfl
    · split at hw
      · next h3 =>
        let k := w - nl.piIds.size - nl.flops.size
        have hEq : (nl.drivers.toArray[k]'h3).outId = id := beq_iff_eq.mp hw
        have hMemD : (nl.drivers.toArray[k]'h3) ∈ nl.drivers := by
          simp
        have hMem : id ∈ nl.drivers.map (·.outId) := hEq ▸ List.mem_map_of_mem hMemD
        rw [List.contains_iff_mem.mpr hMem]
        cases nl.piIds.toList.contains id <;>
          cases (nl.flops.toList.map (·.qId)).contains id <;> rfl
      · cases hw

/-- Witness-checked linear `checkAllNetsDrivenFast` implies `checkAllNetsDriven` (`<= std3`). -/
theorem checkAllNetsDrivenFast_implies_checkAllNetsDriven (nl : ElabNetlist)
    (h : checkAllNetsDrivenFast nl = true) : checkAllNetsDriven nl = true := by
  unfold checkAllNetsDrivenFast at h
  unfold checkAllNetsDriven
  rw [List.all_eq_true] at h ⊢
  intro id hid
  exact checkDrivenWitnessAt_sound nl _ id (h id hid)

/-- Every in-bounds net of a `checkAllNetsDriven` netlist is explicitly owned by a primary
input, a flip-flop `Q`, or a combinational driver (zero silent-`false` floating nets). -/
theorem allNetsDriven_no_floating {nl : ElabNetlist}
    (h : checkAllNetsDriven nl = true) (id : NetId) (hid : id < nl.numNets) :
    id ∈ nl.piIds.toList ∨ id ∈ nl.flops.toList.map (·.qId) ∨
      id ∈ nl.drivers.map (·.outId) := by
  unfold checkAllNetsDriven at h
  have hMem : id ∈ List.range nl.numNets := List.mem_range.mpr hid
  have hId := List.all_eq_true.mp h id hMem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hId
  rcases hId with (hPi | hQ) | hDrv
  · exact Or.inl hPi
  · exact Or.inr (Or.inl hQ)
  · exact Or.inr (Or.inr hDrv)

private theorem elaborateModule_wf {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModule m lib = .ok (nl, report)) : checkElabWf nl = true := by
  unfold elaborateModule at h
  cases hraw : buildRawElab m lib with
  | error e => simp [hraw] at h
  | ok p =>
    simp only [hraw] at h
    split at h
    · next hwf =>
      simp only [Bool.and_eq_true] at hwf
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact checkElabWfFast_implies_checkElabWf p.1 hwf.1
    · simp at h

private theorem elaborateModule_allDriven {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModule m lib = .ok (nl, report)) : checkAllNetsDriven nl = true := by
  unfold elaborateModule at h
  cases hraw : buildRawElab m lib with
  | error e => simp [hraw] at h
  | ok p =>
    simp only [hraw] at h
    split at h
    · next hwf =>
      simp only [Bool.and_eq_true] at hwf
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact checkAllNetsDrivenFast_implies_checkAllNetsDriven p.1 hwf.2
    · simp at h

/-! ## 2. Lowered Circuit & Soundness Theorem -/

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
  .ok
    { elabNet := nl
    , trace := report
    , aig := aig
    , nextLits := nextLits
    , outLits := outLits }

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
  unfold lowerNetlist at h
  cases helab : elaborateModule m lib with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind, lowerElabToAigFast_eq] at h
    have hwfCheck : checkElabWf er.1 = true := elaborateModule_wf helab
    cases hlow : lowerElabToAig er.1 with
    | error e => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      rcases res with ⟨aig, nextLits, outLits⟩
      subst h
      have hs := lowerElabToAig_sound hwfCheck hlow
      refine ⟨hs.1, ?_, ?_⟩
      · intro inp st
        funext i
        exact hs.2.1 inp st i
      · intro inp st
        funext j
        exact hs.2.2 inp st j

/-- Extract the underlying `checkElabWf` and `lowerElabToAig` witnesses from `lowerNetlist`. -/
theorem lowerNetlist_wf_parts {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc) :
    checkElabWf lc.elabNet = true ∧
      lowerElabToAig lc.elabNet = .ok (lc.aig, lc.nextLits, lc.outLits) := by
  unfold lowerNetlist at h
  cases helab : elaborateModule m lib with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind, lowerElabToAigFast_eq] at h
    have hwf := elaborateModule_wf helab
    cases hlow : lowerElabToAig er.1 with
    | error e => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      rcases res with ⟨aig, nextLits, outLits⟩
      subst h
      exact ⟨hwf, hlow⟩

/-! ## 2b. Verified Lowering to Binary `AigerSeq` / `Aiger19` -/

/-- Canonicalize an AND gate operand pair so `l ≤ r` (required by `AigerSeq.Wf`). -/
def normalizeAndPair (p : UInt32 × UInt32) : UInt32 × UInt32 :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Default `LatchReset` array (`.undef` for every flop, matching unconstrained initial
state in `LoweredCircuit.toSeqCircuit`). -/
def ElabNetlist.defaultLatchResets (nl : ElabNetlist) : Array LatchReset :=
  Array.replicate nl.flops.size .undef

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
      { I := I
      , L := L
      , O := O
      , A := A
      , latchNext := lc.nextLits
      , latchReset := resets
      , outs := lc.outLits
      , ands := lc.aig.nodes.map normalizeAndPair }

/-- Convert a `LoweredCircuit` directly to a 5-field `Aiger19` model. -/
def LoweredCircuit.toAiger19 (lc : LoweredCircuit)
    (resets : Array LatchReset := lc.elabNet.defaultLatchResets) :
    Except String Aiger19 :=
  (lc.toAigerSeq resets).map Aiger19.ofSeq

/-- Parse-elaborate-lower a `NetlistModule` directly to a well-formed `Aiger19` model. -/
def lowerNetlistToAiger19 (m : NetlistModule) (lib : CellLib) :
    Except String Aiger19 := do
  let lc ← lowerNetlist m lib
  lc.toAiger19

private theorem stepVal_normalizeAndPair (acc : Array Bool) (p : UInt32 × UInt32) :
    Aig.stepVal acc (normalizeAndPair p) = Aig.stepVal acc p := by
  unfold normalizeAndPair Aig.stepVal
  split
  · rfl
  · simp [Bool.and_comm]

private theorem foldl_stepVal_normalize (gs : List (UInt32 × UInt32)) (acc : Array Bool) :
    (gs.map normalizeAndPair).foldl Aig.stepVal acc = gs.foldl Aig.stepVal acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons, stepVal_normalizeAndPair]
    exact ih _

private theorem aig_evalLit_congr_atoms {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (h : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l := by
  have hi : Aig.initVals g.A ρ1 = Aig.initVals g.A ρ2 := by
    unfold Aig.initVals
    congr 1
    funext i
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact h i.val (by omega) (by omega)
  simp only [Aig.evalLit, Aig.evalNode, Aig.evalNodes, hi]

private theorem encodeEnv_eq_aigEnv (nl : ElabNetlist)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ nl.piIds.size + nl.flops.size) :
    encodeEnv nl inp st n = AigerSeq.aigEnv inp st n := by
  unfold encodeEnv AigerSeq.aigEnv
  have hne0 : (n == 0) = false := beq_false_of_ne (by omega : n ≠ 0)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  by_cases hpi : n - 1 < nl.piIds.size
  · have hpi2 : 1 ≤ n ∧ n ≤ nl.piIds.size := ⟨h1, by omega⟩
    simp only [hpi, hpi2, ↓reduceDIte, and_self]
  · have hpi2 : ¬ (1 ≤ n ∧ n ≤ nl.piIds.size) := by omega
    have hfl1 : n - 1 - nl.piIds.size < nl.flops.size := by omega
    have hfl2 : nl.piIds.size + 1 ≤ n ∧ n ≤ nl.piIds.size + nl.flops.size := by omega
    simp only [hpi, hpi2, hfl1, hfl2, ↓reduceDIte, and_self]
    exact congrArg st (Fin.ext (by dsimp; omega))

private theorem normalizeAndPair_le (p : UInt32 × UInt32) :
    (normalizeAndPair p).1.toNat ≤ (normalizeAndPair p).2.toNat := by
  unfold normalizeAndPair
  split
  · next hle => exact UInt32.le_iff_toNat_le.mp hle
  · next hgt =>
    have hnot : ¬ (p.1.toNat ≤ p.2.toNat) := fun h => hgt (UInt32.le_iff_toNat_le.mpr h)
    dsimp only
    omega

private theorem normalizeAndPair_lsr1_lt {p : UInt32 × UInt32} {lim : Nat}
    (h1 : (p.1 >>> 1).toNat < lim) (h2 : (p.2 >>> 1).toNat < lim) :
    ((normalizeAndPair p).1 >>> 1).toNat < lim ∧ ((normalizeAndPair p).2 >>> 1).toNat < lim := by
  unfold normalizeAndPair
  split
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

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
  unfold LoweredCircuit.toAiger19 LoweredCircuit.toAigerSeq at h19
  dsimp only at h19
  split at h19
  · simp [Except.map] at h19
  · next hM =>
    split at h19
    · simp [Except.map] at h19
    · next hRst =>
      simp only [Except.map, Except.ok.injEq] at h19
      subst h19
      have hMle : lc.elabNet.piIds.size + lc.elabNet.flops.size + lc.aig.nodes.size ≤
          aigerMaxM := by simpa using hM
      have hRstSz : resets.size = lc.elabNet.flops.size := by simpa using hRst
      have hSnd := lowerElabToAig_sound hwf hlow
      have hLits := lowerElabToAig_lits_wf hwf hlow
      have hAigWf := hSnd.1
      have hAeq := hLits.1
      let seq : AigerSeq :=
        { I := lc.elabNet.piIds.size
        , L := lc.elabNet.flops.size
        , O := lc.elabNet.poSigs.size
        , A := lc.aig.nodes.size
        , latchNext := lc.nextLits
        , latchReset := resets
        , outs := lc.outLits
        , ands := lc.aig.nodes.map normalizeAndPair }
      have hMval : seq.M =
          lc.elabNet.piIds.size + lc.elabNet.flops.size + lc.aig.nodes.size := rfl
      have hBaseWf : seq.Wf :=
        { m_le := by unfold aigerMaxM at hMle; exact hMle
        , latchNext_sz := hLits.2.1
        , latchReset_sz := hRstSz
        , outs_sz := hLits.2.2.1
        , ands_sz := by simp [seq]
        , latchNext_bd := fun i hi => by
            have hlt := hLits.2.2.2.1 i hi
            rw [u32_lsr1_toNat, hAeq] at hlt
            rw [hMval]; dsimp only [seq]; omega
        , outs_bd := fun j hj => by
            have hlt := hLits.2.2.2.2 j hj
            rw [u32_lsr1_toNat, hAeq] at hlt
            rw [hMval]; dsimp only [seq]; omega
        , ands_wf := fun j hj => by
            have hj' : j < lc.aig.nodes.size := by simpa [seq] using hj
            have hw := hAigWf j hj'
            rw [hAeq] at hw
            simp only [seq, Array.getElem_map]
            have hlr := normalizeAndPair_lsr1_lt hw.1 hw.2
            exact ⟨hlr.1, hlr.2, normalizeAndPair_le lc.aig.nodes[j]⟩ }
      have hWf19 : (Aiger19.ofSeq seq).Wf :=
        { base_wf := hBaseWf
        , bad_bd := fun _ hi => by simp [Aiger19.ofSeq] at hi
        , cons_bd := fun _ hi => by simp [Aiger19.ofSeq] at hi
        , justice_bd := fun _ hi => by simp [Aiger19.ofSeq] at hi
        , fair_bd := fun _ hi => by simp [Aiger19.ofSeq] at hi }
      refine ⟨hWf19, rfl, rfl, rfl, rfl, fun inp st hI hL => ?_⟩
      have hNormEval : ∀ (l : UInt32),
          (Aiger19.ofSeq seq).base.evalLit (Bits.cast hI inp) (Bits.cast hL st) l =
            lc.aig.evalLit (encodeEnv lc.elabNet inp st) l := by
        intro l
        have hCastI : Bits.cast hI inp = inp := rfl
        have hCastL : Bits.cast hL st = st := rfl
        rw [hCastI, hCastL]
        unfold AigerSeq.evalLit AigerSeq.toAig Aiger19.ofSeq
        dsimp only
        have hEqNodes :
            ({ A := lc.elabNet.piIds.size + lc.elabNet.flops.size
             , nodes := lc.aig.nodes.map normalizeAndPair } : Aig).evalNodes
              (AigerSeq.aigEnv inp st) =
            lc.aig.evalNodes (AigerSeq.aigEnv inp st) := by
          unfold Aig.evalNodes
          rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map,
            foldl_stepVal_normalize, hAeq]
        have hEv : ({ A := lc.elabNet.piIds.size + lc.elabNet.flops.size
                    , nodes := lc.aig.nodes.map normalizeAndPair } : Aig).evalLit
            (AigerSeq.aigEnv inp st) l = lc.aig.evalLit (AigerSeq.aigEnv inp st) l := by
          simp only [Aig.evalLit, Aig.evalNode, hEqNodes]
        rw [hEv]
        exact (aig_evalLit_congr_atoms (fun n hn1 hn2 =>
          encodeEnv_eq_aigEnv lc.elabNet inp st n hn1 (by rw [← hAeq]; exact hn2)) l).symm
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [hNormEval]; exact hSnd.2.1 inp st i
      · rw [hNormEval]; exact hSnd.2.2 inp st j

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
  cases hlc : lowerNetlist m lib with
  | error e => simp [hlc, bind, Except.bind] at h
  | ok lc =>
    simp only [hlc, bind, Except.bind] at h
    have ⟨hwf, hlow⟩ := lowerNetlist_wf_parts hlc
    have hs := loweredCircuit_toAiger19_sound hwf hlow h
    exact ⟨hs.1, hs.2.1, lc, rfl, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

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
  have hwf := (lowerNetlist_wf_parts h).1
  have htopo := (checkElabWf_parts hwf).2.2.2.2.2
  have hNext := congrFun (hs.2.1 inp st) i
  rw [hNext]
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
  simp [evalFlopNext, hRst]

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
  simp [evalFlopNext, ElabEnable.eval, hGated, hRst]

/-- Strict single-clock-domain lowering: validates that all flops share one exact
`(rootClock, polarity)` pair (rejecting both multi-clock and mixed posedge/negedge modules). -/
def lowerNetlistSingleDomain (m : NetlistModule) (lib : CellLib) :
    Except String LoweredCircuit := do
  let (nl, report) ← elaborateModule m lib
  checkSingleClockDomain report
  let (aig, nextLits, outLits) ← lowerElabToAigFast nl
  .ok
    { elabNet := nl
    , trace := report
    , aig := aig
    , nextLits := nextLits
    , outLits := outLits }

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
  (fun d => v ⟨d.val, by omega⟩, fun i => v ⟨ldc.domains.size + i.val, by omega⟩)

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
    { elabNet := nl
    , trace := report
    , domains := domains
    , aig := aig
    , nextLits := nextLits
    , outLits := outLits }

end

public section

/-- Every net in a lowered `LoweredCircuit` produced by `lowerNetlist` is guaranteed to be
explicitly driven (primary input, flop `Q`, or combinational driver — zero floating nets). -/
theorem lowerNetlist_allNetsDriven {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc) : checkAllNetsDriven lc.elabNet = true := by
  unfold lowerNetlist at h
  cases helab : elaborateModule m lib with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind] at h
    have hd := elaborateModule_allDriven helab
    cases hlow : lowerElabToAigFast er.1 with
    | error e => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      rcases res with ⟨aig, nextLits, outLits⟩
      subst h
      exact hd

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem buildRawElabCore_trace_and_domain {m : NetlistModule} {lib : CellLib}
    {allowBB : Bool} {nl : ElabNetlist} {report : ClockTraceReport}
    (h : buildRawElabCore m lib allowBB false = .ok (nl, report)) :
    traceModuleClocks m lib = .ok report ∧ checkSingleClockDomain report = .ok () := by
  unfold buildRawElabCore at h
  by_cases hbb : m.isBlackbox = true
  · simp [hbb, bind, Except.bind] at h
  · simp only [hbb, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    cases h1 : validateModuleDecls m with
    | error _ => simp [h1] at h
    | ok decls =>
      simp only [h1] at h
      cases h2 : buildTraceDriverMap m lib with
      | error _ => simp [h2] at h
      | ok drvMap =>
        simp only [h2] at h
        cases h3 : traceModuleClocks m lib with
        | error _ => simp [h3] at h
        | ok rpt =>
          simp only [h3, Bool.not_false, ↓reduceIte] at h
          cases hDom : checkSingleClockDomain rpt with
          | error _ => simp [hDom] at h
          | ok u =>
            simp only [hDom] at h
            cases h4 : collectModulePorts m decls {} with
            | error _ => simp [h4] at h
            | ok ports =>
              simp only [h4] at h
              obtain ⟨_, _, h⟩ := except_bind_ok (f := fun _ => _) h
              obtain ⟨_, _, h⟩ := except_bind_ok (f := fun _ => _) h
              obtain ⟨_, _, h⟩ := except_bind_ok (f := fun _ => _) h
              obtain ⟨_, _, h⟩ := except_bind_ok (f := fun _ => _) h
              obtain ⟨_, _, h⟩ := except_bind_ok (f := fun _ => _) h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              exact ⟨rfl, hDom⟩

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
    rw [hFl] at h
    dsimp only at h
    cases hFind : rest.find? (fun f => f.rootClock != f0.rootClock || f.polarity != f0.polarity)
      with
    | some fBad => rw [hFind] at h; cases h
    | none =>
      have hEq0 : ∀ f ∈ f0 :: rest, f.rootClock = f0.rootClock ∧ f.polarity = f0.polarity := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hRest
        · exact ⟨rfl, rfl⟩
        · have hFalse := List.find?_eq_none.mp hFind f hRest
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hFalse
          exact hFalse
      intro f₁ hf₁ f₂ hf₂
      obtain ⟨r1, p1⟩ := hEq0 f₁ hf₁
      obtain ⟨r2, p2⟩ := hEq0 f₂ hf₂
      exact ⟨r1.trans r2.symm, p1.trans p2.symm⟩

/-- Every module accepted by `elaborateModule` produces `traceModuleClocks m lib = .ok report`
satisfying `checkSingleClockDomain report = .ok ()` (`<= std3`). -/
theorem elaborateModule_singleClockDomain {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModule m lib = .ok (nl, report)) :
    traceModuleClocks m lib = .ok report ∧ checkSingleClockDomain report = .ok () := by
  unfold elaborateModule buildRawElab at h
  cases hraw : buildRawElabCore m lib false false with
  | error _ => simp [hraw] at h
  | ok p =>
    simp only [hraw] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact buildRawElabCore_trace_and_domain hraw
    · simp at h

/-- Every module accepted by `lowerNetlist` satisfies `checkSingleClockDomain` (no mixed
`posedge` + `negedge` or multi-root clock collapse, `<= std3`). -/
theorem lowerNetlist_singleClockDomain {m : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (h : lowerNetlist m lib = .ok lc) : checkSingleClockDomain lc.trace = .ok () := by
  unfold lowerNetlist at h
  cases helab : elaborateModule m lib with
  | error _ => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind] at h
    have hDom := (elaborateModule_singleClockDomain helab).2
    cases hlow : lowerElabToAigFast er.1 with
    | error _ => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      rcases res with ⟨aig, nextLits, outLits⟩
      subst h
      exact hDom

private theorem elaborateModuleMultiClock_wf {m : NetlistModule} {lib : CellLib}
    {allowBB : Bool} {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModuleMultiClock m lib allowBB = .ok (nl, report)) :
    checkElabWf nl = true := by
  unfold elaborateModuleMultiClock at h
  cases hraw : buildRawElabCore m lib allowBB true with
  | error e => simp [hraw] at h
  | ok p =>
    simp only [hraw] at h
    split at h
    · next hwf =>
      simp only [Bool.and_eq_true] at hwf
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact checkElabWfFast_implies_checkElabWf p.1 hwf.1
    · simp at h

/-- Soundness of strict single-clock-domain lowering `lowerNetlistSingleDomain` (`<= std3`). -/
theorem lowerNetlistSingleDomain_sound (m : NetlistModule) (lib : CellLib) (lc : LoweredCircuit)
    (h : lowerNetlistSingleDomain m lib = .ok lc) :
    checkSingleClockDomain lc.trace = .ok () ∧
    lc.aig.Wf ∧
    (∀ inp st, lc.toSeqCircuit.nextState inp st = evalNetlistNext true lc.elabNet inp st) ∧
    (∀ inp st, lc.toSeqCircuit.outFn inp st = evalNetlistOut lc.elabNet inp st) := by
  unfold lowerNetlistSingleDomain at h
  cases helab : elaborateModule m lib with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind] at h
    cases hdom : checkSingleClockDomain er.2 with
    | error e => simp [hdom] at h
    | ok u =>
      simp only [hdom, lowerElabToAigFast_eq] at h
      have hwfCheck : checkElabWf er.1 = true := elaborateModule_wf helab
      cases hlow : lowerElabToAig er.1 with
      | error e => simp [hlow] at h
      | ok res =>
        simp only [hlow, Except.ok.injEq] at h
        rcases res with ⟨aig, nextLits, outLits⟩
        subst h
        have hs := lowerElabToAig_sound hwfCheck hlow
        refine ⟨hdom, hs.1, ?_, ?_⟩
        · intro inp st; funext i; exact hs.2.1 inp st i
        · intro inp st; funext j; exact hs.2.2 inp st j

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
  cases helab : elaborateModuleMultiClock m lib allowBB with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind] at h
    have hwfCheck : checkElabWf er.1 = true := elaborateModuleMultiClock_wf helab
    cases hlow : lowerElabToAigDomains er.1 er.1.clockDomains with
    | error e => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      rcases res with ⟨aig, nextLits, outLits⟩
      subst h
      have hs := lowerElabToAigDomains_sound hwfCheck hlow
      refine ⟨hs.1, fun allIn st => ?_, fun allIn st => ?_⟩
      · funext i
        exact hs.2.1 (LoweredDomainCircuit.splitTicksIn _ allIn).1
          (LoweredDomainCircuit.splitTicksIn _ allIn).2 st i
      · funext j
        exact hs.2.2 (LoweredDomainCircuit.splitTicksIn _ allIn).1
          (LoweredDomainCircuit.splitTicksIn _ allIn).2 st j

end

end LeanQbe.T.Examples.Cec.Netlist
