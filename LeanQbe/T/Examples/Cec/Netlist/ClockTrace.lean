/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells

/-!
# Cycle-Safe Clock-Tree & Reset-Polarity Tracer (`Cec.Netlist.ClockTrace`)

Traces clock and reset paths backward from every flip-flop lane through `assign`
aliases, combinational buffers/inverters (`BUF`/`INV`), and integrated clock-gating
cells (`ICG_POS`/`ICG_NEG`), resolving each flop to:
- `(rootClock, polarity, effEnables, resetKind, resetNet)`
- Explicit rejection of combinational clock/reset loops (total, fuel-bounded)
- Clean reporting and comparison of `ResetKind.async` vs `ResetKind.sync` vs `ResetKind.none`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Bit-Level Signal & Expression Elaboration -/

/-- Canonical 1-bit net identifier `(wireName, bitIndex)`. -/
structure NetBit where
  name : String
  bit : Nat
  deriving DecidableEq, Hashable

/-- Bit-level netlist signal: either a constant Boolean or a `NetBit`. -/
inductive Signal where
  | const (val : Bool)
  | net (nb : NetBit)
  deriving DecidableEq

end

public section

deriving instance Repr, Inhabited for NetBit, Signal

namespace Signal

/-- Total `String` label without `Std.Format`. -/
def describe : Signal → String
  | .const true => "1'b1"
  | .const false => "1'b0"
  | .net nb => s!"{nb.name}[{nb.bit}]"

end Signal

/-- Lookup table of declared nets/ports in a `NetlistModule`. -/
abbrev NetDeclTable := Std.HashMap String NetDecl

/-- Build a `NetDeclTable` from module declarations, preferring port declarations. -/
@[expose] def buildDeclTable (m : NetlistModule) : NetDeclTable :=
  let m1 := m.decls.foldl (fun acc d =>
    if d.dir.isNone && !acc.contains d.name then acc.insert d.name d
    else acc) ({} : NetDeclTable)
  m.decls.foldl (fun acc d =>
    if d.dir.isSome then acc.insert d.name d else acc) m1

/-- Validate module port and wire declarations, rejecting duplicate header ports, missing or
undeclared ports, duplicate `wire` or port declarations, and conflicting scalar-vs-vector or
`[msb:lsb]` range declarations (e.g. `wire [3:0] a; input a;`), while permitting matching
non-ANSI `input [3:0] a; wire [3:0] a;` pairs. -/
def validateModuleDecls (m : NetlistModule) : Except String NetDeclTable := do
  let mut portSet : Std.HashSet String := {}
  for p in m.ports do
    if portSet.contains p then
      .error s!"duplicate port `{p}` in header of module `{m.name}`"
    portSet := portSet.insert p
  let mut seenWire : Std.HashMap String NetDecl := {}
  let mut seenPort : Std.HashMap String NetDecl := {}
  for d in m.decls do
    match d.dir with
    | none =>
      if seenWire.contains d.name then
        .error s!"duplicate wire declaration `{d.name}` in module `{m.name}`"
      match seenPort.get? d.name with
      | some dp =>
        if dp.range != d.range then
          .error s!"conflicting declaration width/range for `{d.name}` in module `{m.name}`"
      | none => pure ()
      seenWire := seenWire.insert d.name d
    | some _ =>
      if !m.ports.isEmpty && !portSet.contains d.name then
        .error s!"port declaration `{d.name}` is missing from module `{m.name}` header"
      if seenPort.contains d.name then
        .error s!"duplicate or conflicting port declaration `{d.name}` in module `{m.name}`"
      match seenWire.get? d.name with
      | some dw =>
        if dw.range != d.range then
          .error s!"conflicting declaration width/range for `{d.name}` in module `{m.name}`"
      | none => pure ()
      seenPort := seenPort.insert d.name d
  for p in m.ports do
    if !seenPort.contains p then
      .error s!"header port `{p}` in module `{m.name}` lacks input/output declaration"
  .ok (buildDeclTable m)

/-- Reject duplicate instance names within a single module scope. -/
def validateUniqueInstNames (m : NetlistModule) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  for inst in m.insts do
    if seen.contains inst.instName then
      .error s!"duplicate instance name `{inst.instName}` in module `{m.name}`"
    seen := seen.insert inst.instName

mutual
/-- Flatten a structural `Expr` into an MSB-first list of 1-bit `Signal`s, rejecting any
undeclared net identifier. -/
@[expose] def flattenExpr (decls : NetDeclTable) : Expr → Except String (List Signal)
  | .const bits => .ok (bits.map Signal.const)
  | .ident name =>
    match decls.get? name with
    | some d => .ok (d.indices.map fun idx => .net { name := name, bit := idx })
    | none => .error s!"undeclared net `{name}`"
  | .bitSelect name idx =>
    match decls.get? name with
    | some d =>
      match d.range with
      | some r =>
        if r.contains idx then .ok [.net { name := name, bit := idx }]
        else .error s!"bit select {name}[{idx}] out of range [{r.msb}:{r.lsb}]"
      | none =>
        if idx == 0 then .ok [.net { name := name, bit := 0 }]
        else .error s!"bit select {name}[{idx}] on scalar net"
    | none => .error s!"undeclared net `{name}` in bit-select `{name}[{idx}]`"
  | .partSelect name msb lsb =>
    let r : BitRange := { msb := msb, lsb := lsb }
    match decls.get? name with
    | some d =>
      match d.range with
      | some dr =>
        if dr.contains msb && dr.contains lsb then
          .ok (r.indices.map fun idx => .net { name := name, bit := idx })
        else
          .error s!"part select {name}[{msb}:{lsb}] out of range [{dr.msb}:{dr.lsb}]"
      | none => .error s!"part select {name}[{msb}:{lsb}] on scalar net"
    | none => .error s!"undeclared net `{name}` in part-select `{name}[{msb}:{lsb}]`"
  | .concat elems => flattenExprList decls elems

/-- Flatten a list of structural `Expr`s without `List.attachWith`. -/
@[expose] def flattenExprList (decls : NetDeclTable) : List Expr → Except String (List Signal)
  | [] => .ok []
  | e :: es => do
    let s1 ← flattenExpr decls e
    let s2 ← flattenExprList decls es
    .ok (s1 ++ s2)
end

/-- Extract bit `bit` (0 = LSB) of a flattened MSB-first signal list. -/
@[expose] def getLsbSignal? (sigs : List Signal) (bit : Nat) : Option Signal :=
  if bit < sigs.length then
    sigs[sigs.length - 1 - bit]?
  else
    none

/-- Look up an optional named port connection, enforce uniqueness and exact `expectedWidth`,
and extract bit `bit` (0 = LSB). -/
@[expose] def findPortSignal? (decls : NetDeclTable) (conns : List PortConn)
    (portName : String) (bit : Nat := 0) (expectedWidth : Nat := 1) :
    Except String (Option Signal) := do
  let hits := conns.filter (fun c => c.port == portName)
  match hits with
  | [] => .ok none
  | [{ expr := none, .. }] => .ok none
  | [{ expr := some e, .. }] =>
    let sigs ← flattenExpr decls e
    if sigs.length != expectedWidth then
      .error s!"port `.{portName}` width mismatch: expected {expectedWidth}, got {sigs.length}"
    else
      match getLsbSignal? sigs bit with
      | some s => .ok (some s)
      | none => .error s!"port `.{portName}` width {sigs.length} too narrow for bit {bit}"
  | _ => .error s!"duplicate port connection `.{portName}`"

/-- Look up a required named port connection, enforce uniqueness and exact `expectedWidth`,
and extract bit `bit` (0 = LSB). -/
@[expose] def requirePortSignal (decls : NetDeclTable) (instName : String)
    (conns : List PortConn) (portName : String) (bit : Nat := 0)
    (expectedWidth : Nat := 1) : Except String Signal := do
  match ← findPortSignal? decls conns portName bit expectedWidth with
  | some s => .ok s
  | none => .error s!"instance `{instName}` missing required port `.{portName}`"

/-- Validate all port connections on a cell instance against `kind`: rejects duplicate port
names, unrecognized/misspelled port names, undeclared nets, and port width mismatches. -/
def validateCellInstConns (decls : NetDeclTable) (inst : CellInst)
    (kind : CellKind) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  for c in inst.conns do
    if seen.contains c.port then
      .error s!"duplicate port connection `.{c.port}` on instance `{inst.instName}`"
    seen := seen.insert c.port
    let some expectedW := kind.portWidth? c.port
      | .error s!"unknown port `.{c.port}` on cell `{inst.cellType}` (`{inst.instName}`)"
    match c.expr with
    | none => pure ()
    | some e =>
      let sigs ← flattenExpr decls e
      if sigs.length != expectedW then
        .error s!"instance `{inst.instName}` port `.{c.port}` width mismatch: \
expected {expectedW}, got {sigs.length}"

/-! ## 2. Trace Driver Graph & Cycle-Safe Clock/Reset Tracing -/

end

@[expose] public section

/-- Driver classification used during backward clock and reset tracing. -/
inductive TraceDriver where
  | buf (src : Signal) (inv : Bool)
  | icg (instName : String) (clkSrc : Signal) (enSrc : Signal)
      (enPol : ActivePol) (teSrc? : Option Signal) (edgePol : ClockPolarity)
  | flopQ (instName : String)
  | nonClockGate (cellType instName : String)

/-- One enable condition accumulated along a clock-gating chain or flop enable pin. -/
structure EnableCond where
  enSig : Signal
  enPol : ActivePol
  teSig? : Option Signal := none
  icgInst : Option String := none

/-- Result of tracing a flop clock pin back to its root clock source. -/
structure ClockOrigin where
  rootClock : Signal
  polarity : ClockPolarity
  enables : List EnableCond

/-- Result of tracing a flop reset/set pin back through buffers and inverters. -/
structure ResetOrigin where
  rootReset : Signal
  pol : ActivePol

end

public section

deriving instance DecidableEq for EnableCond, ClockOrigin, ResetOrigin
deriving instance Repr, Inhabited for TraceDriver, EnableCond, ClockOrigin, ResetOrigin

def insertTraceDriver (m : Std.HashMap NetBit TraceDriver) (nb : NetBit)
    (drv : TraceDriver) : Except String (Std.HashMap NetBit TraceDriver) :=
  if m.contains nb then
    .error s!"multiple drivers on net `{nb.name}[{nb.bit}]`"
  else
    .ok (m.insert nb drv)

def collectCombTraceDriver (decls : NetDeclTable) (inst : CellInst)
    (spec : CombCellSpec) (m : Std.HashMap NetBit TraceDriver) :
    Except String (Std.HashMap NetBit TraceDriver) := do
  let mut acc := m
  for (outPin, expr) in spec.outputs do
    match ← findPortSignal? decls inst.conns outPin 0 with
    | none => pure ()
    | some (.const _) =>
      .error s!"output port `.{outPin}` of `{inst.instName}` cannot drive a constant"
    | some (.net outNb) =>
      match expr.asBuffer? with
      | some (inPin, inv) =>
        let src ← requirePortSignal decls inst.instName inst.conns inPin 0
        acc ← insertTraceDriver acc outNb (.buf src inv)
      | none =>
        acc ← insertTraceDriver acc outNb (.nonClockGate inst.cellType inst.instName)
  .ok acc

/-- Build the `TraceDriver` map for all `assign`s and cell instances in a module. -/
def buildTraceDriverMap (m : NetlistModule) (lib : CellLib) :
    Except String (Std.HashMap NetBit TraceDriver) := do
  let decls ← validateModuleDecls m
  validateUniqueInstNames m
  let mut drvMap : Std.HashMap NetBit TraceDriver := {}
  for a in m.assigns do
    let lhsSigs ← flattenExpr decls a.lhs
    let rhsSigs ← flattenExpr decls a.rhs
    if lhsSigs.length != rhsSigs.length then
      .error s!"assign width mismatch: LHS {lhsSigs.length} vs RHS {rhsSigs.length}"
    for (l, r) in lhsSigs.zip rhsSigs do
      match l with
      | .const _ => .error "cannot assign to constant expression"
      | .net nb => drvMap ← insertTraceDriver drvMap nb (.buf r false)
  for inst in m.insts do
    let some kind := lib.lookup inst.cellType
      | .error s!"unknown cell type `{inst.cellType}` on instance `{inst.instName}`"
    validateCellInstConns decls inst kind
    match kind with
    | .comb spec =>
      drvMap ← collectCombTraceDriver decls inst spec drvMap
    | .icg spec =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
      let teSig? ←
        match spec.tePin with
        | some tp => findPortSignal? decls inst.conns tp
        | none => .ok none
      match ← findPortSignal? decls inst.conns spec.gclkPin with
      | none => pure ()
      | some (.const _) =>
        .error s!"ICG `{inst.instName}` output `.{spec.gclkPin}` cannot be constant"
      | some (.net outNb) =>
        let drv := TraceDriver.icg inst.instName clkSig enSig spec.enPol teSig? spec.edgePol
        drvMap ← insertTraceDriver drvMap outNb drv
    | .dff spec =>
      for lane in spec.lanes do
        let qW := spec.pinWidth lane.qPin
        match ← findPortSignal? decls inst.conns lane.qPin lane.qBit qW with
        | some (.net qNb) => drvMap ← insertTraceDriver drvMap qNb (.flopQ inst.instName)
        | some (.const _) => .error s!"flop `{inst.instName}` `.{lane.qPin}` cannot be constant"
        | none => pure ()
        match lane.qnPin with
        | some qnP =>
          let qnW := spec.pinWidth qnP
          match ← findPortSignal? decls inst.conns qnP lane.qnBit qnW with
          | some (.net qnNb) =>
            drvMap ← insertTraceDriver drvMap qnNb (.flopQ inst.instName)
          | some (.const _) => .error s!"flop `{inst.instName}` `.{qnP}` cannot be constant"
          | none => pure ()
        | none => pure ()
    | .latch spec =>
      match ← findPortSignal? decls inst.conns spec.qPin 0 with
      | some (.net qNb) =>
        drvMap ← insertTraceDriver drvMap qNb (.nonClockGate inst.cellType inst.instName)
      | some (.const _) =>
        .error s!"latch `{inst.instName}` `.{spec.qPin}` cannot be constant"
      | none => pure ()
      match spec.qnPin with
      | some qnP =>
        match ← findPortSignal? decls inst.conns qnP 0 with
        | some (.net qnNb) =>
          drvMap ← insertTraceDriver drvMap qnNb (.nonClockGate inst.cellType inst.instName)
        | some (.const _) =>
          .error s!"latch `{inst.instName}` `.{qnP}` cannot be constant"
        | none => pure ()
      | none => pure ()
    | .blackbox spec =>
      for p in spec.ports do
        match p.dir with
        | .input =>
          for b in List.range p.width do
            let _ ← requirePortSignal decls inst.instName inst.conns p.name b p.width
        | .output =>
          for b in List.range p.width do
            match ← findPortSignal? decls inst.conns p.name b p.width with
            | some (.net nb) =>
              drvMap ← insertTraceDriver drvMap nb (.nonClockGate inst.cellType inst.instName)
            | some (.const _) =>
              .error s!"blackbox `{inst.instName}` `.{p.name}` cannot drive constant"
            | none => pure ()
        | .inout =>
          .error s!"inout port `.{p.name}` on blackbox `{inst.cellType}` is not supported"
  .ok drvMap

/-- Cycle-safe backward clock tracer through buffers, inverters, `assign`s, and `ICG`s. -/
@[expose] def traceClockSignal (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
    (visited : List NetBit) (sig : Signal) (pol : ClockPolarity)
    (enables : List EnableCond) : Except String ClockOrigin :=
  match fuel with
  | 0 => .error "clock trace fuel exhausted (potential combinational clock loop)"
  | fuel + 1 =>
    match sig with
    | .const b => .ok { rootClock := .const b, polarity := pol, enables := enables }
    | .net nb =>
      if visited.contains nb then
        .error s!"combinational clock loop detected at `{nb.name}[{nb.bit}]`"
      else
        match drvMap.get? nb with
        | none => .ok { rootClock := .net nb, polarity := pol, enables := enables }
        | some (.buf src inv) =>
          let pol' := if inv then pol.flip else pol
          traceClockSignal drvMap fuel (nb :: visited) src pol' enables
        | some (.icg instName clkSrc enSrc enPol teSrc? _edgePol) =>
          let cond : EnableCond :=
            { enSig := enSrc, enPol := enPol, teSig? := teSrc?, icgInst := some instName }
          traceClockSignal drvMap fuel (nb :: visited) clkSrc pol (cond :: enables)
        | some (.flopQ instName) =>
          .error s!"clock path driven by flop `{instName}` at `{nb.name}[{nb.bit}]`"
        | some (.nonClockGate cellTy instName) =>
          .error s!"non-clock gate `{cellTy}` (`{instName}`) on clock path at `{nb.name}[{nb.bit}]`"

/-- Cycle-safe backward reset/set tracer through `assign`, `BUF`, and `INV`. -/
@[expose] def traceResetSignal (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
    (visited : List NetBit) (sig : Signal) (pol : ActivePol) :
    Except String ResetOrigin :=
  match fuel with
  | 0 => .error "reset trace fuel exhausted (potential combinational reset loop)"
  | fuel + 1 =>
    match sig with
    | .const b => .ok { rootReset := .const b, pol := pol }
    | .net nb =>
      if visited.contains nb then
        .error s!"combinational reset loop detected at `{nb.name}[{nb.bit}]`"
      else
        match drvMap.get? nb with
        | none => .ok { rootReset := .net nb, pol := pol }
        | some (.buf src inv) =>
          let pol' := if inv then pol.flip else pol
          traceResetSignal drvMap fuel (nb :: visited) src pol'
        | some _ => .ok { rootReset := .net nb, pol := pol }

/-- `HashSet`-backed cycle-safe backward clock tracer (`O(depth)` per uncached net). -/
@[expose] def traceClockSignalFast (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
    (visited : Std.HashSet NetBit) (sig : Signal) (pol : ClockPolarity)
    (enables : List EnableCond) : Except String ClockOrigin :=
  match fuel with
  | 0 => .error "clock trace fuel exhausted (potential combinational clock loop)"
  | fuel + 1 =>
    match sig with
    | .const b => .ok { rootClock := .const b, polarity := pol, enables := enables }
    | .net nb =>
      if visited.contains nb then
        .error s!"combinational clock loop detected at `{nb.name}[{nb.bit}]`"
      else
        match drvMap.get? nb with
        | none => .ok { rootClock := .net nb, polarity := pol, enables := enables }
        | some (.buf src inv) =>
          let pol' := if inv then pol.flip else pol
          traceClockSignalFast drvMap fuel (visited.insert nb) src pol' enables
        | some (.icg instName clkSrc enSrc enPol teSrc? _edgePol) =>
          let cond : EnableCond :=
            { enSig := enSrc, enPol := enPol, teSig? := teSrc?, icgInst := some instName }
          traceClockSignalFast drvMap fuel (visited.insert nb) clkSrc pol (cond :: enables)
        | some (.flopQ instName) =>
          .error s!"clock path driven by flop `{instName}` at `{nb.name}[{nb.bit}]`"
        | some (.nonClockGate cellTy instName) =>
          .error s!"non-clock gate `{cellTy}` (`{instName}`) on clock path at `{nb.name}[{nb.bit}]`"

/-- `HashSet`-backed cycle-safe backward reset/set/scan-enable tracer (`O(depth)`). -/
@[expose] def traceResetSignalFast (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
    (visited : Std.HashSet NetBit) (sig : Signal) (pol : ActivePol) :
    Except String ResetOrigin :=
  match fuel with
  | 0 => .error "reset trace fuel exhausted (potential combinational reset loop)"
  | fuel + 1 =>
    match sig with
    | .const b => .ok { rootReset := .const b, pol := pol }
    | .net nb =>
      if visited.contains nb then
        .error s!"combinational reset loop detected at `{nb.name}[{nb.bit}]`"
      else
        match drvMap.get? nb with
        | none => .ok { rootReset := .net nb, pol := pol }
        | some (.buf src inv) =>
          let pol' := if inv then pol.flip else pol
          traceResetSignalFast drvMap fuel (visited.insert nb) src pol'
        | some _ => .ok { rootReset := .net nb, pol := pol }

/-! ## 3. Traced Flop Records & Async-vs-Sync Reset Diagnostics -/

end

@[expose] public section

/-- Resolved clock, enable, reset, preset, and scan attributes for a single 1-bit flop lane. -/
structure TracedFlop where
  instName : String
  cellType : String
  laneIdx : Nat
  rootClock : Signal
  polarity : ClockPolarity
  effEnables : List EnableCond
  resetKind : ResetKind
  resetNet : Option (Signal × ActivePol × Bool)
  dSig : Signal
  qBit : NetBit
  qnBit : Option NetBit
  presetKind : ResetKind := .none
  presetNet : Option (Signal × ActivePol × Bool) := none
  scanNet : Option (Signal × ActivePol × Signal) := none

/-- Summary report of all traced flip-flops in a structural Verilog module. -/
structure ClockTraceReport where
  moduleName : String
  flops : List TracedFlop
  asyncResetCount : Nat
  syncResetCount : Nat
  noResetCount : Nat
  asyncPresetCount : Nat := 0

/-- Mismatch diagnostic when comparing two flip-flops' reset or clock disciplines. -/
structure FlopKindMismatch where
  goldInst : String
  implInst : String
  goldKind : ResetKind
  implKind : ResetKind
  reason : String

end

public section

deriving instance DecidableEq for TracedFlop, ClockTraceReport, FlopKindMismatch
deriving instance Repr, Inhabited for TracedFlop, ClockTraceReport, FlopKindMismatch

@[expose] def traceClockCached (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
    (cache : Std.HashMap NetBit ClockOrigin) (sig : Signal) (pol : ClockPolarity) :
    Except String (ClockOrigin × Std.HashMap NetBit ClockOrigin) :=
  match sig with
  | .const b => .ok ({ rootClock := .const b, polarity := pol, enables := [] }, cache)
  | .net nb =>
    match cache.get? nb with
    | some orig =>
      let pol' := match pol with | .posedge => orig.polarity | .negedge => orig.polarity.flip
      .ok ({ orig with polarity := pol' }, cache)
    | none => do
      let orig ← traceClockSignalFast drvMap fuel {} (.net nb) .posedge []
      let pol' := match pol with | .posedge => orig.polarity | .negedge => orig.polarity.flip
      .ok ({ orig with polarity := pol' }, cache.insert nb orig)

@[expose] def traceResetCached (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
    (cache : Std.HashMap NetBit ResetOrigin) (sig : Signal) (pol : ActivePol) :
    Except String (ResetOrigin × Std.HashMap NetBit ResetOrigin) :=
  match sig with
  | .const b => .ok ({ rootReset := .const b, pol := pol }, cache)
  | .net nb =>
    match cache.get? nb with
    | some orig =>
      let pol' := match pol with | .high => orig.pol | .low => orig.pol.flip
      .ok ({ orig with pol := pol' }, cache)
    | none => do
      let orig ← traceResetSignalFast drvMap fuel {} (.net nb) .high
      let pol' := match pol with | .high => orig.pol | .low => orig.pol.flip
      .ok ({ orig with pol := pol' }, cache.insert nb orig)

/-- Trace all flip-flop lanes in `m` under cell library `lib`. -/
@[expose] def traceModuleClocks (m : NetlistModule) (lib : CellLib) :
    Except String ClockTraceReport := do
  let decls := buildDeclTable m
  let drvMap ← buildTraceDriverMap m lib
  let fuel := drvMap.size + 2
  let mut clkCache : Std.HashMap NetBit ClockOrigin := {}
  let mut rstCache : Std.HashMap NetBit ResetOrigin := {}
  let mut traced : Array TracedFlop := #[]
  let mut nAsync := 0
  let mut nSync := 0
  let mut nNone := 0
  let mut nAsyncPreset := 0
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | none => .error s!"unknown cell type `{inst.cellType}` on instance `{inst.instName}`"
    | some (.dff spec) =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
      let (clkOrig, clkCache') ← traceClockCached drvMap fuel clkCache clkSig spec.clkPol
      clkCache := clkCache'
      let mut laneIdx := 0
      let mut prevQBit : Option NetBit := none
      for lane in spec.lanes do
        let dSig ← requirePortSignal decls inst.instName inst.conns lane.dPin lane.dBit
          (spec.pinWidth lane.dPin)
        let qnBit ←
          match lane.qnPin with
          | none => .ok none
          | some qnP =>
            match ← findPortSignal? decls inst.conns qnP lane.qnBit (spec.pinWidth qnP) with
            | none => .ok none
            | some (.net nb) => .ok (some nb)
            | some (.const _) =>
              .error s!"flop `{inst.instName}` `.{qnP}` cannot be constant"
        let qBit ←
          match ← findPortSignal? decls inst.conns lane.qPin lane.qBit
              (spec.pinWidth lane.qPin) with
          | some (.net nb) => .ok nb
          | some (.const _) => .error s!"flop `{inst.instName}` `.{lane.qPin}` cannot be constant"
          | none => .ok { name := s!"__flop_q_{inst.instName}_{laneIdx}", bit := 0 }
        let ownEn : List EnableCond ←
          match lane.en with
          | none => .ok []
          | some es =>
            let eSig ← requirePortSignal decls inst.instName inst.conns es.pin
            .ok [{ enSig := eSig, enPol := es.pol, teSig? := none, icgInst := none }]
        let resetNet? ←
          match lane.rst.kind, lane.rst.pin with
          | .none, _ => .ok none
          | _, none =>
            .error s!"flop cell `{inst.cellType}` specifies reset kind without pin"
          | _, some rPin =>
            let rSig ← requirePortSignal decls inst.instName inst.conns rPin
            let (rOrig, rc') ← traceResetCached drvMap fuel rstCache rSig lane.rst.pol
            rstCache := rc'
            .ok (some (rOrig.rootReset, rOrig.pol, lane.rst.resetVal))
        let presetNet? ←
          match lane.preset.kind, lane.preset.pin with
          | .none, _ => .ok none
          | _, none =>
            .error s!"flop cell `{inst.cellType}` specifies preset kind without pin"
          | _, some pPin =>
            let pSig ← requirePortSignal decls inst.instName inst.conns pPin
            let (pOrig, rc') ← traceResetCached drvMap fuel rstCache pSig lane.preset.pol
            rstCache := rc'
            .ok (some (pOrig.rootReset, pOrig.pol, lane.preset.resetVal))
        let scanNet? ←
          match lane.scan with
          | none => .ok none
          | some sc =>
            let seSig ← requirePortSignal decls inst.instName inst.conns sc.sePin
            let (seOrig, rc') ← traceResetCached drvMap fuel rstCache seSig sc.sePol
            rstCache := rc'
            let siSig : Signal ←
              if sc.siPrevLane then
                match prevQBit with
                | some pq => .ok (.net pq)
                | none =>
                  .error s!"flop `{inst.instName}` lane {laneIdx}: siPrevLane has no prior lane"
              else
                requirePortSignal decls inst.instName inst.conns sc.siPin sc.siBit
                  (spec.pinWidth sc.siPin)
            .ok (some (seOrig.rootReset, seOrig.pol, siSig))
        nAsync := nAsync + if lane.rst.kind == .async then 1 else 0
        nSync := nSync + if lane.rst.kind == .sync then 1 else 0
        nNone := nNone +
          if lane.rst.kind == .none && lane.preset.kind == .none then 1 else 0
        nAsyncPreset := nAsyncPreset + if lane.preset.kind == .async then 1 else 0
        let tf : TracedFlop :=
          { instName := inst.instName
          , cellType := inst.cellType
          , laneIdx := laneIdx
          , rootClock := clkOrig.rootClock
          , polarity := clkOrig.polarity
          , effEnables := clkOrig.enables ++ ownEn
          , resetKind := lane.rst.kind
          , resetNet := resetNet?
          , dSig := dSig
          , qBit := qBit
          , qnBit := qnBit
          , presetKind := lane.preset.kind
          , presetNet := presetNet?
          , scanNet := scanNet? }
        traced := traced.push tf
        prevQBit := some qBit
        laneIdx := laneIdx + 1
    | some _ => pure ()
  .ok
    { moduleName := m.name
    , flops := traced.toList
    , asyncResetCount := nAsync
    , syncResetCount := nSync
    , noResetCount := nNone
    , asyncPresetCount := nAsyncPreset }

/-- Compare two traced flops for clock polarity and async-vs-sync reset compatibility. -/
def checkFlopKindCompat (gold impl : TracedFlop) : Except FlopKindMismatch Unit :=
  if gold.polarity != impl.polarity then
    .error
      { goldInst := gold.instName
      , implInst := impl.instName
      , goldKind := gold.resetKind
      , implKind := impl.resetKind
      , reason :=
          s!"clock polarity mismatch: {gold.polarity.describe} vs {impl.polarity.describe}" }
  else if gold.resetKind != impl.resetKind then
    .error
      { goldInst := gold.instName
      , implInst := impl.instName
      , goldKind := gold.resetKind
      , implKind := impl.resetKind
      , reason :=
          s!"reset kind mismatch: {gold.resetKind.describe} vs {impl.resetKind.describe}" }
  else
    match gold.resetNet, impl.resetNet with
    | some (_, gPol, gVal), some (_, iPol, iVal) =>
      if gPol != iPol then
        .error
          { goldInst := gold.instName
          , implInst := impl.instName
          , goldKind := gold.resetKind
          , implKind := impl.resetKind
          , reason := s!"reset polarity mismatch: {gPol.describe} vs {iPol.describe}" }
      else if gVal != iVal then
        .error
          { goldInst := gold.instName
          , implInst := impl.instName
          , goldKind := gold.resetKind
          , implKind := impl.resetKind
          , reason := s!"reset value mismatch: {gVal} vs {iVal}" }
      else
        .ok ()
    | none, none => .ok ()
    | _, _ =>
      .error
        { goldInst := gold.instName
        , implInst := impl.instName
        , goldKind := gold.resetKind
        , implKind := impl.resetKind
        , reason := "reset presence mismatch" }

end

end LeanQbe.T.Examples.Cec.Netlist
