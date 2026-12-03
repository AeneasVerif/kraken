/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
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
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Bit-level netlist signal: either a constant Boolean or a `NetBit`. -/
inductive Signal where
  | const (val : Bool)
  | net (nb : NetBit)
  deriving DecidableEq, Repr, Inhabited

/-- Lookup table of declared nets/ports in a `NetlistModule`. -/
abbrev NetDeclTable := Std.HashMap String NetDecl

/-- Build a `NetDeclTable` from module declarations, preferring port declarations. -/
def buildDeclTable (m : NetlistModule) : NetDeclTable :=
  let m1 := m.decls.foldl (fun acc d =>
    if d.dir.isNone && !acc.contains d.name then acc.insert d.name d
    else acc) ({} : NetDeclTable)
  m.decls.foldl (fun acc d =>
    if d.dir.isSome then acc.insert d.name d else acc) m1

/-- Flatten a structural `Expr` into an MSB-first list of 1-bit `Signal`s. -/
def flattenExpr (decls : NetDeclTable) : Expr → Except String (List Signal)
  | .const bits => .ok (bits.map Signal.const)
  | .ident name =>
    match decls.get? name with
    | some d => .ok (d.indices.map fun idx => .net { name := name, bit := idx })
    | none => .ok [.net { name := name, bit := 0 }]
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
    | none => .ok [.net { name := name, bit := idx }]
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
    | none => .ok (r.indices.map fun idx => .net { name := name, bit := idx })
  | .concat elems => do
    let parts ← elems.mapM (flattenExpr decls)
    .ok parts.flatten

/-- Extract bit `bit` (0 = LSB) of a flattened MSB-first signal list. -/
def getLsbSignal? (sigs : List Signal) (bit : Nat) : Option Signal :=
  if bit < sigs.length then
    sigs[sigs.length - 1 - bit]?
  else
    none

/-- Look up an optional named port connection and extract bit `bit` (0 = LSB). -/
def findPortSignal? (decls : NetDeclTable) (conns : List PortConn)
    (portName : String) (bit : Nat := 0) : Except String (Option Signal) :=
  match conns.find? (fun c => c.port == portName) with
  | none => .ok none
  | some { expr := none, .. } => .ok none
  | some { expr := some e, .. } => do
    let sigs ← flattenExpr decls e
    match getLsbSignal? sigs bit with
    | some s => .ok (some s)
    | none => .error s!"port `.{portName}` width {sigs.length} too narrow for bit {bit}"

/-- Look up a required named port connection and extract bit `bit` (0 = LSB). -/
def requirePortSignal (decls : NetDeclTable) (instName : String)
    (conns : List PortConn) (portName : String) (bit : Nat := 0) :
    Except String Signal := do
  match ← findPortSignal? decls conns portName bit with
  | some s => .ok s
  | none => .error s!"instance `{instName}` missing required port `.{portName}`"

/-! ## 2. Trace Driver Graph & Cycle-Safe Clock/Reset Tracing -/

/-- Driver classification used during backward clock and reset tracing. -/
inductive TraceDriver where
  | buf (src : Signal) (inv : Bool)
  | icg (instName : String) (clkSrc : Signal) (enSrc : Signal)
      (enPol : ActivePol) (teSrc? : Option Signal) (edgePol : ClockPolarity)
  | flopQ (instName : String)
  | nonClockGate (cellType instName : String)
  deriving Repr, Inhabited

/-- One enable condition accumulated along a clock-gating chain or flop enable pin. -/
structure EnableCond where
  enSig : Signal
  enPol : ActivePol
  teSig? : Option Signal := none
  icgInst : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Result of tracing a flop clock pin back to its root clock source. -/
structure ClockOrigin where
  rootClock : Signal
  polarity : ClockPolarity
  enables : List EnableCond
  deriving DecidableEq, Repr, Inhabited

/-- Result of tracing a flop reset/set pin back through buffers and inverters. -/
structure ResetOrigin where
  rootReset : Signal
  pol : ActivePol
  deriving DecidableEq, Repr, Inhabited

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
  let decls := buildDeclTable m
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
    match lib.lookup inst.cellType with
    | none => .error s!"unknown cell type `{inst.cellType}` on instance `{inst.instName}`"
    | some (.comb spec) =>
      drvMap ← collectCombTraceDriver decls inst spec drvMap
    | some (.icg spec) =>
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
    | some (.dff spec) =>
      for lane in spec.lanes do
        match ← findPortSignal? decls inst.conns lane.qPin lane.qBit with
        | some (.net qNb) => drvMap ← insertTraceDriver drvMap qNb (.flopQ inst.instName)
        | some (.const _) => .error s!"flop `{inst.instName}` `.{lane.qPin}` cannot be constant"
        | none => pure ()
        match lane.qnPin with
        | some qnP =>
          match ← findPortSignal? decls inst.conns qnP lane.qnBit with
          | some (.net qnNb) =>
            drvMap ← insertTraceDriver drvMap qnNb (.flopQ inst.instName)
          | some (.const _) => .error s!"flop `{inst.instName}` `.{qnP}` cannot be constant"
          | none => pure ()
        | none => pure ()
    | some (.blackbox spec) =>
      for p in spec.ports do
        if p.dir == .output then
          for b in List.range p.width do
            match ← findPortSignal? decls inst.conns p.name b with
            | some (.net nb) =>
              drvMap ← insertTraceDriver drvMap nb (.nonClockGate inst.cellType inst.instName)
            | _ => pure ()
  .ok drvMap

/-- Cycle-safe backward clock tracer through buffers, inverters, `assign`s, and `ICG`s. -/
def traceClockSignal (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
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
def traceResetSignal (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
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

/-! ## 3. Traced Flop Records & Async-vs-Sync Reset Diagnostics -/

/-- Resolved clock, enable, and reset attributes for a single 1-bit flip-flop lane. -/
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
  deriving DecidableEq, Repr, Inhabited

/-- Summary report of all traced flip-flops in a structural Verilog module. -/
structure ClockTraceReport where
  moduleName : String
  flops : List TracedFlop
  asyncResetCount : Nat
  syncResetCount : Nat
  noResetCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mismatch diagnostic when comparing two flip-flops' reset or clock disciplines. -/
structure FlopKindMismatch where
  goldInst : String
  implInst : String
  goldKind : ResetKind
  implKind : ResetKind
  reason : String
  deriving DecidableEq, Repr, Inhabited

/-- Trace all flip-flop lanes in `m` under cell library `lib`. -/
def traceModuleClocks (m : NetlistModule) (lib : CellLib) :
    Except String ClockTraceReport := do
  let decls := buildDeclTable m
  let drvMap ← buildTraceDriverMap m lib
  let fuel := drvMap.size + 2
  let mut traced : List TracedFlop := []
  let mut nAsync := 0
  let mut nSync := 0
  let mut nNone := 0
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | none => .error s!"unknown cell type `{inst.cellType}` on instance `{inst.instName}`"
    | some (.dff spec) =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
      let clkOrig ← traceClockSignal drvMap fuel [] clkSig spec.clkPol []
      let mut laneIdx := 0
      for lane in spec.lanes do
        let dSig ← requirePortSignal decls inst.instName inst.conns lane.dPin lane.dBit
        let qSig ← requirePortSignal decls inst.instName inst.conns lane.qPin lane.qBit
        let qBit ←
          match qSig with
          | .net nb => .ok nb
          | .const _ => .error s!"flop `{inst.instName}` `.{lane.qPin}` cannot be constant"
        let qnBit ←
          match lane.qnPin with
          | none => .ok none
          | some qnP =>
            match ← findPortSignal? decls inst.conns qnP lane.qnBit with
            | none => .ok none
            | some (.net nb) => .ok (some nb)
            | some (.const _) =>
              .error s!"flop `{inst.instName}` `.{qnP}` cannot be constant"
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
            let rOrig ← traceResetSignal drvMap fuel [] rSig lane.rst.pol
            .ok (some (rOrig.rootReset, rOrig.pol, lane.rst.resetVal))
        match lane.rst.kind with
        | .async => nAsync := nAsync + 1
        | .sync => nSync := nSync + 1
        | .none => nNone := nNone + 1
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
          , qnBit := qnBit }
        traced := traced ++ [tf]
        laneIdx := laneIdx + 1
    | some _ => pure ()
  .ok
    { moduleName := m.name
    , flops := traced
    , asyncResetCount := nAsync
    , syncResetCount := nSync
    , noResetCount := nNone }

/-- Compare two traced flops for clock polarity and async-vs-sync reset compatibility. -/
def checkFlopKindCompat (gold impl : TracedFlop) : Except FlopKindMismatch Unit :=
  if gold.polarity != impl.polarity then
    .error
      { goldInst := gold.instName
      , implInst := impl.instName
      , goldKind := gold.resetKind
      , implKind := impl.resetKind
      , reason := s!"clock polarity mismatch: {repr gold.polarity} vs {repr impl.polarity}" }
  else if gold.resetKind != impl.resetKind then
    .error
      { goldInst := gold.instName
      , implInst := impl.instName
      , goldKind := gold.resetKind
      , implKind := impl.resetKind
      , reason := s!"reset kind mismatch: {repr gold.resetKind} vs {repr impl.resetKind}" }
  else
    match gold.resetNet, impl.resetNet with
    | some (_, gPol, gVal), some (_, iPol, iVal) =>
      if gPol != iPol then
        .error
          { goldInst := gold.instName
          , implInst := impl.instName
          , goldKind := gold.resetKind
          , implKind := impl.resetKind
          , reason := s!"reset polarity mismatch: {repr gPol} vs {repr iPol}" }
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
