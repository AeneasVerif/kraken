/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap.Basic
public import LeanQbe.T.Examples.Cec.Netlist.Syntax

/-!
# Generic Standard-Cell Semantics & Parameterized `CellLib` (`Cec.Netlist.Cells`)

Vendor-neutral standard-cell abstraction for structural netlists:
- `CombExpr`: auditable combinational Boolean formulas over cell input pin names
- `ClockPolarity`, `ActivePol`, `ResetKind`: explicit distinction between **async** vs
  **sync** reset/set, active-high vs active-low reset & enable, and posedge vs negedge
- `DffCellSpec`: single- and multi-bit flip-flops (`DFF_MB2`, `DFF_MB4`, scan-mux `SDFF*`,
  dual clear/preset, and inverted `QN` outputs)
- `IcgCellSpec`: integrated clock-gating primitives (`ICG_POS`, `ICG_NEG`)
- `LatchCellSpec`: level-sensitive lockup-latch primitives (`LOCKUP_LATCH_H`, `LOCKUP_LATCH_L`)
- `BlackboxCellSpec`: black-box macro port declarations
- `CellLib` & `genericCellLib`: parameterized cell lookup table with a complete
  generic standard-cell library
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

public section

/-! ## 1. Combinational Cell Expressions -/

/-- Auditable Boolean expression over cell input pin names. -/
inductive CombExpr where
  | const (val : Bool)
  | pin (name : String)
  | not (e : CombExpr)
  | and (a b : CombExpr)
  | or (a b : CombExpr)
  | xor (a b : CombExpr)
  | ite (cond t f : CombExpr)

namespace CombExpr

/-- Evaluate a `CombExpr` given input pin values. -/
@[expose] def eval (env : String → Bool) : CombExpr → Bool
  | .const v => v
  | .pin p => env p
  | .not e => !(eval env e)
  | .and a b => eval env a && eval env b
  | .or a b => eval env a || eval env b
  | .xor a b => eval env a ^^ eval env b
  | .ite c t f => if eval env c then eval env t else eval env f

/-- Collect all input pin names referenced in a `CombExpr`. -/
@[expose] def pins : CombExpr → List String
  | .const _ => []
  | .pin p => [p]
  | .not e => e.pins
  | .and a b => a.pins ++ b.pins
  | .or a b => a.pins ++ b.pins
  | .xor a b => a.pins ++ b.pins
  | .ite c t f => c.pins ++ t.pins ++ f.pins

end CombExpr

/-- Specification of a combinational (or tie) standard cell. -/
structure CombCellSpec where
  inputs : List String
  outputs : List (String × CombExpr)

/-! ## 2. Clock, Enable, Reset & Sequential Cell Specifications -/

/-- Active clock edge polarity. -/
inductive ClockPolarity where
  | posedge
  | negedge

namespace ClockPolarity

/-- Invert clock edge polarity (across a clock inverter). -/
@[expose] def flip : ClockPolarity → ClockPolarity
  | .posedge => .negedge
  | .negedge => .posedge

end ClockPolarity

/-- Active signal polarity (active-high vs active-low). -/
inductive ActivePol where
  | high
  | low

namespace ActivePol

/-- Invert active polarity (across a signal inverter). -/
@[expose] def flip : ActivePol → ActivePol
  | .high => .low
  | .low => .high

/-- Whether a Boolean signal value triggers an active condition under this polarity. -/
@[expose] def isActive (pol : ActivePol) (v : Bool) : Bool :=
  match pol with
  | .high => v
  | .low => !v

/-- Target Boolean constant matching active polarity (`high ↦ true`, `low ↦ false`). -/
@[expose] def activeBool : ActivePol → Bool
  | .high => true
  | .low => false

end ActivePol

/-- Flip-flop reset/preset timing discipline: none, asynchronous, or synchronous. -/
inductive ResetKind where
  | none
  | async
  | sync

/-- Reset/preset specification for one flip-flop lane. -/
structure DffResetSpec where
  kind : ResetKind := .none
  pin : Option String := none
  pol : ActivePol := .high
  resetVal : Bool := false

/-- Enable specification for one flip-flop lane. -/
structure DffEnableSpec where
  pin : String
  pol : ActivePol := .high

/-- Scan-mux specification (`d_eff = if seActive then si else d`) for DFT scan flip-flops.
When `siPrevLane = true` on lane `k + 1` of a multi-bit bank, the scan input comes from
lane `k`'s `Q` output (internal scan daisy chain); otherwise it reads `siPin[siBit]`. -/
structure DffScanSpec where
  sePin : String := "SE"
  sePol : ActivePol := .high
  siPin : String := "SI"
  siBit : Nat := 0
  siPrevLane : Bool := false

/-- Specification of a single 1-bit storage lane inside a single- or multi-bit DFF. -/
structure DffLaneSpec where
  dPin : String
  dBit : Nat := 0
  qPin : String
  qBit : Nat := 0
  qnPin : Option String := none
  qnBit : Nat := 0
  en : Option DffEnableSpec := none
  rst : DffResetSpec := {}
  preset : DffResetSpec := {}
  scan : Option DffScanSpec := none

/-- Single- or multi-bit D flip-flop standard-cell specification. -/
structure DffCellSpec where
  clkPin : String := "CLK"
  clkPol : ClockPolarity := .posedge
  lanes : List DffLaneSpec

/-- Integrated clock-gating (`ICG`) cell specification. -/
structure IcgCellSpec where
  clkPin : String := "CLK"
  enPin : String := "EN"
  enPol : ActivePol := .high
  tePin : Option String := some "TE"
  gclkPin : String := "GCLK"
  edgePol : ClockPolarity := .posedge

/-- Level-sensitive latch specification (such as a DFT scan-chain lockup latch or an
async-clear storage latch like `sg13cmos5l_dlhrq_1`).
When `transparent = true`, synchronous lowering treats the latch as a combinational
pass-through (`Q := D`, optional `QN := !D`) only after verifying that `enPin` either
traces to constant-active (`enPol.activeBool`) or to the module's ungated synchronous
`rootClock`. State-holding (`stateHolding = true`, `transparent = false`) latches are
rejected during direct synchronous lowering and must be lowered through the verified
two-phase latch-to-virtual-DFF reduction (`LatchPhaseReduction`). -/
structure LatchCellSpec where
  dPin : String := "D"
  enPin : String := "E"
  enPol : ActivePol := .high
  qPin : String := "Q"
  qnPin : Option String := some "QN"
  transparent : Bool := true
  /-- Optional asynchronous clear/reset pin (e.g. active-low `RESET_B` on `dlhrq_1`). -/
  rst : DffResetSpec := {}
  /-- `true` for real state-holding level-sensitive latches (`dlhrq_1`), `false` for
  transparent scan lockup latches (`dlhq_1`). -/
  stateHolding : Bool := false

namespace LatchCellSpec

/-- Foundry level-sensitive latch transition matching Liberty `latch (IQ, IQN)` semantics:
async clear dominates enable; when enabled, `Q := D`; otherwise holds `curQ`. -/
@[expose] def evalPhase (spec : LatchCellSpec) (rstAct enAct dVal curQ : Bool) : Bool :=
  match spec.rst.kind with
  | .async =>
    if rstAct then spec.rst.resetVal
    else if enAct then dVal else curQ
  | _ =>
    if enAct then dVal else curQ

end LatchCellSpec

namespace IcgCellSpec

/-- Foundry two-phase posedge-ICG (`latch_posedge`, e.g. `sg13cmos5l_lgcp_1`) transition
matching Liberty `statetable ("CLK GATE", "int_GATE")` and `GCLK = CLK * int_GATE`:
- `clkHigh = false` (`Φ₀` low phase): internal latch transparent (`intGate' = enAct`),
  `gclk = false`.
- `clkHigh = true` (`Φ₁` high phase): internal latch holds (`intGate' = intGate`),
  `gclk = intGate`. -/
@[expose] def evalPhase (clkHigh enAct intGate : Bool) : Bool × Bool :=
  if clkHigh then (intGate, intGate) else (enAct, false)

end IcgCellSpec

/-- Named port of a black-box macro cell. -/
structure BlackboxPortSpec where
  name : String
  dir : PortDir
  width : Nat := 1

/-- Black-box macro cell interface specification. -/
structure BlackboxCellSpec where
  ports : List BlackboxPortSpec

/-- Classification and operational semantics of a standard cell or macro. -/
inductive CellKind where
  | comb (spec : CombCellSpec)
  | dff (spec : DffCellSpec)
  | icg (spec : IcgCellSpec)
  | latch (spec : LatchCellSpec)
  | blackbox (spec : BlackboxCellSpec)

/-- Parameterized cell-name lookup table mapping cell type names to `CellKind`. -/
structure CellLib where
  lookup : String → Option CellKind

end

public section
deriving instance DecidableEq for
  CombExpr, CombCellSpec, BlackboxPortSpec, BlackboxCellSpec
end

@[expose] public section
deriving instance DecidableEq for
  ClockPolarity, ActivePol, ResetKind,
  DffResetSpec, DffEnableSpec, DffScanSpec, DffLaneSpec, DffCellSpec,
  IcgCellSpec, LatchCellSpec, CellKind
end

public section

deriving instance Repr, Inhabited for
  CombExpr, CombCellSpec, ClockPolarity, ActivePol, ResetKind,
  DffResetSpec, DffEnableSpec, DffScanSpec, DffLaneSpec, DffCellSpec,
  IcgCellSpec, LatchCellSpec, BlackboxPortSpec, BlackboxCellSpec, CellKind

namespace CombExpr

/-- Recognize simple buffer (`inv = false`) or inverter (`inv = true`) expressions
for transparent clock/reset tracing. -/
def asBuffer? : CombExpr → Option (String × Bool)
  | .pin p => some (p, false)
  | .not (.pin p) => some (p, true)
  | _ => none

end CombExpr

namespace ClockPolarity

/-- Total `String` label without `Std.Format`. -/
def describe : ClockPolarity → String
  | .posedge => "posedge"
  | .negedge => "negedge"

end ClockPolarity

namespace ActivePol

/-- Total `String` label without `Std.Format`. -/
def describe : ActivePol → String
  | .high => "high"
  | .low => "low"

end ActivePol

namespace ResetKind

/-- Total `String` label without `Std.Format`. -/
def describe : ResetKind → String
  | .none => "none"
  | .async => "async"
  | .sync => "sync"

end ResetKind

namespace DffCellSpec

/-- Declared `(pinName, bitIndex)` pairs referenced by a `DffCellSpec`. -/
def pinBitRefs (spec : DffCellSpec) : List (String × Nat) :=
  (spec.clkPin, 0) ::
    spec.lanes.flatMap fun lane =>
      let base : List (String × Nat) := [(lane.dPin, lane.dBit), (lane.qPin, lane.qBit)]
      let qnL := match lane.qnPin with | some p => [(p, lane.qnBit)] | none => []
      let enL := match lane.en with | some es => [(es.pin, 0)] | none => []
      let rstL :=
        match lane.rst.kind, lane.rst.pin with
        | .none, _ | _, none => []
        | _, some p => [(p, 0)]
      let setL :=
        match lane.preset.kind, lane.preset.pin with
        | .none, _ | _, none => []
        | _, some p => [(p, 0)]
      let scanL :=
        match lane.scan with
        | none => []
        | some sc =>
          (sc.sePin, 0) :: (if sc.siPrevLane then [] else [(sc.siPin, sc.siBit)])
      base ++ qnL ++ enL ++ rstL ++ setL ++ scanL

/-- Expected bit width of `pin` on `spec` (`none` if `pin` is not a valid port of `spec`). -/
def portWidth? (spec : DffCellSpec) (pin : String) : Option Nat :=
  let hits := spec.pinBitRefs.filter (fun (p, _) => p == pin)
  if hits.isEmpty then none
  else some (hits.foldl (fun acc (_, b) => max acc (b + 1)) 1)

/-- Expected bit width of a known pin `pin` on `spec` (defaulting to `1`). -/
def pinWidth (spec : DffCellSpec) (pin : String) : Nat :=
  (spec.portWidth? pin).getD 1

end DffCellSpec

namespace CellKind

/-- Expected bit width of `port` on a standard cell or black-box macro (`none` if `port` is
not a declared pin of this cell). -/
def portWidth? (k : CellKind) (port : String) : Option Nat :=
  match k with
  | .comb spec =>
    if spec.inputs.contains port || spec.outputs.any (fun (p, _) => p == port) then some 1
    else none
  | .dff spec => spec.portWidth? port
  | .icg spec =>
    if port == spec.clkPin || port == spec.enPin || port == spec.gclkPin ||
        spec.tePin == some port then
      some 1
    else
      none
  | .latch spec =>
    if port == spec.dPin || port == spec.enPin || port == spec.qPin ||
        spec.qnPin == some port ||
        (spec.rst.kind != .none && spec.rst.pin == some port) then
      some 1
    else
      none
  | .blackbox spec =>
    (spec.ports.find? (fun p => p.name == port)).map (·.width)

end CellKind

/-! ## 3. Parameterized Cell Library & Generic Standard-Cell Library -/

namespace CellLib

/-- Empty cell library. -/
def empty : CellLib := ⟨fun _ => none⟩

/-- Construct a `CellLib` from an association list of `(cellType, CellKind)` entries. -/
@[expose] def ofList (entries : List (String × CellKind)) : CellLib :=
  let map : Std.HashMap String CellKind :=
    entries.foldl (fun m (k, v) => m.insert k v) {}
  ⟨fun name => map.get? name⟩

/-- Combine two cell libraries, preferring entries from `primary`. -/
def merge (primary fallback : CellLib) : CellLib :=
  ⟨fun name => match primary.lookup name with
    | some k => some k
    | none => fallback.lookup name⟩

/-- Extend a `CellLib` with an additional entry. -/
def insert (lib : CellLib) (name : String) (kind : CellKind) : CellLib :=
  ⟨fun s => if s == name then some kind else lib.lookup s⟩

end CellLib

def comb1 (a : String) (e : CombExpr) : CellKind :=
  .comb { inputs := [a], outputs := [("Y", e)] }

def comb2 (a b : String) (e : CombExpr) : CellKind :=
  .comb { inputs := [a, b], outputs := [("Y", e)] }

def comb3 (a b c : String) (e : CombExpr) : CellKind :=
  .comb { inputs := [a, b, c], outputs := [("Y", e)] }

def stdLane (en : Option DffEnableSpec := none)
    (rst : DffResetSpec := {}) (preset : DffResetSpec := {})
    (scan : Option DffScanSpec := none) : DffLaneSpec :=
  { dPin := "D", qPin := "Q", qnPin := some "QN"
  , en := en, rst := rst, preset := preset, scan := scan }

def scanLane (en : Option DffEnableSpec := none)
    (rst : DffResetSpec := {}) (preset : DffResetSpec := {})
    (scan : DffScanSpec := {}) : DffLaneSpec :=
  stdLane en rst preset (some scan)

def bankLane (idx : Nat) (en : Option DffEnableSpec := none)
    (rst : DffResetSpec := {}) (preset : DffResetSpec := {})
    (scan : Option DffScanSpec := none) : DffLaneSpec :=
  { dPin := s!"D{idx}", qPin := s!"Q{idx}", qnPin := some s!"QN{idx}"
  , en := en, rst := rst, preset := preset, scan := scan }

/-- Construct `n` multi-bit DFF lanes with optional shared reset/preset/enable and internal
daisy-chained DFT scan path (`SI -> lane 0 -> lane 1 -> ... -> lane (n - 1)`). -/
def scanBankLanes (n : Nat) (rst : DffResetSpec := {}) (preset : DffResetSpec := {})
    (en : Option DffEnableSpec := none) (sePin : String := "SE")
    (sePol : ActivePol := .high) (siPin : String := "SI") : List DffLaneSpec :=
  (List.range n).map fun idx =>
    bankLane idx en rst preset
      (some { sePin := sePin, sePol := sePol, siPin := siPin, siPrevLane := idx != 0 })

/-- Generic, vendor-neutral standard-cell library (`AND2/3`, `OR2/3`, `NAND2/3`, `NOR2/3`,
`XOR2`, `XNOR2`, `INV`, `BUF`, `MUX2`, `AOI21/22`, `OAI21/22`, `HA`, `FA`, `TIE0/1`, `DFF*`,
scan-mux `SDFF*`, dual clear/preset, multi-bit `DFF_MB2/4` & `SDFF_MB2/4` with `QN`,
`ICG_POS/NEG`, and transparent lockup latches `LOCKUP_LATCH_H/L`). -/
def genericCellEntries : List (String × CellKind) :=
  let arstHi : DffResetSpec := { kind := .async, pin := some "RST", pol := .high }
  let arstLo : DffResetSpec := { kind := .async, pin := some "RST_N", pol := .low }
  let srstHi : DffResetSpec := { kind := .sync, pin := some "RST", pol := .high }
  let srstLo : DffResetSpec := { kind := .sync, pin := some "RST_N", pol := .low }
  let asetHi : DffResetSpec :=
    { kind := .async, pin := some "SET", pol := .high, resetVal := true }
  let asetLo : DffResetSpec :=
    { kind := .async, pin := some "SET_N", pol := .low, resetVal := true }
  let ssetHi : DffResetSpec :=
    { kind := .sync, pin := some "SET", pol := .high, resetVal := true }
  let ssetLo : DffResetSpec :=
    { kind := .sync, pin := some "SET_N", pol := .low, resetVal := true }
  let enHi : Option DffEnableSpec := some { pin := "EN", pol := .high }
  let enLo : Option DffEnableSpec := some { pin := "EN_N", pol := .low }
  [ ("AND2", comb2 "A" "B" (.and (.pin "A") (.pin "B")))
  , ("AND3", comb3 "A" "B" "C" (.and (.and (.pin "A") (.pin "B")) (.pin "C")))
  , ("OR2", comb2 "A" "B" (.or (.pin "A") (.pin "B")))
  , ("OR3", comb3 "A" "B" "C" (.or (.or (.pin "A") (.pin "B")) (.pin "C")))
  , ("NAND2", comb2 "A" "B" (.not (.and (.pin "A") (.pin "B"))))
  , ("NAND3", comb3 "A" "B" "C" (.not (.and (.and (.pin "A") (.pin "B")) (.pin "C"))))
  , ("NOR2", comb2 "A" "B" (.not (.or (.pin "A") (.pin "B"))))
  , ("NOR3", comb3 "A" "B" "C" (.not (.or (.or (.pin "A") (.pin "B")) (.pin "C"))))
  , ("XOR2", comb2 "A" "B" (.xor (.pin "A") (.pin "B")))
  , ("XNOR2", comb2 "A" "B" (.not (.xor (.pin "A") (.pin "B"))))
  , ("INV", comb1 "A" (.not (.pin "A")))
  , ("BUF", comb1 "A" (.pin "A"))
  , ("MUX2", .comb
      { inputs := ["A", "B", "S"]
      , outputs := [("Y", .ite (.pin "S") (.pin "B") (.pin "A"))] })
  , ("AOI21", .comb
      { inputs := ["A1", "A2", "B"]
      , outputs := [("Y", .not (.or (.and (.pin "A1") (.pin "A2")) (.pin "B")))] })
  , ("OAI21", .comb
      { inputs := ["A1", "A2", "B"]
      , outputs := [("Y", .not (.and (.or (.pin "A1") (.pin "A2")) (.pin "B")))] })
  , ("AOI22", .comb
      { inputs := ["A1", "A2", "B1", "B2"]
      , outputs :=
          [("Y", .not (.or (.and (.pin "A1") (.pin "A2")) (.and (.pin "B1") (.pin "B2"))))] })
  , ("OAI22", .comb
      { inputs := ["A1", "A2", "B1", "B2"]
      , outputs :=
          [("Y", .not (.and (.or (.pin "A1") (.pin "A2")) (.or (.pin "B1") (.pin "B2"))))] })
  , ("HA", .comb
      { inputs := ["A", "B"]
      , outputs :=
          [ ("SUM", .xor (.pin "A") (.pin "B"))
          , ("CO", .and (.pin "A") (.pin "B")) ] })
  , ("FA", .comb
      { inputs := ["A", "B", "CI"]
      , outputs :=
          [ ("SUM", .xor (.xor (.pin "A") (.pin "B")) (.pin "CI"))
          , ("CO", .or (.and (.pin "A") (.pin "B"))
              (.and (.pin "CI") (.xor (.pin "A") (.pin "B")))) ] })
  , ("TIE0", .comb { inputs := [], outputs := [("Y", .const false)] })
  , ("TIE1", .comb { inputs := [], outputs := [("Y", .const true)] })
  , ("DFF", .dff { lanes := [stdLane] })
  , ("DFF_NEG", .dff { clkPol := .negedge, lanes := [stdLane] })
  , ("DFF_ARST", .dff { lanes := [stdLane none arstHi] })
  , ("DFF_ARST_N", .dff { lanes := [stdLane none arstLo] })
  , ("DFF_SRST", .dff { lanes := [stdLane none srstHi] })
  , ("DFF_SRST_N", .dff { lanes := [stdLane none srstLo] })
  , ("DFF_ASET", .dff { lanes := [stdLane none asetHi] })
  , ("DFF_ASET_N", .dff { lanes := [stdLane none asetLo] })
  , ("DFF_SSET", .dff { lanes := [stdLane none ssetHi] })
  , ("DFF_SSET_N", .dff { lanes := [stdLane none ssetLo] })
  , ("DFF_ARST_ASET", .dff { lanes := [stdLane none arstHi asetHi] })
  , ("DFF_ARST_N_ASET_N", .dff { lanes := [stdLane none arstLo asetLo] })
  , ("DFF_SRST_SSET", .dff { lanes := [stdLane none srstHi ssetHi] })
  , ("DFF_SRST_N_SSET_N", .dff { lanes := [stdLane none srstLo ssetLo] })
  , ("DFF_EN", .dff { lanes := [stdLane enHi] })
  , ("DFF_EN_N", .dff { lanes := [stdLane enLo] })
  , ("DFF_EN_ARST", .dff { lanes := [stdLane enHi arstHi] })
  , ("DFF_EN_ARST_N", .dff { lanes := [stdLane enHi arstLo] })
  , ("DFF_MB2", .dff { lanes := [bankLane 0, bankLane 1] })
  , ("DFF_MB4", .dff { lanes := [bankLane 0, bankLane 1, bankLane 2, bankLane 3] })
  , ("DFF_MB2_ARST_N", .dff { lanes := [bankLane 0 none arstLo, bankLane 1 none arstLo] })
  , ("DFF_MB4_ARST_N", .dff
      { lanes :=
          [ bankLane 0 none arstLo, bankLane 1 none arstLo
          , bankLane 2 none arstLo, bankLane 3 none arstLo ] })
  , ("SDFF", .dff { lanes := [scanLane] })
  , ("SDFF_NEG", .dff { clkPol := .negedge, lanes := [scanLane] })
  , ("SDFF_ARST", .dff { lanes := [scanLane none arstHi] })
  , ("SDFF_ARST_N", .dff { lanes := [scanLane none arstLo] })
  , ("SDFF_SRST", .dff { lanes := [scanLane none srstHi] })
  , ("SDFF_SRST_N", .dff { lanes := [scanLane none srstLo] })
  , ("SDFF_ASET", .dff { lanes := [scanLane none asetHi] })
  , ("SDFF_ASET_N", .dff { lanes := [scanLane none asetLo] })
  , ("SDFF_SSET", .dff { lanes := [scanLane none ssetHi] })
  , ("SDFF_SSET_N", .dff { lanes := [scanLane none ssetLo] })
  , ("SDFF_ARST_ASET", .dff { lanes := [scanLane none arstHi asetHi] })
  , ("SDFF_ARST_N_ASET_N", .dff { lanes := [scanLane none arstLo asetLo] })
  , ("SDFF_SRST_SSET", .dff { lanes := [scanLane none srstHi ssetHi] })
  , ("SDFF_SRST_N_SSET_N", .dff { lanes := [scanLane none srstLo ssetLo] })
  , ("SDFF_EN", .dff { lanes := [scanLane enHi] })
  , ("SDFF_EN_N", .dff { lanes := [scanLane enLo] })
  , ("SDFF_EN_ARST", .dff { lanes := [scanLane enHi arstHi] })
  , ("SDFF_EN_ARST_N", .dff { lanes := [scanLane enHi arstLo] })
  , ("SDFF_MB2", .dff { lanes := scanBankLanes 2 })
  , ("SDFF_MB4", .dff { lanes := scanBankLanes 4 })
  , ("SDFF_MB2_ARST_N", .dff { lanes := scanBankLanes 2 arstLo })
  , ("SDFF_MB4_ARST_N", .dff { lanes := scanBankLanes 4 arstLo })
  , ("SDFF_MB2_SRST_N", .dff { lanes := scanBankLanes 2 srstLo })
  , ("SDFF_MB4_SRST_N", .dff { lanes := scanBankLanes 4 srstLo })
  , ("ICG_POS", .icg { edgePol := .posedge })
  , ("ICG_NEG", .icg { edgePol := .negedge })
  , ("LOCKUP_LATCH_H", .latch
      { dPin := "D", enPin := "E", enPol := .high, qPin := "Q"
      , qnPin := some "QN", transparent := true })
  , ("LOCKUP_LATCH_L", .latch
      { dPin := "D", enPin := "EN", enPol := .low, qPin := "Q"
      , qnPin := some "QN", transparent := true })
  , ("LATCH_H", .latch
      { dPin := "D", enPin := "E", enPol := .high, qPin := "Q"
      , qnPin := some "QN", transparent := false })
  ]

/-- Default generic standard-cell library instance. -/
def genericCellLib : CellLib :=
  CellLib.ofList genericCellEntries

end

end LeanQbe.T.Examples.Cec.Netlist
