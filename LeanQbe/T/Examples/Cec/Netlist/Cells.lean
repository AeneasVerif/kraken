/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import LeanQbe.T.Examples.Cec.Netlist.Syntax

/-!
# Generic Standard-Cell Semantics & Parameterized `CellLib` (`Cec.Netlist.Cells`)

Vendor-neutral standard-cell abstraction for structural netlists:
- `CombExpr`: auditable combinational Boolean formulas over cell input pin names
- `ClockPolarity`, `ActivePol`, `ResetKind`: explicit distinction between **async** vs
  **sync** reset/set, active-high vs active-low reset & enable, and posedge vs negedge
- `DffCellSpec`: single- and multi-bit flip-flops (`DFF_MB2`, `DFF_MB4`)
- `IcgCellSpec`: integrated clock-gating primitives (`ICG_POS`, `ICG_NEG`)
- `BlackboxCellSpec`: black-box macro port declarations
- `CellLib` & `genericCellLib`: parameterized cell lookup table with a complete
  generic standard-cell library
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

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
  deriving DecidableEq, Repr, Inhabited

namespace CombExpr

/-- Evaluate a `CombExpr` given input pin values. -/
def eval (env : String → Bool) : CombExpr → Bool
  | .const v => v
  | .pin p => env p
  | .not e => !(eval env e)
  | .and a b => eval env a && eval env b
  | .or a b => eval env a || eval env b
  | .xor a b => eval env a ^^ eval env b
  | .ite c t f => if eval env c then eval env t else eval env f

/-- Collect all input pin names referenced in a `CombExpr`. -/
def pins : CombExpr → List String
  | .const _ => []
  | .pin p => [p]
  | .not e => e.pins
  | .and a b => a.pins ++ b.pins
  | .or a b => a.pins ++ b.pins
  | .xor a b => a.pins ++ b.pins
  | .ite c t f => c.pins ++ t.pins ++ f.pins

/-- Recognize simple buffer (`inv = false`) or inverter (`inv = true`) expressions
for transparent clock/reset tracing. -/
def asBuffer? : CombExpr → Option (String × Bool)
  | .pin p => some (p, false)
  | .not (.pin p) => some (p, true)
  | _ => none

end CombExpr

/-- Specification of a combinational (or tie) standard cell. -/
structure CombCellSpec where
  inputs : List String
  outputs : List (String × CombExpr)
  deriving DecidableEq, Repr, Inhabited

/-! ## 2. Clock, Enable, Reset & Sequential Cell Specifications -/

/-- Active clock edge polarity. -/
inductive ClockPolarity where
  | posedge
  | negedge
  deriving DecidableEq, Repr, Inhabited

namespace ClockPolarity

/-- Invert clock edge polarity (across a clock inverter). -/
def flip : ClockPolarity → ClockPolarity
  | .posedge => .negedge
  | .negedge => .posedge

end ClockPolarity

/-- Active signal polarity (active-high vs active-low). -/
inductive ActivePol where
  | high
  | low
  deriving DecidableEq, Repr, Inhabited

namespace ActivePol

/-- Invert active polarity (across a signal inverter). -/
def flip : ActivePol → ActivePol
  | .high => .low
  | .low => .high

/-- Whether a Boolean signal value triggers an active condition under this polarity. -/
def isActive (pol : ActivePol) (v : Bool) : Bool :=
  match pol with
  | .high => v
  | .low => !v

/-- Target Boolean constant matching active polarity (`high ↦ true`, `low ↦ false`). -/
def activeBool : ActivePol → Bool
  | .high => true
  | .low => false

end ActivePol

/-- Flip-flop reset/preset timing discipline: none, asynchronous, or synchronous. -/
inductive ResetKind where
  | none
  | async
  | sync
  deriving DecidableEq, Repr, Inhabited

/-- Reset/preset specification for one flip-flop lane. -/
structure DffResetSpec where
  kind : ResetKind := .none
  pin : Option String := none
  pol : ActivePol := .high
  resetVal : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Enable specification for one flip-flop lane. -/
structure DffEnableSpec where
  pin : String
  pol : ActivePol := .high
  deriving DecidableEq, Repr, Inhabited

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
  deriving DecidableEq, Repr, Inhabited

/-- Single- or multi-bit D flip-flop standard-cell specification. -/
structure DffCellSpec where
  clkPin : String := "CLK"
  clkPol : ClockPolarity := .posedge
  lanes : List DffLaneSpec
  deriving DecidableEq, Repr, Inhabited

/-- Integrated clock-gating (`ICG`) cell specification. -/
structure IcgCellSpec where
  clkPin : String := "CLK"
  enPin : String := "EN"
  enPol : ActivePol := .high
  tePin : Option String := some "TE"
  gclkPin : String := "GCLK"
  edgePol : ClockPolarity := .posedge
  deriving DecidableEq, Repr, Inhabited

/-- Named port of a black-box macro cell. -/
structure BlackboxPortSpec where
  name : String
  dir : PortDir
  width : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- Black-box macro cell interface specification. -/
structure BlackboxCellSpec where
  ports : List BlackboxPortSpec
  deriving DecidableEq, Repr, Inhabited

/-- Classification and operational semantics of a standard cell or macro. -/
inductive CellKind where
  | comb (spec : CombCellSpec)
  | dff (spec : DffCellSpec)
  | icg (spec : IcgCellSpec)
  | blackbox (spec : BlackboxCellSpec)
  deriving DecidableEq, Repr, Inhabited

/-! ## 3. Parameterized Cell Library & Generic Standard-Cell Library -/

/-- Parameterized cell-name lookup table mapping cell type names to `CellKind`. -/
structure CellLib where
  lookup : String → Option CellKind

namespace CellLib

/-- Empty cell library. -/
def empty : CellLib := ⟨fun _ => none⟩

/-- Construct a `CellLib` from an association list of `(cellType, CellKind)` entries. -/
def ofList (entries : List (String × CellKind)) : CellLib :=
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

def stdLane (en : Option DffEnableSpec := none)
    (rst : DffResetSpec := {}) : DffLaneSpec :=
  { dPin := "D", qPin := "Q", qnPin := some "QN", en := en, rst := rst }

def bankLane (idx : Nat) : DffLaneSpec :=
  { dPin := s!"D{idx}", qPin := s!"Q{idx}" }

/-- Generic, vendor-neutral standard-cell library (`AND2`, `OR2`, `NAND2`, `NOR2`, `XOR2`,
`XNOR2`, `INV`, `BUF`, `MUX2`, `AOI21`, `OAI21`, `HA`, `FA`, `TIE0`, `TIE1`, `DFF`,
`DFF_ARST`, `DFF_SRST`, `DFF_EN`, `DFF_EN_ARST`, `DFF_MB2`, `DFF_MB4`, `ICG_POS`, `ICG_NEG`,
plus active-low and negedge variants). -/
def genericCellEntries : List (String × CellKind) :=
  [ ("AND2", comb2 "A" "B" (.and (.pin "A") (.pin "B")))
  , ("OR2", comb2 "A" "B" (.or (.pin "A") (.pin "B")))
  , ("NAND2", comb2 "A" "B" (.not (.and (.pin "A") (.pin "B"))))
  , ("NOR2", comb2 "A" "B" (.not (.or (.pin "A") (.pin "B"))))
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
  , ("DFF_ARST", .dff
      { lanes := [stdLane none { kind := .async, pin := some "RST", pol := .high }] })
  , ("DFF_ARST_N", .dff
      { lanes := [stdLane none { kind := .async, pin := some "RST_N", pol := .low }] })
  , ("DFF_SRST", .dff
      { lanes := [stdLane none { kind := .sync, pin := some "RST", pol := .high }] })
  , ("DFF_SRST_N", .dff
      { lanes := [stdLane none { kind := .sync, pin := some "RST_N", pol := .low }] })
  , ("DFF_ASET", .dff
      { lanes :=
          [stdLane none
            { kind := .async, pin := some "SET", pol := .high, resetVal := true }] })
  , ("DFF_SSET", .dff
      { lanes :=
          [stdLane none
            { kind := .sync, pin := some "SET", pol := .high, resetVal := true }] })
  , ("DFF_EN", .dff { lanes := [stdLane (some { pin := "EN", pol := .high })] })
  , ("DFF_EN_N", .dff { lanes := [stdLane (some { pin := "EN_N", pol := .low })] })
  , ("DFF_EN_ARST", .dff
      { lanes :=
          [stdLane (some { pin := "EN", pol := .high })
            { kind := .async, pin := some "RST", pol := .high }] })
  , ("DFF_MB2", .dff { lanes := [bankLane 0, bankLane 1] })
  , ("DFF_MB4", .dff { lanes := [bankLane 0, bankLane 1, bankLane 2, bankLane 3] })
  , ("ICG_POS", .icg { edgePol := .posedge })
  , ("ICG_NEG", .icg { edgePol := .negedge })
  ]

/-- Default generic standard-cell library instance. -/
def genericCellLib : CellLib :=
  CellLib.ofList genericCellEntries

end

end LeanQbe.T.Examples.Cec.Netlist
