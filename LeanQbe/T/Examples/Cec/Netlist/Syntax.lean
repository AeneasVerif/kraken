/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Structural Gate-Level Verilog AST (`Cec.Netlist.Syntax`)

Pure-Lean abstract syntax tree for a general-purpose structural gate-level Verilog subset:
- Module headers (`module`, port list, optional `(* blackbox *)` attribute)
- Net and port declarations (`input`, `output`, `inout`, `wire`, scalar and `[msb:lsb]` buses)
- Continuous `assign` statements and sized binary/hex/decimal constant literals (`1'b0`, `1'b1`)
- Named-port cell instances (`.P(expr)` and unconnected `.P()`), concatenations (`{a, b}`),
  bit-selects (`w[i]`), part-selects (`w[m:l]`), and escaped identifiers (`\foo[0] `)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-- Direction of a module port declaration. -/
inductive PortDir where
  | input
  | output
  | inout
  deriving DecidableEq

/-- Bit range `[msb : lsb]` of a vector net or port. -/
structure BitRange where
  msb : Nat
  lsb : Nat
  deriving DecidableEq

namespace BitRange

/-- Number of bits in `[msb : lsb]`. -/
def width (r : BitRange) : Nat :=
  if r.msb ≥ r.lsb then r.msb - r.lsb + 1 else r.lsb - r.msb + 1

/-- Ordered list of bit indices from MSB to LSB. -/
def indices (r : BitRange) : List Nat :=
  let w := r.width
  if r.msb ≥ r.lsb then
    (List.range w).map (fun k => r.msb - k)
  else
    (List.range w).map (fun k => r.msb + k)

/-- Check whether `idx` lies within `[msb : lsb]`. -/
def contains (r : BitRange) (idx : Nat) : Bool :=
  if r.msb ≥ r.lsb then r.lsb ≤ idx && idx ≤ r.msb
  else r.msb ≤ idx && idx ≤ r.lsb

end BitRange

/-- Declaration of a scalar or vector net/port (`dir = none` for internal `wire`). -/
structure NetDecl where
  dir : Option PortDir := none
  range : Option BitRange := none
  name : String

namespace NetDecl

/-- Ordered bit indices of a net declaration (`[0]` for scalar). -/
def indices (d : NetDecl) : List Nat :=
  match d.range with
  | none => [0]
  | some r => r.indices

/-- Bit width of a net declaration (`1` for scalar). -/
def width (d : NetDecl) : Nat :=
  match d.range with
  | none => 1
  | some r => r.width

end NetDecl

/-- Structural netlist expression appearing in `assign` and cell port connections. -/
inductive Expr where
  /-- Constant bit vector stored MSB-first (e.g. `1'b0` -> `[false]`). -/
  | const (bits : List Bool)
  /-- Scalar or vector identifier (escaped identifiers retain leading `\`). -/
  | ident (name : String)
  /-- Single-bit select `name[idx]`. -/
  | bitSelect (name : String) (idx : Nat)
  /-- Vector part-select `name[msb:lsb]`. -/
  | partSelect (name : String) (msb lsb : Nat)
  /-- Concatenation `{e1, e2, ...}` ordered MSB-first. -/
  | concat (elems : List Expr)

/-- Continuous assignment `assign lhs = rhs;`. -/
structure AssignStmt where
  lhs : Expr
  rhs : Expr

/-- Named port connection `.port(expr)` (or `.port()` when `expr = none`). -/
structure PortConn where
  port : String
  expr : Option Expr

/-- Gate or sequential cell instance `cellType instName (.P(expr), ...);`. -/
structure CellInst where
  cellType : String
  instName : String
  conns : List PortConn

/-- Parsed structural Verilog module (or black-box module declaration). -/
structure NetlistModule where
  name : String
  ports : List String := []
  decls : List NetDecl := []
  assigns : List AssignStmt := []
  insts : List CellInst := []
  isBlackbox : Bool := false

namespace NetlistModule

/-- Look up the declaration of `netName`, preferring port declarations over plain `wire`. -/
def findDecl? (m : NetlistModule) (netName : String) : Option NetDecl :=
  match m.decls.find? (fun d => d.name == netName && d.dir.isSome) with
  | some d => some d
  | none => m.decls.find? (fun d => d.name == netName)

end NetlistModule

/-- Collection of structural Verilog modules parsed from a netlist source file. -/
structure VerilogDesign where
  modules : List NetlistModule

end

public section

namespace Expr

/-- Structural equality on netlist expressions. -/
def beq : Expr → Expr → Bool
  | .const b1, .const b2 => b1 == b2
  | .ident n1, .ident n2 => n1 == n2
  | .bitSelect n1 i1, .bitSelect n2 i2 => n1 == n2 && i1 == i2
  | .partSelect n1 m1 l1, .partSelect n2 m2 l2 => n1 == n2 && m1 == m2 && l1 == l2
  | .concat es1, .concat es2 => beqList es1 es2
  | _, _ => false
where
  beqList : List Expr → List Expr → Bool
    | [], [] => true
    | x :: xs, y :: ys => beq x y && beqList xs ys
    | _, _ => false

instance : BEq Expr := ⟨Expr.beq⟩

end Expr

end

@[expose] public section
deriving instance DecidableEq for NetDecl
end

public section
deriving instance BEq for AssignStmt, PortConn, CellInst, NetlistModule, VerilogDesign
deriving instance Repr, Inhabited for
  PortDir, BitRange, NetDecl, Expr, AssignStmt, PortConn, CellInst, NetlistModule, VerilogDesign

namespace NetlistModule

/-- Primary port declarations in module header port order. -/
def portDecls (m : NetlistModule) : List NetDecl :=
  m.ports.filterMap fun p =>
    m.decls.find? (fun d => d.name == p && d.dir.isSome)

end NetlistModule

namespace VerilogDesign

/-- Look up a module definition by name. -/
def findModule? (d : VerilogDesign) (name : String) : Option NetlistModule :=
  d.modules.find? (fun m => m.name == name)

end VerilogDesign

end

end LeanQbe.T.Examples.Cec.Netlist
