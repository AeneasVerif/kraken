/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Emit.Sv
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Synthesizable, Verilator-Lint-Clean Verilog-2001 Emitter (`TinySilicon.Emit.Verilog2001`)

Pure Tier-0 (`<= std3`), completely untrusted Verilog-2001 emitter lowering flat `WordModule`
and modular `ModWordPkg` circuits directly into clean IEEE 1364-2001 RTL accepted with zero
warnings by `verilator --lint-only`, `yosys`, and `librelane` (`openroad` / `klayout` / `magic` /
`netgen`).

Trust model: this emitter sits **100% outside the TCB** — every synthesized and post-P&R gate
netlist (`final/nl/<top>.nl.v`) is proved bit-for-bit equivalent directly back to the Quartz
`QSeqModule` via `Cec.Netlist.SiliconMiterBridge.qSeqSiliconStepEquiv_of_zero_gap_posts`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Emit.Pp
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. Width-Safe Verilog-2001 Helpers -/

/-- Named top-level port segment slicing a packed `QType` bit vector (in LSB-to-MSB order). -/
structure PortSlice where
  name  : String
  width : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Collect named `PortSlice`s matching `QType.pack` (for `.struct`, head is HIGH bits, tail is
LOW bits, so emitting fields in reverse order yields contiguous LSB-to-MSB slices). -/
def structPortSlices (t : QType) (fallbackName : String) : List PortSlice :=
  match t with
  | .struct _ fs =>
    (fs.reverse.filterMap fun (nm, ft) =>
      if ft.size == 0 then none else some { name := nm, width := ft.size })
  | _ =>
    if t.size == 0 then [] else [{ name := fallbackName, width := t.size }]

/-- Optional asynchronous active-low reset binding on a sequential top module. -/
structure AsyncResetCfg where
  rstPortName : String := "rst_n"
  resetValHex : String := "0"
  deriving DecidableEq, Repr, Inhabited

/-- Render a Verilog-2001 range declaration `[w-1:0] ` (empty string for 1-bit wires). -/
def vRange (w : Nat) : String :=
  if w ≤ 1 then "" else s!"[{w - 1}:0] "

/-- Render a bit-select `s[idx]` (avoiding illegal indexing on 1-bit scalars). -/
def vBit (s : String) (w idx : Nat) : String :=
  if w ≤ 1 then s else s!"{s}[{idx}]"

/-- Render a part-select `s[hi:lo]` (avoiding redundant/illegal slices on scalars). -/
def vSlice (s : String) (aw lo len : Nat) : String :=
  if len == 0 then ""
  else if lo >= aw then s!"\{{len}\{1'b0}}"
  else if lo == 0 && len == aw then s
  else if lo + len ≤ aw then
    if len == 1 then vBit s aw lo else s!"{s}[{lo + len - 1}:{lo}]"
  else
    let avail := aw - lo
    let pad := len - avail
    let loExpr := if avail == 1 then vBit s aw lo else s!"{s}[{aw - 1}:{lo}]"
    s!"\{\{{pad}\{1'b0}}, {loExpr}}"

/-- Render a zero-constant of width `w > 0`. -/
def vZero (w : Nat) : String :=
  if w ≤ 1 then "1'b0" else s!"{w}'h0"

/-- Render a `BitVec w` constant in Verilog-2001 hex notation (`w'h...`). -/
def vConst {w : Nat} (v : BitVec w) : String :=
  if w == 0 then "" else s!"{w}'h{natToHex v.toNat}"

/-- Render an exact-width Verilog-2001 RHS expression for a single `WordOp`. -/
def emitWordOpRhs (slotName : Nat → String) (op : WordOp) : String :=
  match op with
  | .const _ v => vConst v
  | .not w a => if w == 0 then "" else s!"~{slotName a}"
  | .and w a b => if w == 0 then "" else s!"({slotName a} & {slotName b})"
  | .or w a b => if w == 0 then "" else s!"({slotName a} | {slotName b})"
  | .xor w a b => if w == 0 then "" else s!"({slotName a} ^ {slotName b})"
  | .add w a b => if w == 0 then "" else s!"({slotName a} + {slotName b})"
  | .sub w a b => if w == 0 then "" else s!"({slotName a} - {slotName b})"
  | .mul w a b => if w == 0 then "" else s!"({slotName a} * {slotName b})"
  | .shl w nw a s =>
    if w == 0 then "" else if nw == 0 then slotName a else s!"({slotName a} << {slotName s})"
  | .lshr w nw a s =>
    if w == 0 then "" else if nw == 0 then slotName a else s!"({slotName a} >> {slotName s})"
  | .ashr w nw a s =>
    if w == 0 then "" else if nw == 0 then slotName a
    else s!"($signed({slotName a}) >>> {slotName s})"
  | .eq w a b => if w == 0 then "1'b1" else s!"({slotName a} == {slotName b})"
  | .ult w a b => if w == 0 then "1'b0" else s!"({slotName a} < {slotName b})"
  | .slt w a b => if w == 0 then "1'b0" else s!"($signed({slotName a}) < $signed({slotName b}))"
  | .extract aw lo len a => vSlice (slotName a) aw lo len
  | .concat w1 w2 hi lo =>
    if w1 == 0 && w2 == 0 then ""
    else if w1 == 0 then slotName lo
    else if w2 == 0 then slotName hi
    else s!"\{{slotName hi}, {slotName lo}}"
  | .zext aw w' a =>
    if w' == 0 then ""
    else if aw == 0 then vZero w'
    else if w' == aw then slotName a
    else if w' > aw then s!"\{\{{w' - aw}\{1'b0}}, {slotName a}}"
    else vSlice (slotName a) aw 0 w'
  | .sext aw w' a =>
    if w' == 0 then ""
    else if aw == 0 then vZero w'
    else if w' == aw then slotName a
    else if w' > aw then
      let signBit := vBit (slotName a) aw (aw - 1)
      s!"\{\{{w' - aw}\{{signBit}}}, {slotName a}}"
    else vSlice (slotName a) aw 0 w'
  | .rep ew n a =>
    if ew * n == 0 then "" else if n == 1 then slotName a else s!"\{{n}\{{slotName a}}}"
  | .ite w c t f =>
    if w == 0 then "" else s!"({slotName c} ? {slotName t} : {slotName f})"

/-! ## 2. Modular `ModWordPkg` Combinational + Sequential Verilog-2001 Emitter -/

/-- Emit one combinational `ModWordFn` inside a `ModWordPkg` as a standalone Verilog-2001 module
named `{pfx}_fn_{fnIdx}`. -/
def emitModWordFnModule (pfx : String) (fnIdx : Nat) (f : ModWordFn) : String := Id.run do
  let modName := s!"{pfx}_fn_{fnIdx}"
  let mut lines : Array String := #[]
  let mut hdrPorts : Array String := #[]
  if f.inW > 0 then hdrPorts := hdrPorts.push s!"  input  wire {vRange f.inW}in_bus"
  if f.outW > 0 then hdrPorts := hdrPorts.push s!"  output wire {vRange f.outW}out_bus"
  lines := lines.push "/* verilator lint_off UNUSEDSIGNAL */"
  lines := lines.push "/* verilator lint_off DECLFILENAME */"
  lines := lines.push s!"module {modName} ("
  lines := lines.push (String.intercalate ",\n" hdrPorts.toList)
  lines := lines.push ");"
  let slotName (idx : Nat) : String :=
    if idx == 0 then "in_bus" else s!"w_{idx}"
  for h : k in [0:f.stmts.size] do
    let slotIdx := k + 1
    match f.stmts[k] with
    | .prim op =>
      let w := op.outWidth
      if w > 0 then
        let rhs := emitWordOpRhs slotName op
        lines := lines.push s!"  wire {vRange w}w_{slotIdx};"
        lines := lines.push s!"  assign w_{slotIdx} = {rhs};"
    | .call calleeIdx inW outW argSlot =>
      if outW > 0 then
        lines := lines.push s!"  wire {vRange outW}w_{slotIdx};"
      let mut conns : Array String := #[]
      if inW > 0 then conns := conns.push s!".in_bus({slotName argSlot})"
      if outW > 0 then conns := conns.push s!".out_bus(w_{slotIdx})"
      let connStr := String.intercalate ", " conns.toList
      lines := lines.push s!"  {pfx}_fn_{calleeIdx} u_call_{slotIdx} ({connStr});"
  if f.outW > 0 then
    lines := lines.push s!"  assign out_bus = {slotName f.outSlot};"
  lines := lines.push "endmodule"
  lines := lines.push "/* verilator lint_on DECLFILENAME */"
  lines := lines.push "/* verilator lint_on UNUSEDSIGNAL */"
  return String.intercalate "\n" lines.toList

/-- Emit a complete `ModWordPkg` (with root `pkg.fns[pkg.fns.size - 1]` taking `(State ++ In)`
packed LSB-first as `In` low, `State` high — matching `flattenModQSeq`!) wrapped in a top-level
clocked sequential module `topName` with named ports (`inSlices`, `outSlices`). -/
def emitModWordPkgSeqVerilog (topName : String) (pkg : ModWordPkg)
    (inW stateW outW : Nat)
    (inSlices outSlices : List PortSlice)
    (asyncRst? : Option AsyncResetCfg := none) : String := Id.run do
  let mut parts : Array String := #[]
  parts := parts.push "// Generated by LeanQbe TinySilicon.Emit.Verilog2001 (untrusted emitter)"
  parts := parts.push "// Verified post-P&R via SiliconMiterBridge (<= std3)"
  parts := parts.push ""
  for h : i in [0:pkg.fns.size] do
    parts := parts.push (emitModWordFnModule topName i pkg.fns[i])
    parts := parts.push ""
  let rootIdx := pkg.fns.size - 1
  let mut top : Array String := #[]
  let mut ports : Array String := #[s!"  input  wire clk"]
  for p in inSlices do
    ports := ports.push s!"  input  wire {vRange p.width}{p.name}"
  for p in outSlices do
    ports := ports.push s!"  output wire {vRange p.width}{p.name}"
  top := top.push s!"module {topName} ("
  top := top.push (String.intercalate ",\n" ports.toList)
  top := top.push ");"
  -- Pack input ports (inSlices is LSB-to-MSB, so Verilog concat is MSB-to-LSB = reversed)
  if inW > 0 then
    let inConcat := String.intercalate ", " (inSlices.reverse.map (·.name))
    top := top.push s!"  wire {vRange inW}in_packed = \{{inConcat}};"
  if stateW > 0 then
    top := top.push s!"  reg  {vRange stateW}state_q;"
    top := top.push s!"  wire {vRange stateW}state_next;"
  if outW > 0 then
    top := top.push s!"  wire {vRange outW}out_packed;"
  let combInW := stateW + inW
  let combOutW := stateW + outW
  if combInW > 0 then
    let combInExpr :=
      if stateW > 0 && inW > 0 then "{state_q, in_packed}"
      else if stateW > 0 then "state_q"
      else "in_packed"
    top := top.push s!"  wire {vRange combInW}step_in = {combInExpr};"
  if combOutW > 0 then
    top := top.push s!"  wire {vRange combOutW}step_out;"
  let mut rootConns : Array String := #[]
  if combInW > 0 then rootConns := rootConns.push ".in_bus(step_in)"
  if combOutW > 0 then rootConns := rootConns.push ".out_bus(step_out)"
  top := top.push
    s!"  {topName}_fn_{rootIdx} u_step ({String.intercalate ", " rootConns.toList});"
  -- `QSeqModule.step` returns `(.pair State Out)`, where `State` is HIGH bits and `Out` is LOW!
  if outW > 0 then
    top := top.push s!"  assign out_packed = {vSlice "step_out" combOutW 0 outW};"
  if stateW > 0 then
    top := top.push s!"  assign state_next = {vSlice "step_out" combOutW outW stateW};"
    match asyncRst? with
    | none =>
      top := top.push "  always @(posedge clk) begin"
      top := top.push "    state_q <= state_next;"
      top := top.push "  end"
    | some cfg =>
      top := top.push s!"  always @(posedge clk or negedge {cfg.rstPortName}) begin"
      top := top.push s!"    if (!{cfg.rstPortName})"
      top := top.push s!"      state_q <= {stateW}'h{cfg.resetValHex};"
      top := top.push "    else"
      top := top.push "      state_q <= state_next;"
      top := top.push "  end"
  -- Unpack out_packed into named outSlices (LSB-to-MSB)
  let mut bitOff : Nat := 0
  for p in outSlices do
    if p.width > 0 then
      top := top.push s!"  assign {p.name} = {vSlice "out_packed" outW bitOff p.width};"
      bitOff := bitOff + p.width
  top := top.push "endmodule"
  parts := parts.push (String.intercalate "\n" top.toList)
  return String.intercalate "\n" parts.toList ++ "\n"

/-! ## 3. Flat `WordModule` Emitter & Basic Sanity Lemmas (`<= std3`) -/

/-- Emit a flat `WordModule In Reg Out` as a single Verilog-2001 module. -/
def emitWordModuleVerilog {In Reg Out : List Nat} (topName : String)
    (m : WordModule In Reg Out)
    (inNames regNames outNames : List String)
    (asyncRst? : Option AsyncResetCfg := none) : String := Id.run do
  let nIn := In.length
  let nReg := Reg.length
  let mut lines : Array String := #[]
  let mut ports : Array String := #["  input  wire clk"]
  for i in [0:nIn] do
    let w := In.getD i 0
    if w > 0 then
      let nm := inNames.getD i s!"in_{i}"
      ports := ports.push s!"  input  wire {vRange w}{nm}"
  for i in [0:Out.length] do
    let w := Out.getD i 0
    if w > 0 then
      let nm := outNames.getD i s!"out_{i}"
      ports := ports.push s!"  output wire {vRange w}{nm}"
  lines := lines.push s!"module {topName} ("
  lines := lines.push (String.intercalate ",\n" ports.toList)
  lines := lines.push ");"
  for i in [0:nReg] do
    let w := Reg.getD i 0
    if w > 0 then
      let nm := regNames.getD i s!"reg_{i}"
      lines := lines.push s!"  reg  {vRange w}{nm};"
  let slotName (idx : Nat) : String :=
    if idx < nIn then inNames.getD idx s!"in_{idx}"
    else if idx < nIn + nReg then regNames.getD (idx - nIn) s!"reg_{idx - nIn}"
    else s!"s_{idx}"
  for h : k in [0:m.stmts.size] do
    let op := m.stmts[k]
    let w := op.outWidth
    if w > 0 then
      let sIdx := nIn + nReg + k
      let rhs := emitWordOpRhs slotName op
      lines := lines.push s!"  wire {vRange w}s_{sIdx};"
      lines := lines.push s!"  assign s_{sIdx} = {rhs};"
  for i in [0:Out.length] do
    let w := Out.getD i 0
    if w > 0 then
      let nm := outNames.getD i s!"out_{i}"
      let sIdx := m.outSlots.getD i 0
      lines := lines.push s!"  assign {nm} = {slotName sIdx};"
  if nReg > 0 then
    match asyncRst? with
    | none =>
      lines := lines.push "  always @(posedge clk) begin"
      for i in [0:nReg] do
        let w := Reg.getD i 0
        if w > 0 then
          let nm := regNames.getD i s!"reg_{i}"
          let nxt := m.nextRegSlots.getD i 0
          lines := lines.push s!"    {nm} <= {slotName nxt};"
      lines := lines.push "  end"
    | some cfg =>
      lines := lines.push s!"  always @(posedge clk or negedge {cfg.rstPortName}) begin"
      lines := lines.push s!"    if (!{cfg.rstPortName}) begin"
      for i in [0:nReg] do
        let w := Reg.getD i 0
        if w > 0 then
          let nm := regNames.getD i s!"reg_{i}"
          lines := lines.push s!"      {nm} <= {vZero w};"
      lines := lines.push "    end else begin"
      for i in [0:nReg] do
        let w := Reg.getD i 0
        if w > 0 then
          let nm := regNames.getD i s!"reg_{i}"
          let nxt := m.nextRegSlots.getD i 0
          lines := lines.push s!"      {nm} <= {slotName nxt};"
      lines := lines.push "    end"
      lines := lines.push "  end"
  lines := lines.push "endmodule"
  lines := lines.push "/* verilator lint_on DECLFILENAME */"
  lines := lines.push "/* verilator lint_on UNUSEDSIGNAL */"
  return String.intercalate "\n" lines.toList ++ "\n"

theorem vRange_one : vRange 1 = "" := rfl

theorem vZero_one : vZero 1 = "1'b0" := rfl

theorem vConst_zero_8 : vConst (0#8) = toString 8 ++ "'h0" := by
  simp only [vConst, beq_iff_eq, show (8 : Nat) ≠ 0 by decide, ↓reduceIte,
    BitVec.toNat_zero, natToHex_zero, String.append_assoc]
  rfl

#assert_std3 vRange_one
#assert_std3 vZero_one
#assert_std3 vConst_zero_8

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
