/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# PDK-Parameterized Clock-Gated Verilog-2001 Emitter (`TinySilicon.Emit.Verilog2001Icg`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) untrusted Verilog-2001 emitter extending
`TinySilicon.Emit.Verilog2001` with Integrated Clock Gating (ICG) support for:
- **`IcgPdkTarget.behavioral`**: glitch-free active-low latch + AND gate (Verilator-lint-clean).
- **`IcgPdkTarget.ihpSg13g2`**: official IHP SG13G2 `sg13g2_lgcp_1` (`.CLK`, `.GATE`, `.GCLK`;
  3-pin non-scan ICG matching `sg13g2_stdcell.v` and `StdCellsIhpSg13g2.arch_lgcp`).
- **`IcgPdkTarget.ihpSg13g2Scan`**: official IHP SG13G2 `sg13g2_slgcp_1` (`.CLK`, `.GATE`,
  `.SCE(1'b0)`, `.GCLK`; 4-pin scan-capable ICG matching `StdCellsIhpSg13g2.arch_slgcp`).
- **`IcgPdkTarget.ihpSg13cmos5l`**: official IHP SG13CMOS5L `sg13cmos5l_lgcp_1` (`.CLK`, `.GATE`,
  `.GCLK`; pin-compatible 3-pin non-scan ICG matching `sg13cmos5l_stdcell.v`).
- **`IcgPdkTarget.ihpSg13cmos5lScan`**: official IHP SG13CMOS5L `sg13cmos5l_slgcp_1` (`.CLK`,
  `.GATE`, `.SCE(1'b0)`, `.GCLK`; pin-compatible 4-pin scan-capable ICG).
- **`IcgPdkTarget.gf180mcu`**: official GF180MCU 7T 5V `gf180mcu_fd_sc_mcu7t5v0__icgtp_2`
  (`.CLK`, `.E`, `.TE(1'b0)`, `.Q`; matching `gf180mcu_fd_sc_mcu7t5v0.v` and
  `StdCellsGf180.arch_icgtp`).

## Split-Bank Register Architecture (Zero `MULTIDRIVEN` Warnings)
Instead of driving disjoint bit-slices of a single `reg [stateW-1:0] state_q` from two separate
`always` blocks (which triggers Verilator `MULTIDRIVEN`), `emitModWordPkgSeqVerilogGated` emits
separate always-on (`state_aon_hi_q` / `state_aon_lo_q` on `posedge clk`) and gated
(`state_gated_q` on `posedge gclk`) register banks reassembled via a single continuous `wire`
concatenation `state_q`. Post-P&R equivalence is handled natively by `ClockTraceProofs` +
`ElabAigNative` + `VerilogSpanNative` (`VSP1`), which lower every `gclk`-clocked flop to
`ite effEn d q` matching single-clock Quartz stutter.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Emit.Pp
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180

@[expose] public section

/-! ## 1. PDK ICG Target Definitions & Foundry Pin Audit -/

/-- Clock-gating implementation target for `emitModWordPkgSeqVerilogGated`. -/
inductive IcgPdkTarget where
  /-- Pure behavioral glitch-free active-low-latch + AND ICG for portable RTL simulation. -/
  | behavioral
  /-- Official IHP SG13G2 130nm `sg13g2_lgcp_1` (`.CLK`, `.GATE`, `.GCLK`; no scan pin). -/
  | ihpSg13g2
  /-- Official IHP SG13G2 130nm `sg13g2_slgcp_1` (`.CLK`, `.GATE`, `.SCE(1'b0)`, `.GCLK`). -/
  | ihpSg13g2Scan
  /-- Official IHP SG13CMOS5L 130nm `sg13cmos5l_lgcp_1` (`.CLK`, `.GATE`, `.GCLK`). -/
  | ihpSg13cmos5l
  /-- Official IHP SG13CMOS5L 130nm `sg13cmos5l_slgcp_1` (`.CLK`, `.GATE`, `.SCE`, `.GCLK`). -/
  | ihpSg13cmos5lScan
  /-- Official GF180MCU 180nm 7T 5V `gf180mcu_fd_sc_mcu7t5v0__icgtp_2` (`.TE(1'b0)`). -/
  | gf180mcu
  deriving DecidableEq, Repr, Inhabited

/-- Foundry standard-cell name for a physical `IcgPdkTarget` (`none` for `.behavioral`). -/
def IcgPdkTarget.cellName? : IcgPdkTarget → Option String
  | .behavioral        => none
  | .ihpSg13g2         => some "sg13g2_lgcp_1"
  | .ihpSg13g2Scan     => some "sg13g2_slgcp_1"
  | .ihpSg13cmos5l     => some "sg13cmos5l_lgcp_1"
  | .ihpSg13cmos5lScan => some "sg13cmos5l_slgcp_1"
  | .gf180mcu          => some "gf180mcu_fd_sc_mcu7t5v0__icgtp_2"

/-- Expected `Cec.Netlist.IcgCellSpec` for a physical `IcgPdkTarget` (`none` for `.behavioral`). -/
def IcgPdkTarget.icgSpec? : IcgPdkTarget → Option IcgCellSpec
  | .behavioral => none
  | .ihpSg13g2 | .ihpSg13cmos5l =>
    some { clkPin := "CLK", enPin := "GATE", enPol := .high
         , tePin := none, gclkPin := "GCLK", edgePol := .posedge }
  | .ihpSg13g2Scan | .ihpSg13cmos5lScan =>
    some { clkPin := "CLK", enPin := "GATE", enPol := .high
         , tePin := some "SCE", gclkPin := "GCLK", edgePol := .posedge }
  | .gf180mcu =>
    some { clkPin := "CLK", enPin := "E", enPol := .high
         , tePin := some "TE", gclkPin := "Q", edgePol := .posedge }

/-- Configuration splitting `state_q[stateW-1:0]` into an always-on bank on `posedge clk` and a
clock-gated bit-range `[gatedLo, gatedHi)` on `posedge gclk` driven by 1 ICG cell. -/
structure ClockGateCfg where
  target      : IcgPdkTarget := .behavioral
  /-- Bit index in `out_packed[outW-1:0]` driving the active-high ICG enable (`clk_en`). -/
  clkEnOutBit : Nat
  /-- Inclusive lower bit offset of the clock-gated register bank inside `state_q`. -/
  gatedLo     : Nat
  /-- Exclusive upper bit offset of the clock-gated register bank inside `state_q`. -/
  gatedHi     : Nat
  /-- Instance name for the ICG cell (also used as prefix for the behavioral latch). -/
  icgInstName : String := "u_icg_main"
  /-- Optional XOR-masked active-low async reset `(rstPortName, fullResetMask)`, automatically
  sliced across `aonLo` / `gated` / `aonHi` banks (preserving `state_*_raw_q` names for
  `ZeroGapBuilder.parseStateBankBitIdx?`). -/
  asyncReset? : Option (String × Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- Render the `w`-bit slice `[lo, lo + w)` of `fullMask` as a Verilog-2001 constant literal. -/
def vMaskSliceHex (fullMask lo w : Nat) : String :=
  let v := (BitVec.ofNat w (fullMask >>> lo)).toNat
  if w == 0 then ""
  else if w == 1 then (if v == 0 then "1'b0" else "1'b1")
  else s!"{w}'h{natToHex v}"

/-- Compute the exact `[lo, hi)` bit range of a named top-level field inside a packed
`QType.struct` (where head fields occupy HIGH bits and tail fields occupy LOW bits). -/
def structFieldBitRange (t : QType) (fieldName : String) : Option (Nat × Nat) :=
  match t with
  | .struct _ fs =>
    let rec go (off : Nat) : List (String × QType) → Option (Nat × Nat)
      | [] => none
      | (nm, ft) :: rest =>
        let w := ft.size
        if nm == fieldName then some (off, off + w)
        else go (off + w) rest
    go 0 fs.reverse
  | _ => none

/-! ## 2. ICG Cell Verilog-2001 Instantiation & Split-Bank Sequential Emitter -/

/-- Emit IEEE 1364-2001 Verilog lines instantiating 1 positive-edge ICG cell for `target`. -/
def emitIcgInstance (target : IcgPdkTarget) (instName clkNet enNet gclkNet : String) :
    List String :=
  match target with
  | .behavioral =>
    [ "  /* verilator lint_off LATCH */"
    , s!"  reg  {instName}_en_latch;"
    , s!"  always @({clkNet} or {enNet}) begin"
    , s!"    if (!{clkNet})"
    , s!"      {instName}_en_latch = {enNet};"
    , "  end"
    , "  /* verilator lint_on LATCH */"
    , s!"  assign {gclkNet} = {clkNet} & {instName}_en_latch;" ]
  | .ihpSg13g2 =>
    [ s!"  sg13g2_lgcp_1 {instName} ("
    , s!"    .CLK({clkNet}),"
    , s!"    .GATE({enNet}),"
    , s!"    .GCLK({gclkNet})"
    , "  );" ]
  | .ihpSg13g2Scan =>
    [ s!"  sg13g2_slgcp_1 {instName} ("
    , s!"    .CLK({clkNet}),"
    , s!"    .GATE({enNet}),"
    , "    .SCE(1'b0),"
    , s!"    .GCLK({gclkNet})"
    , "  );" ]
  | .ihpSg13cmos5l =>
    [ s!"  sg13cmos5l_lgcp_1 {instName} ("
    , s!"    .CLK({clkNet}),"
    , s!"    .GATE({enNet}),"
    , s!"    .GCLK({gclkNet})"
    , "  );" ]
  | .ihpSg13cmos5lScan =>
    [ s!"  sg13cmos5l_slgcp_1 {instName} ("
    , s!"    .CLK({clkNet}),"
    , s!"    .GATE({enNet}),"
    , "    .SCE(1'b0),"
    , s!"    .GCLK({gclkNet})"
    , "  );" ]
  | .gf180mcu =>
    [ "  /* verilator lint_off PINMISSING */"
    , s!"  gf180mcu_fd_sc_mcu7t5v0__icgtp_2 {instName} ("
    , s!"    .CLK({clkNet}),"
    , s!"    .E({enNet}),"
    , "    .TE(1'b0),"
    , s!"    .Q({gclkNet})"
    , "  );"
    , "  /* verilator lint_on PINMISSING */" ]

/-- Emit a complete `ModWordPkg` wrapped in a clock-gated Verilog-2001 top module `topName`,
splitting `state_q[stateW-1:0]` into an always-on bank on `posedge clk` and a gated bank
`[cfg.gatedLo, cfg.gatedHi)` on `posedge gclk` driven by 1 instantiated ICG cell. -/
def emitModWordPkgSeqVerilogGated (topName : String) (pkg : ModWordPkg)
    (inW stateW outW : Nat)
    (inSlices outSlices : List PortSlice)
    (cfg : ClockGateCfg)
    (asyncRst? : Option AsyncResetCfg := none) : String := Id.run do
  let mut parts : Array String := #[]
  parts := parts.push "// Generated by LeanQbe TinySilicon.Emit.Verilog2001Icg (untrusted emitter)"
  parts := parts.push "// Verified post-P&R via ClockTraceProofs + ElabAigNative + VSP1 (<= std3)"
  parts := parts.push ""
  for h : i in [0:pkg.fns.size] do
    parts := parts.push (emitModWordFnModule topName i pkg.fns[i])
    parts := parts.push ""
  let rootIdx := pkg.fns.size - 1
  let gLo := min cfg.gatedLo stateW
  let gHi := min cfg.gatedHi stateW
  let hasGated := gLo < gHi
  let aonLoW := if hasGated then gLo else stateW
  let gatedW := if hasGated then gHi - gLo else 0
  let aonHiW := if hasGated then stateW - gHi else 0
  let mut top : Array String := #[]
  let mut ports : Array String := #["  input  wire clk"]
  for p in inSlices do
    ports := ports.push s!"  input  wire {vRange p.width}{p.name}"
  for p in outSlices do
    ports := ports.push s!"  output wire {vRange p.width}{p.name}"
  top := top.push "/* verilator lint_off DECLFILENAME */"
  top := top.push s!"module {topName} ("
  top := top.push (String.intercalate ",\n" ports.toList)
  top := top.push ");"
  if inW > 0 then
    let inConcat := String.intercalate ", " (inSlices.reverse.map (·.name))
    top := top.push s!"  wire {vRange inW}in_packed = \{{inConcat}};"
  if stateW > 0 then
    match cfg.asyncReset? with
    | some (_, fullMask) =>
      if hasGated then
        if aonHiW > 0 then
          let hiHex := vMaskSliceHex fullMask gHi aonHiW
          top := top.push s!"  localparam {vRange aonHiW}AON_HI_RESET_MASK = {hiHex};"
        let gHex := vMaskSliceHex fullMask gLo gatedW
        top := top.push s!"  localparam {vRange gatedW}GATED_RESET_MASK = {gHex};"
        if aonLoW > 0 then
          let loHex := vMaskSliceHex fullMask 0 aonLoW
          top := top.push s!"  localparam {vRange aonLoW}AON_LO_RESET_MASK = {loHex};"
        if aonHiW > 0 then
          top := top.push s!"  reg  {vRange aonHiW}state_aon_hi_raw_q;"
        top := top.push s!"  reg  {vRange gatedW}state_gated_raw_q;"
        if aonLoW > 0 then
          top := top.push s!"  reg  {vRange aonLoW}state_aon_lo_raw_q;"
        if aonHiW > 0 then
          top := top.push
            s!"  wire {vRange aonHiW}state_aon_hi_q = state_aon_hi_raw_q ^ AON_HI_RESET_MASK;"
        top := top.push
          s!"  wire {vRange gatedW}state_gated_q = state_gated_raw_q ^ GATED_RESET_MASK;"
        if aonLoW > 0 then
          top := top.push
            s!"  wire {vRange aonLoW}state_aon_lo_q = state_aon_lo_raw_q ^ AON_LO_RESET_MASK;"
        let mut segs : Array String := #[]
        if aonHiW > 0 then segs := segs.push "state_aon_hi_q"
        segs := segs.push "state_gated_q"
        if aonLoW > 0 then segs := segs.push "state_aon_lo_q"
        let qExpr :=
          if segs.size == 1 then segs[0]!
          else s!"\{{String.intercalate ", " segs.toList}}"
        top := top.push s!"  wire {vRange stateW}state_q = {qExpr};"
      else
        let aonHex := vMaskSliceHex fullMask 0 stateW
        top := top.push s!"  localparam {vRange stateW}AON_RESET_MASK = {aonHex};"
        top := top.push s!"  reg  {vRange stateW}state_aon_raw_q;"
        top := top.push s!"  wire {vRange stateW}state_q = state_aon_raw_q ^ AON_RESET_MASK;"
    | none =>
      if hasGated then
        if aonHiW > 0 then
          top := top.push s!"  reg  {vRange aonHiW}state_aon_hi_q;"
        top := top.push s!"  reg  {vRange gatedW}state_gated_q;"
        if aonLoW > 0 then
          top := top.push s!"  reg  {vRange aonLoW}state_aon_lo_q;"
        let mut segs : Array String := #[]
        if aonHiW > 0 then segs := segs.push "state_aon_hi_q"
        segs := segs.push "state_gated_q"
        if aonLoW > 0 then segs := segs.push "state_aon_lo_q"
        let qExpr :=
          if segs.size == 1 then segs[0]!
          else s!"\{{String.intercalate ", " segs.toList}}"
        top := top.push s!"  wire {vRange stateW}state_q = {qExpr};"
      else
        top := top.push s!"  reg  {vRange stateW}state_aon_q;"
        top := top.push s!"  wire {vRange stateW}state_q = state_aon_q;"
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
  if outW > 0 then
    top := top.push s!"  assign out_packed = {vSlice "step_out" combOutW 0 outW};"
  if stateW > 0 then
    top := top.push s!"  assign state_next = {vSlice "step_out" combOutW outW stateW};"
    if hasGated then
      top := top.push "  wire icg_clk_en;"
      top := top.push "  wire gclk;"
      let enExpr :=
        if cfg.clkEnOutBit < outW then vSlice "out_packed" outW cfg.clkEnOutBit 1
        else "1'b1"
      top := top.push s!"  assign icg_clk_en = {enExpr};"
      for l in emitIcgInstance cfg.target cfg.icgInstName "clk" "icg_clk_en" "gclk" do
        top := top.push l
      -- Always-on flip-flop bank clocked by root `clk`
      if aonHiW > 0 || aonLoW > 0 then
        match cfg.asyncReset? with
        | some (rstPort, _) =>
          top := top.push s!"  always @(posedge clk or negedge {rstPort}) begin"
          top := top.push s!"    if (!{rstPort}) begin"
          if aonHiW > 0 then
            top := top.push s!"      state_aon_hi_raw_q <= {vZero aonHiW};"
          if aonLoW > 0 then
            top := top.push s!"      state_aon_lo_raw_q <= {vZero aonLoW};"
          top := top.push "    end else begin"
          if aonHiW > 0 then
            let hiNext := vSlice "state_next" stateW gHi aonHiW
            top := top.push s!"      state_aon_hi_raw_q <= {hiNext} ^ AON_HI_RESET_MASK;"
          if aonLoW > 0 then
            let loNext := vSlice "state_next" stateW 0 aonLoW
            top := top.push s!"      state_aon_lo_raw_q <= {loNext} ^ AON_LO_RESET_MASK;"
          top := top.push "    end"
          top := top.push "  end"
        | none =>
          match asyncRst? with
          | none =>
            top := top.push "  always @(posedge clk) begin"
            if aonHiW > 0 then
              top := top.push
                s!"    state_aon_hi_q <= {vSlice "state_next" stateW gHi aonHiW};"
            if aonLoW > 0 then
              top := top.push
                s!"    state_aon_lo_q <= {vSlice "state_next" stateW 0 aonLoW};"
            top := top.push "  end"
          | some rcfg =>
            top := top.push s!"  always @(posedge clk or negedge {rcfg.rstPortName}) begin"
            top := top.push s!"    if (!{rcfg.rstPortName}) begin"
            if aonHiW > 0 then
              top := top.push s!"      state_aon_hi_q <= {vZero aonHiW};"
            if aonLoW > 0 then
              top := top.push s!"      state_aon_lo_q <= {vZero aonLoW};"
            top := top.push "    end else begin"
            if aonHiW > 0 then
              top := top.push
                s!"      state_aon_hi_q <= {vSlice "state_next" stateW gHi aonHiW};"
            if aonLoW > 0 then
              top := top.push
                s!"      state_aon_lo_q <= {vSlice "state_next" stateW 0 aonLoW};"
            top := top.push "    end"
            top := top.push "  end"
      -- Clock-gated flip-flop bank clocked by ICG output `gclk`
      match cfg.asyncReset? with
      | some (rstPort, _) =>
        let gNext := vSlice "state_next" stateW gLo gatedW
        top := top.push s!"  always @(posedge gclk or negedge {rstPort}) begin"
        top := top.push s!"    if (!{rstPort})"
        top := top.push s!"      state_gated_raw_q <= {vZero gatedW};"
        top := top.push "    else"
        top := top.push s!"      state_gated_raw_q <= {gNext} ^ GATED_RESET_MASK;"
        top := top.push "  end"
      | none =>
        match asyncRst? with
        | none =>
          top := top.push "  always @(posedge gclk) begin"
          top := top.push s!"    state_gated_q <= {vSlice "state_next" stateW gLo gatedW};"
          top := top.push "  end"
        | some rcfg =>
          top := top.push s!"  always @(posedge gclk or negedge {rcfg.rstPortName}) begin"
          top := top.push s!"    if (!{rcfg.rstPortName})"
          top := top.push s!"      state_gated_q <= {vZero gatedW};"
          top := top.push "    else"
          top := top.push s!"      state_gated_q <= {vSlice "state_next" stateW gLo gatedW};"
          top := top.push "  end"
    else
      match cfg.asyncReset? with
      | some (rstPort, _) =>
        top := top.push s!"  always @(posedge clk or negedge {rstPort}) begin"
        top := top.push s!"    if (!{rstPort})"
        top := top.push s!"      state_aon_raw_q <= {vZero stateW};"
        top := top.push "    else"
        top := top.push "      state_aon_raw_q <= state_next ^ AON_RESET_MASK;"
        top := top.push "  end"
      | none =>
        match asyncRst? with
        | none =>
          top := top.push "  always @(posedge clk) begin"
          top := top.push "    state_aon_q <= state_next;"
          top := top.push "  end"
        | some rcfg =>
          top := top.push s!"  always @(posedge clk or negedge {rcfg.rstPortName}) begin"
          top := top.push s!"    if (!{rcfg.rstPortName})"
          top := top.push s!"      state_aon_q <= {stateW}'h{rcfg.resetValHex};"
          top := top.push "    else"
          top := top.push "      state_aon_q <= state_next;"
          top := top.push "  end"
  let mut bitOff : Nat := 0
  for p in outSlices do
    if p.width > 0 then
      top := top.push s!"  assign {p.name} = {vSlice "out_packed" outW bitOff p.width};"
      bitOff := bitOff + p.width
  top := top.push "endmodule"
  top := top.push "/* verilator lint_on DECLFILENAME */"
  parts := parts.push (String.intercalate "\n" top.toList)
  return String.intercalate "\n" parts.toList ++ "\n"

/-! ## 3. Standalone Self-Contained Clock-Gating Demo (`qIcgDemoMod`) -/

end

public section

-- Demo input bundle (`4` bits): synchronous reset, sleep request, wake pin, payload increment.
quartz_struct! IcgDemoIn where
  rst_n     : BitVec 1
  sleep_req : BitVec 1
  wake_pin  : BitVec 1
  inc_en    : BitVec 1

-- Demo state bundle (`10` FFs): bits `[9:8]` always-on WFE enable, bits `[7:0]` gated payload.
quartz_struct! IcgDemoState where
  sleep_q   : BitVec 1
  clk_en_q  : BitVec 1
  payload_q : BitVec 8

-- Demo output bundle (`10` bits): bit `[9]` ICG enable, `[8]` sleeping, `[7:0]` payload.
quartz_struct! IcgDemoOut where
  clk_en   : BitVec 1
  sleeping : BitVec 1
  payload  : BitVec 8

end

@[expose] public section

/-- Standalone clock-gated Quartz demo: always-on `sleep_q` + `clk_en_q` controlling a gated
8-bit `payload_q` counter with exact single-clock Quartz stutter semantics. -/
def qIcgDemo {var fn} :
    QFns var fn (.pair IcgDemoState.qtype IcgDemoIn.qtype)
      (.pair IcgDemoState.qtype IcgDemoOut.qtype) :=
  (quartz|
    fn icg_demo_step (arg) :=
      let (st, inp) := arg
      let clkEn := (!inp.rst_n) || st.clk_en_q
      let sleepQN :=
        if !inp.rst_n then 0#1
        else if inp.wake_pin then 0#1
        else if inp.sleep_req then 1#1
        else st.sleep_q
      let clkEnQN := if !inp.rst_n then 1#1 else !sleepQN
      let payloadRaw :=
        if !inp.rst_n then 0#8
        else if inp.inc_en then st.payload_q + 1#8
        else st.payload_q
      let payloadN := if clkEn then payloadRaw else st.payload_q
      let nxt : IcgDemoState.qtype :=
        { sleep_q := sleepQN, clk_en_q := clkEnQN, payload_q := payloadN }
      let out : IcgDemoOut.qtype :=
        { clk_en := clkEn, sleeping := inp.rst_n && st.sleep_q, payload := st.payload_q }
      (nxt, out))

/-- Sequential wrapper for `qIcgDemo`. -/
def qIcgDemoMod : QSeqModule IcgDemoIn.qtype IcgDemoState.qtype IcgDemoOut.qtype where
  name := "tv0bio_icg_demo"
  initState := .undef IcgDemoState.qtype
  step := fun {_var _fn} => qIcgDemo

/-- Lowered `ModWordPkg` for `qIcgDemoMod`. -/
def icgDemoModPkg : ModWordPkg where
  fns := #[flattenModQSeq [] qIcgDemoMod]

/-- Emit `tv0bio_icg_demo` Verilog-2001 targeting any `IcgPdkTarget` (`behavioral`, `ihpSg13g2`,
`ihpSg13g2Scan`, `ihpSg13cmos5l`, `ihpSg13cmos5lScan`, or `gf180mcu`). -/
def emitIcgDemoVerilog (target : IcgPdkTarget) : String :=
  emitModWordPkgSeqVerilogGated "tv0bio_icg_demo" icgDemoModPkg
    IcgDemoIn.qtype.size IcgDemoState.qtype.size IcgDemoOut.qtype.size
    (structPortSlices IcgDemoIn.qtype "in_bus")
    (structPortSlices IcgDemoOut.qtype "out_bus")
    { target := target, clkEnOutBit := 9, gatedLo := 0, gatedHi := 8
    , icgInstName := "u_icg_demo" }

/-! ## 4. Machine-Checked PDK ICG CellLib Audit & Demo Layout Theorems (`<= std3`) -/

/-- Exact match between `IcgPdkTarget.ihpSg13g2` (`sg13g2_lgcp_1`) and `StdCellsIhpSg13g2`. -/
theorem icg_ihp_lgcp_matches_pdk :
    sg13g2LibPure.lookup "sg13g2_lgcp_1" =
      IcgPdkTarget.ihpSg13g2.icgSpec?.map CellKind.icg := by
  decide

/-- Exact match between `IcgPdkTarget.ihpSg13g2Scan` (`sg13g2_slgcp_1`) and `StdCellsIhpSg13g2`. -/
theorem icg_ihp_slgcp_matches_pdk :
    sg13g2LibPure.lookup "sg13g2_slgcp_1" =
      IcgPdkTarget.ihpSg13g2Scan.icgSpec?.map CellKind.icg := by
  decide

/-- Exact match between `IcgPdkTarget.gf180mcu` (`gf180mcu_fd_sc_mcu7t5v0__icgtp_2`) and
`StdCellsGf180`. -/
theorem icg_gf180_icgtp2_matches_pdk :
    gf180LibPure.lookup "gf180mcu_fd_sc_mcu7t5v0__icgtp_2" =
      IcgPdkTarget.gf180mcu.icgSpec?.map CellKind.icg := by
  decide

/-- Exact packed bit ranges & well-formedness of the standalone ICG demo module. -/
theorem icgDemo_layout_and_ranges :
    IcgDemoIn.qtype.size = 4 ∧
    IcgDemoState.qtype.size = 10 ∧
    IcgDemoOut.qtype.size = 10 ∧
    structFieldBitRange IcgDemoState.qtype "payload_q" = some (0, 8) ∧
    structFieldBitRange IcgDemoState.qtype "clk_en_q" = some (8, 9) ∧
    structFieldBitRange IcgDemoState.qtype "sleep_q" = some (9, 10) ∧
    structFieldBitRange IcgDemoOut.qtype "clk_en" = some (9, 10) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qIcgDemo_wf : QFns.Wf (fun var fn => qIcgDemo (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qIcgDemoMod_wf : qIcgDemoMod.Wf :=
  QSeqModule.wf_of_roundtrip qIcgDemoMod rfl (fun _ _ => rfl)

/-- Pin-compatibility between `ihpSg13cmos5l`/`ihpSg13cmos5lScan` and `ihpSg13g2`/`ihpSg13g2Scan`
ICG specs (`sg13cmos5l_lgcp_1` / `sg13cmos5l_slgcp_1`). -/
theorem icg_ihp_cmos5l_matches_sg13g2_spec :
    IcgPdkTarget.ihpSg13cmos5l.cellName? = some "sg13cmos5l_lgcp_1" ∧
    IcgPdkTarget.ihpSg13cmos5lScan.cellName? = some "sg13cmos5l_slgcp_1" ∧
    IcgPdkTarget.ihpSg13cmos5l.icgSpec? = IcgPdkTarget.ihpSg13g2.icgSpec? ∧
    IcgPdkTarget.ihpSg13cmos5lScan.icgSpec? = IcgPdkTarget.ihpSg13g2Scan.icgSpec? :=
  ⟨rfl, rfl, rfl, rfl⟩

#assert_std3 icg_ihp_lgcp_matches_pdk
#assert_std3 icg_ihp_slgcp_matches_pdk
#assert_std3 icg_ihp_cmos5l_matches_sg13g2_spec
#assert_std3 icg_gf180_icgtp2_matches_pdk
#assert_std3 icgDemo_layout_and_ranges
#assert_std3 qIcgDemo_wf
#assert_std3 qIcgDemoMod_wf

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
