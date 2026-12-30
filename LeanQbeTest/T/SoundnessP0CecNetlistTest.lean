/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
import LeanQbe.T.Examples.Cec.Netlist.ClockTraceProofs
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Cec.Netlist.Hier
import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Cec.Seq.Model
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
meta import LeanQbe.T.Examples.Cec.Netlist.ClockTraceProofs
meta import LeanQbe.T.Examples.Cec.Netlist.AigLower
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.Hier
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign

/-!
# Soundness P0-10 Regression Suite (`Cec.Netlist`: `S5-12` .. `S5-16`)

M6 private-import leaf test verifying all 5 `Cec/Netlist` P0 soundness fixes (`<= std3`):
1. `S5-12` (`Parser.lean`): reject `#(...)` module and instance parameters (`parameter`,
   `localparam`, `defparam`) instead of silently discarding overrides.
2. `S5-13` (`ClockTrace.lean`, `Lower.lean`, `Hier.lean`): reject undeclared wire names (typos),
   floating/undriven nets and outputs, missing `.SI` on `SDFF*`, and unconnected submodule inputs.
3. `S5-14` (`Cells.lean`, `ClockTrace.lean`, `Hier.lean`): reject multi-bit bus truncation on
   1-bit cell pins, width mismatches on multi-bit macro pins, duplicate port connections, and
   unknown/misspelled port names on both cells and submodules.
4. `S5-15` (`Lower.lean`, `Hier.lean`, `Cells.lean`): reject opaque/inactive, arbitrary-data-pin,
   and ICG-gated `LOCKUP_LATCH_H`/`LOCKUP_LATCH_L` enables while accepting constant-active enables
   and DFT lockup latches gated by the module's ungated synchronous `rootClock`.
5. `S5-16` (`Parser.lean`, `ClockTrace.lean`, `Hier.lean`): preserve leading `\` on escaped
   identifiers (`\u0/x ` vs flattened `"u0/x"`), enforce child port directions & collision checks
   in `flattenDesign`, and reject conflicting/duplicate declaration widths in `validateModuleDecls`.
6. Kernel `#assert_std3` audit across all `Cec.Netlist` soundness theorems (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessP0CecNetlistTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.Hier

section

private def bitsOfList {n : Nat} (xs : List Bool) : Bits n :=
  fun i => xs.getD i.val false

private def bitsToList {n : Nat} (v : Bits n) : List Bool :=
  (List.finRange n).map v

private def parseAndLower (src : String) (lib : CellLib := genericCellLib) :
    Except String LoweredCircuit := do
  let m ← parseModule src
  lowerNetlist m lib

private def parseAndFlattenLower (src topName : String) (lib : CellLib := genericCellLib) :
    Except String LoweredCircuit := do
  let d ← Hier.parseDesignWithLib lib src
  flattenAndLowerDesign d topName lib

private def parseAndLowerHier (src topName : String) (lib : CellLib := genericCellLib) :
    Except String LoweredHier := do
  let d ← Hier.parseDesignWithLib lib src
  lowerHierDesign d topName lib

/-! ## 1. `S5-12`: Reject `#(...)` Module & Instance Parameters -/

-- Negative 1a: parameterized module header `#(parameter W = 8)`
#guard (parseModule "
module param_mod #(parameter W = 8) (input a, output y);
  assign y = a;
endmodule
").isOk == false

-- Negative 1b: positional `#(...)` on module header
#guard (parseModule "
module param_mod2 #(8) (input a, output y);
  assign y = a;
endmodule
").isOk == false

-- Negative 1c: `#(.INIT(...))` on leaf cell instances (exact S5-12 counterexample)
#guard (parseModule "
module dff_init1 (input clk, input d, output q);
  DFF #(.INIT(1'b1)) u0 (.CLK(clk), .D(d), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseModule "
module dff_init0 (input clk, input d, output q);
  DFF #(.INIT(1'b0)) u0 (.CLK(clk), .D(d), .Q(q), .QN());
endmodule
").isOk == false

-- Negative 1d: `#(...)` parameter override on hierarchical submodule instantiation
#guard (Hier.parseDesign "
module sub_m (input a, output y);
  assign y = a;
endmodule
module top_m (input a, output y);
  sub_m #(4) u0 (.a(a), .y(y));
endmodule
").isOk == false

-- Negative 1e: body `parameter` / `localparam` / `defparam` statements
#guard (parseModule "
module body_param (input a, output y);
  parameter W = 4;
  assign y = a;
endmodule
").isOk == false

#guard (parseModule "
module body_localparam (input a, output y);
  localparam W = 4;
  assign y = a;
endmodule
").isOk == false

#guard (parseModule "
module body_defparam (input a, output y);
  BUF u0 (.A(a), .Y(y));
  defparam u0.DELAY = 1;
endmodule
").isOk == false

-- Positive 1f: `#` inside an escaped identifier `\net#0 ` remains valid IEEE 1364 syntax
#guard
  match parseAndLower "
module escaped_hash_ok (input a, output y);
  wire \\net#0 ;
  BUF u0 (.A(a), .Y(\\net#0 ));
  assign y = \\net#0 ;
endmodule
" with
  | .ok lc => lc.toSeqCircuit.nIn == 1 && lc.toSeqCircuit.nOut == 1
  | .error _ => false

/-- Universal `S5-12` theorem (`<= std3`): any `module <name> # ...` token stream is rejected
by `Detail.parseOneModule` regardless of parameter payload or remaining fuel. -/
theorem s5_12_module_hash_rejected (fuel : Nat) (modName : String) (l0 l1 l2 : Nat)
    (rest : List Token) :
    let toks : Array Token :=
      (#[ { kind := .kw "module", line := l0 }
        , { kind := .ident modName, line := l1 }
        , { kind := .hash, line := l2 } ] ++ rest.toArray)
    (Detail.parseOneModule (fuel + 1) { toks := toks, idx := 0 }).isOk = false := by
  intro toks
  have h0 : toks[0]? = some { kind := .kw "module", line := l0 } := by simp [toks]
  have h1 : toks[1]? = some { kind := .ident modName, line := l1 } := by simp [toks]
  have h2 : toks[2]? = some { kind := .hash, line := l2 } := by simp [toks]
  unfold Detail.parseOneModule Detail.skipAttributesAux Detail.expectKind Detail.expectIdent
    Detail.PState.peek? Detail.PState.advance
  simp [h0, h1, h2, bind, Except.bind, Except.isOk, Except.toBool]

/-- Universal `S5-12` theorem (`<= std3`): any `<cellType> # ...` instance token stream is
rejected by `Detail.parseModuleBody` regardless of parameter payload or remaining fuel. -/
theorem s5_12_inst_hash_rejected (fuel : Nat) (m : NetlistModule) (cellTy : String)
    (l1 l2 : Nat) (rest : List Token) :
    let toks : Array Token :=
      (#[ { kind := .ident cellTy, line := l1 }
        , { kind := .hash, line := l2 } ] ++ rest.toArray)
    (Detail.parseModuleBody (fuel + 2) { toks := toks, idx := 0 } m).isOk = false := by
  intro toks
  have h0 : toks[0]? = some { kind := .ident cellTy, line := l1 } := by simp [toks]
  have h1 : toks[1]? = some { kind := .hash, line := l2 } := by simp [toks]
  unfold Detail.parseModuleBody Detail.parseModuleBodyLoop Detail.skipAttributesAux
    Detail.PState.peek? Detail.PState.advance
  simp [h0, h1, bind, Except.bind, Except.isOk, Except.toBool]

/-! ## 2. `S5-13`: Reject Undeclared (Typos), Floating/Undriven Nets, Missing `.SI`,
    & Unconnected Submodule Inputs -/

-- Negative 2a: undeclared wire typo on gate input (exact S5-13 counterexample)
#guard (parseAndLower "
module typo_gate (input x, input y, output z);
  AND2 u0 (.A(x), .B(y_typo), .Y(z));
endmodule
").isOk == false

-- Negative 2b: undeclared wire in `assign`, bit-select, part-select, and concatenation
#guard (parseAndLower "
module typo_assign (input a, output y);
  assign y = a_typo;
endmodule
").isOk == false

#guard (parseAndLower "
module typo_bitsel (input [1:0] a, output y);
  assign y = a_typo[0];
endmodule
").isOk == false

#guard (parseAndLower "
module typo_partsel (input [3:0] a, output [1:0] y);
  assign y = a_typo[1:0];
endmodule
").isOk == false

#guard (parseAndLower "
module typo_concat (input a, output [1:0] y);
  assign y = {a, b_typo};
endmodule
").isOk == false

-- Negative 2c: declared internal `wire` left floating/undriven and read by gate, flop, or ICG
#guard (parseAndLower "
module floating_gate_in (input a, output y);
  wire w_float;
  AND2 u0 (.A(a), .B(w_float), .Y(y));
endmodule
").isOk == false

#guard (parseAndLower "
module floating_flop_d (input clk, output q);
  wire d_float;
  DFF u0 (.CLK(clk), .D(d_float), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseAndLower "
module floating_flop_clk (input d, output q);
  wire clk_float;
  DFF u0 (.CLK(clk_float), .D(d), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseAndLower "
module floating_icg_en (input clk, input a, output y);
  wire en_float, gclk;
  ICG_POS u0 (.CLK(clk), .EN(en_float), .TE(1'b0), .GCLK(gclk));
  assign y = a;
endmodule
").isOk == false

-- Negative 2d: undriven primary output port (whole scalar and partial bus bit)
#guard (parseAndLower "
module undriven_out (input a, output y);
endmodule
").isOk == false

#guard (parseAndLower "
module partial_undriven_bus_out (input a, output [1:0] y);
  assign y[0] = a;
endmodule
").isOk == false

-- Negative 2e: missing or empty `.SI` on `SDFF` / `SDFF_MB2`
#guard (parseAndLower "
module sdff_missing_si (input clk, input se, input d, output q);
  SDFF u0 (.CLK(clk), .SE(se), .D(d), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseAndLower "
module sdff_empty_si (input clk, input se, input d, output q);
  SDFF u0 (.CLK(clk), .SE(se), .SI(), .D(d), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseAndLower "
module sdff_mb2_missing_si (input clk, input se, input d0, input d1, output q0, output q1);
  SDFF_MB2 u0 (.CLK(clk), .SE(se), .D0(d0), .D1(d1), .Q0(q0), .Q1(q1));
endmodule
").isOk == false

-- Negative 2f: unconnected submodule input in both `flattenAndLowerDesign` and `lowerHierDesign`
private def unconnSubInDesign : String := "
module child_and (input a, input b, output y);
  AND2 u0 (.A(a), .B(b), .Y(y));
endmodule
module top_unconn_in (input a, output y);
  child_and u_c (.a(a), .b(), .y(y));
endmodule
"

private def omittedSubInDesign : String := "
module child_and (input a, input b, output y);
  AND2 u0 (.A(a), .B(b), .Y(y));
endmodule
module top_omit_in (input a, output y);
  child_and u_c (.a(a), .y(y));
endmodule
"

#guard (parseAndFlattenLower unconnSubInDesign "top_unconn_in").isOk == false
#guard (parseAndLowerHier unconnSubInDesign "top_unconn_in").isOk == false
#guard (parseAndFlattenLower omittedSubInDesign "top_omit_in").isOk == false
#guard (parseAndLowerHier omittedSubInDesign "top_omit_in").isOk == false

-- Positive 2g: unconnected submodule *output* (`.aux()`) with all inputs connected is valid,
-- and lowered circuit satisfies `checkAllNetsDriven`.
private def validUnconnSubOutDesign : String := "
module child_two_out (input a, input b, output y, output aux);
  AND2 u0 (.A(a), .B(b), .Y(y));
  OR2 u1 (.A(a), .B(b), .Y(aux));
endmodule
module top_unconn_out (input a, input b, output y);
  child_two_out u_c (.a(a), .b(b), .y(y), .aux());
endmodule
"

#guard
  match parseAndFlattenLower validUnconnSubOutDesign "top_unconn_out" with
  | .ok lc => checkAllNetsDriven lc.elabNet && lc.toSeqCircuit.nIn == 2 && lc.toSeqCircuit.nOut == 1
  | .error _ => false

-- Negative 2h: child submodule with undriven output port even when unconnected in parent
#guard (parseAndFlattenLower "
module child_bad_out (input a, output y, output undrv_aux);
  assign y = a;
endmodule
module top_hides_bad_out (input a, output y);
  child_bad_out u_c (.a(a), .y(y), .undrv_aux());
endmodule
" "top_hides_bad_out").isOk == false

/-! ## 3. `S5-14`: Reject Multi-Bit Truncation on 1-Bit Pins & Duplicate / Unknown Ports -/

-- Negative 3a: 4-bit bus connected to 1-bit cell input pin (exact S5-14 counterexample)
#guard (parseAndLower "
module wide_on_1bit_in (input [3:0] a, input b, output y);
  AND2 u0 (.A(a), .B(b), .Y(y));
endmodule
").isOk == false

-- Negative 3b: 4-bit bus connected to 1-bit cell output pin (exact S5-14 counterexample)
#guard (parseAndLower "
module wide_on_1bit_out (input a, input b, output [3:0] y);
  AND2 u0 (.A(a), .B(b), .Y(y));
endmodule
").isOk == false

-- Negative 3c: 2-bit concatenation and 2-bit part-select on 1-bit cell pin
#guard (parseAndLower "
module concat_on_1bit (input a, input b, output y);
  BUF u0 (.A({a, b}), .Y(y));
endmodule
").isOk == false

#guard (parseAndLower "
module slice2_on_1bit (input [3:0] a, output y);
  BUF u0 (.A(a[2:1]), .Y(y));
endmodule
").isOk == false

-- Negative 3d: width mismatch on multi-bit blackbox port
private def testBbLib : CellLib :=
  genericCellLib.insert "BB_PAIR"
    (.blackbox
      { ports :=
          [ { name := "IN2", dir := .input, width := 2 }
          , { name := "OUT2", dir := .output, width := 2 } ] })

#guard (parseAndLower "
module bb_bad_width (input [3:0] x, output y);
  BB_PAIR u0 (.IN2(x), .OUT2());
  assign y = x[0];
endmodule
" testBbLib).isOk == false

-- Negative 3e: duplicate port connections on leaf cell and on submodule
#guard (parseAndLower "
module dup_leaf_port (input a, input b, input c, output y);
  AND2 u0 (.A(a), .A(c), .B(b), .Y(y));
endmodule
").isOk == false

#guard (parseAndLower "
module dup_empty_port (input clk, input d, output q);
  DFF u0 (.CLK(clk), .D(d), .Q(q), .QN(), .QN());
endmodule
").isOk == false

private def dupSubPortDesign : String := "
module sub1 (input a, output y);
  assign y = a;
endmodule
module top_dup_sub (input a, input b, output y);
  sub1 u0 (.a(a), .a(b), .y(y));
endmodule
"

#guard (parseAndFlattenLower dupSubPortDesign "top_dup_sub").isOk == false
#guard (parseAndLowerHier dupSubPortDesign "top_dup_sub").isOk == false

-- Negative 3f: unknown / misspelled port names on leaf cells and on submodules
#guard (parseAndLower "
module unknown_icg_port (input clk, input en, input te, input d, output q);
  wire gclk;
  ICG_POS u_icg (.CLK(clk), .EN(en), .TEST_EN(te), .GCLK(gclk));
  DFF u_ff (.CLK(gclk), .D(d), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseAndLower "
module unknown_dff_port (input clk, input d, output q, output qn);
  DFF u_ff (.CLK(clk), .D(d), .Q(q), .Q_N(qn));
endmodule
").isOk == false

#guard (parseAndLower "
module extra_comb_port (input a, input b, output y);
  AND2 u0 (.A(a), .B(b), .Y(y), .EXTRA(a));
endmodule
").isOk == false

private def unknownSubPortDesign : String := "
module sub1 (input a, output y);
  assign y = a;
endmodule
module top_unk_sub (input a, output y);
  sub1 u0 (.a(a), .y(y), .misspelled(a));
endmodule
"

#guard (parseAndFlattenLower unknownSubPortDesign "top_unk_sub").isOk == false
#guard (parseAndLowerHier unknownSubPortDesign "top_unk_sub").isOk == false

-- Positive 3g: 1-bit bit-select `a[2]` and 1-bit part-select `a[2:2]` on 1-bit pin succeed
#guard
  match parseAndLower "
module slice1_ok (input [3:0] a, output y);
  AND2 u0 (.A(a[2]), .B(a[2:2]), .Y(y));
endmodule
" with
  | .ok lc =>
    let c := lc.toSeqCircuit
    -- `a[3:0]` MSB-first: index 0 = a[3], index 1 = a[2], index 2 = a[1], index 3 = a[0]
    let inHi : Bits c.nIn := bitsOfList [false, true, false, false]
    let inLo : Bits c.nIn := bitsOfList [true, false, true, true]
    let st0 : Bits c.nReg := bitsOfList []
    bitsToList (c.outFn inHi st0) == [true] && bitsToList (c.outFn inLo st0) == [false]
  | .error _ => false

/-! ## 4. `S5-15`: Respect Lockup-Latch Enable Pin (`LOCKUP_LATCH_H` / `LOCKUP_LATCH_L`) -/

-- Negative 4a: permanently closed/opaque `LOCKUP_LATCH_H` with `.E(1'b0)` (exact S5-15 CEX!)
#guard (parseAndLower "
module latch_h_closed (input d, output q);
  LOCKUP_LATCH_H u0 (.D(d), .E(1'b0), .Q(q), .QN());
endmodule
").isOk == false

-- Negative 4b: permanently closed/opaque `LOCKUP_LATCH_L` with `.EN(1'b1)`
#guard (parseAndLower "
module latch_l_closed (input d, output q);
  LOCKUP_LATCH_L u0 (.D(d), .EN(1'b1), .Q(q), .QN());
endmodule
").isOk == false

-- Negative 4c: opaque enable through inverter (`INV(1'b1) -> 0` on `LOCKUP_LATCH_H`) or `TIE0`
#guard (parseAndLower "
module latch_h_inv_closed (input d, output q);
  wire dis;
  INV u_i (.A(1'b1), .Y(dis));
  LOCKUP_LATCH_H u0 (.D(d), .E(dis), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseAndLower "
module latch_h_tie0_closed (input d, output q);
  wire dis;
  TIE0 u_z (.Y(dis));
  LOCKUP_LATCH_H u0 (.D(d), .E(dis), .Q(q), .QN());
endmodule
").isOk == false

-- Negative 4d: arbitrary data enable pin in unclocked module and in clocked module (`en != clk`)
#guard (parseAndLower "
module latch_arb_unclocked (input d, input en, output q);
  LOCKUP_LATCH_H u0 (.D(d), .E(en), .Q(q), .QN());
endmodule
").isOk == false

#guard (parseAndLower "
module latch_arb_clocked (input clk, input en, input d, output q, output lq);
  DFF u_ff (.CLK(clk), .D(d), .Q(q), .QN());
  LOCKUP_LATCH_H u0 (.D(q), .E(en), .Q(lq), .QN());
endmodule
").isOk == false

-- Negative 4e: lockup latch gated by ICG-gated clock `gclk` (can freeze closed when `en = 0`)
#guard (parseAndLower "
module latch_icg_gated (input clk, input en, input d, output lq);
  wire gclk, q;
  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(1'b0), .GCLK(gclk));
  DFF u_ff (.CLK(gclk), .D(d), .Q(q), .QN());
  LOCKUP_LATCH_L u0 (.D(q), .EN(gclk), .Q(lq), .QN());
endmodule
").isOk == false

-- Negative 4f: opaque lockup latch inside top-level glue of `lowerHierDesign`
#guard (parseAndLowerHier "
module child_id (input a, output y);
  assign y = a;
endmodule
module top_bad_glue_latch (input a, output q);
  wire w;
  child_id u_c (.a(a), .y(w));
  LOCKUP_LATCH_H u_l (.D(w), .E(1'b0), .Q(q), .QN());
endmodule
" "top_bad_glue_latch").isOk == false

-- Positive 4g: constant-active `LOCKUP_LATCH_H (.E(1'b1))` & `LOCKUP_LATCH_L (.EN(1'b0))`
#guard
  match parseAndLower "
module latch_const_active_ok (input d, output qh, output qhn, output ql, output qln);
  wire en_hi;
  INV u_i (.A(1'b0), .Y(en_hi));
  LOCKUP_LATCH_H u_h (.D(d), .E(en_hi), .Q(qh), .QN(qhn));
  LOCKUP_LATCH_L u_l (.D(d), .EN(1'b0), .Q(ql), .QN(qln));
endmodule
" with
  | .ok lc =>
    let c := lc.toSeqCircuit
    let st0 : Bits c.nReg := bitsOfList []
    bitsToList (c.outFn (bitsOfList [false]) st0) == [false, true, false, true] &&
      bitsToList (c.outFn (bitsOfList [true]) st0) == [true, false, true, false]
  | .error _ => false

-- Positive 4h: post-CTS clock buffer (`BUF`) downstream of an ICG (`ICG_POS`) satisfies
-- `checkAllNetsDriven` cleanly without weakening `latch_icg_gated` rejection above.
#guard
  match parseAndLower "
module icg_cts_buf_ok (input clk, input en, input d, output q);
  wire gclk, gclk_buf;
  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(1'b0), .GCLK(gclk));
  BUF u_cts (.A(gclk), .Y(gclk_buf));
  DFF u_ff (.CLK(gclk_buf), .D(d), .Q(q), .QN());
endmodule
" with
  | .ok lc => checkAllNetsDriven lc.elabNet && lc.toSeqCircuit.nReg == 1
  | .error _ => false

-- Positive 4i: multi-clock `lowerNetlistDomains` accepts a lockup latch gated by one of the
-- module's ungated root clocks (`clk0` in `{clk0, clk1}`), while single-clock `lowerNetlist`
-- rejects it and arbitrary/ICG enables remain rejected in multi-clock mode.
#guard
  match parseModule "
module multiclock_lockup_ok (
  input clk0, input clk1, input d0, input d1, output q0, output q1, output lq
);
  DFF u0 (.CLK(clk0), .D(d0), .Q(q0), .QN());
  DFF u1 (.CLK(clk1), .D(d1), .Q(q1), .QN());
  LOCKUP_LATCH_L u_l (.D(q0), .EN(clk0), .Q(lq), .QN());
endmodule
" with
  | .ok m =>
    !(lowerNetlist m genericCellLib).isOk &&
      (lowerNetlistDomains m genericCellLib).isOk
  | .error _ => false

/-! ## 5. `S5-16`: Escaped-Identifier Isolation, Child Port Directions, & Conflicting Decls -/

-- Positive & Non-Shorting 5a: top-level escaped `\u0/x ` MUST NOT collide with or short to
-- submodule `u0`'s internal wire `x` (`"\\u0/x"` vs `"u0/x"` — exact S5-16 Sub-bug 1 test!)
private def escapedVsHierSrc : String := "
module child_inv (input b_in, output y_out);
  wire x;
  INV u_inv (.A(b_in), .Y(x));
  assign y_out = x;
endmodule

module top_esc (input a, input b, output y_top, output y_sub);
  wire \\u0/x ;
  BUF u_buf (.A(a), .Y(\\u0/x ));
  assign y_top = \\u0/x ;
  child_inv u0 (.b_in(b), .y_out(y_sub));
endmodule
"

#guard
  match parseAndFlattenLower escapedVsHierSrc "top_esc" with
  | .ok lc =>
    let c := lc.toSeqCircuit
    let st0 : Bits c.nReg := bitsOfList []
    c.nIn == 2 && c.nOut == 2 &&
      [false, true].all fun va =>
      [false, true].all fun vb =>
        bitsToList (c.outFn (bitsOfList [va, vb]) st0) == [va, !vb]
  | .error _ => false

-- Negative 5b: programmatic raw AST with literal `"u0/x"` wire colliding with flattened `u0`'s `x`
private def rawCollidingDesign : Array NetModule :=
  let childRaw : NetlistModule :=
    { name := "child_c"
    , ports := ["a", "y"]
    , decls :=
        [ { dir := some .input, name := "a" }
        , { dir := some .output, name := "y" }
        , { dir := none, name := "x" } ]
    , assigns :=
        [ { lhs := .ident "x", rhs := .ident "a" }
        , { lhs := .ident "y", rhs := .ident "x" } ] }
  let topRaw : NetlistModule :=
    { name := "top_c"
    , ports := ["a", "y1", "y2"]
    , decls :=
        [ { dir := some .input, name := "a" }
        , { dir := some .output, name := "y1" }
        , { dir := some .output, name := "y2" }
        , { dir := none, name := "u0/x" } ]
    , assigns :=
        [ { lhs := .ident "u0/x", rhs := .ident "a" }
        , { lhs := .ident "y1", rhs := .ident "u0/x" } ]
    , insts :=
        [ { cellType := "child_c", instName := "u0"
          , conns :=
              [ { port := "a", expr := some (.ident "a") }
              , { port := "y", expr := some (.ident "y2") } ] } ] }
  #[ { raw := childRaw, leafInsts := [], subInsts := [], classifiedInsts := [] }
   , { raw := topRaw, leafInsts := [], subInsts := topRaw.insts
     , classifiedInsts := topRaw.insts.map .submod } ]

#guard (flattenDesign rawCollidingDesign "top_c" genericCellLib).isOk == false

-- Negative 5c: child port direction violations in `flattenDesign`
-- (1) Child output connected to constant
#guard (parseAndFlattenLower "
module child_o (input a, output y);
  assign y = a;
endmodule
module top_o_const (input a, output z);
  child_o u0 (.a(a), .y(1'b0));
  assign z = a;
endmodule
" "top_o_const").isOk == false

-- (2) Child output connected to primary input
#guard (parseAndFlattenLower "
module child_o (input a, output y);
  assign y = a;
endmodule
module top_o_pi (input a, input b, output z);
  child_o u0 (.a(a), .y(b));
  assign z = b;
endmodule
" "top_o_pi").isOk == false

-- (3) Two output bits of same child instance shorted to the same wire
#guard (parseAndFlattenLower "
module child_o2 (input a, output [1:0] y);
  assign y = {a, a};
endmodule
module top_o_short (input a, output z);
  child_o2 u0 (.a(a), .y({z, z}));
endmodule
" "top_o_short").isOk == false

-- (4) Child module driving its own `input` port backwards into an undriven parent wire
#guard (parseAndFlattenLower "
module bad_backdrive (input x, output y);
  BUF u0 (.A(1'b1), .Y(x));
  assign y = x;
endmodule
module top_backdrive (input a, output y);
  wire w;
  bad_backdrive u0 (.x(w), .y(y));
endmodule
" "top_backdrive").isOk == false

-- (5) Submodule with `inout` port
#guard (parseAndFlattenLower "
module child_io (input a, inout io_p, output y);
  assign y = a;
endmodule
module top_io (input a, output y);
  wire w;
  child_io u0 (.a(a), .io_p(w), .y(y));
endmodule
" "top_io").isOk == false

-- Negative 5d: scalar-overwrites-vector & conflicting/duplicate declarations (S5-16 Sub-bug 3!)
private def scalarOverwritesVecSrc : String := "
module scalar_over_vec (a, y);
  wire [3:0] a;
  input a;
  output y;
  assign y = a;
endmodule
"

#guard (parseAndLower scalarOverwritesVecSrc).isOk == false
#guard
  match parseModule scalarOverwritesVecSrc with
  | .ok m => (modulePortLayout m).isOk == false && (modulePortLayoutFast m).isOk == false
  | .error _ => false

#guard (parseAndLower "
module vec_over_scalar (a, y);
  input a;
  wire [3:0] a;
  output [3:0] y;
  assign y = a;
endmodule
").isOk == false

#guard (parseAndLower "
module endian_conflict (a, y);
  input [3:0] a;
  wire [0:3] a;
  output [3:0] y;
  assign y = a;
endmodule
").isOk == false

#guard (parseAndLower "
module dup_wire_decl (input a, output y);
  wire w;
  wire w;
  BUF u0 (.A(a), .Y(w));
  assign y = w;
endmodule
").isOk == false

#guard (parseAndLower "
module conflicting_port_dir (a);
  input a;
  output a;
endmodule
").isOk == false

#guard (parseAndLower "
module dup_hdr_port (input a, input a, output y);
  assign y = a;
endmodule
").isOk == false

-- Positive 5e: matching non-ANSI `input [3:0] a; wire [3:0] a;` with identical range succeeds
#guard
  match parseAndLower "
module valid_non_ansi (a, y);
  input [3:0] a;
  wire [3:0] a;
  output [3:0] y;
  wire [3:0] y;
  assign y = a;
endmodule
" with
  | .ok lc => lc.toSeqCircuit.nIn == 4 && lc.toSeqCircuit.nOut == 4 && checkAllNetsDriven lc.elabNet
  | .error _ => false

-- Kernel-proved rejection of `wire [3:0] a; input a;` on `modulePortLayout` (`<= std3`)
private def badScalarOverVecAst : NetlistModule where
  name := "bad_decl"
  ports := ["a", "y"]
  decls :=
    [ { dir := none, range := some ⟨3, 0⟩, name := "a" }
    , { dir := some .input, range := none, name := "a" }
    , { dir := some .output, range := none, name := "y" } ]

theorem s5_16_scalar_overwrites_vector_rejected :
    (modulePortLayout badScalarOverVecAst).isOk = false := by
  decide

/-! ## 6. `S-5` Residual Soundness Fixes: Single-Clock-Domain Enforcement,
    Blackbox/PI Collision Rejection & `ClockTraceProofs` Fidelity -/

-- Negative 6a: mixed `posedge` + `negedge` flops on the same `rootClock` (`DFF` + `DFF_NEG` on
-- `clk`, and `DFF` on `clk` + `DFF` on `INV(clk)`) MUST be rejected by `elaborateModule`,
-- `elaborateModuleWithBlackboxOracle`, `lowerNetlist`, and `lowerNetlistToAiger19` (even though
-- legacy `checkSingleRootClock` accepts a shared `rootClock`).
private def mixedEdgeSameClkSrc : String := "
module mixed_edge_same_clk (input clk, input d0, input d1, output q0, output q1);
  DFF u_pos (.CLK(clk), .D(d0), .Q(q0), .QN());
  DFF_NEG u_neg (.CLK(clk), .D(d1), .Q(q1), .QN());
endmodule
"

private def mixedEdgeViaInvClkSrc : String := "
module mixed_edge_inv_clk (input clk, input d0, input d1, output q0, output q1);
  wire clk_n;
  INV u_cinv (.A(clk), .Y(clk_n));
  DFF u_pos (.CLK(clk), .D(d0), .Q(q0), .QN());
  DFF u_inv (.CLK(clk_n), .D(d1), .Q(q1), .QN());
endmodule
"

#guard
  match parseModule mixedEdgeSameClkSrc with
  | .ok m =>
    let rootOnlyOk :=
      match traceModuleClocks m genericCellLib with
      | .ok rpt => (checkSingleRootClock rpt).isOk && !(checkSingleClockDomain rpt).isOk
      | .error _ => false
    rootOnlyOk &&
      !(elaborateModule m genericCellLib).isOk &&
      !(elaborateModuleWithBlackboxOracle m genericCellLib).isOk &&
      !(lowerNetlist m genericCellLib).isOk &&
      !(lowerNetlistToAiger19 m genericCellLib).isOk &&
      (lowerNetlistDomains m genericCellLib).isOk
  | .error _ => false

#guard
  match parseModule mixedEdgeViaInvClkSrc with
  | .ok m =>
    !(elaborateModule m genericCellLib).isOk &&
      !(lowerNetlist m genericCellLib).isOk &&
      !(lowerNetlistToAiger19 m genericCellLib).isOk &&
      (lowerNetlistDomains m genericCellLib).isOk
  | .error _ => false

-- Negative 6b: hierarchical mixed-edge across sibling submodules and inside top-level glue
-- MUST be rejected by `lowerHierDesign`, `flattenAndLowerDesign`, and `flattenAndLowerToAiger19`.
private def hierSiblingMixedEdgeSrc : String := "
module sub_pos (input clk, input d, output q);
  DFF u0 (.CLK(clk), .D(d), .Q(q), .QN());
endmodule
module sub_neg (input clk, input d, output q);
  DFF_NEG u0 (.CLK(clk), .D(d), .Q(q), .QN());
endmodule
module top_hier_mixed (input clk, input d, output q);
  wire w;
  sub_pos u_p (.clk(clk), .d(d), .q(w));
  sub_neg u_n (.clk(clk), .d(w), .q(q));
endmodule
"

private def hierGlueMixedEdgeSrc : String := "
module sub_buf (input a, output y);
  BUF u0 (.A(a), .Y(y));
endmodule
module top_glue_mixed (input clk, input d, output q0, output q1);
  wire w;
  sub_buf u_b (.a(d), .y(w));
  DFF u_p (.CLK(clk), .D(w), .Q(q0), .QN());
  DFF_NEG u_n (.CLK(clk), .D(w), .Q(q1), .QN());
endmodule
"

#guard (parseAndLowerHier hierSiblingMixedEdgeSrc "top_hier_mixed").isOk == false
#guard (parseAndFlattenLower hierSiblingMixedEdgeSrc "top_hier_mixed").isOk == false
#guard
  match Hier.parseDesign hierSiblingMixedEdgeSrc with
  | .ok d => !(flattenAndLowerToAiger19 d "top_hier_mixed" genericCellLib).isOk
  | .error _ => false

#guard (parseAndLowerHier hierGlueMixedEdgeSrc "top_glue_mixed").isOk == false
#guard (parseAndFlattenLower hierGlueMixedEdgeSrc "top_glue_mixed").isOk == false

-- Positive 6c: `DFF` on `clk` + `DFF_NEG` on `INV(clk)` both resolve to `(clk, .posedge)` and
-- succeed in `lowerNetlist` and `lowerNetlistToAiger19`!
#guard
  match parseModule "
module cancel_inv_neg_ok (input clk, input d0, input d1, output q0, output q1);
  wire clk_n;
  INV u_cinv (.A(clk), .Y(clk_n));
  DFF u_p (.CLK(clk), .D(d0), .Q(q0), .QN());
  DFF_NEG u_n (.CLK(clk_n), .D(d1), .Q(q1), .QN());
endmodule
" with
  | .ok m => (lowerNetlist m genericCellLib).isOk && (lowerNetlistToAiger19 m genericCellLib).isOk
  | .error _ => false

-- Negative 6d: `.blackbox` output colliding with a module `input` port or shared across two
-- blackbox outputs MUST be rejected by `elaborateModuleWithBlackboxOracle` and
-- `lowerNetlistDomains ... (allowBlackboxOracle := true)`.
#guard
  match parseModule "
module bb_drives_pi (input [1:0] x, output y);
  wire r1;
  BB_PAIR u0 (.IN2(x), .OUT2({r1, x[0]}));
  assign y = r1;
endmodule
" with
  | .ok m =>
    !(elaborateModuleWithBlackboxOracle m testBbLib).isOk &&
      !(lowerNetlistDomains m testBbLib true).isOk
  | .error _ => false

#guard
  match parseModule "
module bb_shared_out (input [1:0] x, output [1:0] y);
  wire a, b, shared_w;
  BB_PAIR u0 (.IN2(x), .OUT2({a, shared_w}));
  BB_PAIR u1 (.IN2(x), .OUT2({b, shared_w}));
  assign y = {a, b};
endmodule
" with
  | .ok m =>
    !(elaborateModuleWithBlackboxOracle m testBbLib).isOk &&
      !(lowerNetlistDomains m testBbLib true).isOk
  | .error _ => false

-- Positive 6e: `ClockTraceProofs` preset + scan-enable polarity tracing & two-frame `evalIcgOutput`
#guard
  match parseModule "
module preset_scan_trace (
  input clk, input rst_n, input set_hi, input se_n, input si, input [1:0] d,
  output [1:0] q
);
  wire set_n, se_hi;
  INV u_sinv (.A(set_hi), .Y(set_n));
  INV u_seinv (.A(se_n), .Y(se_hi));
  SDFF_ARST_N_ASET_N u_f0 (
    .CLK(clk), .RST_N(rst_n), .SET_N(set_n), .SE(se_hi), .SI(si), .D(d[0]), .Q(q[0]), .QN()
  );
  SDFF_MB2 u_f12 (
    .CLK(clk), .SE(se_hi), .SI(q[0]), .D0(d[0]), .D1(d[1]),
    .Q0(), .Q1(q[1]), .QN0(), .QN1()
  );
endmodule
" with
  | .ok m =>
    match traceModuleClocks m genericCellLib with
    | .ok rpt =>
      match rpt.flops with
      | [f0, f1, f2] =>
        f0.presetKind == .async &&
        f0.presetNet == some (.net { name := "set_hi", bit := 0 }, .high, true) &&
        f0.scanNet ==
          some (.net { name := "se_n", bit := 0 }, .low, .net { name := "si", bit := 0 }) &&
        f1.scanNet ==
          some (.net { name := "se_n", bit := 0 }, .low, .net { name := "q", bit := 0 }) &&
        f2.scanNet == some (.net { name := "se_n", bit := 0 }, .low, .net f1.qBit) &&
        rpt.asyncResetCount == 1 &&
        rpt.syncResetCount == 0 &&
        rpt.asyncPresetCount == 1 &&
        rpt.noResetCount == 2 &&
        evalIcgOutput .posedge true false == false &&
        evalIcgOutput .negedge false false == true
      | _ => false
    | .error _ => false
  | .error _ => false

-- Regression L05: `ClockTraceReport` counts `asyncPresetCount` and excludes async/sync preset
-- flops from `noResetCount` (pure async-preset, dual async-reset+preset, pure sync-preset,
-- and genuine no-reset/no-preset).
private def presetTestLib : CellLib :=
  let lib1 := genericCellLib.insert "DFF_PURE_APRESET"
    (.dff
      { lanes :=
          [stdLane none {}
            { kind := .async, pin := some "SET_N", pol := .low, resetVal := true }] })
  lib1.insert "DFF_PURE_SPRESET"
    (.dff
      { lanes :=
          [stdLane none {}
            { kind := .sync, pin := some "SET", pol := .high, resetVal := true }] })

-- L05(a): pure async-preset flop increments `asyncPresetCount` and leaves `noResetCount == 0`.
#guard
  match parseModule "
module l05_pure_apreset (input clk, input set_n, input d, output q);
  DFF_PURE_APRESET u0 (.CLK(clk), .SET_N(set_n), .D(d), .Q(q), .QN());
endmodule
" >>= (traceModuleClocks · presetTestLib) with
  | .ok rpt =>
    rpt.flops.length == 1 && rpt.asyncResetCount == 0 && rpt.syncResetCount == 0 &&
      rpt.asyncPresetCount == 1 && rpt.noResetCount == 0
  | .error _ => false

-- L05(b): dual async-reset + async-preset flop increments both async counts, `noResetCount == 0`.
#guard
  match parseModule "
module l05_dual_arst_apreset (input clk, input rst, input set, input d, output q);
  DFF_ARST_ASET u0 (.CLK(clk), .RST(rst), .SET(set), .D(d), .Q(q), .QN());
endmodule
" >>= (traceModuleClocks · presetTestLib) with
  | .ok rpt =>
    rpt.flops.length == 1 && rpt.asyncResetCount == 1 && rpt.syncResetCount == 0 &&
      rpt.asyncPresetCount == 1 && rpt.noResetCount == 0
  | .error _ => false

-- L05(c): genuine no-reset/no-preset flop increments `noResetCount`.
#guard
  match parseModule "
module l05_no_reset (input clk, input d, output q);
  DFF u0 (.CLK(clk), .D(d), .Q(q), .QN());
endmodule
" >>= (traceModuleClocks · presetTestLib) with
  | .ok rpt =>
    rpt.flops.length == 1 && rpt.asyncResetCount == 0 && rpt.syncResetCount == 0 &&
      rpt.asyncPresetCount == 0 && rpt.noResetCount == 1
  | .error _ => false

-- L05(d): pure sync-preset flop is excluded from `noResetCount` and `asyncPresetCount`.
#guard
  match parseModule "
module l05_pure_spreset (input clk, input set, input d, output q);
  DFF_PURE_SPRESET u0 (.CLK(clk), .SET(set), .D(d), .Q(q), .QN());
endmodule
" >>= (traceModuleClocks · presetTestLib) with
  | .ok rpt =>
    rpt.flops.length == 1 && rpt.asyncResetCount == 0 && rpt.syncResetCount == 0 &&
      rpt.asyncPresetCount == 0 && rpt.noResetCount == 0
  | .error _ => false

-- L05(e): combined module with all four flop reset/preset disciplines.
#guard
  match parseModule "
module l05_combined (input clk, input rst, input set, input set_n, input [3:0] d, output [3:0] q);
  DFF_PURE_APRESET u0 (.CLK(clk), .SET_N(set_n), .D(d[0]), .Q(q[0]), .QN());
  DFF_ARST_ASET u1 (.CLK(clk), .RST(rst), .SET(set), .D(d[1]), .Q(q[1]), .QN());
  DFF u2 (.CLK(clk), .D(d[2]), .Q(q[2]), .QN());
  DFF_PURE_SPRESET u3 (.CLK(clk), .SET(set), .D(d[3]), .Q(q[3]), .QN());
endmodule
" >>= (traceModuleClocks · presetTestLib) with
  | .ok rpt =>
    rpt.flops.length == 4 && rpt.asyncResetCount == 1 && rpt.syncResetCount == 0 &&
      rpt.asyncPresetCount == 2 && rpt.noResetCount == 1
  | .error _ => false

-- Regression L06: `SiliconAlign.cutBlackboxes` fails closed on unconnected blackbox inputs
-- (both omitted ports and explicit `.PIN()`) unless explicitly allowlisted via
-- `allowedUnconnectedInputs`, while still allowing unconnected blackbox outputs.
#guard
  match parseModule "
module l06_bb_omitted_in (output [1:0] y);
  BB_PAIR u0 (.OUT2(y));
endmodule
" with
  | .ok m =>
    let defErr :=
      match SiliconAlign.cutBlackboxes m testBbLib with
      | .error msg => msg == "blackbox `u0` input `.IN2` is unconnected"
      | .ok _ => false
    let wrongAllowErr := !(SiliconAlign.cutBlackboxes m testBbLib ["OTHER"]).isOk
    let allowOk :=
      match SiliconAlign.cutBlackboxes m testBbLib ["IN2"] with
      | .ok (cutMod, _) =>
        cutMod.assigns.any fun a =>
          a.lhs == .ident "bb_in__u0__IN2" && a.rhs == .const [false, false]
      | .error _ => false
    defErr && wrongAllowErr && allowOk
  | .error _ => false

#guard
  match parseModule "
module l06_bb_empty_in (output [1:0] y);
  BB_PAIR u0 (.IN2(), .OUT2(y));
endmodule
" with
  | .ok m =>
    let defErr :=
      match SiliconAlign.cutBlackboxes m testBbLib with
      | .error msg => msg == "blackbox `u0` input `.IN2` is unconnected"
      | .ok _ => false
    let allowOk := (SiliconAlign.cutBlackboxes m testBbLib ["IN2"]).isOk
    defErr && allowOk
  | .error _ => false

#guard
  match parseModule "
module l06_bb_unconn_out (input [1:0] x, output y);
  BB_PAIR u0 (.IN2(x), .OUT2());
  assign y = x[0];
endmodule
" with
  | .ok m => (SiliconAlign.cutBlackboxes m testBbLib).isOk
  | .error _ => false

-- Universal kernel-proved (`<= std3`) `S-5` theorems:
-- (1) Any module `m` whose clock trace contains two flops with mismatched `(rootClock, polarity)`
--     (including `posedge` vs `negedge` on the exact same `rootClock`) is universally rejected
--     by `elaborateModule`, `lowerNetlist`, and `lowerNetlistToAiger19`.
theorem s5_mixed_edge_rejected (m : NetlistModule) (lib : CellLib) (rpt : ClockTraceReport)
    (hTr : traceModuleClocks m lib = .ok rpt)
    (f₁ f₂ : TracedFlop) (hf₁ : f₁ ∈ rpt.flops) (hf₂ : f₂ ∈ rpt.flops)
    (hMismatch : f₁.rootClock ≠ f₂.rootClock ∨ f₁.polarity ≠ f₂.polarity) :
    (elaborateModule m lib).isOk = false ∧
      (lowerNetlist m lib).isOk = false ∧
      (lowerNetlistToAiger19 m lib).isOk = false := by
  have hNoElab : ∀ p, elaborateModule m lib ≠ .ok p := by
    rintro ⟨nl, report⟩ hOk
    obtain ⟨hTr2, hDom⟩ := elaborateModule_singleClockDomain hOk
    rw [hTr] at hTr2
    cases hTr2
    obtain ⟨hRc, hPol⟩ := checkSingleClockDomain_pairwise hDom f₁ hf₁ f₂ hf₂
    rcases hMismatch with hNeRc | hNePol
    · exact hNeRc hRc
    · exact hNePol hPol
  have hElabFalse : (elaborateModule m lib).isOk = false := by
    cases hE : elaborateModule m lib with
    | error _ => rfl
    | ok p => exact False.elim (hNoElab p hE)
  have hLowFalse : (lowerNetlist m lib).isOk = false := by
    unfold lowerNetlist
    cases hE : elaborateModule m lib with
    | error _ => rfl
    | ok p => exact False.elim (hNoElab p hE)
  have hAigFalse : (lowerNetlistToAiger19 m lib).isOk = false := by
    cases hA : lowerNetlistToAiger19 m lib with
    | error _ => rfl
    | ok g19 =>
      obtain ⟨_, _, lc, hL, _⟩ := lowerNetlistToAiger19_sound m lib g19 hA
      rw [hL] at hLowFalse; cases hLowFalse
  exact ⟨hElabFalse, hLowFalse, hAigFalse⟩

-- (2) Any two-flop `ClockTraceReport` sharing one `rootClock` with `.posedge` and `.negedge`
--     passes legacy `checkSingleRootClock` yet is strictly rejected by `checkSingleClockDomain`.
theorem s5_same_root_mixed_pol_separated (modName : String) (rc : Signal)
    (fPos fNeg : TracedFlop)
    (hRcPos : fPos.rootClock = rc) (hRcNeg : fNeg.rootClock = rc)
    (hPolPos : fPos.polarity = .posedge) (hPolNeg : fNeg.polarity = .negedge) :
    let rpt : ClockTraceReport :=
      { moduleName := modName, flops := [fPos, fNeg]
      , asyncResetCount := 0, syncResetCount := 0, noResetCount := 2 }
    checkSingleRootClock rpt = .ok () ∧ (checkSingleClockDomain rpt).isOk = false := by
  intro rpt
  have hSameRc : (fNeg.rootClock != fPos.rootClock) = false := by
    rw [hRcPos, hRcNeg]; exact bne_self_eq_false rc
  refine ⟨?_, ?_⟩
  · simp [rpt, checkSingleRootClock, hSameRc]
  · simp [rpt, checkSingleClockDomain, hSameRc, hPolPos, hPolNeg, Except.isOk, Except.toBool]

/-! ## 7. Kernel `#assert_std3` Audit Across `Cec.Netlist` Soundness Theorems -/

#assert_std3 LeanQbe.T.Examples.Cec.Netlist.evalDrivers_fixpoint
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerElabToAig_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.checkElabWfFast_implies_checkElabWf
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.checkAllNetsDrivenFast_implies_checkAllNetsDriven
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.allNetsDriven_no_floating
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlist_allNetsDriven
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.checkSingleClockDomain_pairwise
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.elaborateModule_singleClockDomain
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlist_singleClockDomain
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lower_step_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.loweredCircuit_toAiger19_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlistToAiger19_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlist_scanOff_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlistSingleDomain_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlistDomains_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.traceClockSignal_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.traceClockSignalFast_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.traceClockCached_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.evalClockEdge_icgOutput
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.ClockNetActive.eq_evalClockEdge
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.clockTrace_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.Hier.lowerHier_fieldAcyclic_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.Hier.lowerHier_traceEquiv
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.Hier.lowerHier_reuse_traceEquiv
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.Hier.flattenAndLowerDesign_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.Hier.flattenAndLowerDesign_singleClockDomain
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.Hier.flattenAndLowerToAiger19_sound
#assert_std3 s5_12_module_hash_rejected
#assert_std3 s5_12_inst_hash_rejected
#assert_std3 s5_16_scalar_overwrites_vector_rejected
#assert_std3 s5_mixed_edge_rejected
#assert_std3 s5_same_root_mixed_pol_separated

end

end LeanQbeTest.T.SoundnessP0CecNetlistTest
