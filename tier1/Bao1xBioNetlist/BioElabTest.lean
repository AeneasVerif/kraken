/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioElab
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells

/-!
# CI-Safe Synthetic Unit Tests for BIO Netlist Front-End (`BioElabTest`)

Exercises `BioCells`, `bioCompositeWrapperModules`, `BioElab.classifyBioDesign`, and
`BioElab.lowerBioSubmoduleFromDesign` exclusively on hand-written synthetic structural Verilog
netlists (never reading or containing any excerpt of the external BIO netlist):

1. Single-clock synthetic submodule combining BIO-new cells (`INR4D`, `MUX3D`, `MUX4D`, `XNR3D`,
   `SDFSND`, `MB2SRLSDFSNQD`, `MB4SRLSDFCNQD`, `SDFKCNQD`, `CKLNQD`, dead `LNQD` lockup latch),
   post-CTS clock port auto-aliasing, DFT zero-ties, and `checkAllNetsDrivenFast`.
2. Dual-clock synthetic submodule verifying `multiClock := true` + `ticksToEnables` lowering,
   `aigerPiBitKeysMsb.size == aigerSeq.I`, and `checkAllNetsDrivenFast`.
3. Non-flop ICG sink (`icg_wrap`, R94 `P1-3` counterexample): verifies default `rebuildIcg = true`
   preserves exact `ENCLK = CLK & (EN | TE)` across all 8 input combinations with
   `checkAllNetsDrivenFast = true`, while explicit `rebuildIcg = false` fails closed.
4. Blackbox cutting (`bioram1kx32` behind `CKLNQD`) + `QN`-only scan flop (`SDFQNOPTBAD`):
   verifies gated `bb_in__*__clk` cone, `QN = ~q_int`, and `checkAllNetsDrivenFast = true`.
5. Harness validation negative & escaped-identifier tests (`P2-4`, `P2-5`).
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
open Bao1xBioNetlist.BioElab

public section

private def synthSingleClockVerilog : String :=
"module synth_icg(CLK, EN, TE, ENCLK);
  input CLK; input EN; input TE; output ENCLK;
  CKLNQD u (.CP(CLK), .E(EN), .TE(TE), .Q(ENCLK));
endmodule

module synth_sub(clk, clock_opt_cts_func1_ZCTSNET_0, rst_n, en, sel, d, y, q_set, q_clr,
                 test_se, test_si1, test_so1);
  input clk;
  input clock_opt_cts_func1_ZCTSNET_0;
  input rst_n;
  input en;
  input [1:0] sel;
  input [3:0] d;
  output y;
  output [1:0] q_set;
  output [3:0] q_clr;
  input test_se;
  input test_si1;
  output test_so1;
  wire gclk;
  wire m3, m4, x3, i4;
  wire q_kcn, q_sdfsnd, qn_sdfsnd;
  wire lock_q;
  synth_icg u_icg (.CLK(clock_opt_cts_func1_ZCTSNET_0), .EN(en), .TE(test_se), .ENCLK(gclk));
  MUX3D u_m3 (.I0(d[0]), .I1(d[1]), .I2(d[2]), .S0(sel[0]), .S1(sel[1]), .Z(m3));
  MUX4D u_m4 (.I0(d[0]), .I1(d[1]), .I2(d[2]), .I3(d[3]), .S0(sel[0]), .S1(sel[1]), .Z(m4));
  XNR3D u_x3 (.A1(m3), .A2(m4), .A3(q_kcn), .ZN(x3));
  INR4D u_i4 (.A1(x3), .B1(q_sdfsnd), .B2(qn_sdfsnd), .B3(1'h0), .ZN(i4));
  SDFKCNQD u_kcn (.CP(clk), .D(d[0]), .CN(rst_n), .SE(test_se), .SI(test_si1), .Q(q_kcn));
  SDFSND u_sn (.CP(clk), .D(d[1]), .SDN(rst_n), .SE(test_se), .SI(q_kcn),
               .Q(q_sdfsnd), .QN(qn_sdfsnd));
  MB2SRLSDFSNQD mb_set_reg_1_0_ (.CP(gclk), .SDN(rst_n), .D1(d[1]), .D2(d[0]),
                                 .Q1(q_set[1]), .Q2(q_set[0]), .SE(test_se), .SI(q_sdfsnd));
  MB4SRLSDFCNQD mb_clr_reg_3_0_ (.CP(clk), .CDN(rst_n), .D1(d[3]), .D2(d[2]),
                                 .D3(d[1]), .D4(d[0]),
                                 .Q1(q_clr[3]), .Q2(q_clr[2]), .Q3(q_clr[1]), .Q4(q_clr[0]),
                                 .SE(test_se), .SI(q_set[0]));
  LNQD LOCKUP0 (.D(q_clr[0]), .EN(clk), .Q(lock_q));
  BUFFD u_so (.I(lock_q), .Z(test_so1));
  BUFFD u_y (.I(i4), .Z(y));
endmodule
"

private def synthDualClockVerilog : String :=
"module synth_dual(clk_a, clk_b, clock_opt_cts_func1_ZCTSNET_0, rst_n, a_in, b_out,
                  test_se, test_si, test_so);
  input clk_a;
  input clk_b;
  input clock_opt_cts_func1_ZCTSNET_0;
  input rst_n;
  input a_in;
  output b_out;
  input test_se;
  input test_si;
  output test_so;
  wire q_a;
  SDFCNQD u_a (.CP(clk_a), .CDN(rst_n), .D(a_in), .SE(test_se), .SI(test_si), .Q(q_a));
  SDFSNQOPPSBD u_b (.CP(clock_opt_cts_func1_ZCTSNET_0), .SDN(rst_n), .D(q_a),
                    .SE(test_se), .SI(q_a), .Q(b_out));
  BUFFD u_so (.I(b_out), .Z(test_so));
endmodule
"

private def synthIcgWrapVerilog : String :=
"module icg_wrap(CLK, EN, TE, ENCLK);
  input CLK;
  input EN;
  input TE;
  output ENCLK;
  CKLNQD u (.CP(CLK), .E(EN), .TE(TE), .Q(ENCLK));
endmodule
"

private def synthRamAndQnOnlyVerilog : String :=
"module synth_ram_qn(clk, en, d_bit, qn_out, rdata, test_se, test_si);
  input clk;
  input en;
  input d_bit;
  output qn_out;
  output [31:0] rdata;
  input test_se;
  input test_si;
  wire gclk;
  CKLNQD u_icg (.CP(clk), .E(en), .TE(test_se), .Q(gclk));
  SDFQNOPTBAD u_qn (.CP(clk), .D(d_bit), .SE(test_se), .SI(test_si), .QN(qn_out));
  bioram1kx32 u_ram (
    .q(rdata), .clk(gclk), .cen(1'h0), .wen(32'd0), .a(10'h000), .d(32'd0),
    .ema(3'h0), .emaw(2'h0), .emas(1'h0), .gwen(1'h1), .ret1n(1'h1),
    .wabl(1'h0), .wablm(2'h0), .rawl(1'h0), .rawlm(2'h0)
  );
endmodule
"

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (got exp : α) : IO Unit := do
  if got != exp then
    throw <| IO.userError s!"BioElabTest FAILED [{label}]: got {repr got}, expected {repr exp}"

private def assertErr {α : Type} (label : String) (r : Except String α) : IO Unit := do
  match r with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError s!"BioElabTest FAILED [{label}]: expected error, got ok"

def main : IO UInt32 := do
  -- Test 1: single-clock synthetic BIO module with CTS alias, wrappers, dead lockup latch
  let d1 ← IO.ofExcept (parseDesign synthSingleClockVerilog)
  let (c1, tied1, _) ← IO.ofExcept (classifyBioDesign d1 true)
  assertEq "t1.tiedUndriven" tied1 0
  let m1 ← IO.ofExcept (lowerBioSubmoduleFromDesign d1 c1 "synth_sub"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk", multiClock := false })
  -- 1 (u_kcn) + 1 (u_sn) + 2 (mb_set_reg_1_0_) + 4 (mb_clr_reg_3_0_) = 8 flops
  assertEq "t1.flopCount" m1.flopCount 8
  assertEq "t1.domains" m1.domains.size 1
  assertEq "t1.piBits" m1.piBitCount 9
  assertEq "t1.aigerPiKeys" m1.aigerPiBitKeysMsb.size m1.aigerSeq.I
  assertEq "t1.poBits" m1.poBitCount 7
  assertEq "t1.aigerL" m1.aigerSeq.L 8
  assertEq "t1.wf" (fastCheckElabWf m1.elabNet) true
  assertEq "t1.drivenBase" (checkAllNetsDrivenFast m1.elabBase) true
  assertEq "t1.drivenFinal" (checkAllNetsDrivenFast m1.elabNet) true
  assertEq "t1.noLatch" (m1.cutMod.insts.any (·.cellType == "LNQD")) false
  -- Verify async-set (q_set -> 1) and async-clear (q_clr -> 0) when rst_n = 0, en = 0
  let inpRst0 : Bits m1.aigerSeq.I := fun _ => false
  let stInit : Bits m1.aigerSeq.L := fun i =>
    let rk := m1.flopRegKeys.getD i.val ""
    if rk.startsWith "mb_clr_reg" then true else false
  let evalNext (idx : Nat) : Bool :=
    m1.aigerSeq.evalLit inpRst0 stInit (m1.aigerSeq.latchNext.getD idx 0)
  for idx in [0:m1.flopRegKeys.size] do
    let rk := m1.flopRegKeys[idx]!
    if rk.startsWith "mb_set_reg" then
      assertEq s!"t1.asyncSet.{rk}" (evalNext idx) true
    else if rk.startsWith "mb_clr_reg" then
      assertEq s!"t1.asyncClr.{rk}" (evalNext idx) false
  -- Test 2: dual-clock synthetic BIO module with explicit CTS port alias
  let d2 ← IO.ofExcept (parseDesign synthDualClockVerilog)
  let (c2, tied2, _) ← IO.ofExcept (classifyBioDesign d2 true)
  assertEq "t2.tiedUndriven" tied2 0
  let m2 ← IO.ofExcept (lowerBioSubmoduleFromDesign d2 c2 "synth_dual"
    { tieDftZero := true, dropScanOuts := true
    , portAliases := [("clock_opt_cts_func1_ZCTSNET_0", "clk_b")]
    , multiClock := true })
  assertEq "t2.flopCount" m2.flopCount 2
  assertEq "t2.domains" m2.domains.size 2
  assertEq "t2.piBits" m2.piBitCount 6
  assertEq "t2.piKeysBase" m2.piBitKeysMsb.size 4
  assertEq "t2.aigerPiKeys" m2.aigerPiBitKeysMsb.size m2.aigerSeq.I
  assertEq "t2.poBits" m2.poBitCount 1
  assertEq "t2.wf" (fastCheckElabWf m2.elabNet) true
  assertEq "t2.drivenBase" (checkAllNetsDrivenFast m2.elabBase) true
  assertEq "t2.drivenFinal" (checkAllNetsDrivenFast m2.elabNet) true
  -- Test 3 (R94 P1-3): ICG driving a primary output preserves CLK & (EN | TE) under default cfg,
  -- passes checkAllNetsDrivenFast (0 floating nets), and fails closed if rebuildIcg := false
  let d3 ← IO.ofExcept (parseDesign synthIcgWrapVerilog)
  let (c3, _, _) ← IO.ofExcept (classifyBioDesign d3 true)
  let m3 ← IO.ofExcept (lowerBioSubmoduleFromDesign d3 c3 "icg_wrap" {})
  assertEq "t3.piBits" m3.piBitCount 3
  assertEq "t3.poBits" m3.poBitCount 1
  assertEq "t3.wf" (fastCheckElabWf m3.elabNet) true
  assertEq "t3.drivenBase" (checkAllNetsDrivenFast m3.elabBase) true
  assertEq "t3.drivenFinal" (checkAllNetsDrivenFast m3.elabNet) true
  -- Exhaustively verify ENCLK = CLK & (EN | TE) over all 8 input combinations
  for clk in [false, true] do
    for en in [false, true] do
      for te in [false, true] do
        let inp : Bits m3.aigerSeq.I := fun i =>
          if i.val == 0 then clk else if i.val == 1 then en else te
        let st0 : Bits m3.aigerSeq.L := fun _ => false
        let got := m3.aigerSeq.evalLit inp st0 (m3.aigerSeq.outs.getD 0 0)
        assertEq s!"t3.icg({clk},{en},{te})" got (clk && (en || te))
  -- Explicit rebuildIcg := false must fail closed on non-flop ICG sink
  assertErr "t3.rebuildIcgFalse.rejects"
    (lowerBioSubmoduleFromDesign d3 c3 "icg_wrap" { rebuildIcg := false })
  -- Test 4: blackbox cutting (bioram1kx32 behind CKLNQD) + QN-only flop (SDFQNOPTBAD)
  let d4 ← IO.ofExcept (parseDesign synthRamAndQnOnlyVerilog)
  let (c4, _, _) ← IO.ofExcept (classifyBioDesign d4 true)
  let m4 ← IO.ofExcept (lowerBioSubmoduleFromDesign d4 c4 "synth_ram_qn" {})
  assertEq "t4.flopCount" m4.flopCount 1
  assertEq "t4.cutPorts" m4.cutPorts.length 15
  assertEq "t4.wf" (fastCheckElabWf m4.elabNet) true
  assertEq "t4.drivenBase" (checkAllNetsDrivenFast m4.elabBase) true
  assertEq "t4.drivenFinal" (checkAllNetsDrivenFast m4.elabNet) true
  -- Find `bb_in__u_u_ram__clk` PO index and verify exact `clk & en` (since test_se = 0)
  let some ramClkIdx := (List.range m4.poBitKeysMsb.size).find? fun i =>
    (m4.poBitKeysMsb[i]!).1.endsWith "__clk"
    | throw <| IO.userError "t4: missing cut ram clk PO"
  let some qnOutIdx := (List.range m4.poBitKeysMsb.size).find? fun i =>
    (m4.poBitKeysMsb[i]!).1 == "qn_out"
    | throw <| IO.userError "t4: missing qn_out PO"
  for clk in [false, true] do
    for en in [false, true] do
      for stQ in [false, true] do
        let inp : Bits m4.aigerSeq.I := fun i =>
          if i.val == 0 then clk else if i.val == 1 then en else false
        let st : Bits m4.aigerSeq.L := fun _ => stQ
        let gotClk := m4.aigerSeq.evalLit inp st (m4.aigerSeq.outs.getD ramClkIdx 0)
        let gotQn := m4.aigerSeq.evalLit inp st (m4.aigerSeq.outs.getD qnOutIdx 0)
        assertEq s!"t4.ramClk({clk},{en})" gotClk (clk && en)
        assertEq s!"t4.qnOut({stQ})" gotQn (!stQ)
  -- Explicit rebuildIcg := false must also fail closed when ICG drives cut bioram1kx32.clk
  assertErr "t4.rebuildIcgFalse.rejects"
    (lowerBioSubmoduleFromDesign d4 c4 "synth_ram_qn" { rebuildIcg := false })
  -- Test 5 (R94 P2-4 & P2-5): reject aliasing input -> output, and check escaped-ident spacing
  let some modDual := d2.findModule? "synth_dual"
    | throw <| IO.userError "t5: synth_dual missing"
  assertErr "t5.aliasToOutput.rejects"
    (buildModuleHarness modDual "H_bad" { portAliases := [("a_in", "b_out")] })
  assertErr "t5.aliasToTiedZero.rejects"
    (buildModuleHarness modDual "H_bad2" { portAliases := [("a_in", "test_se")] })
  let escMod : NetlistModule :=
    { name := "\\esc/mod", ports := ["\\in/0", "\\out/0"]
    , decls :=
        [ { dir := some .input, name := "\\in/0" }
        , { dir := some .output, name := "\\out/0" } ] }
  let escHarness ← IO.ofExcept (buildModuleHarness escMod "H_esc" {})
  let escParsed ← IO.ofExcept (parseDesign escHarness)
  assertEq "t5.escHarness.parsed" escParsed.modules.length 1
  IO.println "BioElabTest: ALL SYNTHETIC UNIT TESTS PASSED."
  return 0

end
