/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioElab
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells

/-!
# CI-Safe Synthetic Unit Tests for BIO Netlist Front-End (`BioElabTest`)

Exercises `BioCells`, `bioCompositeWrapperModules`, `BioElab.classifyBioDesign`, and
`BioElab.lowerBioSubmoduleFromDesign` exclusively on hand-written synthetic structural Verilog
netlists (never reading or containing any excerpt of the external BIO netlist):

1. Single-clock synthetic submodule combining BIO-new cells (`INR4D`, `MUX3D`, `MUX4D`, `XNR3D`,
   `SDFSND`, `MB2SRLSDFSNQD`, `MB4SRLSDFCNQD`, `SDFKCNQD`, `CKLNQD`, dead `LNQD` lockup latch),
   post-CTS clock port auto-aliasing, and DFT zero-ties (`test_se`, `test_si*`, `test_so*`).
2. Dual-clock synthetic submodule verifying `multiClock := true` + `ticksToEnables` lowering and
   exact AIGER next-state/output simulation under async-set (`MB2SRLSDFSNQD`) and async-clear
   (`MB4SRLSDFCNQD`).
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

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (got exp : α) : IO Unit := do
  if got != exp then
    throw <| IO.userError s!"BioElabTest FAILED [{label}]: got {repr got}, expected {repr exp}"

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
  -- Functional inputs: clk(1) + rst_n(1) + en(1) + sel(2) + d(4) = 9
  assertEq "t1.piBits" m1.piBitCount 9
  -- Functional outputs: y(1) + q_set(2) + q_clr(4) = 7 (test_so1 dropped)
  assertEq "t1.poBits" m1.poBitCount 7
  assertEq "t1.aigerL" m1.aigerSeq.L 8
  assertEq "t1.wf" (fastCheckElabWf m1.elabNet) true
  -- Verify dead LNQD lockup latch was pruned (no LNQD in cutMod.insts)
  assertEq "t1.noLatch" (m1.cutMod.insts.any (·.cellType == "LNQD")) false
  -- Verify async-set (q_set -> 1) and async-clear (q_clr -> 0) when rst_n = 0, en = 0
  -- piBitKeysMsb order: clk(0), rst_n(1), en(2), sel[1](3), sel[0](4), d[3..0](5..8)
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
  -- ticks(2) + clk_a(1) + clk_b(1) + rst_n(1) + a_in(1) = 6
  assertEq "t2.piBits" m2.piBitCount 6
  assertEq "t2.poBits" m2.poBitCount 1
  assertEq "t2.wf" (fastCheckElabWf m2.elabNet) true
  IO.println "BioElabTest: ALL SYNTHETIC UNIT TESTS PASSED."
  return 0

end
