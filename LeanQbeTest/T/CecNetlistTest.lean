/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
meta import LeanQbe.T.Examples.Cec.Netlist.AigLower
meta import LeanQbe.T.Examples.Cec.Netlist.Lower

/-!
# Tests & Axiom Audits for Structural-Verilog Netlist Front End (`CecNetlistTest`)

Exercises:
1. Structural Verilog parsing (`//` and `/* ... */` comments, escaped identifiers `\foo[0] `,
   buses `[msb:lsb]`, concatenations `{a, b}`, bit/part-selects, `assign`, `1'b0`/`1'b1`,
   `(* blackbox *)` declarations).
2. Generic standard-cell library (`CellLib`, `genericCellLib`, custom cell overrides).
3. Cycle-safe clock & reset tracing through `BUF`/`INV`/`ICG_POS`/`ICG_NEG`, loop
   rejection, and async-vs-sync reset mismatch diagnostics.
4. Multi-bit flop unbanking (`DFF_MB2`, `DFF_MB4`), ICG enable folding, combinational
   cycle rejection, and end-to-end `Cec.Seq.stepMiter_implies_traceEquiv` equivalence.
5. Explicit proof & `#guard` checks distinguishing `DFF_ARST` vs `DFF_SRST` both when
   the clock is gated and when no clock edge occurs.
6. Kernel axiom audit (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecNetlistTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

section

/-! ## 1. Structural Verilog Parser & Black-Box Tests -/

private def sampleDesignSrc : String := "
// Black-box macro declaration
(* blackbox *)
module BB_MEM (
  input clk,
  input [1:0] addr,
  output [3:0] rdata
);
endmodule

/* Structural top module exercising buses, escapes, concatenations, and ties */
module top_sample (clk, in_bus, out_bus, flag);
  input clk;
  input [3:0] in_bus;
  output [3:0] out_bus;
  output flag;
  wire [1:0] lo_pair;
  wire \\foo[0] , t0, t1, sum_w, co_w;
  assign lo_pair = in_bus[1:0];
  assign \\foo[0]  = in_bus[3];
  TIE0 u_t0 (.Y(t0));
  TIE1 u_t1 (.Y(t1));
  HA u_ha (.A(lo_pair[0]), .B(lo_pair[1]), .SUM(sum_w), .CO(co_w));
  AND2 u_and (.A(\\foo[0] ), .B(t1), .Y(flag));
  assign out_bus = {in_bus[2], sum_w, co_w, t0};
endmodule
"

private def parsedDesignOk : Bool :=
  match parseDesign sampleDesignSrc with
  | .ok d =>
    match d.findModule? "BB_MEM", d.findModule? "top_sample" with
    | some bb, some top =>
      bb.isBlackbox && !top.isBlackbox &&
        top.ports == ["clk", "in_bus", "out_bus", "flag"] &&
        top.insts.length == 4 && top.assigns.length == 3
    | _, _ => false
  | .error _ => false

#guard parsedDesignOk

private def unterminatedCommentRejected : Bool :=
  match parseModule "module bad; /* oops endmodule" with
  | .error _ => true
  | .ok _ => false

#guard unterminatedCommentRejected

/-! ## 2. Clock Tracing, ICG Folding, Loop Rejection & Reset Polarity -/

private def clockTraceSrc : String := "
module clk_demo (input clk, input en, input te, input rst_n, input d, output q0, output q1);
  wire clk_b, clk_n, gclk, rst_hi;
  BUF u_cbuf (.A(clk), .Y(clk_b));
  INV u_cinv (.A(clk_b), .Y(clk_n));
  ICG_POS u_icg (.CLK(clk_n), .EN(en), .TE(te), .GCLK(gclk));
  INV u_rinv (.A(rst_n), .Y(rst_hi));
  DFF_ARST u_ff0 (.CLK(gclk), .D(d), .RST(rst_hi), .Q(q0), .QN());
  DFF_SRST u_ff1 (.CLK(clk_n), .D(d), .RST(rst_hi), .Q(q1), .QN());
endmodule
"

private def checkClockTraceDemo : Bool :=
  match parseModule clockTraceSrc with
  | .error _ => false
  | .ok m =>
    match traceModuleClocks m genericCellLib with
    | .error _ => false
    | .ok rpt =>
      rpt.asyncResetCount == 1 &&
      rpt.syncResetCount == 1 &&
      rpt.noResetCount == 0 &&
      match rpt.flops with
      | [f0, f1] =>
        f0.rootClock == .net { name := "clk", bit := 0 } &&
        f0.polarity == .negedge &&
        f0.effEnables.length == 1 &&
        f0.resetKind == .async &&
        f0.resetNet == some (.net { name := "rst_n", bit := 0 }, .low, false) &&
        f1.rootClock == .net { name := "clk", bit := 0 } &&
        f1.polarity == .negedge &&
        f1.effEnables.isEmpty &&
        f1.resetKind == .sync &&
        (match checkFlopKindCompat f0 f1 with
         | Except.error mm => mm.goldKind == .async && mm.implKind == .sync
         | Except.ok _ => false)
      | _ => false

#guard checkClockTraceDemo

private def clockLoopSrc : String := "
module clk_loop (input d, output q);
  wire c1, c2;
  BUF u1 (.A(c2), .Y(c1));
  INV u2 (.A(c1), .Y(c2));
  DFF u_ff (.CLK(c1), .D(d), .Q(q), .QN());
endmodule
"

private def clockLoopRejected : Bool :=
  match parseModule clockLoopSrc with
  | .error _ => false
  | .ok m =>
    match traceModuleClocks m genericCellLib with
    | .error _ => true
    | .ok _ => false

#guard clockLoopRejected

private def combLoopSrc : String := "
module comb_loop (input a, output y);
  wire w1, w2;
  AND2 u1 (.A(a), .B(w2), .Y(w1));
  OR2 u2 (.A(w1), .B(a), .Y(w2));
  assign y = w2;
endmodule
"

private def combLoopRejected : Bool :=
  match parseModule combLoopSrc with
  | .error _ => false
  | .ok m =>
    match lowerNetlist m genericCellLib with
    | .error _ => true
    | .ok _ => false

#guard combLoopRejected

/-! ## 3. Multi-Bit Flop Unbanking (`DFF_MB2`, `DFF_MB4`) & Custom `CellLib` -/

private def mb4Src : String := "
module mb4_pipe (
  input clk,
  input [3:0] d,
  output [3:0] q
);
  DFF_MB4 u_bank (
    .CLK(clk),
    .D0(d[0]), .D1(d[1]), .D2(d[2]), .D3(d[3]),
    .Q0(q[0]), .Q1(q[1]), .Q2(q[2]), .Q3(q[3])
  );
endmodule
"

private def mb4LowersToFourFlops : Bool :=
  match parseModule mb4Src with
  | .error _ => false
  | .ok m =>
    match lowerNetlist m genericCellLib with
    | .error _ => false
    | .ok lc =>
      let c := lc.toSeqCircuit
      c.nIn == 5 && c.nOut == 4 && c.nReg == 4

#guard mb4LowersToFourFlops

private def customLibSrc : String := "
module custom_mod (input a, input b, input c, output y);
  MY_CUSTOM_AND u0 (.X(a), .Y(b), .Z(y));
endmodule
"

private def customLib : CellLib :=
  genericCellLib.insert "MY_CUSTOM_AND"
    (.comb { inputs := ["X", "Y"], outputs := [("Z", .and (.pin "X") (.pin "Y"))] })

private def customLibWorks : Bool :=
  match parseModule customLibSrc with
  | .error _ => false
  | .ok m =>
    match lowerNetlist m customLib with
    | .error _ => false
    | .ok lc =>
      let c := lc.toSeqCircuit
      if h : 0 < c.nOut then
        let inp1 : Bits c.nIn := fun i => i.val == 0 || i.val == 1
        let inp0 : Bits c.nIn := fun i => i.val == 0
        let st0 : Bits c.nReg := fun _ => false
        c.outFn inp1 st0 ⟨0, h⟩ == true && c.outFn inp0 st0 ⟨0, h⟩ == false
      else false

#guard customLibWorks

private def allGatesSrc : String := "
module all_gates (
  input clk, input en, input en_n, input rst, input rst_n, input set,
  input a, input b, input ci, input s,
  output [6:0] y_comb,
  output [7:0] q_seq
);
  wire clk_n, gclk_n;
  NAND2 u0 (.A(a), .B(b), .Y(y_comb[0]));
  NOR2 u1 (.A(a), .B(b), .Y(y_comb[1]));
  XNOR2 u2 (.A(a), .B(b), .Y(y_comb[2]));
  MUX2 u3 (.A(a), .B(b), .S(s), .Y(y_comb[3]));
  FA u4 (.A(a), .B(b), .CI(ci), .SUM(y_comb[4]), .CO(y_comb[5]));
  assign y_comb[6] = y_comb[4];
  INV u_cinv (.A(clk), .Y(clk_n));
  ICG_NEG u_icgn (.CLK(clk_n), .EN(en), .TE(1'b0), .GCLK(gclk_n));
  DFF u_d0 (.CLK(clk), .D(a), .Q(q_seq[0]), .QN());
  DFF_NEG u_d1 (.CLK(gclk_n), .D(a), .Q(q_seq[1]), .QN());
  DFF_EN_ARST u_d2 (.CLK(clk), .EN(en), .RST(rst), .D(a), .Q(q_seq[2]), .QN());
  DFF_ARST_N u_d3 (.CLK(clk), .RST_N(rst_n), .D(a), .Q(q_seq[3]), .QN());
  DFF_SRST_N u_d4 (.CLK(clk), .RST_N(rst_n), .D(a), .Q(q_seq[4]), .QN());
  DFF_EN_N u_d5 (.CLK(clk), .EN_N(en_n), .D(a), .Q(q_seq[5]), .QN());
  DFF_ASET u_d6 (.CLK(clk), .SET(set), .D(a), .Q(q_seq[6]), .QN());
  DFF_SSET u_d7 (.CLK(clk), .SET(set), .D(a), .Q(q_seq[7]), .QN());
endmodule
"

private def allGatesLowerOk : Bool :=
  match parseModule allGatesSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    lc.toSeqCircuit.nIn == 10 && lc.toSeqCircuit.nOut == 15 &&
      lc.toSeqCircuit.nReg == 8 && lc.trace.asyncResetCount == 3 &&
      lc.trace.syncResetCount == 2 && lc.trace.noResetCount == 3
  | .error _ => false

#guard allGatesLowerOk

/-! ## 4. End-to-End `StepMiter` Equivalence of Parsed Netlists (ICG + `DFF_MB2` vs `DFF_EN`) -/

private def goldCounterSrc : String := "
module cnt_gold (input clk, input en, output [1:0] q);
  wire n0, n1, q0_w, q1_w, c0, t1;
  TIE1 u_one (.Y(t1));
  HA u_inc (.A(q0_w), .B(t1), .SUM(n0), .CO(c0));
  XOR2 u_x1 (.A(q1_w), .B(c0), .Y(n1));
  DFF_EN u_f0 (.CLK(clk), .EN(en), .D(n0), .Q(q0_w), .QN());
  DFF_EN u_f1 (.CLK(clk), .EN(en), .D(n1), .Q(q1_w), .QN());
  assign q = {q1_w, q0_w};
endmodule
"

private def implCounterSrc : String := "
module cnt_impl (input clk, input en, output [1:0] q);
  wire gclk, q0_w, q1_w, n0, n1, not_q0, aoi_w, oai_w;
  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(1'b0), .GCLK(gclk));
  INV u_inv0 (.A(q0_w), .Y(not_q0));
  BUF u_buf0 (.A(not_q0), .Y(n0));
  // n1 = q0_w ^ q1_w computed via AOI21/OAI21/INV:
  // aoi_w = !((q0_w && q1_w) || 1'b0) = !(q0_w && q1_w)
  // oai_w = !((q0_w || q1_w) && aoi_w) = !((q0_w || q1_w) && !(q0_w && q1_w))
  AOI21 u_aoi (.A1(q0_w), .A2(q1_w), .B(1'b0), .Y(aoi_w));
  OAI21 u_oai (.A1(q0_w), .A2(q1_w), .B(aoi_w), .Y(oai_w));
  INV u_xor_fix (.A(oai_w), .Y(n1));
  DFF_MB2 u_bank (.CLK(gclk), .D0(n0), .D1(n1), .Q0(q0_w), .Q1(q1_w));
  assign q = {q1_w, q0_w};
endmodule
"

private def checkParsedCounterEquivBool : Bool :=
  match parseModule goldCounterSrc >>= (lowerNetlist · genericCellLib),
        parseModule implCounterSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lcG, .ok lcI =>
    let cG := lcG.toSeqCircuit
    let cI := lcI.toSeqCircuit
    if hG : cG.nIn = 2 ∧ cG.nOut = 2 ∧ cG.nReg = 2 then
      if hI : cI.nIn = 2 ∧ cI.nOut = 2 ∧ cI.nReg = 2 then
        [false, true].all fun bClk =>
        [false, true].all fun bEn =>
        [false, true].all fun s0 =>
        [false, true].all fun s1 =>
          let iv : Bits 2 := fun i => if i.val == 0 then bClk else bEn
          let sv : Bits 2 := fun i => if i.val == 0 then s0 else s1
          let iG := Bits.cast hG.1.symm iv
          let sG := Bits.cast hG.2.2.symm sv
          let iI := Bits.cast hI.1.symm iv
          let sI := Bits.cast hI.2.2.symm sv
          cG.outFn iG sG ⟨0, by omega⟩ == cI.outFn iI sI ⟨0, by omega⟩ &&
          cG.outFn iG sG ⟨1, by omega⟩ == cI.outFn iI sI ⟨1, by omega⟩ &&
          cG.nextState iG sG ⟨0, by omega⟩ == cI.nextState iI sI ⟨0, by omega⟩ &&
          cG.nextState iG sG ⟨1, by omega⟩ == cI.nextState iI sI ⟨1, by omega⟩
      else false
    else false
  | _, _ => false

#guard checkParsedCounterEquivBool

/-- Kernel-checked elaborated netlists matching `cnt_gold` and `cnt_impl` (without `HashMap`),
used to certify `StepMiterHolds` and `TraceEquiv` inside Lean's kernel. -/
private abbrev goldElab : ElabNetlist where
  numNets := 7
  piIds := #[0, 1] -- 0=clk, 1=en
  poSigs := #[.net 3, .net 2] -- {q1, q0}
  flops :=
    #[ { instName := "u_f0", laneIdx := 0, qId := 2, dSig := .net 4
       , enConds := [{ enSig := .net 1, enActive := true }]
       , rst := {}, rootClock := .net 0, clkPol := .posedge }
     , { instName := "u_f1", laneIdx := 1, qId := 3, dSig := .net 6
       , enConds := [{ enSig := .net 1, enActive := true }]
       , rst := {}, rootClock := .net 0, clkPol := .posedge } ]
  drivers :=
    [ { outId := 4, expr := .xor (.net 2) (.const true) }
    , { outId := 5, expr := .and (.net 2) (.const true) }
    , { outId := 6, expr := .xor (.net 3) (.net 5) } ]

private abbrev implElab : ElabNetlist where
  numNets := 8
  piIds := #[0, 1] -- 0=clk, 1=en
  poSigs := #[.net 3, .net 2] -- {q1, q0}
  flops :=
    #[ { instName := "u_bank", laneIdx := 0, qId := 2, dSig := .net 4
       , enConds := [{ enSig := .net 1, enActive := true, teSig? := some (.const false) }]
       , rst := {}, rootClock := .net 0, clkPol := .posedge }
     , { instName := "u_bank", laneIdx := 1, qId := 3, dSig := .net 7
       , enConds := [{ enSig := .net 1, enActive := true, teSig? := some (.const false) }]
       , rst := {}, rootClock := .net 0, clkPol := .posedge } ]
  drivers :=
    [ { outId := 4, expr := .not (.net 2) }
    , { outId := 5, expr := .not (.or (.and (.net 2) (.net 3)) (.const false)) }
    , { outId := 6, expr := .not (.and (.or (.net 2) (.net 3)) (.net 5)) }
    , { outId := 7, expr := .not (.net 6) } ]

private abbrev elabToSeqCircuit (nl : ElabNetlist) : SeqCircuit where
  nIn := nl.piIds.size
  nOut := nl.poSigs.size
  nReg := nl.flops.size
  nextState := fun inp st i =>
    match lowerElabToAig nl with
    | .ok (aig, nextLits, _) =>
      aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0)
    | .error _ => false
  outFn := fun inp st j =>
    match lowerElabToAig nl with
    | .ok (aig, _, outLits) =>
      aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0)
    | .error _ => false

private theorem elabToSeqCircuit_sound {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    (hok : (lowerElabToAig nl).isOk = true) :
    (∀ inp st (i : Fin nl.flops.size),
      (elabToSeqCircuit nl).nextState inp st i = evalNetlistNext true nl inp st i) ∧
    (∀ inp st (j : Fin nl.poSigs.size),
      (elabToSeqCircuit nl).outFn inp st j = evalNetlistOut nl inp st j) := by
  refine ⟨fun inp st i => ?_, fun inp st j => ?_⟩ <;>
    (dsimp only [elabToSeqCircuit]
     cases h : lowerElabToAig nl with
     | error e => rw [h] at hok; cases hok
     | ok res =>
       rcases res with ⟨aig, nextLits, outLits⟩
       have hs := lowerElabToAig_sound hwf h
       first | exact hs.2.1 inp st i | exact hs.2.2 inp st j)

private abbrev goldCounterCirc : SeqCircuit := elabToSeqCircuit goldElab
private abbrev implCounterCirc : SeqCircuit := elabToSeqCircuit implElab

private theorem goldElab_wf : checkElabWf goldElab = true := by decide
private theorem implElab_wf : checkElabWf implElab = true := by decide
private theorem goldElab_ok : (lowerElabToAig goldElab).isOk = true := by decide
private theorem implElab_ok : (lowerElabToAig implElab).isOk = true := by decide

private theorem counter_all_cases :
    ∀ (b0 b1 q0 q1 : Bool),
      let iv : Bits 2 := fun i => if i.val == 0 then b0 else b1
      let sv : Bits 2 := fun i => if i.val == 0 then q0 else q1
      (evalNetlistOut goldElab iv sv 0 == evalNetlistOut implElab iv sv 0) = true ∧
      (evalNetlistOut goldElab iv sv 1 == evalNetlistOut implElab iv sv 1) = true ∧
      (evalNetlistNext true goldElab iv sv 0 == evalNetlistNext true implElab iv sv 0) = true ∧
      (evalNetlistNext true goldElab iv sv 1 == evalNetlistNext true implElab iv sv 1) = true := by
  decide

theorem counter_step_miter_holds :
    StepMiterHolds goldCounterCirc implCounterCirc rfl rfl
      (RegCorr.id 2).Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have hSt : sI = sG := (RegCorr.id_rel sG sI).mp hR
  subst hSt
  have hInpI : inpI = inp := by funext i; rfl
  rw [hInpI]
  have hsG := elabToSeqCircuit_sound goldElab_wf goldElab_ok
  have hsI := elabToSeqCircuit_sound implElab_wf implElab_ok
  let iv : Bits 2 := fun i => if i.val == 0 then inp 0 else inp 1
  let sv : Bits 2 := fun i => if i.val == 0 then sI 0 else sI 1
  have hInpEq : inp = iv := by
    funext i
    rcases i with ⟨_ | _ | _, hi⟩
    · rfl
    · rfl
    · change _ < 2 at hi; omega
  have hStEq : sI = sv := by
    funext i
    rcases i with ⟨_ | _ | _, hi⟩
    · rfl
    · rfl
    · change _ < 2 at hi; omega
  have hSpec := counter_all_cases (inp 0) (inp 1) (sI 0) (sI 1)
  refine ⟨?_, ?_, trivial⟩
  · funext j
    change implCounterCirc.outFn inp sI j = goldCounterCirc.outFn inp sI j
    rw [hsI.2 inp sI j, hsG.2 inp sI j, hInpEq, hStEq]
    rcases j with ⟨_ | _ | _, hj⟩
    · exact (beq_iff_eq.mp hSpec.1).symm
    · exact (beq_iff_eq.mp hSpec.2.1).symm
    · change _ < 2 at hj; omega
  · rw [RegCorr.id_rel]
    funext i
    change implCounterCirc.nextState inp sI i = goldCounterCirc.nextState inp sI i
    rw [hsI.1 inp sI i, hsG.1 inp sI i, hInpEq, hStEq]
    rcases i with ⟨_ | _ | _, hi⟩
    · exact (beq_iff_eq.mp hSpec.2.2.1).symm
    · exact (beq_iff_eq.mp hSpec.2.2.2).symm
    · change _ < 2 at hi; omega

theorem counter_parsed_trace_equiv :
    TraceEquiv goldCounterCirc implCounterCirc rfl rfl
      (fun sG sI => (RegCorr.id 2).Rel sG sI ∧ True) :=
  stepMiter_implies_traceEquiv (gold := goldCounterCirc) (impl := implCounterCirc)
    (RegCorr.id 2) (fun _ _ => True) counter_step_miter_holds

/-! ## 5. `DFF_ARST` vs `DFF_SRST` Behavioral Distinction Under Gated Clock -/

private def gatedArstSrc : String := "
module m_arst (input clk, input en, input rst, input d, output q);
  wire gclk;
  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(1'b0), .GCLK(gclk));
  DFF_ARST u_ff (.CLK(gclk), .D(d), .RST(rst), .Q(q), .QN());
endmodule
"

private def gatedSrstSrc : String := "
module m_srst (input clk, input en, input rst, input d, output q);
  wire gclk;
  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(1'b0), .GCLK(gclk));
  DFF_SRST u_ff (.CLK(gclk), .D(d), .RST(rst), .Q(q), .QN());
endmodule
"

private def gatedClkResetDiffersBool : Bool :=
  match parseModule gatedArstSrc >>= (lowerNetlist · genericCellLib),
        parseModule gatedSrstSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lcArst, .ok lcSrst =>
    let cArst := lcArst.toSeqCircuit
    let cSrst := lcSrst.toSeqCircuit
    if hA : cArst.nIn = 4 ∧ cArst.nReg = 1 then
      if hS : cSrst.nIn = 4 ∧ cSrst.nReg = 1 then
        let inp : Bits 4 := fun i => i.val == 0 || i.val == 2 || i.val == 3
        let st : Bits 1 := fun _ => true
        let nextArst := cArst.nextState (Bits.cast hA.1.symm inp)
          (Bits.cast hA.2.symm st) ⟨0, by omega⟩
        let nextSrst := cSrst.nextState (Bits.cast hS.1.symm inp)
          (Bits.cast hS.2.symm st) ⟨0, by omega⟩
        nextArst == false && nextSrst == true
      else false
    else false
  | _, _ => false

#guard gatedClkResetDiffersBool

private abbrev arstElab : ElabNetlist where
  numNets := 5
  piIds := #[0, 1, 2, 3] -- clk, en, rst, d
  poSigs := #[.net 4]
  flops :=
    #[ { instName := "u_ff", laneIdx := 0, qId := 4, dSig := .net 3
       , enConds := [{ enSig := .net 1, enActive := true, teSig? := some (.const false) }]
       , rst := { kind := .async, sig? := some (.net 2), active := true, resetVal := false }
       , rootClock := .net 0, clkPol := .posedge } ]
  drivers := []

private abbrev srstElab : ElabNetlist where
  numNets := 5
  piIds := #[0, 1, 2, 3] -- clk, en, rst, d
  poSigs := #[.net 4]
  flops :=
    #[ { instName := "u_srst", laneIdx := 0, qId := 4, dSig := .net 3
       , enConds := [{ enSig := .net 1, enActive := true, teSig? := some (.const false) }]
       , rst := { kind := .sync, sig? := some (.net 2), active := true, resetVal := false }
       , rootClock := .net 0, clkPol := .posedge } ]
  drivers := []

private theorem arstElab_wf : checkElabWf arstElab = true := by decide
private theorem srstElab_wf : checkElabWf srstElab = true := by decide
private theorem arstElab_ok : (lowerElabToAig arstElab).isOk = true := by decide
private theorem srstElab_ok : (lowerElabToAig srstElab).isOk = true := by decide

private abbrev gatedArstCirc : SeqCircuit := elabToSeqCircuit arstElab
private abbrev gatedSrstCirc : SeqCircuit := elabToSeqCircuit srstElab

theorem gated_arst_vs_srst_differs :
    let inp : Bits 4 := fun i => i.val == 0 || i.val == 2 || i.val == 3
    let st : Bits 1 := fun _ => true
    gatedArstCirc.nextState inp st 0 = false ∧
      gatedSrstCirc.nextState inp st 0 = true := by
  intro inp st
  have hsA := elabToSeqCircuit_sound arstElab_wf arstElab_ok
  have hsS := elabToSeqCircuit_sound srstElab_wf srstElab_ok
  rw [hsA.1 inp st 0, hsS.1 inp st 0]
  decide

theorem no_clock_edge_arst_vs_srst_differs :
    let inp : Bits 4 := fun i => i.val == 0 || i.val == 2 || i.val == 3
    let st : Bits 1 := fun _ => true
    evalNetlistNext false arstElab inp st 0 = false ∧
      evalNetlistNext false srstElab inp st 0 = true := by
  decide

/-! ## 6. Axiom Audit (`<= std3`, `0` sorry / unsafe) -/

#assert_std3 LeanQbe.T.Examples.Cec.Netlist.evalDrivers_fixpoint
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerElabToAig_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lower_step_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.dff_arst_vs_srst_without_clock_edge
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.dff_arst_vs_srst_when_clock_gated
#assert_std3 counter_parsed_trace_equiv
#assert_std3 gated_arst_vs_srst_differs
#assert_std3 no_clock_edge_arst_vs_srst_differs

end

end LeanQbeTest.T.CecNetlistTest
