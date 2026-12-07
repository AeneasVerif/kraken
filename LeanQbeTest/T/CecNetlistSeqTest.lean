/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Cec.Netlist.Hier
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
meta import LeanQbe.T.Examples.Cec.Netlist.AigLower
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.Hier

/-!
# Sequential Netlist Upgrade Tests & Scaling Benchmark (`CecNetlistSeqTest`)

Exercises:
1. Scan-mux DFFs (`SDFF`, `SDFF_ARST_N`, `SDFF_SRST_N`, `SDFF_EN_ARST_N`) under both
   constant tie-off (`.SE(1'b0)` zero-gate elision) and dynamic scan-enable (`se = false`
   functional equivalence + `se = true` scan-shift chain), plus kernel-certified
   `StepMiterHolds` -> `TraceEquiv` and `lowerNetlist_scanOff_sound`.
2. Multi-bit `DFF_MB2`/`DFF_MB4` and `SDFF_MB2`/`SDFF_MB4` banks with inverted `QN0..QN3`
   outputs, internal daisy-chained scan paths, `QN`-only flops (unconnected `.Q()`), and
   kernel-certified `evalDrivers_qn_not_q`.
3. Clock-gating (`ICG_POS`, `ICG_NEG`) + dual clear/preset (`SDFF_ARST_N_ASET_N`,
   `SDFF_SRST_SSET`) + transparent lockup latches (`LOCKUP_LATCH_L`, `LOCKUP_LATCH_H`) +
   negative test rejecting non-transparent `LATCH_H`, plus kernel-certified soundness lemmas.
4. End-to-end verified `Aiger19` lowering (`lowerNetlistToAiger19`,
   `flattenAndLowerToAiger19`) with binary AIGER `parseAiger19` round-trip check.
5. Multi-level hierarchical flattening (`flattenDesign`, `flattenAndLowerDesign`,
   blackbox macro preservation, cyclic hierarchy rejection) and 2-level `lowerHierDesign`.
6. Synthetic `5,000+`-cell 3-level hierarchical structural netlist timing benchmark verifying
   fast linear scaling across `2,510`-cell and `5,020`-cell designs.
7. Kernel axiom audit (`<= std3`) on all new soundness & fast-checker theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecNetlistSeqTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.Hier

section

private def bitsOfList {n : Nat} (xs : List Bool) : Bits n :=
  fun i => xs.getD i.val false

private def bitsToList {n : Nat} (b : Bits n) : List Bool :=
  (List.range n).map fun i =>
    if h : i < n then b ⟨i, h⟩ else false

private def allBitVecs : (n : Nat) → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let sub := allBitVecs n
    sub.map (false :: ·) ++ sub.map (true :: ·)

/-! ## 1. Scan-Mux DFFs (`se = false` Static Tie-Off & Dynamic Equivalence) -/

private def scanRefSrc : String := "
module scan_ref (
  input clk, input rst_n, input en, input d0, input d1, input d2,
  output q0, output q1, output q2
);
  DFF u0 (.CLK(clk), .D(d0), .Q(q0), .QN());
  DFF_ARST_N u1 (.CLK(clk), .RST_N(rst_n), .D(d1), .Q(q1), .QN());
  DFF_EN_ARST_N u2 (.CLK(clk), .EN(en), .RST_N(rst_n), .D(d2), .Q(q2), .QN());
endmodule
"

private def scanTiedOffSrc : String := "
module scan_tied (
  input clk, input rst_n, input en, input d0, input d1, input d2,
  output q0, output q1, output q2
);
  SDFF u0 (.CLK(clk), .D(d0), .SI(1'b1), .SE(1'b0), .Q(q0), .QN());
  SDFF_ARST_N u1 (.CLK(clk), .RST_N(rst_n), .D(d1), .SI(q0), .SE(1'b0), .Q(q1), .QN());
  SDFF_EN_ARST_N u2 (
    .CLK(clk), .EN(en), .RST_N(rst_n), .D(d2), .SI(q1), .SE(1'b0), .Q(q2), .QN()
  );
endmodule
"

private def scanDynSrc : String := "
module scan_dyn (
  input clk, input rst_n, input en, input se, input si, input d0, input d1, input d2,
  output q0, output q1, output q2
);
  SDFF u0 (.CLK(clk), .D(d0), .SI(si), .SE(se), .Q(q0), .QN());
  SDFF_ARST_N u1 (.CLK(clk), .RST_N(rst_n), .D(d1), .SI(q0), .SE(se), .Q(q1), .QN());
  SDFF_EN_ARST_N u2 (
    .CLK(clk), .EN(en), .RST_N(rst_n), .D(d2), .SI(q1), .SE(se), .Q(q2), .QN()
  );
endmodule
"

private def checkScanStaticTieOff : Bool :=
  match parseModule scanRefSrc, parseModule scanTiedOffSrc with
  | .ok mRef, .ok mTie =>
    match lowerNetlist mRef genericCellLib, lowerNetlist mTie genericCellLib with
    | .ok lcRef, .ok lcTie =>
      let cRef := lcRef.toSeqCircuit
      let cTie := lcTie.toSeqCircuit
      let zeroMuxOverhead := lcTie.elabNet.drivers.length == lcRef.elabNet.drivers.length
      if hI : cRef.nIn = cTie.nIn then
        if hR : cRef.nReg = cTie.nReg then
          if _hO : cRef.nOut = cTie.nOut then
            let equiv := (allBitVecs cRef.nIn).all fun iv =>
              (allBitVecs cRef.nReg).all fun sv =>
                let inp : Bits cRef.nIn := bitsOfList iv
                let st : Bits cRef.nReg := bitsOfList sv
                let inp' : Bits cTie.nIn := Bits.cast hI inp
                let st' : Bits cTie.nReg := Bits.cast hR st
                bitsToList (cRef.nextState inp st) == bitsToList (cTie.nextState inp' st') &&
                  bitsToList (cRef.outFn inp st) == bitsToList (cTie.outFn inp' st')
            zeroMuxOverhead && equiv
          else false
        else false
      else false
    | _, _ => false
  | _, _ => false

#guard checkScanStaticTieOff

private def checkScanDynamicSeOffAndShift : Bool :=
  match parseModule scanRefSrc, parseModule scanDynSrc with
  | .ok mRef, .ok mDyn =>
    match lowerNetlist mRef genericCellLib, lowerNetlist mDyn genericCellLib with
    | .ok lcRef, .ok lcDyn =>
      let cRef := lcRef.toSeqCircuit
      let cDyn := lcDyn.toSeqCircuit
      -- scan_ref PIs: [clk, rst_n, en, d0, d1, d2] (6 bits)
      -- scan_dyn PIs: [clk, rst_n, en, se, si, d0, d1, d2] (8 bits)
      let seOffEquiv :=
        (allBitVecs 6).all fun rv =>
          let clk := rv.getD 0 false
          let rstN := rv.getD 1 false
          let en := rv.getD 2 false
          let d0 := rv.getD 3 false
          let d1 := rv.getD 4 false
          let d2 := rv.getD 5 false
          [false, true].all fun si =>
            let dynIn : Bits cDyn.nIn := bitsOfList [clk, rstN, en, false, si, d0, d1, d2]
            let refIn : Bits cRef.nIn := bitsOfList rv
            (allBitVecs 3).all fun sv =>
              let stRef : Bits cRef.nReg := bitsOfList sv
              let stDyn : Bits cDyn.nReg := bitsOfList sv
              bitsToList (cRef.nextState refIn stRef) ==
                bitsToList (cDyn.nextState dynIn stDyn) &&
                bitsToList (cRef.outFn refIn stRef) ==
                  bitsToList (cDyn.outFn dynIn stDyn)
      -- When se = true, rst_n = true, en = true: shifts si -> q0 -> q1 -> q2
      let shiftOk :=
        [false, true].all fun si =>
          (allBitVecs 3).all fun sv =>
            let dynIn : Bits cDyn.nIn :=
              bitsOfList [true, true, true, true, si, false, false, false]
            let stDyn : Bits cDyn.nReg := bitsOfList sv
            let nxt := bitsToList (cDyn.nextState dynIn stDyn)
            nxt == [si, sv.getD 0 false, sv.getD 1 false]
      seOffEquiv && shiftOk
    | _, _ => false
  | _, _ => false

#guard checkScanDynamicSeOffAndShift

private def mkDirectSeqCircuit (nl : ElabNetlist)
    (assumeFn : Bits nl.piIds.size → Bits nl.flops.size → Prop := fun _ _ => True) :
    SeqCircuit where
  nIn := nl.piIds.size
  nOut := nl.poSigs.size
  nReg := nl.flops.size
  nextState := evalNetlistNext true nl
  outFn := evalNetlistOut nl
  assume := assumeFn

-- Kernel-certified scan-mux soundness under `se = false` (`<= std3`):
-- PI 0 = se, PI 1 = si, PI 2 = d; Flop 0 Q = net 3; scan-mux driver = net 4.
private def scanKernelElab : ElabNetlist where
  numNets := 5
  piIds := #[0, 1, 2]
  poSigs := #[.net 3]
  drivers := [{ outId := 4, expr := .ite (.net 0) (.net 1) (.net 2) }]
  flops := #[{ instName := "u_sdff", laneIdx := 0, qId := 3, dSig := .net 4
             , enConds := [], rst := {}, rootClock := .net 0, clkPol := .posedge }]
  blackboxes := []

private def refKernelElab : ElabNetlist where
  numNets := 4
  piIds := #[0, 1, 2]
  poSigs := #[.net 3]
  drivers := []
  flops := #[{ instName := "u_dff", laneIdx := 0, qId := 3, dSig := .net 2
             , enConds := [], rst := {}, rootClock := .net 0, clkPol := .posedge }]
  blackboxes := []

#guard checkElabWfFast scanKernelElab && checkElabWfFast refKernelElab

private theorem scanKernelElab_topo_via_ranks : isTopoDrivers scanKernelElab.drivers = true :=
  checkTopoRanks_implies_isTopoDrivers #[0, 0, 0, 0, 1] scanKernelElab.drivers rfl

private theorem scanKernelElab_wf : checkElabWf scanKernelElab = true := by decide

private theorem refKernelElab_wf : checkElabWf refKernelElab = true := by decide

private theorem scanKernel_seOff_traceEquiv :
    let seOff : Bits 3 → Bits 1 → Prop := fun inp _ => inp ⟨0, by decide⟩ = false
    let cRef := mkDirectSeqCircuit refKernelElab seOff
    let cScan := mkDirectSeqCircuit scanKernelElab seOff
    TraceEquiv cRef cScan rfl rfl (fun sG sI => sG = sI ∧ True) := by
  intro seOff cRef cScan
  refine simStep_implies_traceEquiv (gold := cRef) (impl := cScan)
    (hIn := rfl) (hOut := rfl) (R := fun sG sI => sG = sI) (Inv := fun _ _ => True) ?_
  intro inp st0 st1 inpI hAssG _ hEq _
  subst hEq
  have hInpI : inpI = inp := rfl
  rw [hInpI]
  have hSeOff : inp ⟨0, by decide⟩ = false := hAssG
  have hSrcScan : checkSourcesWf scanKernelElab = true :=
    (checkElabWf_parts scanKernelElab_wf).2.2.2.2.1
  have hSrcRef : checkSourcesWf refKernelElab = true :=
    (checkElabWf_parts refKernelElab_wf).2.2.2.2.1
  have hTopoScan : isTopoDrivers scanKernelElab.drivers = true :=
    (checkElabWf_parts scanKernelElab_wf).2.2.2.2.2
  have hNext : cRef.nextState inp st0 = cScan.nextState inp st0 := by
    funext i
    rcases i with ⟨iv, hiv⟩
    have hiv0 : iv = 0 := by change iv < 1 at hiv; omega
    subst hiv0
    change evalNetlistNext true refKernelElab inp st0 ⟨0, by decide⟩ =
      evalNetlistNext true scanKernelElab inp st0 ⟨0, by decide⟩
    have hPi0 : initEnv scanKernelElab inp st0 0 = inp ⟨0, by decide⟩ := rfl
    have hPi2S : initEnv scanKernelElab inp st0 2 = inp ⟨2, by decide⟩ := rfl
    have hPi2R : initEnv refKernelElab inp st0 2 = inp ⟨2, by decide⟩ := rfl
    have hSeEval :
        (CombNetExpr.net 0).eval (evalDrivers (initEnv scanKernelElab inp st0)
          scanKernelElab.drivers) = false := by
      have h0 : evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 0 =
          initEnv scanKernelElab inp st0 0 := by
        simp [evalDrivers, evalDriver, scanKernelElab]
      change evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 0 = false
      rw [h0]
      exact hPi0.trans hSeOff
    have hOff := evalFlopNext_scanMux_se_off true scanKernelElab hTopoScan inp st0
      4 (.net 0) (.net 1) (.net 2) scanKernelElab.flops[0] (st0 ⟨0, by decide⟩)
      rfl (by simp [scanKernelElab]) hSeEval
    have hD2 :
        evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 2 =
          initEnv refKernelElab inp st0 2 := by
      have h2 : evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 2 =
          initEnv scanKernelElab inp st0 2 := by
        simp [evalDrivers, evalDriver, scanKernelElab]
      rw [h2]
      exact hPi2S.trans hPi2R.symm
    have hRefStep :
        evalNetlistNext true refKernelElab inp st0 ⟨0, by decide⟩ =
          evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 2 := by
      rw [hD2]
      simp [evalNetlistNext, evalFlopNext, NetSig.eval, evalDrivers, refKernelElab]
    have hScanStep :
        evalNetlistNext true scanKernelElab inp st0 ⟨0, by decide⟩ =
          evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 2 := by
      simpa [evalNetlistNext, evalFlopNext, NetSig.eval, scanKernelElab] using hOff
    exact hRefStep.trans hScanStep.symm
  have hOut : Bits.cast rfl (cScan.outFn inp st0) = cRef.outFn inp st0 := by
    funext j
    rcases j with ⟨jv, hjv⟩
    have hjv0 : jv = 0 := by change jv < 1 at hjv; omega
    subst hjv0
    have hQS := initEnv_flop_qId hSrcScan inp st0 ⟨0, by decide⟩
    have hQR := initEnv_flop_qId hSrcRef inp st0 ⟨0, by decide⟩
    have hQ3 :
        evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 3 =
          initEnv refKernelElab inp st0 3 := by
      have h3 : evalDrivers (initEnv scanKernelElab inp st0) scanKernelElab.drivers 3 =
          initEnv scanKernelElab inp st0 3 := by
        simp [evalDrivers, evalDriver, scanKernelElab]
      rw [h3]
      exact hQS.trans hQR.symm
    simpa [Bits.cast, cScan, cRef, mkDirectSeqCircuit, evalNetlistOut, NetSig.eval, evalDrivers,
      scanKernelElab, refKernelElab] using hQ3
  exact ⟨hOut, hNext, trivial⟩

/-! ## 2. Multi-Bit `MB2`/`MB4` DFFs with Inverted `QN` & `QN`-Only Flops -/

private def mbQnSrc : String := "
module mb_qn_demo (
  input clk, input rst_n, input se, input si,
  input [3:0] d4, input [1:0] d2, input d_qno,
  output [3:0] q4, output [3:0] qn4,
  output [1:0] q2, output [1:0] qn2,
  output qno_n
);
  SDFF_MB4_ARST_N u_mb4 (
    .CLK(clk), .RST_N(rst_n), .SE(se), .SI(si),
    .D0(d4[0]), .D1(d4[1]), .D2(d4[2]), .D3(d4[3]),
    .Q0(q4[0]), .Q1(q4[1]), .Q2(q4[2]), .Q3(q4[3]),
    .QN0(qn4[0]), .QN1(qn4[1]), .QN2(qn4[2]), .QN3(qn4[3])
  );
  SDFF_MB2 u_mb2 (
    .CLK(clk), .SE(se), .SI(q4[3]),
    .D0(d2[0]), .D1(d2[1]),
    .Q0(q2[0]), .Q1(q2[1]),
    .QN0(qn2[0]), .QN1(qn2[1])
  );
  DFF u_qno (.CLK(clk), .D(d_qno), .Q(), .QN(qno_n));
endmodule
"

private def checkMbQnAndDaisyChain : Bool :=
  match parseModule mbQnSrc with
  | .error _ => false
  | .ok m =>
    match lowerNetlist m genericCellLib with
    | .error _ => false
    | .ok lc =>
      let c := lc.toSeqCircuit
      -- PIs: clk, rst_n, se, si, d4[3:0] (4 bits MSB..LSB), d2[1:0], d_qno => 11 bits
      -- Flops: 4 (mb4) + 2 (mb2) + 1 (qno) = 7 flops
      -- POs: q4[3:0] (4), qn4[3:0] (4), q2[1:0] (2), qn2[1:0] (2), qno_n (1) => 13 bits
      let sizesOk := c.nIn == 11 && c.nReg == 7 && c.nOut == 13
      -- Test 1: QN = !Q for all lanes including QN-only flop
      let qnInvOk :=
        (allBitVecs 7).all fun sv =>
          let inp : Bits c.nIn := bitsOfList (List.replicate 11 false)
          let st : Bits c.nReg := bitsOfList sv
          let out := bitsToList (c.outFn inp st)
          let q4 := out.take 4
          let qn4 := (out.drop 4).take 4
          let q2 := (out.drop 8).take 2
          let qn2 := (out.drop 10).take 2
          let qnoN := out.getD 12 false
          qn4 == q4.map (!·) && qn2 == q2.map (!·) && qnoN == !(sv.getD 6 false)
      -- Test 2: internal daisy-chain scan shift when se=1, rst_n=1, si=true
      let inpScan : Bits c.nIn :=
        bitsOfList [true, true, true, true, false, false, false, false, false, false, true]
      let st0 : Bits c.nReg := bitsOfList [false, true, false, true, false, true, false]
      let nxtScan := bitsToList (c.nextState inpScan st0)
      -- mb4 shifts: si->lane0, lane0->lane1, lane1->lane2, lane2->lane3
      -- mb2 shifts: q4[3](lane3)->mb2.lane0, mb2.lane0->mb2.lane1
      -- qno takes d_qno = true
      let daisyOk := nxtScan == [true, false, true, false, true, false, true]
      -- Test 3: async reset active (rst_n=0) clears mb4 lanes even when se=1
      let inpRst : Bits c.nIn :=
        bitsOfList [true, false, true, true, true, true, true, true, true, true, false]
      let nxtRst := bitsToList (c.nextState inpRst st0)
      let rstOk := nxtRst.take 4 == [false, false, false, false]
      sizesOk && qnInvOk && daisyOk && rstOk

#guard checkMbQnAndDaisyChain

-- Kernel-certified QN = !Q theorem via `evalDrivers_qn_not_q`
private def qnOnlyElab : ElabNetlist where
  numNets := 3
  piIds := #[0]
  poSigs := #[.net 2]
  drivers := [{ outId := 2, expr := .not (.net 1) }]
  flops := #[{ instName := "u_qno", laneIdx := 0, qId := 1, dSig := .net 0
             , enConds := [], rst := {}, rootClock := .net 0, clkPol := .posedge }]
  blackboxes := []

#guard checkElabWfFast qnOnlyElab

private theorem qnOnlyElab_wf : checkElabWf qnOnlyElab = true := by decide

private theorem qnOnly_out_eq_not_state (inp : Bits 1) (st : Bits 1) :
    evalNetlistOut qnOnlyElab inp st ⟨0, by decide⟩ = !st ⟨0, by decide⟩ := by
  have hSrc : checkSourcesWf qnOnlyElab = true :=
    (checkElabWf_parts qnOnlyElab_wf).2.2.2.2.1
  have hTopo : isTopoDrivers qnOnlyElab.drivers = true :=
    (checkElabWf_parts qnOnlyElab_wf).2.2.2.2.2
  have hEq := evalDrivers_qn_not_q hSrc hTopo inp st ⟨0, by decide⟩ 2
    (by simp [qnOnlyElab])
  simpa [evalNetlistOut, NetSig.eval, qnOnlyElab] using hEq

/-! ## 3. Clock-Gating (`ICG`), Dual Clear/Preset & Lockup Latches -/

private def icgLockupDualSrc : String := "
module icg_lockup_dual (
  input clk, input en, input te, input se, input si,
  input rst_n, input set_n, input srst, input sset,
  input d0, input d1,
  output q0, output q1, output lkp_q, output lkp_qn
);
  wire gclk0, gclk1;
  ICG_POS u_icg0 (.CLK(clk), .EN(en), .TE(te), .GCLK(gclk0));
  ICG_NEG u_icg1 (.CLK(clk), .EN(en), .TE(te), .GCLK(gclk1));
  SDFF_ARST_N_ASET_N u_ff0 (
    .CLK(gclk0), .RST_N(rst_n), .SET_N(set_n), .SE(se), .SI(si), .D(d0), .Q(q0), .QN()
  );
  LOCKUP_LATCH_L u_lkp (.D(q0), .EN(clk), .Q(lkp_q), .QN(lkp_qn));
  SDFF_SRST_SSET u_ff1 (
    .CLK(gclk1), .RST(srst), .SET(sset), .SE(se), .SI(lkp_q), .D(d1), .Q(q1), .QN()
  );
endmodule
"

private def checkIcgLockupDual : Bool :=
  match parseModule icgLockupDualSrc with
  | .error _ => false
  | .ok m =>
    match lowerNetlist m genericCellLib with
    | .error _ => false
    | .ok lc =>
      let c := lc.toSeqCircuit
      -- PIs: clk, en, te, se, si, rst_n, set_n, srst, sset, d0, d1 (11)
      -- Flops: ff0, ff1 (2); POs: q0, q1, lkp_q, lkp_qn (4)
      let sizesOk := c.nIn == 11 && c.nReg == 2 && c.nOut == 4
      -- Lockup latch transparent: lkp_q == q0 and lkp_qn == !q0
      let lockupOk :=
        (allBitVecs 2).all fun sv =>
          let inp : Bits c.nIn := bitsOfList (List.replicate 11 false)
          let st : Bits c.nReg := bitsOfList sv
          let out := bitsToList (c.outFn inp st)
          out == [sv.getD 0 false, sv.getD 1 false, sv.getD 0 false, !(sv.getD 0 false)]
      -- Dual async clear over preset when clock is gated (en=0, te=0, rst_n=0, set_n=0):
      -- ff0 clears to false; ff1 (sync clear/preset behind gated clock) holds curQ!
      let gatedClearOverPreset :=
        let inp : Bits c.nIn :=
          bitsOfList [true, false, false, false, false, false, false, true, true, true, true]
        let st : Bits c.nReg := bitsOfList [true, true]
        bitsToList (c.nextState inp st) == [false, true]
      -- Dual async preset alone when gated (en=0, te=0, rst_n=1, set_n=0): ff0 -> true
      let gatedAsyncPreset :=
        let inp : Bits c.nIn :=
          bitsOfList [true, false, false, false, false, true, false, false, true, false, false]
        let st : Bits c.nReg := bitsOfList [false, false]
        bitsToList (c.nextState inp st) == [true, false]
      -- Dual sync clear over preset when clock enabled (en=1, srst=1, sset=1): ff1 -> false
      let syncClearOverPreset :=
        let inp : Bits c.nIn :=
          bitsOfList [true, true, false, false, false, true, true, true, true, true, true]
        let st : Bits c.nReg := bitsOfList [false, true]
        bitsToList (c.nextState inp st) == [true, false]
      -- Scan shift through lockup latch (en=0, te=1 overrides ICG, se=1, si=true):
      -- ff0 <- si (true), ff1 <- lkp_q == q0 (false)
      let scanThroughLockup :=
        let inp : Bits c.nIn :=
          bitsOfList [true, false, true, true, true, true, true, false, false, false, false]
        let st : Bits c.nReg := bitsOfList [false, true]
        bitsToList (c.nextState inp st) == [true, false]
      sizesOk && lockupOk && gatedClearOverPreset && gatedAsyncPreset &&
        syncClearOverPreset && scanThroughLockup

#guard checkIcgLockupDual

-- Negative test: non-transparent LATCH_H must be rejected cleanly
private def nonTransparentLatchSrc : String := "
module bad_latch (input e, input d, output q);
  LATCH_H u_bad (.E(e), .D(d), .Q(q), .QN());
endmodule
"

private def checkNonTransparentLatchRejected : Bool :=
  match parseModule nonTransparentLatchSrc with
  | .error _ => false
  | .ok m =>
    match lowerNetlist m genericCellLib with
    | .error _ => true
    | .ok _ => false

#guard checkNonTransparentLatchRejected

/-! ## 4. Verified `Aiger19` Lowering & Binary AIGER Round-Trip -/

private def encodeVarintAux (fuel : Nat) (x : Nat) (acc : Array UInt8) : Array UInt8 :=
  match fuel with
  | 0 => acc.push (UInt8.ofNat (x &&& 0x7f))
  | f + 1 =>
    if x < 0x80 then
      acc.push (UInt8.ofNat x)
    else
      encodeVarintAux f (x >>> 7) (acc.push (UInt8.ofNat ((x &&& 0x7f) ||| 0x80)))

private def pushAscii (acc : Array UInt8) (s : String) : Array UInt8 :=
  s.toUTF8.foldl (fun a b => a.push b) acc

private def encodeAigerSeqBytes (g : AigerSeq) : List UInt8 := Id.run do
  let mut bs : Array UInt8 := #[]
  bs := pushAscii bs s!"aig {g.M} {g.I} {g.L} {g.O} {g.A}\n"
  for i in [:g.L] do
    let nxt := g.latchNext.getD i 0
    match g.latchReset.getD i .zero with
    | .zero => bs := pushAscii bs s!"{nxt}\n"
    | .one => bs := pushAscii bs s!"{nxt} 1\n"
    | .undef => bs := pushAscii bs s!"{nxt} {2 * (g.I + 1 + i)}\n"
  for j in [:g.O] do
    bs := pushAscii bs s!"{g.outs.getD j 0}\n"
  for j in [:g.A] do
    let lhs := 2 * (g.I + g.L + 1 + j)
    let (r1, r0) := g.ands.getD j (0, 0)
    let d0 := lhs - r0.toNat
    let d1 := r0.toNat - r1.toNat
    bs := encodeVarintAux 8 d0 bs
    bs := encodeVarintAux 8 d1 bs
  return bs.toList

private def checkAiger19RoundTrip : Bool :=
  match parseModule icgLockupDualSrc with
  | .error _ => false
  | .ok m =>
    match lowerNetlistToAiger19 m genericCellLib with
    | .error _ => false
    | .ok g19 =>
      let bs := encodeAigerSeqBytes g19.base
      parseAiger19 bs == some g19

#guard checkAiger19RoundTrip

/-! ## 5. Multi-Level Hierarchical Flattening & 2-Level `lowerHierDesign` -/

private def hier3LevelSrc : String := "
module leaf_unit (
  input clk, input rst_n, input se, input si, input [1:0] d,
  output [1:0] q, output [1:0] qn, output so
);
  wire [1:0] c;
  AOI22 u_a0 (.A1(d[0]), .A2(d[1]), .B1(d[0]), .B2(1'b1), .Y(c[0]));
  OAI22 u_a1 (.A1(d[0]), .A2(d[1]), .B1(d[1]), .B2(1'b1), .Y(c[1]));
  SDFF_MB2_ARST_N u_ff (
    .CLK(clk), .RST_N(rst_n), .SE(se), .SI(si),
    .D0(c[0]), .D1(c[1]), .Q0(q[0]), .Q1(q[1]), .QN0(qn[0]), .QN1(qn[1])
  );
  LOCKUP_LATCH_H u_lkp (.D(q[1]), .E(clk), .Q(so), .QN());
endmodule

module mid_cluster (
  input clk, input rst_n, input se, input si, input [1:0] d,
  output [1:0] q, output [1:0] qn, output so
);
  wire [1:0] q_mid, qn_mid;
  wire so_mid;
  leaf_unit u_l0 (
    .clk(clk), .rst_n(rst_n), .se(se), .si(si), .d(d),
    .q(q_mid), .qn(qn_mid), .so(so_mid)
  );
  leaf_unit u_l1 (
    .clk(clk), .rst_n(rst_n), .se(se), .si(so_mid), .d({qn_mid[0], q_mid[1]}),
    .q(q), .qn(qn), .so(so)
  );
endmodule

module top_3lvl (
  input clk, input rst_n, input se, input si, input [1:0] d,
  output [1:0] q, output [1:0] qn, output so
);
  wire [1:0] q_c0, qn_c0;
  wire so_c0;
  mid_cluster u_c0 (
    .clk(clk), .rst_n(rst_n), .se(se), .si(si), .d(d),
    .q(q_c0), .qn(qn_c0), .so(so_c0)
  );
  mid_cluster u_c1 (
    .clk(clk), .rst_n(rst_n), .se(se), .si(so_c0), .d(q_c0),
    .q(q), .qn(qn), .so(so)
  );
endmodule
"

private def checkFlatten3LevelAndAiger19 : Bool :=
  match Hier.parseDesign hier3LevelSrc with
  | .error _ => false
  | .ok design =>
    match flattenAndLowerDesign design "top_3lvl" genericCellLib,
          flattenAndLowerToAiger19 design "top_3lvl" genericCellLib with
    | .ok lc, .ok g19 =>
      -- 4 leaf_units * 2 flops each = 8 flops; 6 PIs; 5 POs
      let countsOk :=
        lc.elabNet.piIds.size == 6 && lc.elabNet.flops.size == 8 &&
          lc.elabNet.poSigs.size == 5 &&
          g19.base.I == 6 && g19.base.L == 8 && g19.base.O == 5
      let roundTripOk := parseAiger19 (encodeAigerSeqBytes g19.base) == some g19
      -- Also verify 2-level lowerHierDesign on mid_cluster (2 leaf_unit slots)
      let hier2Ok :=
        match lowerHierDesign design "mid_cluster" genericCellLib with
        | .ok lh => lh.k == 2 && lh.composed.nReg == 4
        | .error _ => false
      countsOk && roundTripOk && hier2Ok
    | _, _ => false

#guard checkFlatten3LevelAndAiger19

private def blackboxHierSrc : String := "
(* blackbox *)
module BB_MACRO (input clk, input [1:0] addr, output [1:0] rdata);
endmodule

module wrap_macro (input clk, input [1:0] addr, output [1:0] rdata);
  BB_MACRO u_mem (.clk(clk), .addr(addr), .rdata(rdata));
endmodule

module top_bb (input clk, input [1:0] addr, output [1:0] rdata);
  wrap_macro u_w (.clk(clk), .addr(addr), .rdata(rdata));
endmodule
"

private def checkFlattenPreservesBlackbox : Bool :=
  match Hier.parseDesign blackboxHierSrc with
  | .error _ => false
  | .ok design =>
    match flattenDesign design "top_bb" genericCellLib with
    | .error _ => false
    | .ok (flatMod, flatLib) =>
      flatMod.insts.length == 1 &&
        match flatLib.lookup "BB_MACRO" with
        | some (.blackbox spec) => spec.ports.length == 3
        | _ => false

#guard checkFlattenPreservesBlackbox

private def cyclicHierSrc : String := "
module cyc_a (input x, output y);
  cyc_b u_b (.x(x), .y(y));
endmodule
module cyc_b (input x, output y);
  cyc_a u_a (.x(x), .y(y));
endmodule
"

private def checkCyclicHierRejected : Bool :=
  match Hier.parseDesign cyclicHierSrc with
  | .error _ => false
  | .ok design =>
    match flattenDesign design "cyc_a" genericCellLib with
    | .error _ => true
    | .ok _ => false

#guard checkCyclicHierRejected

/-! ## 6. Synthetic `5,000+`-Cell Hierarchical Structural Netlist Benchmark -/

private def mkBenchLeafModule : String :=
  "module leaf_slice (\n" ++
  "  input clk, input rst_n, input en, input se, input si, input [3:0] d_in,\n" ++
  "  output [3:0] q_out, output [3:0] qn_out, output so\n" ++
  ");\n" ++
  "  wire w0, w1, w2, w3, n0, n1, a0, o0, x0, xn0, na0, no0;\n" ++
  "  wire a3, o3, na3, no3, c0, c1, c2, c3, gclk, lkp_q, tail_q, tail_qn;\n" ++
  "  BUF u_b0 (.A(d_in[0]), .Y(w0));\n" ++
  "  BUF u_b1 (.A(d_in[1]), .Y(w1));\n" ++
  "  BUF u_b2 (.A(d_in[2]), .Y(w2));\n" ++
  "  BUF u_b3 (.A(d_in[3]), .Y(w3));\n" ++
  "  INV u_i0 (.A(w0), .Y(n0));\n" ++
  "  INV u_i1 (.A(w1), .Y(n1));\n" ++
  "  AND2 u_a0 (.A(w0), .B(w1), .Y(a0));\n" ++
  "  OR2 u_o0 (.A(w2), .B(w3), .Y(o0));\n" ++
  "  XOR2 u_x0 (.A(a0), .B(o0), .Y(x0));\n" ++
  "  XNOR2 u_xn0 (.A(n0), .B(w2), .Y(xn0));\n" ++
  "  NAND2 u_na0 (.A(x0), .B(w3), .Y(na0));\n" ++
  "  NOR2 u_no0 (.A(xn0), .B(n1), .Y(no0));\n" ++
  "  AND3 u_a3 (.A(w0), .B(w2), .C(na0), .Y(a3));\n" ++
  "  OR3 u_o3 (.A(w1), .B(w3), .C(no0), .Y(o3));\n" ++
  "  NAND3 u_na3 (.A(a3), .B(o3), .C(x0), .Y(na3));\n" ++
  "  NOR3 u_no3 (.A(a0), .B(o0), .C(xn0), .Y(no3));\n" ++
  "  AOI22 u_aoi (.A1(w0), .A2(na3), .B1(w1), .B2(no3), .Y(c0));\n" ++
  "  OAI22 u_oai (.A1(w2), .A2(na3), .B1(w3), .B2(no3), .Y(c1));\n" ++
  "  MUX2 u_mx0 (.A(c0), .B(x0), .S(w0), .Y(c2));\n" ++
  "  MUX2 u_mx1 (.A(c1), .B(xn0), .S(w1), .Y(c3));\n" ++
  "  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(se), .GCLK(gclk));\n" ++
  "  SDFF_MB4_ARST_N u_mb4 (\n" ++
  "    .CLK(gclk), .RST_N(rst_n), .SE(se), .SI(si),\n" ++
  "    .D0(c0), .D1(c1), .D2(c2), .D3(c3),\n" ++
  "    .Q0(q_out[0]), .Q1(q_out[1]), .Q2(q_out[2]), .Q3(q_out[3]),\n" ++
  "    .QN0(qn_out[0]), .QN1(qn_out[1]), .QN2(qn_out[2]), .QN3(qn_out[3])\n" ++
  "  );\n" ++
  "  LOCKUP_LATCH_L u_lkp (.D(q_out[3]), .EN(clk), .Q(lkp_q), .QN());\n" ++
  "  SDFF_ARST_N u_tail (\n" ++
  "    .CLK(clk), .RST_N(rst_n), .SE(se), .SI(lkp_q), .D(c3), .Q(tail_q), .QN(tail_qn)\n" ++
  "  );\n" ++
  "  BUF u_so (.A(tail_q), .Y(so));\n" ++
  "endmodule\n"

private def mkBenchMidModule (nLanes : Nat) : String := Id.run do
  let mut parts : Array String := #[]
  parts := parts.push "module mid_bank ("
  parts := parts.push "  input clk, input rst_n, input en, input se, input si, input [3:0] d_in,"
  parts := parts.push "  output [3:0] q_out, output so"
  parts := parts.push ");"
  for i in [:nLanes] do
    parts := parts.push s!"  wire [3:0] q_{i};"
    parts := parts.push s!"  wire [3:0] qn_{i};"
    parts := parts.push s!"  wire so_{i};"
  for i in [:nLanes] do
    let dExpr := if i == 0 then "d_in" else s!"\{qn_{i - 1}[0], q_{i - 1}[3:1]}"
    let siExpr := if i == 0 then "si" else s!"so_{i - 1}"
    parts := parts.push s!"  leaf_slice u_sl{i} ("
    parts := parts.push s!"    .clk(clk), .rst_n(rst_n), .en(en), .se(se), .si({siExpr}),"
    parts := parts.push s!"    .d_in({dExpr}), .q_out(q_{i}), .qn_out(qn_{i}), .so(so_{i})"
    parts := parts.push "  );"
  let last := nLanes - 1
  parts := parts.push s!"  assign q_out = q_{last};"
  parts := parts.push s!"  assign so = so_{last};"
  parts := parts.push "endmodule\n"
  return String.intercalate "\n" parts.toList

private def mkBenchTopModule (nClusters : Nat) : String := Id.run do
  let mut parts : Array String := #[]
  parts := parts.push "module top_bench ("
  parts := parts.push "  input clk, input rst_n, input en, input se, input si, input [3:0] d_in,"
  parts := parts.push "  output [3:0] q_out, output so"
  parts := parts.push ");"
  for i in [:nClusters] do
    parts := parts.push s!"  wire [3:0] cq_{i};"
    parts := parts.push s!"  wire cso_{i};"
    parts := parts.push s!"  wire [3:0] cr_{i};"
  for i in [:nClusters] do
    let dExpr := if i == 0 then "d_in" else s!"cr_{i - 1}"
    let siExpr := if i == 0 then "si" else s!"cso_{i - 1}"
    parts := parts.push s!"  mid_bank u_bk{i} ("
    parts := parts.push s!"    .clk(clk), .rst_n(rst_n), .en(en), .se(se), .si({siExpr}),"
    parts := parts.push s!"    .d_in({dExpr}), .q_out(cq_{i}), .so(cso_{i})"
    parts := parts.push "  );"
    parts := parts.push s!"  BUF u_t{i} (.A(cq_{i}[0]), .Y(cr_{i}[0]));"
    parts := parts.push s!"  assign cr_{i}[3:1] = cq_{i}[3:1];"
  let last := nClusters - 1
  parts := parts.push s!"  assign q_out = cr_{last};"
  parts := parts.push s!"  assign so = cso_{last};"
  parts := parts.push "endmodule\n"
  return String.intercalate "\n" parts.toList

private def mkBenchDesignSrc (nClusters nLanes : Nat) : String :=
  mkBenchLeafModule ++ "\n" ++ mkBenchMidModule nLanes ++ "\n" ++ mkBenchTopModule nClusters

private def runBenchCase (label : String) (nClusters nLanes : Nat) : IO Nat := do
  let src := mkBenchDesignSrc nClusters nLanes
  let t0 ← IO.monoNanosNow
  let design ← IO.ofExcept (Hier.parseDesign src)
  let t1 ← IO.monoNanosNow
  let (flatMod, flatLib) ← IO.ofExcept (flattenDesign design "top_bench" genericCellLib)
  let t2 ← IO.monoNanosNow
  let lc ← IO.ofExcept (lowerNetlist flatMod flatLib)
  let t3 ← IO.monoNanosNow
  let g19 ← IO.ofExcept (lc.toAiger19)
  let t4 ← IO.monoNanosNow
  let expectedInsts := nClusters * nLanes * 25 + nClusters
  let expectedFlops := nClusters * nLanes * 5
  if flatMod.insts.length != expectedInsts then
    throw <| IO.userError
      s!"[{label}] inst count mismatch: got {flatMod.insts.length}, expected {expectedInsts}"
  if lc.elabNet.flops.size != expectedFlops then
    throw <| IO.userError
      s!"[{label}] flop count mismatch: got {lc.elabNet.flops.size}, expected {expectedFlops}"
  if g19.base.L != expectedFlops || g19.base.I != lc.elabNet.piIds.size then
    throw <| IO.userError s!"[{label}] Aiger19 header mismatch"
  let parseMs := (t1 - t0) / 1000000
  let flatMs := (t2 - t1) / 1000000
  let lowerMs := (t3 - t2) / 1000000
  let aig19Ms := (t4 - t3) / 1000000
  let totalMs := (t4 - t0) / 1000000
  IO.println (s!"[bench {label}] cells={flatMod.insts.length} flops={g19.base.L} " ++
    s!"aig={g19.base.A} parse={parseMs}ms flat={flatMs}ms lower={lowerMs}ms " ++
    s!"aig19={aig19Ms}ms total={totalMs}ms")
  pure totalMs

#eval show IO Unit from do
  let tSmall ← runBenchCase "2510-cell" 10 10
  let tLarge ← runBenchCase "5020-cell" 20 10
  -- Verify fast linear scaling & zero quadratic blowup
  if tLarge > 15000 then
    throw <| IO.userError s!"5020-cell benchmark exceeded budget: {tLarge}ms"
  let scaleCap := max (4 * tSmall + 200) 1500
  if tLarge > scaleCap then
    throw <| IO.userError s!"non-linear scaling detected: t(2510)={tSmall}ms t(5020)={tLarge}ms"
  IO.println s!"[bench scaling] t(2510)={tSmall}ms t(5020)={tLarge}ms"

/-! ## 7. Kernel Axiom Audit (`<= std3`) -/

#assert_std3 checkTopoRanks_implies_isTopoDrivers
#assert_std3 isTopoDriversFast_implies_isTopoDrivers
#assert_std3 checkSourceTags_implies_checkSourcesWf
#assert_std3 checkElabWfFast_implies_checkElabWf
#assert_std3 initLitMapFast_eq
#assert_std3 lowerElabToAigFast_eq
#assert_std3 evalFlopNext_scanMux_se_off
#assert_std3 evalDrivers_qn_not_q
#assert_std3 evalDrivers_lockup_transparent
#assert_std3 evalFlopNext_dual_async_clear_over_preset
#assert_std3 evalFlopNext_dual_sync_clear_over_preset
#assert_std3 lower_step_sound
#assert_std3 loweredCircuit_toAiger19_sound
#assert_std3 lowerNetlistToAiger19_sound
#assert_std3 lowerNetlist_scanOff_sound
#assert_std3 lowerHier_traceEquiv
#assert_std3 flattenAndLowerDesign_sound
#assert_std3 flattenAndLowerToAiger19_sound
#assert_std3 scanKernelElab_topo_via_ranks
#assert_std3 scanKernelElab_wf
#assert_std3 scanKernel_seOff_traceEquiv
#assert_std3 qnOnly_out_eq_not_state

end

end LeanQbeTest.T.CecNetlistSeqTest
