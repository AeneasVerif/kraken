/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
public import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l

/-!
# End-to-End Positive & Adversarial Negative Tests for Pulsed-ICG Latch-RF Verification
(`LeanQbe.T.Examples.Quartz.TinySilicon.Verify.LatchPhaseReductionTest`)

Pure Tier-0, `<= std3` (`0` `sorry`, `0` warnings) test suite exercising real parsed
`ihp-sg13cmos5l` structural Verilog netlists through:
`parseDesign → auditAndRewriteLatchRf → elaborateModule → lowerNetlist → exhaustive functional
equivalence against Pure-FF golden netlists`!

Covers:
- **POS 1:** Full 2-register × 2-bit zero-bypass latch RF (`wdata_q[1:0]` on `main_gclk`,
  `2× sg13cmos5l_lgcp_1` word ICGs, `4× sg13cmos5l_dlhrq_1` latches with `RESET_B = rst_n`,
  combinational self-feedback `d = r0 ^ in` into `wdata_q.D` modeling `addi x1, x1, 1`!).
- **POS 2:** Odd-polarity staging path (`wdata_q → sg13cmos5l_inv_1 → dlhrq_1.D`, `pol = true`).
- **NEG 1..7:** Direct combinational loop, staging-DFF fanout leak, 2-level cascaded ICG,
  inverted `RESET_B`, missing `latchEn → stageEn` implication, direct `Lower.lean` bypass, and
  resetless scan lockup `dlhq_1` — all fail closed!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Verify.LatchPhaseReductionTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l

@[expose] public section

/-! ## 1. Test Netlists (`ihp-sg13cmos5l` Structural Verilog) -/

/-- Golden Pure-FF 2-register × 2-bit RF with combinational self-feedback (`d = r0 ^ din`). -/
def vGoldPureFf : String :=
  "module rf_top (clk, rst_n, main_en, we, wsel, din0, din1, r0_0, r0_1, r1_0, r1_1);\n" ++
  "  input clk;\n  input rst_n;\n  input main_en;\n  input we;\n  input wsel;\n" ++
  "  input din0;\n  input din1;\n" ++
  "  output r0_0;\n  output r0_1;\n  output r1_0;\n  output r1_1;\n" ++
  "  wire n_wsel, we_main, en0, en1, gclk0, gclk1, d0, d1;\n" ++
  "  sg13cmos5l_inv_1 u_inv_s (.A(wsel), .Y(n_wsel));\n" ++
  "  sg13cmos5l_and2_1 u_we_m (.A(main_en), .B(we), .X(we_main));\n" ++
  "  sg13cmos5l_and2_1 u_en0 (.A(we_main), .B(n_wsel), .X(en0));\n" ++
  "  sg13cmos5l_and2_1 u_en1 (.A(we_main), .B(wsel), .X(en1));\n" ++
  "  sg13cmos5l_lgcp_1 u_icg0 (.CLK(clk), .GATE(en0), .GCLK(gclk0));\n" ++
  "  sg13cmos5l_lgcp_1 u_icg1 (.CLK(clk), .GATE(en1), .GCLK(gclk1));\n" ++
  "  sg13cmos5l_xor2_1 u_fb0 (.A(r0_0), .B(din0), .X(d0));\n" ++
  "  sg13cmos5l_xor2_1 u_fb1 (.A(r0_1), .B(din1), .X(d1));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_r0_0 (.CLK(gclk0), .D(d0), .RESET_B(rst_n), .Q(r0_0));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_r0_1 (.CLK(gclk0), .D(d1), .RESET_B(rst_n), .Q(r0_1));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_r1_0 (.CLK(gclk1), .D(d0), .RESET_B(rst_n), .Q(r1_0));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_r1_1 (.CLK(gclk1), .D(d1), .RESET_B(rst_n), .Q(r1_1));\n" ++
  "endmodule\n"

/-- Zero-bypass pulsed-ICG latch RF: `wdata_q[1:0]` staged on `main_gclk` feeding `4× dlhrq_1`
through buffers, with exact same `d = r0 ^ din` self-feedback (`addi x1, x1, 1` pattern!). -/
def vPosLatchRf : String :=
  "module rf_top (clk, rst_n, main_en, we, wsel, din0, din1, r0_0, r0_1, r1_0, r1_1);\n" ++
  "  input clk;\n  input rst_n;\n  input main_en;\n  input we;\n  input wsel;\n" ++
  "  input din0;\n  input din1;\n" ++
  "  output r0_0;\n  output r0_1;\n  output r1_0;\n  output r1_1;\n" ++
  "  wire n_wsel, we_main, en0, en1, gclk_main, gclk0, gclk1, d0, d1;\n" ++
  "  wire wd0, wd1, wd0_b, wd1_b;\n" ++
  "  sg13cmos5l_inv_1 u_inv_s (.A(wsel), .Y(n_wsel));\n" ++
  "  sg13cmos5l_and2_1 u_we_m (.A(main_en), .B(we), .X(we_main));\n" ++
  "  sg13cmos5l_and2_1 u_en0 (.A(we_main), .B(n_wsel), .X(en0));\n" ++
  "  sg13cmos5l_and2_1 u_en1 (.A(we_main), .B(wsel), .X(en1));\n" ++
  "  sg13cmos5l_lgcp_1 u_icg_main (.CLK(clk), .GATE(main_en), .GCLK(gclk_main));\n" ++
  "  sg13cmos5l_lgcp_1 u_icg0 (.CLK(clk), .GATE(en0), .GCLK(gclk0));\n" ++
  "  sg13cmos5l_lgcp_1 u_icg1 (.CLK(clk), .GATE(en1), .GCLK(gclk1));\n" ++
  "  sg13cmos5l_xor2_1 u_fb0 (.A(r0_0), .B(din0), .X(d0));\n" ++
  "  sg13cmos5l_xor2_1 u_fb1 (.A(r0_1), .B(din1), .X(d1));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_wd0 (.CLK(gclk_main), .D(d0), .RESET_B(rst_n), .Q(wd0));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_wd1 (.CLK(gclk_main), .D(d1), .RESET_B(rst_n), .Q(wd1));\n" ++
  "  sg13cmos5l_buf_1 u_b0 (.A(wd0), .X(wd0_b));\n" ++
  "  sg13cmos5l_buf_1 u_b1 (.A(wd1), .X(wd1_b));\n" ++
  "  sg13cmos5l_dlhrq_1 u_r0_0 (.GATE(gclk0), .D(wd0_b), .RESET_B(rst_n), .Q(r0_0));\n" ++
  "  sg13cmos5l_dlhrq_1 u_r0_1 (.GATE(gclk0), .D(wd1_b), .RESET_B(rst_n), .Q(r0_1));\n" ++
  "  sg13cmos5l_dlhrq_1 u_r1_0 (.GATE(gclk1), .D(wd0_b), .RESET_B(rst_n), .Q(r1_0));\n" ++
  "  sg13cmos5l_dlhrq_1 u_r1_1 (.GATE(gclk1), .D(wd1_b), .RESET_B(rst_n), .Q(r1_1));\n" ++
  "endmodule\n"

/-- Positive test 2: staging DFF feeds `dlhrq_1.D` through an `inv_1` (`pol = true`). -/
def vPosInvPolLatch : String :=
  "module inv_top (clk, rst_n, en, din, q);\n" ++
  "  input clk;\n  input rst_n;\n  input en;\n  input din;\n  output q;\n" ++
  "  wire gclk, wd, wd_n;\n" ++
  "  sg13cmos5l_lgcp_1 u_icg (.CLK(clk), .GATE(en), .GCLK(gclk));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_wd (.CLK(clk), .D(din), .RESET_B(rst_n), .Q(wd));\n" ++
  "  sg13cmos5l_inv_1 u_inv (.A(wd), .Y(wd_n));\n" ++
  "  sg13cmos5l_dlhrq_1 u_lat (.GATE(gclk), .D(wd_n), .RESET_B(rst_n), .Q(q));\n" ++
  "endmodule\n"

def vGoldInvPolFf : String :=
  "module inv_top (clk, rst_n, en, din, q);\n" ++
  "  input clk;\n  input rst_n;\n  input en;\n  input din;\n  output q;\n" ++
  "  wire gclk, din_n;\n" ++
  "  sg13cmos5l_lgcp_1 u_icg (.CLK(clk), .GATE(en), .GCLK(gclk));\n" ++
  "  sg13cmos5l_inv_1 u_inv (.A(din), .Y(din_n));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_lat (.CLK(gclk), .D(din_n), .RESET_B(rst_n), .Q(q));\n" ++
  "endmodule\n"

/-- NEG 1: Direct combinational loop (`dlhrq_1.D` driven by `xor2_1`, no staging DFF!). -/
def vNegCombLoop : String :=
  "module bad1 (clk, rst_n, en, din, q);\n" ++
  "  input clk;\n  input rst_n;\n  input en;\n  input din;\n  output q;\n" ++
  "  wire gclk, fb;\n" ++
  "  sg13cmos5l_lgcp_1 u_icg (.CLK(clk), .GATE(en), .GCLK(gclk));\n" ++
  "  sg13cmos5l_xor2_1 u_fb (.A(q), .B(din), .X(fb));\n" ++
  "  sg13cmos5l_dlhrq_1 u_lat (.GATE(gclk), .D(fb), .RESET_B(rst_n), .Q(q));\n" ++
  "endmodule\n"

/-- NEG 2: Staging DFF `wd` illegally leaks to a module output port! -/
def vNegStageLeak : String :=
  "module bad2 (clk, rst_n, en, din, q, leak);\n" ++
  "  input clk;\n  input rst_n;\n  input en;\n  input din;\n  output q;\n  output leak;\n" ++
  "  wire gclk, wd;\n" ++
  "  sg13cmos5l_lgcp_1 u_icg (.CLK(clk), .GATE(en), .GCLK(gclk));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_wd (.CLK(clk), .D(din), .RESET_B(rst_n), .Q(wd));\n" ++
  "  sg13cmos5l_dlhrq_1 u_lat (.GATE(gclk), .D(wd), .RESET_B(rst_n), .Q(q));\n" ++
  "  sg13cmos5l_buf_1 u_leak (.A(wd), .X(leak));\n" ++
  "endmodule\n"

/-- NEG 3: 2-level cascaded ICG into `dlhrq_1.GATE`! -/
def vNegCascadedIcg : String :=
  "module bad3 (clk, rst_n, en1, en2, din, q);\n" ++
  "  input clk;\n  input rst_n;\n  input en1;\n  input en2;\n  input din;\n  output q;\n" ++
  "  wire g1, g2, wd;\n" ++
  "  sg13cmos5l_lgcp_1 u_icg1 (.CLK(clk), .GATE(en1), .GCLK(g1));\n" ++
  "  sg13cmos5l_lgcp_1 u_icg2 (.CLK(g1), .GATE(en2), .GCLK(g2));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_wd (.CLK(clk), .D(din), .RESET_B(rst_n), .Q(wd));\n" ++
  "  sg13cmos5l_dlhrq_1 u_lat (.GATE(g2), .D(wd), .RESET_B(rst_n), .Q(q));\n" ++
  "endmodule\n"

/-- NEG 4: Inverted `RESET_B` on `dlhrq_1`! -/
def vNegBadReset : String :=
  "module bad4 (clk, rst_n, en, din, q);\n" ++
  "  input clk;\n  input rst_n;\n  input en;\n  input din;\n  output q;\n" ++
  "  wire gclk, wd, rst_inv;\n" ++
  "  sg13cmos5l_lgcp_1 u_icg (.CLK(clk), .GATE(en), .GCLK(gclk));\n" ++
  "  sg13cmos5l_inv_1 u_ri (.A(rst_n), .Y(rst_inv));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_wd (.CLK(clk), .D(din), .RESET_B(rst_n), .Q(wd));\n" ++
  "  sg13cmos5l_dlhrq_1 u_lat (.GATE(gclk), .D(wd), .RESET_B(rst_inv), .Q(q));\n" ++
  "endmodule\n"

/-- NEG 5: Sleep-mode desync (`latchIcg.GATE = we` does NOT imply `stageIcg.GATE = main_en`!). -/
def vNegMissingImplication : String :=
  "module bad5 (clk, rst_n, main_en, we, din, q);\n" ++
  "  input clk;\n  input rst_n;\n  input main_en;\n  input we;\n  input din;\n  output q;\n" ++
  "  wire gm, gl, wd;\n" ++
  "  sg13cmos5l_lgcp_1 u_icg_m (.CLK(clk), .GATE(main_en), .GCLK(gm));\n" ++
  "  sg13cmos5l_lgcp_1 u_icg_l (.CLK(clk), .GATE(we), .GCLK(gl));\n" ++
  "  sg13cmos5l_dfrbpq_1 u_wd (.CLK(gm), .D(din), .RESET_B(rst_n), .Q(wd));\n" ++
  "  sg13cmos5l_dlhrq_1 u_lat (.GATE(gl), .D(wd), .RESET_B(rst_n), .Q(q));\n" ++
  "endmodule\n"

/-- NEG 7: Transparent resetless scan lockup latch `sg13cmos5l_dlhq_1`! -/
def vNegLockupLatch : String :=
  "module bad7 (clk, rst_n, din, q);\n" ++
  "  input clk;\n  input rst_n;\n  input din;\n  output q;\n" ++
  "  sg13cmos5l_dlhq_1 u_lk (.GATE(clk), .D(din), .Q(q));\n" ++
  "endmodule\n"

/-! ## 2. Pure Exhaustive Equivalence & Rejection Checkers -/

/-- Helper: parse the single top module from a Verilog string. -/
def parseTop (src : String) : Except String NetlistModule := do
  let d ← parseDesign src
  match d.modules.head? with
  | some m => .ok m
  | none => .error "no module found"

/-- Exhaustively check over all `2^(nPi + nFlop)` 2-valued assignments that:
1. Both `gGold` and `gImpl` agree bit-for-bit on all `nFlop` next-state bits and first `nOrigPo`
   output bits, AND
2. Every extra `__latch_en_imp_*` PO (`idx ≥ nOrigPo`) in `gImpl` evaluates to `true`! -/
def checkExhaustiveEquivAndImps (gGold gImpl : AigerSeq) (nOrigPo : Nat) : Bool := Id.run do
  if gGold.I != gImpl.I || gGold.L != gImpl.L || gGold.O != nOrigPo || gImpl.O < nOrigPo then
    return false
  let nI := gGold.I
  let nL := gGold.L
  let totalBits := nI + nL
  let nCases := 1 <<< totalBits
  for mask in [0:nCases] do
    let inpG : Bits gGold.I := fun i => (mask >>> i.val) &&& 1 == 1
    let stG : Bits gGold.L := fun j => (mask >>> (nI + j.val)) &&& 1 == 1
    let inpI : Bits gImpl.I := fun i => (mask >>> i.val) &&& 1 == 1
    let stI : Bits gImpl.L := fun j => (mask >>> (nI + j.val)) &&& 1 == 1
    for j in [0:nL] do
      let gNext := gGold.evalLit inpG stG (gGold.latchNext.getD j 0)
      let iNext := gImpl.evalLit inpI stI (gImpl.latchNext.getD j 0)
      if gNext != iNext then return false
    for k in [0:nOrigPo] do
      let gOut := gGold.evalLit inpG stG (gGold.outs.getD k 0)
      let iOut := gImpl.evalLit inpI stI (gImpl.outs.getD k 0)
      if gOut != iOut then return false
    for k in [nOrigPo:gImpl.O] do
      let impVal := gImpl.evalLit inpI stI (gImpl.outs.getD k 0)
      if !impVal then return false
  return true

/-- Run POS 1 end-to-end (`parse → auditAndRewriteLatchRf → lowerNetlist → exhaustive equiv`). -/
def runPos1 : Except String Bool := do
  let mGold ← parseTop vGoldPureFf
  let mLat ← parseTop vPosLatchRf
  let r ← auditAndRewriteLatchRf mLat sg13cmos5lLatchLibPure { expectedLatchCount? := some 4 }
  if r.report.latchCount != 4 || r.report.stagingDffCount != 2 ||
     r.report.latchIcgCount != 2 || r.report.enImpObligationCount != 2 ||
     r.report.invertedDataLatchCount != 0 then
    .error "unexpected POS 1 report"
  let lcGold ← lowerNetlist mGold sg13cmos5lLatchLibPure
  let lcImpl ← lowerNetlist r.rewrittenMod sg13cmos5lLatchLibPure
  let gGold ← lcGold.toAigerSeq
  let gImpl ← lcImpl.toAigerSeq
  .ok (checkExhaustiveEquivAndImps gGold gImpl 4)

/-- Run POS 2 (`pol = true` inverted staging data path) end-to-end. -/
def runPos2 : Except String Bool := do
  let mGold ← parseTop vGoldInvPolFf
  let mLat ← parseTop vPosInvPolLatch
  let r ← auditAndRewriteLatchRf mLat sg13cmos5lLatchLibPure { expectedLatchCount? := some 1 }
  if r.report.latchCount != 1 || r.report.stagingDffCount != 1 ||
     r.report.invertedDataLatchCount != 1 || r.report.enImpObligationCount != 0 then
    .error "unexpected POS 2 report"
  let lcGold ← lowerNetlist mGold sg13cmos5lLatchLibPure
  let lcImpl ← lowerNetlist r.rewrittenMod sg13cmos5lLatchLibPure
  let gGold ← lcGold.toAigerSeq
  let gImpl ← lcImpl.toAigerSeq
  .ok (checkExhaustiveEquivAndImps gGold gImpl 1)

/-- Check that `auditAndRewriteLatchRf` fails closed on `src`. -/
def isAuditRejected (src : String) : Bool :=
  match parseTop src with
  | .ok m =>
    match auditAndRewriteLatchRf m sg13cmos5lLatchLibPure {} with
    | .error _ => true
    | .ok _ => false
  | .error _ => false

/-- Check that raw `dlhrq_1` passed straight to `lowerNetlist` (bypassing reduction) fails! -/
def isDirectLowerRejected : Bool :=
  match parseTop vPosLatchRf with
  | .ok m =>
    match lowerNetlist m sg13cmos5lLatchLibPure with
    | .error _ => true
    | .ok _ => false
  | .error _ => false

/-- Check NEG 5: missing `we → main_en` implication yields `false` on `__latch_en_imp_0`! -/
def isNeg5ImplicationFalsified : Except String Bool := do
  let m ← parseTop vNegMissingImplication
  let r ← auditAndRewriteLatchRf m sg13cmos5lLatchLibPure {}
  if r.report.enImpObligationCount != 1 then .error "expected 1 imp PO"
  let lc ← lowerNetlist r.rewrittenMod sg13cmos5lLatchLibPure
  let g ← lc.toAigerSeq
  -- Concrete counterexample: clk=0, rst_n=1, main_en=0, we=1, din=0
  let inp : Bits g.I := fun i => i.val == 1 || i.val == 3
  let st : Bits g.L := fun _ => false
  let impLit := g.outs.getD 1 0
  .ok (!(g.evalLit inp st impLit))

/-! ## 3. Kernel-Checked Pure Spec & Fail-Closed Compile-Time End-to-End Suite (`<= std3`) -/

/-- Concrete kernel-verified 2-register × 2-bit `TwoPhaseLatchBankSpec` proving bidirectional
`RModule.Refines` equivalence (`<= std3`, `0` `sorry`). -/
def toyLatchBankSpec : TwoPhaseLatchBankSpec where
  nIn := 6  -- [clk, rst_n, main_en, we, wsel, din]
  nOut := 2
  nOther := 0
  nLatch := 2
  nStage := 1
  initArch := fun _ l => l 0 = false ∧ l 1 = false
  initStage := fun s => s 0 = false
  initStage_nonempty := ⟨fun _ => false, rfl⟩
  clkAct := fun inp => inp 0
  rstAct := fun inp => !(inp 1)
  outFn := fun _ _ l => l
  otherNext := fun _ o _ => o
  stageD := fun inp _ l _ => xor (l 0) (inp 5)
  stageEn := fun inp _ _ _ => inp 2
  latchEn := fun inp _ _ i =>
    inp 2 && inp 3 && (if i.val == 0 then !(inp 4) else inp 4)
  stageOfLatch := fun _ => 0
  polOfLatch := fun i => i.val == 1
  hImp := fun inp _ _ i h => by
    cases h2 : inp 2 <;> simp [h2] at h
    rfl

theorem toyLatchBank_bidirectional_rmodule_equiv :
    toyLatchBankSpec.twoPhaseRModule.Refines toyLatchBankSpec.virtualDffRModule rfl rfl ∧
    toyLatchBankSpec.virtualDffRModule.Refines toyLatchBankSpec.twoPhaseRModule rfl rfl ∧
    (∀ rstB gate d curQ,
      sg13cmos5lLatchLibPure.lookup "sg13cmos5l_dlhrq_1" = some arch_dlhrq ∧
      dlhrqLatchSpec.evalPhase (!rstB) gate d curQ =
        (if !rstB then false else if gate then d else curQ)) :=
  ⟨ toyLatchBankSpec.twoPhaseRModule_refines_virtualDffRModule
  , toyLatchBankSpec.virtualDffRModule_refines_twoPhaseRModule
  , fun rstB gate d curQ => by
      have h := sg13cmos5l_dlhrq_truth_table rstB gate d curQ
      exact ⟨h.1, by cases rstB <;> cases gate <;> cases d <;> cases curQ <;> rfl⟩ ⟩

#assert_std3 toyLatchBank_bidirectional_rmodule_equiv

end

run_meta do
  let okPos1 ← match runPos1 with
    | .ok true => pure true
    | .ok false => throwError "LatchPhaseReductionTest: POS 1 equivalence FAILED!"
    | .error e => throwError "LatchPhaseReductionTest: POS 1 error: {e}"
  let okPos2 ← match runPos2 with
    | .ok true => pure true
    | .ok false => throwError "LatchPhaseReductionTest: POS 2 polarity equivalence FAILED!"
    | .error e => throwError "LatchPhaseReductionTest: POS 2 error: {e}"
  let negChecks : List (String × Bool) :=
    [ ("NEG1_comb_loop", isAuditRejected vNegCombLoop)
    , ("NEG2_stage_leak", isAuditRejected vNegStageLeak)
    , ("NEG3_cascaded_icg", isAuditRejected vNegCascadedIcg)
    , ("NEG4_bad_reset", isAuditRejected vNegBadReset)
    , ("NEG5_missing_imp",
        match isNeg5ImplicationFalsified with | .ok true => true | _ => false)
    , ("NEG6_direct_lower_dlhrq", isDirectLowerRejected)
    , ("NEG7_lockup_dlhq", isAuditRejected vNegLockupLatch) ]
  for (nm, ok) in negChecks do
    unless ok do
      throwError "LatchPhaseReductionTest: adversarial check {nm} FAILED!"
  IO.println s!"LatchPhaseReductionTest ALL PASS: POS1={okPos1}, POS2={okPos2}, NEG=7/7 REJECTED"

end LeanQbe.T.Examples.Quartz.TinySilicon.Verify.LatchPhaseReductionTest
