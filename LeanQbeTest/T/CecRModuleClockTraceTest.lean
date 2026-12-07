/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.FieldCompose
import LeanQbe.T.Examples.Cec.Seq.RModule
import LeanQbe.T.Examples.Cec.Seq.RModuleAg
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
import LeanQbe.T.Examples.Cec.Netlist.ClockTraceProofs
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Cec.Netlist.Hier
import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.Backend.BitsPack
import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
import LeanQbe.T.Examples.Quartz.Backend.Bitblast
import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
import LeanQbe.T.Examples.Quartz.Backend.Flatten
import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
import LeanQbe.T.Examples.Quartz.Backend.QuartzRModule
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Cec.Seq.Model
meta import LeanQbe.T.Examples.Cec.Seq.FieldCompose
meta import LeanQbe.T.Examples.Cec.Seq.RModule
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
meta import LeanQbe.T.Examples.Cec.Netlist.ClockTraceProofs
meta import LeanQbe.T.Examples.Cec.Netlist.AigLower
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Quartz.Syntax
meta import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
meta import LeanQbe.T.Examples.Quartz.Backend.Bitblast
meta import LeanQbe.T.Examples.Quartz.Backend.Flatten
meta import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
meta import LeanQbe.T.Examples.Quartz.Backend.QuartzRModule

/-!
# End-to-End Tests: Clock-Tracing Correctness, Multi-Clock Domains, `RModule`, Circular AG
  & Compositional Quartz-vs-Netlist Bridge (`CecRModuleClockTraceTest`)

Exercises all phases (`<= std3`, `0` sorry, `0` warnings, M6 private imports):
1. **`ClockTraceProofs` soundness** on BUF/INV/chained-ICG/negedge/multi-clock netlists
   (exhaustive direct-vs-folded evaluation agreement + `#assert_std3`).
2. **Leaf netlist soundness guards & Phase 3 multi-clock domains:**
   - Flat `lowerNetlist` rejects silent-`false` `.blackbox` outputs; oracle-PI lifting
     (`elaborateModuleWithBlackboxOracle`) lifts connected blackbox outputs into `piIds` while
     rejecting collisions with module primary inputs or other blackbox outputs.
   - Single-clock `lowerNetlist`, `lowerNetlistToAiger19`, and `lowerNetlistSingleDomain` reject
     both distinct multi-clock roots (`clkA` vs `clkB`) and mixed posedge/negedge on one clock.
   - Multi-clock `lowerNetlistDomains` / `lowerElabToAigDomains` succeeds on multi-root and
     mixed-edge clock domains, ticks each domain independently, preserves async reset when clocks
     are quiet, and reduces to `evalNetlistNext` when `nDomains = 1`.
3. **3-level nested `(A ‖ B) ‖ C`** with bidirectional `valid`/`ready` handshake false cycles
   and selective internal wire hiding (`RModule.hide`), verified with `par_refines_congr` and
   `hide_refines_congr`.
4. **Circular Assume-Guarantee (`RModuleAg`):**
   - Dynamic sibling protocol invariant discharge (`valid_A → aligned(addr)`) across a
     bidirectional handshake via `par_assume_guarantee`.
   - Alur–Henzinger Theorem 2 (`P₁ ‖ Q₂ ⊑ Q₁ ∧ Q₁ ‖ P₂ ⊑ Q₂ → P₁ ‖ P₂ ⊑ Q₁ ‖ Q₂`) via
     `par_circular_ag` + `deterministic_traceClosed`.
5. **Blackbox macro atom composition + Quartz-vs-Netlist compositional `RModule` equivalence**
   (`quartz_par_netlist_refines`) with automatic AIG-extracted field `awaitDep` masks!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecRModuleClockTraceTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend

section

private def bitsOfList {n : Nat} (xs : List Bool) : Bits n :=
  fun i => xs.getD i.val false

private def bitsToList {n : Nat} (v : Bits n) : List Bool :=
  (List.finRange n).map v

/-! ## 1. `ClockTraceProofs`: BUF / INV / Chained-ICG / Negedge / Multi-Clock Netlist -/

private def chainedIcgMultiClkSrc : String := "
module chained_icg_multiclk (
  input clkA, input clkB, input en1, input te1, input en2, input te2,
  input rst_n, input d0, input d1,
  output q0, output q1
);
  wire clk_b, clk_inv, gclk1, gclk2, rst_hi;
  BUF u_buf (.A(clkA), .Y(clk_b));
  INV u_inv (.A(clk_b), .Y(clk_inv));
  ICG_POS u_icg1 (.CLK(clk_inv), .EN(en1), .TE(te1), .GCLK(gclk1));
  ICG_NEG u_icg2 (.CLK(gclk1), .EN(en2), .TE(te2), .GCLK(gclk2));
  INV u_rinv (.A(rst_n), .Y(rst_hi));
  DFF_ARST u_ff0 (.CLK(gclk2), .D(d0), .RST(rst_hi), .Q(q0), .QN());
  DFF_NEG u_ff1 (.CLK(clkB), .D(d1), .Q(q1), .QN());
endmodule
"

/-- Exhaustively confirm that the direct un-folded gate-level evaluator `evalClockNetDirect`
agrees 100% with the folded `evalTracedFlopClkActive` predicate across all `2^6 = 64`
combinations of root clock edges and chained ICG enable/test-enable bits! -/
private def checkClockTraceDirectVsFolded : Bool :=
  match parseModule chainedIcgMultiClkSrc with
  | .error _ => false
  | .ok m =>
    match buildTraceDriverMap m genericCellLib, traceModuleClocks m genericCellLib with
    | .ok drvMap, .ok rpt =>
      let fuel := drvMap.size + 2
      match rpt.flops with
      | [f0, f1] =>
        let originsOk :=
          f0.rootClock == .net { name := "clkA", bit := 0 } &&
          f0.polarity == .negedge &&
          f0.effEnables.length == 2 &&
          f0.resetNet == some (.net { name := "rst_n", bit := 0 }, .low, false) &&
          f1.rootClock == .net { name := "clkB", bit := 0 } &&
          f1.polarity == .negedge &&
          f1.effEnables.isEmpty
        let allInputsOk :=
          [false, true].all fun rAPos =>
          [false, true].all fun rANeg =>
          [false, true].all fun rBNeg =>
          [false, true].all fun bEn1 =>
          [false, true].all fun bTe1 =>
          [false, true].all fun bEn2 =>
          [false, true].all fun bTe2 =>
            let rootAct : Signal → ClockPolarity → Bool := fun s p =>
              if s == .net { name := "clkA", bit := 0 } then
                match p with | .posedge => rAPos | .negedge => rANeg
              else if s == .net { name := "clkB", bit := 0 } then
                match p with | .posedge => false | .negedge => rBNeg
              else false
            let env : NetBit → Bool := fun nb =>
              if nb == { name := "en1", bit := 0 } then bEn1
              else if nb == { name := "te1", bit := 0 } then bTe1
              else if nb == { name := "en2", bit := 0 } then bEn2
              else if nb == { name := "te2", bit := 0 } then bTe2
              else false
            let dir0 := evalClockNetDirect drvMap fuel rootAct env
              (.net { name := "gclk2", bit := 0 }) .posedge
            let dir1 := evalClockNetDirect drvMap fuel rootAct env
              (.net { name := "clkB", bit := 0 }) .negedge
            let fold0 := evalTracedFlopClkActive rootAct env f0
            let fold1 := evalTracedFlopClkActive rootAct env f1
            dir0 == some fold0 && dir1 == some fold1
        originsOk && allInputsOk
      | _ => false
    | _, _ => false

#guard checkClockTraceDirectVsFolded

/-! ## 2. Leaf Netlist Soundness Guards (Blackbox + Single-Clock) & Phase 3 Multi-Clock Domains -/

private def bbMacroSpec : BlackboxCellSpec where
  ports :=
    [ { name := "CLK", dir := .input, width := 1 }
    , { name := "ADDR", dir := .input, width := 2 }
    , { name := "RDATA", dir := .output, width := 2 } ]

private def libWithBb : CellLib :=
  genericCellLib.insert "BB_SRAM" (.blackbox bbMacroSpec)

private def flatBbConnectedSrc : String := "
module top_bb_flat (input clk, input [1:0] addr, output [1:0] y);
  wire [1:0] rdata;
  BB_SRAM u_mem (.CLK(clk), .ADDR(addr), .RDATA(rdata));
  BUF u_b0 (.A(rdata[0]), .Y(y[0]));
  BUF u_b1 (.A(rdata[1]), .Y(y[1]));
endmodule
"

private def bbCollidePiSrc : String := "
module top_bb_pi_collide (input clk, input [1:0] addr, output y);
  wire r0;
  BB_SRAM u_mem (.CLK(clk), .ADDR(addr), .RDATA({r0, addr[0]}));
  assign y = r0;
endmodule
"

private def bbCollideTwoBbSrc : String := "
module top_bb_two_collide (input clk, input [1:0] addr, output [1:0] y);
  wire [1:0] rdata;
  wire r_dup;
  BB_SRAM u_m0 (.CLK(clk), .ADDR(addr), .RDATA(rdata));
  BB_SRAM u_m1 (.CLK(clk), .ADDR(addr), .RDATA({r_dup, rdata[0]}));
  assign y = {r_dup, rdata[1]};
endmodule
"

/-- Flat `lowerNetlist` MUST reject `.blackbox` instances with connected output nets
(eliminating the silent-`false` default hazard), while `elaborateModuleWithBlackboxOracle`
lifts the 2-bit blackbox output into explicit oracle PIs (`piIds.size = 3 + 2 = 5`) and rejects
any blackbox output colliding with a module primary input or another blackbox output. -/
private def checkBlackboxSilentFalseBlocked : Bool :=
  let baseOk :=
    match parseModule flatBbConnectedSrc with
    | .error _ => false
    | .ok m =>
      let flatRejected :=
        match lowerNetlist m libWithBb with
        | .error _ => true
        | .ok _ => false
      let oracleOk :=
        match elaborateModuleWithBlackboxOracle m libWithBb with
        | .ok (nl, _) => nl.piIds.size == 5 && nl.poSigs.size == 2 && nl.blackboxes.length == 1
        | .error _ => false
      flatRejected && oracleOk
  let collidePiRejected :=
    match parseModule bbCollidePiSrc with
    | .error _ => false
    | .ok m =>
      (elaborateModuleWithBlackboxOracle m libWithBb).isOk == false &&
        (lowerNetlistDomains m libWithBb true).isOk == false
  let collideTwoRejected :=
    match parseModule bbCollideTwoBbSrc with
    | .error _ => false
    | .ok m =>
      (elaborateModuleWithBlackboxOracle m libWithBb).isOk == false &&
        (lowerNetlistDomains m libWithBb true).isOk == false
  baseOk && collidePiRejected && collideTwoRejected

#guard checkBlackboxSilentFalseBlocked

private def twoClockDomainSrc : String := "
module dual_clk_demo (
  input clkA, input clkB, input rst_n, input dA, input dB,
  output qA, output qB
);
  DFF_ARST_N u_ffA (.CLK(clkA), .RST_N(rst_n), .D(dA), .Q(qA), .QN());
  DFF u_ffB (.CLK(clkB), .D(dB), .Q(qB), .QN());
endmodule
"

private def mixedEdgeSingleRootSrc : String := "
module mixed_edge (input clk, input d0, input d1, output q0, output q1);
  DFF u_pos (.CLK(clk), .D(d0), .Q(q0), .QN());
  DFF_NEG u_neg (.CLK(clk), .D(d1), .Q(q1), .QN());
endmodule
"

/-- Verify:
1. `lowerNetlist`, `lowerNetlistToAiger19`, and `lowerNetlistSingleDomain` reject BOTH
   `dual_clk_demo` (2 distinct root clocks) AND `mixed_edge` (posedge vs negedge on same clock).
2. `lowerNetlistDomains` succeeds on `mixed_edge` with `domains.size == 2` (`(clk, posedge)` and
   `(clk, negedge)`), ticking posedge and negedge flops independently!
3. `lowerNetlistDomains` succeeds on `dual_clk_demo` with `domains.size == 2`, ticking `clkA`
   and `clkB` independently and firing async `rst_n` even when both ticks are `false`! -/
private def checkMultiClockDomainLowering : Bool :=
  let rejectDual :=
    match parseModule twoClockDomainSrc with
    | .ok m =>
      (lowerNetlist m genericCellLib).isOk == false &&
      (lowerNetlistToAiger19 m genericCellLib).isOk == false &&
      (lowerNetlistSingleDomain m genericCellLib).isOk == false
    | .error _ => false
  let rejectAndSplitMixedEdge :=
    match parseModule mixedEdgeSingleRootSrc with
    | .ok m =>
      let flatRej :=
        (lowerNetlist m genericCellLib).isOk == false &&
        (lowerNetlistToAiger19 m genericCellLib).isOk == false &&
        (lowerNetlistSingleDomain m genericCellLib).isOk == false
      let domOk :=
        match lowerNetlistDomains m genericCellLib with
        | .error _ => false
        | .ok ldc =>
          let c := ldc.toSeqCircuit
          -- domains: [clk/pos, clk/neg]; PIs: clk, d0, d1 => nIn = 2 + 3 = 5
          let st0 : Bits c.nReg := bitsOfList [false, false]
          let inPosOnly : Bits c.nIn := bitsOfList [true, false, false, true, true]
          let inNegOnly : Bits c.nIn := bitsOfList [false, true, false, true, true]
          ldc.domains.size == 2 && c.nIn == 5 &&
            bitsToList (c.nextState inPosOnly st0) == [true, false] &&
            bitsToList (c.nextState inNegOnly st0) == [false, true]
      flatRej && domOk
    | .error _ => false
  let domainsOk :=
    match parseModule twoClockDomainSrc >>= (lowerNetlistDomains · genericCellLib) with
    | .error _ => false
    | .ok ldc =>
      let c := ldc.toSeqCircuit
      -- domains: [clkA/pos, clkB/pos]; PIs: clkA, clkB, rst_n, dA, dB => nIn = 2 + 5 = 7
      let szOk := ldc.domains.size == 2 && c.nIn == 7 && c.nReg == 2 && c.nOut == 2
      let st0 : Bits c.nReg := bitsOfList [false, false]
      -- Tick only clkA (tick0=true, tick1=false), rst_n=true, dA=true, dB=true => [true, false]
      let inTickA : Bits c.nIn := bitsOfList [true, false, false, false, true, true, true]
      let nxtA := bitsToList (c.nextState inTickA st0)
      -- Tick only clkB (tick0=false, tick1=true), rst_n=true, dA=true, dB=true => [false, true]
      let inTickB : Bits c.nIn := bitsOfList [false, true, false, false, true, true, true]
      let nxtB := bitsToList (c.nextState inTickB st0)
      -- Neither clock ticks (tick0=false, tick1=false), async rst_n=false from [true, true]
      -- => u_ffA clears to false, u_ffB holds true!
      let st11 : Bits c.nReg := bitsOfList [true, true]
      let inQuietRst : Bits c.nIn := bitsOfList [false, false, false, false, false, true, false]
      let nxtQuiet := bitsToList (c.nextState inQuietRst st11)
      szOk && nxtA == [true, false] && nxtB == [false, true] && nxtQuiet == [false, true]
  rejectDual && rejectAndSplitMixedEdge && domainsOk

#guard checkMultiClockDomainLowering

/-! ## 3. 3-Level Nested `(A ‖ B) ‖ C` with Bidirectional `valid`/`ready` False Cycles + `hide` -/

private def lay1 : PortLayout 1 := PortLayout.single 1 (by decide)
private def lay2_11 : PortLayout 2 :=
  PortLayout.ofWidths [1, 1] (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> decide)
private def lay3_111 : PortLayout 3 :=
  PortLayout.ofWidths [1, 1, 1]
    (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> decide)

private theorem lay1_sz : lay1.fields.size = 1 := rfl
private theorem lay2_sz : lay2_11.fields.size = 2 := rfl
private theorem lay3_sz : lay3_111.fields.size = 3 := rfl

private theorem agree_bit_of_lay2 {inp₁ inp₂ : Bits 2} {k : Nat} (hk : k < 2)
    (h : AgreeOnField (lay2_11.fields[(⟨k, by rw [lay2_sz]; exact hk⟩ : Fin lay2_11.fields.size)])
      inp₁ inp₂) :
    inp₁ ⟨k, hk⟩ = inp₂ ⟨k, hk⟩ := by
  apply h
  rcases k with _ | _ | _
  · simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains]
  · simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains]
  · omega

private theorem agree_bit_of_lay3 {inp₁ inp₂ : Bits 3} {k : Nat} (hk : k < 3)
    (h : AgreeOnField (lay3_111.fields[(⟨k, by rw [lay3_sz]; exact hk⟩ : Fin lay3_111.fields.size)])
      inp₁ inp₂) :
    inp₁ ⟨k, hk⟩ = inp₂ ⟨k, hk⟩ := by
  apply h
  rcases k with _ | _ | _ | _
  · simp [lay3_111, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains]
  · simp [lay3_111, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains]
  · simp [lay3_111, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains]
  · omega

/-- Stage A (`Producer`): inputs `[ext_en (f0), b_ready (f1)]`,
outputs `[a_valid (g0), a_data (g1)]`.
- `a_valid` depends on `ext_en` (`f0`), NOT on `b_ready` (`f1`)!
- `a_data` depends only on state (0 comb deps). -/
private def circA (alt : Bool) : SeqCircuit where
  nIn := 2
  nOut := 2
  nReg := 1
  initOk := fun s => s 0 = false
  nextState := fun inp st _ =>
    if inp 0 && inp 1 then !(st 0) else st 0
  outFn := fun inp st j =>
    if j.val == 0 then inp 0
    else if alt then !(!(st 0)) else st 0

private def depA : Fin lay2_11.fields.size → Fin lay2_11.fields.size → Bool :=
  fun g f => g.val == 0 && f.val == 0

private theorem circA_respects (alt : Bool) :
    RespectsFieldOutDeps (circA alt) (iface := ⟨2, 2⟩) rfl rfl lay2_11 lay2_11 depA := by
  intro g inp₁ inp₂ st hAg j hj
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h0 := agree_bit_of_lay2 (k := 0) (by decide) (hAg ⟨0, by decide⟩ rfl)
    dsimp only [circA, Bits.cast, Fin.cast]
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    exact h0
  · have hj1 : j.val = 1 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    dsimp only [circA, Bits.cast, Fin.cast]
    simp only [hj1]
    rfl
  · rw [lay2_sz] at hg; omega

private def modA (alt : Bool) : RModule :=
  RModule.ofSeqCircuit (circA alt) lay2_11 lay2_11 depA (circA_respects alt)

/-- Stage B (`HandshakeStage`): inputs `[a_valid (f0), a_data (f1), c_ready (f2)]`,
outputs `[b_ready (g0), b_valid (g1), b_data (g2)]`.
- `b_ready` depends ONLY on `c_ready` (`f2`) — backward handshake path `C → B → A`!
- `b_valid` depends ONLY on `a_valid` (`f0`) — forward handshake path `A → B → C`!
- `b_data` depends ONLY on `a_data` (`f1`)!
Notice the bidirectional module-level cycle `A ↔ B` AND `(A ‖ B) ↔ C` is field-acyclic! -/
private def circB : SeqCircuit where
  nIn := 3
  nOut := 3
  nReg := 1
  initOk := fun s => s 0 = false
  nextState := fun inp st _ => if inp 0 && inp 2 then inp 1 else st 0
  outFn := fun inp _ j =>
    if j.val == 0 then inp 2
    else if j.val == 1 then inp 0
    else inp 1

private def depB : Fin lay3_111.fields.size → Fin lay3_111.fields.size → Bool :=
  fun g f => (g.val == 0 && f.val == 2) || (g.val == 1 && f.val == 0) || (g.val == 2 && f.val == 1)

private theorem circB_respects :
    RespectsFieldOutDeps circB (iface := ⟨3, 3⟩) rfl rfl lay3_111 lay3_111 depB := by
  intro g inp₁ inp₂ st hAg j hj
  rcases g with ⟨_ | _ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by
      simp [lay3_111, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h2 := agree_bit_of_lay3 (k := 2) (by decide) (hAg ⟨2, by decide⟩ rfl)
    dsimp only [circB, Bits.cast, Fin.cast]
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    exact h2
  · have hj1 : j.val = 1 := by
      simp [lay3_111, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h0 := agree_bit_of_lay3 (k := 0) (by decide) (hAg ⟨0, by decide⟩ rfl)
    dsimp only [circB, Bits.cast, Fin.cast]
    simp only [hj1]
    exact h0
  · have hj2 : j.val = 2 := by
      simp [lay3_111, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h1 := agree_bit_of_lay3 (k := 1) (by decide) (hAg ⟨1, by decide⟩ rfl)
    dsimp only [circB, Bits.cast, Fin.cast]
    simp only [hj2]
    exact h1
  · rw [lay3_sz] at hg; omega

private def modB : RModule :=
  RModule.ofSeqCircuit circB lay3_111 lay3_111 depB circB_respects

/-- Stage C (`Consumer`): inputs `[b_valid (f0), b_data (f1), ext_drain (f2)]`,
outputs `[c_ready (g0), c_out (g1)]`.
- `c_ready` depends ONLY on `ext_drain` (`f2`) — breaks the bidirectional handshake false cycle!
- `c_out` depends on `b_valid` (`f0`) and `b_data` (`f1`). -/
private def circC : SeqCircuit where
  nIn := 3
  nOut := 2
  nReg := 1
  initOk := fun s => s 0 = false
  nextState := fun inp st _ => if inp 0 && inp 2 then inp 1 else st 0
  outFn := fun inp st j =>
    if j.val == 0 then inp 2
    else (inp 0 && inp 1) ^^ st 0

private def depC : Fin lay2_11.fields.size → Fin lay3_111.fields.size → Bool :=
  fun g f => (g.val == 0 && f.val == 2) || (g.val == 1 && (f.val == 0 || f.val == 1))

private theorem circC_respects :
    RespectsFieldOutDeps circC (iface := ⟨3, 2⟩) rfl rfl lay3_111 lay2_11 depC := by
  intro g inp₁ inp₂ st hAg j hj
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h2 := agree_bit_of_lay3 (k := 2) (by decide) (hAg ⟨2, by decide⟩ rfl)
    dsimp only [circC, Bits.cast, Fin.cast]
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    exact h2
  · have hj1 : j.val = 1 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h0 := agree_bit_of_lay3 (k := 0) (by decide) (hAg ⟨0, by decide⟩ rfl)
    have h1 := agree_bit_of_lay3 (k := 1) (by decide) (hAg ⟨1, by decide⟩ rfl)
    dsimp only [circC, Bits.cast, Fin.cast]
    have h10 : (1 == 0) = false := rfl
    simp only [hj1, h10, Bool.false_eq_true, ↓reduceIte]
    have hAnd : (inp₁ ⟨0, by decide⟩ && inp₁ ⟨1, by decide⟩) =
        (inp₂ ⟨0, by decide⟩ && inp₂ ⟨1, by decide⟩) := by rw [h0, h1]
    exact congrArg (· ^^ st ⟨0, by decide⟩) hAnd
  · rw [lay2_sz] at hg; omega

private def modC : RModule :=
  RModule.ofSeqCircuit circC lay3_111 lay2_11 depC circC_respects

/-- Wiring `A ‖ B`: external inputs `[ext_en (e0), c_ready (e1)]`,
external outputs `[b_valid (e0), b_data (e1), b_ready (e2)]`. -/
private def wmAB (alt : Bool) : RModule.ParWireMap (modA alt) modB where
  extNIn := 2
  extNOut := 3
  extInLayout := lay2_11
  extOutLayout := lay3_111
  inP := fun f => if f.val == 0 then .ext ⟨0, by decide⟩ else .peer ⟨0, by decide⟩
  inQ := fun f =>
    if f.val == 0 then .peer ⟨0, by change 0 < lay2_11.fields.size; decide⟩
    else if f.val == 1 then .peer ⟨1, by change 1 < lay2_11.fields.size; decide⟩
    else .ext ⟨1, by decide⟩
  extOut := fun e =>
    if e.val == 0 then .right ⟨1, by decide⟩
    else if e.val == 1 then .right ⟨2, by decide⟩
    else .right ⟨0, by decide⟩
  inP_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  inQ_width := by
    intro f; rcases f with ⟨_ | _ | _ | _, hf⟩
    · rfl
    · rfl
    · rfl
    · change _ < lay3_111.fields.size at hf; rw [lay3_sz] at hf; omega
  extOut_width := by
    intro e; rcases e with ⟨_ | _ | _ | _, he⟩
    · rfl
    · rfl
    · rfl
    · rw [lay3_sz] at he; omega

private def ranksAB : Array Nat := #[0, 0, 0, 1, 1]

private theorem acycAB (alt : Bool) :
    checkFieldAcyclic (RModule.parInternalEdges (modA alt) modB (wmAB alt)) ranksAB = true := by
  cases alt <;> decide

private def modAB (alt : Bool) : RModule :=
  RModule.par (modA alt) modB (wmAB alt) ranksAB (acycAB alt)

/-- 3-level nested wiring `(A ‖ B) ‖ C` with bidirectional `valid`/`ready` false cycle:
- External inputs: `[ext_en (e0), ext_drain (e1)]`
- `(A ‖ B).in`: `e0 ← ext_en`, `e1 (c_ready) ← peer C.out[0]`
- `C.in`: `f0 (b_valid) ← peer AB.out[0]`, `f1 (b_data) ← peer AB.out[1]`, `f2 ← ext_drain`
- External outputs before hiding: `[c_out (e0), c_ready (e1)]`. -/
private def wmABC (alt : Bool) : RModule.ParWireMap (modAB alt) modC where
  extNIn := 2
  extNOut := 2
  extInLayout := lay2_11
  extOutLayout := lay2_11
  inP := fun f => if f.val == 0 then .ext ⟨0, by decide⟩ else .peer ⟨0, by decide⟩
  inQ := fun f =>
    if f.val == 0 then .peer ⟨0, by change 0 < lay3_111.fields.size; decide⟩
    else if f.val == 1 then .peer ⟨1, by change 1 < lay3_111.fields.size; decide⟩
    else .ext ⟨1, by decide⟩
  extOut := fun e =>
    if e.val == 0 then .right ⟨1, by decide⟩ else .right ⟨0, by decide⟩
  inP_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  inQ_width := by
    intro f; rcases f with ⟨_ | _ | _ | _, hf⟩
    · rfl
    · rfl
    · rfl
    · change _ < lay3_111.fields.size at hf; rw [lay3_sz] at hf; omega
  extOut_width := by
    intro e; rcases e with ⟨_ | _ | _, he⟩
    · rfl
    · rfl
    · rw [lay2_sz] at he; omega

private def ranksABC : Array Nat := #[0, 0, 1, 0, 1]

private theorem acycABC (alt : Bool) :
    checkFieldAcyclic (RModule.parInternalEdges (modAB alt) modC (wmABC alt)) ranksABC = true := by
  cases alt <;> decide

private def modABC (alt : Bool) : RModule :=
  RModule.par (modAB alt) modC (wmABC alt) ranksABC (acycABC alt)

/-- Hide `c_ready`, exposing only `c_out` (`keep := #[0]`). -/
private def modABC_hidden (alt : Bool) : RModule :=
  RModule.hide (modABC alt) #[⟨0, by change 0 < lay2_11.fields.size; decide⟩]

/-- Compositional 3-level nested refinement `((A_impl ‖ B) ‖ C).hide ⊑ ((A_spec ‖ B) ‖ C).hide`
via `par_refines_congr` twice + `hide_refines_congr` (zero flattening, `<= std3`)! -/
theorem nested3_handshake_hide_refines :
    RModule.Refines (modABC_hidden true) (modABC_hidden false) rfl rfl := by
  have hA : RModule.Refines (modA true) (modA false) rfl rfl := by
    intro trIn trOut ⟨trSt, hInit, hStep⟩
    refine ⟨trSt, hInit, fun t => ?_⟩
    rcases hStep t with ⟨hN, hO⟩
    refine ⟨hN, ?_⟩
    change trOut t = (circA false).outFn (trIn t) (trSt t)
    rw [hO]
    funext j
    rcases j with ⟨_ | _ | _, hj⟩ <;> first | simp [circA] | (exfalso; omega)
  have hAB : RModule.Refines (modAB true) (modAB false) rfl rfl :=
    RModule.par_refines_congr (wmAB true) (wmAB false) (acycAB true) (acycAB false)
      rfl rfl rfl rfl rfl rfl
      (fun extIn out2 => by
        funext ⟨k, hk⟩; rcases k with _ | _ | _
        · exact (RModule.wireInP_eq_at (wmAB true) extIn out2 _
              ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).trans
            (RModule.wireInP_eq_at (wmAB false) (Bits.cast rfl extIn) (Bits.cast rfl out2) _
              ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).symm
        · exact (RModule.wireInP_eq_at (wmAB true) extIn out2 _
              ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).trans
            (RModule.wireInP_eq_at (wmAB false) (Bits.cast rfl extIn) (Bits.cast rfl out2) _
              ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).symm
        · change _ < 2 at hk; omega)
      (fun extIn out1 => by
        funext ⟨k, hk⟩; rcases k with _ | _ | _ | _
        · exact (RModule.wireInQ_eq_at (wmAB true) extIn out1 _
              ⟨0, by change 0 < lay3_111.fields.size; decide⟩ rfl).trans
            (RModule.wireInQ_eq_at (wmAB false) (Bits.cast rfl extIn) (Bits.cast rfl out1) _
              ⟨0, by change 0 < lay3_111.fields.size; decide⟩ rfl).symm
        · exact (RModule.wireInQ_eq_at (wmAB true) extIn out1 _
              ⟨1, by change 1 < lay3_111.fields.size; decide⟩ rfl).trans
            (RModule.wireInQ_eq_at (wmAB false) (Bits.cast rfl extIn) (Bits.cast rfl out1) _
              ⟨1, by change 1 < lay3_111.fields.size; decide⟩ rfl).symm
        · exact (RModule.wireInQ_eq_at (wmAB true) extIn out1 _
              ⟨2, by change 2 < lay3_111.fields.size; decide⟩ rfl).trans
            (RModule.wireInQ_eq_at (wmAB false) (Bits.cast rfl extIn) (Bits.cast rfl out1) _
              ⟨2, by change 2 < lay3_111.fields.size; decide⟩ rfl).symm
        · change _ < 3 at hk; omega)
      (fun out1 out2 => by
        funext ⟨k, hk⟩; rcases k with _ | _ | _ | _
        · exact (RModule.wireExtOut_eq_at (wmAB true) out1 out2 _ ⟨0, by decide⟩ rfl).trans
            (RModule.wireExtOut_eq_at (wmAB false) (Bits.cast rfl out1) (Bits.cast rfl out2) _
              ⟨0, by decide⟩ rfl).symm
        · exact (RModule.wireExtOut_eq_at (wmAB true) out1 out2 _ ⟨1, by decide⟩ rfl).trans
            (RModule.wireExtOut_eq_at (wmAB false) (Bits.cast rfl out1) (Bits.cast rfl out2) _
              ⟨1, by decide⟩ rfl).symm
        · exact (RModule.wireExtOut_eq_at (wmAB true) out1 out2 _ ⟨2, by decide⟩ rfl).trans
            (RModule.wireExtOut_eq_at (wmAB false) (Bits.cast rfl out1) (Bits.cast rfl out2) _
              ⟨2, by decide⟩ rfl).symm
        · change _ < 3 at hk; omega)
      hA (RModule.Refines.refl modB)
  have hABC : RModule.Refines (modABC true) (modABC false) rfl rfl :=
    RModule.par_refines_congr (wmABC true) (wmABC false) (acycABC true) (acycABC false)
      rfl rfl rfl rfl rfl rfl
      (fun extIn out2 => by
        funext ⟨k, hk⟩; rcases k with _ | _ | _
        · exact (RModule.wireInP_eq_at (wmABC true) extIn out2 _
              ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).trans
            (RModule.wireInP_eq_at (wmABC false) (Bits.cast rfl extIn) (Bits.cast rfl out2) _
              ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).symm
        · exact (RModule.wireInP_eq_at (wmABC true) extIn out2 _
              ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).trans
            (RModule.wireInP_eq_at (wmABC false) (Bits.cast rfl extIn) (Bits.cast rfl out2) _
              ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).symm
        · change _ < 2 at hk; omega)
      (fun extIn out1 => by
        funext ⟨k, hk⟩; rcases k with _ | _ | _ | _
        · exact (RModule.wireInQ_eq_at (wmABC true) extIn out1 _
              ⟨0, by change 0 < lay3_111.fields.size; decide⟩ rfl).trans
            (RModule.wireInQ_eq_at (wmABC false) (Bits.cast rfl extIn) (Bits.cast rfl out1) _
              ⟨0, by change 0 < lay3_111.fields.size; decide⟩ rfl).symm
        · exact (RModule.wireInQ_eq_at (wmABC true) extIn out1 _
              ⟨1, by change 1 < lay3_111.fields.size; decide⟩ rfl).trans
            (RModule.wireInQ_eq_at (wmABC false) (Bits.cast rfl extIn) (Bits.cast rfl out1) _
              ⟨1, by change 1 < lay3_111.fields.size; decide⟩ rfl).symm
        · exact (RModule.wireInQ_eq_at (wmABC true) extIn out1 _
              ⟨2, by change 2 < lay3_111.fields.size; decide⟩ rfl).trans
            (RModule.wireInQ_eq_at (wmABC false) (Bits.cast rfl extIn) (Bits.cast rfl out1) _
              ⟨2, by change 2 < lay3_111.fields.size; decide⟩ rfl).symm
        · change _ < 3 at hk; omega)
      (fun out1 out2 => by
        funext ⟨k, hk⟩; rcases k with _ | _ | _
        · exact (RModule.wireExtOut_eq_at (wmABC true) out1 out2 _ ⟨0, by decide⟩ rfl).trans
            (RModule.wireExtOut_eq_at (wmABC false) (Bits.cast rfl out1) (Bits.cast rfl out2) _
              ⟨0, by decide⟩ rfl).symm
        · exact (RModule.wireExtOut_eq_at (wmABC true) out1 out2 _ ⟨1, by decide⟩ rfl).trans
            (RModule.wireExtOut_eq_at (wmABC false) (Bits.cast rfl out1) (Bits.cast rfl out2) _
              ⟨1, by decide⟩ rfl).symm
        · change _ < 2 at hk; omega)
      hAB (RModule.Refines.refl modC)
  exact RModule.hide_refines_congr (P := modABC true) (Q := modABC false)
    #[⟨0, by change 0 < lay2_11.fields.size; decide⟩]
    #[⟨0, by change 0 < lay2_11.fields.size; decide⟩]
    rfl (fun _ => rfl) hABC

/-! ## 4. Circular Assume-Guarantee (`par_assume_guarantee` & Alur–Henzinger `par_circular_ag`) -/

/-- Producer `P₁`: outputs `[valid (bit 0), addr_lsb (bit 1)]` with dynamic protocol guarantee
`valid = true → addr_lsb = false` (even-aligned addresses!). -/
private def circProd : SeqCircuit where
  nIn := 2 -- [ext_req, peer_rdy]
  nOut := 2 -- [valid, addr_lsb]
  nReg := 1
  initOk := fun s => s 0 = false
  nextState := fun inp st _ => if inp 0 && inp 1 then !(st 0) else st 0
  outFn := fun inp st j =>
    if j.val == 0 then inp 0
    else if inp 0 then false else st 0

private def depProd : Fin lay2_11.fields.size → Fin lay2_11.fields.size → Bool :=
  fun _ f => f.val == 0

private theorem circProd_respects :
    RespectsFieldOutDeps circProd (iface := ⟨2, 2⟩) rfl rfl lay2_11 lay2_11 depProd := by
  intro g inp₁ inp₂ st hAg j hj
  have h0 := agree_bit_of_lay2 (k := 0) (by decide) (hAg ⟨0, by decide⟩ rfl)
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    dsimp only [circProd, Bits.cast, Fin.cast]
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    exact h0
  · have hj1 : j.val = 1 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    dsimp only [circProd, Bits.cast, Fin.cast]
    simp only [hj1]
    change (if inp₁ ⟨0, by decide⟩ = true then false else st ⟨0, by decide⟩) =
      if inp₂ ⟨0, by decide⟩ = true then false else st ⟨0, by decide⟩
    rw [h0]
  · rw [lay2_sz] at hg; omega

private def agProd : RModule :=
  RModule.ofSeqCircuit circProd lay2_11 lay2_11 depProd circProd_respects
    (guarantee := fun _ _ out => out ⟨0, by decide⟩ = true → out ⟨1, by decide⟩ = false)

/-- Consumer implementation `P₂` vs spec `Q₂`:
- `Q₂` outputs `y = valid && !addr_lsb` and `rdy = ext_rdy`.
- `P₂` optimizes `y = valid` — ONLY equivalent to `Q₂` under the dynamic sibling assumption
  `valid = true → addr_lsb = false` guaranteed by `agProd`! -/
private def circConsImpl : SeqCircuit where
  nIn := 3 -- [valid, addr_lsb, ext_rdy]
  nOut := 2 -- [rdy, y]
  nReg := 1
  initOk := fun s => s 0 = false
  assume := fun inp _ => inp 0 = true → inp 1 = false
  nextState := fun inp st _ => if inp 0 then true else st 0
  outFn := fun inp _ j => if j.val == 0 then inp 2 else inp 0

private def circConsSpec : SeqCircuit where
  nIn := 3
  nOut := 2
  nReg := 1
  initOk := fun s => s 0 = false
  nextState := fun inp st _ => if inp 0 then true else st 0
  outFn := fun inp _ j => if j.val == 0 then inp 2 else inp 0 && !(inp 1)

private def depCons : Fin lay2_11.fields.size → Fin lay3_111.fields.size → Bool :=
  fun g f => (g.val == 0 && f.val == 2) || (g.val == 1 && (f.val == 0 || f.val == 1))

private theorem circConsImpl_respects :
    RespectsFieldOutDeps circConsImpl (iface := ⟨3, 2⟩) rfl rfl lay3_111 lay2_11 depCons := by
  intro g inp₁ inp₂ st hAg j hj
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h2 := agree_bit_of_lay3 (k := 2) (by decide) (hAg ⟨2, by decide⟩ rfl)
    dsimp only [circConsImpl, Bits.cast, Fin.cast]
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    exact h2
  · have hj1 : j.val = 1 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h0 := agree_bit_of_lay3 (k := 0) (by decide) (hAg ⟨0, by decide⟩ rfl)
    dsimp only [circConsImpl, Bits.cast, Fin.cast]
    simp only [hj1]
    exact h0
  · rw [lay2_sz] at hg; omega

private theorem circConsSpec_respects :
    RespectsFieldOutDeps circConsSpec (iface := ⟨3, 2⟩) rfl rfl lay3_111 lay2_11 depCons := by
  intro g inp₁ inp₂ st hAg j hj
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h2 := agree_bit_of_lay3 (k := 2) (by decide) (hAg ⟨2, by decide⟩ rfl)
    dsimp only [circConsSpec, Bits.cast, Fin.cast]
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    exact h2
  · have hj1 : j.val = 1 := by
      simp [lay2_11, PortLayout.ofWidths, PortLayout.mkSpans, FieldSpan.contains] at hj; omega
    have h0 := agree_bit_of_lay3 (k := 0) (by decide) (hAg ⟨0, by decide⟩ rfl)
    have h1 := agree_bit_of_lay3 (k := 1) (by decide) (hAg ⟨1, by decide⟩ rfl)
    dsimp only [circConsSpec, Bits.cast, Fin.cast]
    simp only [hj1]
    change (inp₁ ⟨0, by decide⟩ && !(inp₁ ⟨1, by decide⟩)) =
      (inp₂ ⟨0, by decide⟩ && !(inp₂ ⟨1, by decide⟩))
    rw [h0, h1]
  · rw [lay2_sz] at hg; omega

private def agConsImpl : RModule :=
  RModule.ofSeqCircuit circConsImpl lay3_111 lay2_11 depCons circConsImpl_respects

private def agConsSpec : RModule :=
  RModule.ofSeqCircuit circConsSpec lay3_111 lay2_11 depCons circConsSpec_respects

private def wmAgImpl : RModule.ParWireMap agProd agConsImpl where
  extNIn := 2
  extNOut := 2
  extInLayout := lay2_11
  extOutLayout := lay2_11
  inP := fun f => if f.val == 0 then .ext ⟨0, by decide⟩ else .peer ⟨0, by decide⟩
  inQ := fun f =>
    if f.val == 0 then .peer ⟨0, by decide⟩
    else if f.val == 1 then .peer ⟨1, by decide⟩
    else .ext ⟨1, by decide⟩
  extOut := fun e => if e.val == 0 then .right ⟨0, by decide⟩ else .right ⟨1, by decide⟩
  inP_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  inQ_width := by
    intro f; rcases f with ⟨_ | _ | _ | _, hf⟩
    · rfl
    · rfl
    · rfl
    · change _ < lay3_111.fields.size at hf; rw [lay3_sz] at hf; omega
  extOut_width := by
    intro e; rcases e with ⟨_ | _ | _, he⟩
    · rfl
    · rfl
    · rw [lay2_sz] at he; omega

private def wmAgSpec : RModule.ParWireMap agProd agConsSpec where
  extNIn := 2
  extNOut := 2
  extInLayout := lay2_11
  extOutLayout := lay2_11
  inP := fun f => if f.val == 0 then .ext ⟨0, by decide⟩ else .peer ⟨0, by decide⟩
  inQ := fun f =>
    if f.val == 0 then .peer ⟨0, by decide⟩
    else if f.val == 1 then .peer ⟨1, by decide⟩
    else .ext ⟨1, by decide⟩
  extOut := fun e => if e.val == 0 then .right ⟨0, by decide⟩ else .right ⟨1, by decide⟩
  inP_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  inQ_width := by
    intro f; rcases f with ⟨_ | _ | _ | _, hf⟩
    · rfl
    · rfl
    · rfl
    · change _ < lay3_111.fields.size at hf; rw [lay3_sz] at hf; omega
  extOut_width := by
    intro e; rcases e with ⟨_ | _ | _, he⟩
    · rfl
    · rfl
    · rw [lay2_sz] at he; omega

private def ranksAg : Array Nat := #[0, 0, 0, 1]

private theorem acycAgImpl :
    checkFieldAcyclic (RModule.parInternalEdges agProd agConsImpl wmAgImpl) ranksAg = true := by
  decide

private theorem acycAgSpec :
    checkFieldAcyclic (RModule.parInternalEdges agProd agConsSpec wmAgSpec) ranksAg = true := by
  decide

/-- **Test 4a — Dynamic sibling protocol invariant discharge via `par_assume_guarantee`:**
`agConsImpl` is NOT equivalent to `agConsSpec` standalone (fails when `valid=1, addr_lsb=1`),
but composed with `agProd` its dynamic assumption `valid → !addr_lsb` is discharged at every
cycle and sub-round rank! -/
private theorem wireInQ_wmAgImpl_0 (extIn : Bits wmAgImpl.extNIn) (out1 : Bits agProd.nOut) :
    RModule.wireInQ wmAgImpl extIn out1 ⟨0, by change 0 < 3; omega⟩ =
      out1 ⟨0, by change 0 < 2; omega⟩ := by
  rw [RModule.wireInQ_eq_at wmAgImpl extIn out1 _ ⟨0, by change 0 < lay3_111.fields.size; decide⟩
    (by decide)]
  rfl

private theorem wireInQ_wmAgImpl_1 (extIn : Bits wmAgImpl.extNIn) (out1 : Bits agProd.nOut) :
    RModule.wireInQ wmAgImpl extIn out1 ⟨1, by change 1 < 3; omega⟩ =
      out1 ⟨1, by change 1 < 2; omega⟩ := by
  rw [RModule.wireInQ_eq_at wmAgImpl extIn out1 _ ⟨1, by change 1 < lay3_111.fields.size; decide⟩
    (by decide)]
  rfl

private theorem wireInP_wmAg_eq (extIn : Bits wmAgImpl.extNIn) (out2 : Bits agConsImpl.nOut) :
    Bits.cast rfl (RModule.wireInP wmAgImpl extIn out2) =
      RModule.wireInP wmAgSpec (Bits.cast rfl extIn) (Bits.cast rfl out2) := by
  funext ⟨k, hk⟩; rcases k with _ | _ | _
  · exact (RModule.wireInP_eq_at wmAgImpl extIn out2 _
        ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).trans
      (RModule.wireInP_eq_at wmAgSpec (Bits.cast rfl extIn) (Bits.cast rfl out2) _
        ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).symm
  · exact (RModule.wireInP_eq_at wmAgImpl extIn out2 _
        ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).trans
      (RModule.wireInP_eq_at wmAgSpec (Bits.cast rfl extIn) (Bits.cast rfl out2) _
        ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).symm
  · change _ < 2 at hk; omega

private theorem wireInQ_wmAg_eq (extIn : Bits wmAgImpl.extNIn) (out1 : Bits agProd.nOut) :
    Bits.cast rfl (RModule.wireInQ wmAgImpl extIn out1) =
      RModule.wireInQ wmAgSpec (Bits.cast rfl extIn) (Bits.cast rfl out1) := by
  funext ⟨k, hk⟩; rcases k with _ | _ | _ | _
  · exact (RModule.wireInQ_eq_at wmAgImpl extIn out1 _
        ⟨0, by change 0 < lay3_111.fields.size; decide⟩ rfl).trans
      (RModule.wireInQ_eq_at wmAgSpec (Bits.cast rfl extIn) (Bits.cast rfl out1) _
        ⟨0, by change 0 < lay3_111.fields.size; decide⟩ rfl).symm
  · exact (RModule.wireInQ_eq_at wmAgImpl extIn out1 _
        ⟨1, by change 1 < lay3_111.fields.size; decide⟩ rfl).trans
      (RModule.wireInQ_eq_at wmAgSpec (Bits.cast rfl extIn) (Bits.cast rfl out1) _
        ⟨1, by change 1 < lay3_111.fields.size; decide⟩ rfl).symm
  · exact (RModule.wireInQ_eq_at wmAgImpl extIn out1 _
        ⟨2, by change 2 < lay3_111.fields.size; decide⟩ rfl).trans
      (RModule.wireInQ_eq_at wmAgSpec (Bits.cast rfl extIn) (Bits.cast rfl out1) _
        ⟨2, by change 2 < lay3_111.fields.size; decide⟩ rfl).symm
  · change _ < 3 at hk; omega

private theorem wireExtOut_wmAg_eq (out1 : Bits agProd.nOut) (out2 : Bits agConsImpl.nOut) :
    Bits.cast rfl (RModule.wireExtOut wmAgImpl out1 out2) =
      RModule.wireExtOut wmAgSpec (Bits.cast rfl out1) (Bits.cast rfl out2) := by
  funext ⟨k, hk⟩; rcases k with _ | _ | _
  · exact (RModule.wireExtOut_eq_at wmAgImpl out1 out2 _ ⟨0, by decide⟩ rfl).trans
      (RModule.wireExtOut_eq_at wmAgSpec (Bits.cast rfl out1) (Bits.cast rfl out2) _
        ⟨0, by decide⟩ rfl).symm
  · exact (RModule.wireExtOut_eq_at wmAgImpl out1 out2 _ ⟨1, by decide⟩ rfl).trans
      (RModule.wireExtOut_eq_at wmAgSpec (Bits.cast rfl out1) (Bits.cast rfl out2) _
        ⟨1, by decide⟩ rfl).symm
  · change _ < 2 at hk; omega

theorem ag_dynamic_sibling_discharge :
    RModule.AssumedRefines
      (RModule.par agProd agConsImpl wmAgImpl ranksAg acycAgImpl (fun _ _ => True))
      (RModule.par agProd agConsSpec wmAgSpec ranksAg acycAgSpec)
      rfl rfl := by
  refine RModule.par_noncircular_ag wmAgImpl wmAgSpec acycAgImpl acycAgSpec (fun _ _ => True)
    rfl rfl rfl rfl rfl rfl
    wireInP_wmAg_eq wireInQ_wmAg_eq wireExtOut_wmAg_eq
    (fun _ _ _ _ _ => trivial)
    (fun extIn out1 out2 st1 _ _ _ hStep t => by
      have hO : out1 t = circProd.outFn (RModule.wireInP wmAgImpl (extIn t) (out2 t)) (st1 t) :=
        (hStep t).2
      intro hv
      change out1 t ⟨0, by change 0 < 2; omega⟩ = true at hv
      change out1 t ⟨1, by change 1 < 2; omega⟩ = false
      rw [hO] at hv ⊢
      simp only [circProd, beq_self_eq_true, ↓reduceIte] at hv
      have h10 : (1 == 0) = false := rfl
      simp only [circProd, h10, Bool.false_eq_true, ↓reduceIte, hv])
    (fun extIn out1 _ _ _ _ hGuar hv => by
      change RModule.wireInQ wmAgImpl extIn out1 ⟨0, by change 0 < 3; omega⟩ = true at hv
      change RModule.wireInQ wmAgImpl extIn out1 ⟨1, by change 1 < 3; omega⟩ = false
      rw [wireInQ_wmAgImpl_0] at hv
      rw [wireInQ_wmAgImpl_1]
      exact hGuar hv)
    (fun trIn trOut trSt hExec _ => ⟨trSt, hExec⟩)
    (fun trIn trOut trSt ⟨hI, hS⟩ hAss => by
      refine ⟨trSt, hI, fun t => ?_⟩
      rcases hS t with ⟨hN, hO⟩
      refine ⟨hN, ?_⟩
      change trOut t = circConsSpec.outFn (trIn t) (trSt t)
      rw [hO]
      funext j
      rcases j with ⟨_ | _ | _, hj⟩
      · rfl
      · have hA : trIn t ⟨0, by change 0 < 3; omega⟩ = true →
            trIn t ⟨1, by change 1 < 3; omega⟩ = false := hAss t
        have h10 : (1 == 0) = false := rfl
        dsimp only [circConsImpl, circConsSpec]
        simp only [h10, Bool.false_eq_true, ↓reduceIte]
        change trIn t ⟨0, by change 0 < 3; omega⟩ =
          (trIn t ⟨0, by change 0 < 3; omega⟩ && !trIn t ⟨1, by change 1 < 3; omega⟩)
        cases hv : trIn t ⟨0, by change 0 < 3; omega⟩ with
        | false => rfl
        | true => rw [hA hv]; rfl
      · exfalso; change _ < 2 at hj; omega)

/-- **Test 4b — Alur–Henzinger Theorem 2 (`par_circular_ag`, `<= std3`):**
Proves `agProd ‖ agConsImpl ⊑ agProd ‖ agConsSpec` directly from the circular premises
`agProd ‖ agConsSpec ⊑ agProd` and `agProd ‖ agConsImpl ⊑ agConsSpec` +
`deterministic_traceClosed`! -/
theorem ag_alur_henzinger_circular :
    RModule.Refines
      (RModule.par agProd agConsImpl wmAgImpl ranksAg acycAgImpl)
      (RModule.par agProd agConsSpec wmAgSpec ranksAg acycAgSpec)
      rfl rfl := by
  have hClosedProd : agProd.TraceClosed :=
    RModule.deterministic_traceClosed agProd
      (RModule.ofSeqCircuit_deterministic circProd lay2_11 lay2_11 depProd circProd_respects _)
      (fun s1 s2 h1 h2 => by
        funext i; rcases i with ⟨_ | _, hi⟩
        · exact h1.trans h2.symm
        · exfalso; change _ < 1 at hi; omega)
  have hClosedCons : agConsSpec.TraceClosed :=
    RModule.deterministic_traceClosed agConsSpec
      (RModule.ofSeqCircuit_deterministic circConsSpec lay3_111 lay2_11 depCons
        circConsSpec_respects _)
      (fun s1 s2 h1 h2 => by
        funext i; rcases i with ⟨_ | _, hi⟩
        · exact h1.trans h2.symm
        · exfalso; change _ < 1 at hi; omega)
  refine RModule.par_circular_ag wmAgImpl wmAgSpec wmAgImpl wmAgSpec
    ranksAg ranksAg ranksAg acycAgImpl acycAgSpec acycAgImpl acycAgSpec
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl)
    wireInP_wmAg_eq wireInQ_wmAg_eq
    (fun _ _ => funext fun ⟨_, _⟩ => rfl)
    (fun _ _ => funext fun ⟨_, _⟩ => rfl)
    wireInP_wmAg_eq wireInQ_wmAg_eq wireExtOut_wmAg_eq
    ⟨Bits.zero 1, rfl⟩ ⟨Bits.zero 1, rfl⟩ hClosedProd hClosedCons
    (fun extIn out1 out2 st1 _ hI1 _ hAll => ⟨st1, hI1, fun k => (hAll k).1⟩)
    (fun extIn out1 out2 st1 st2 _ hI2 hAll => by
      refine ⟨st2, hI2, fun k => ?_⟩
      have hP1 : out1 k = circProd.outFn (RModule.wireInP wmAgImpl (extIn k) (out2 k)) (st1 k) :=
        (hAll k).1.2
      have hP2 := (hAll k).2
      refine ⟨hP2.1, ?_⟩
      change out2 k = circConsSpec.outFn (RModule.wireInQ wmAgImpl (extIn k) (out1 k)) (st2 k)
      rw [hP2.2]
      funext j
      rcases j with ⟨_ | _ | _, hj⟩
      · rfl
      · have h10 : (1 == 0) = false := rfl
        dsimp only [circConsImpl, circConsSpec]
        simp only [h10, Bool.false_eq_true, ↓reduceIte]
        change RModule.wireInQ wmAgImpl (extIn k) (out1 k) ⟨0, by change 0 < 3; omega⟩ =
          (RModule.wireInQ wmAgImpl (extIn k) (out1 k) ⟨0, by change 0 < 3; omega⟩ &&
            !RModule.wireInQ wmAgImpl (extIn k) (out1 k) ⟨1, by change 1 < 3; omega⟩)
        rw [wireInQ_wmAgImpl_0, wireInQ_wmAgImpl_1, hP1]
        dsimp only [circProd]
        simp only [beq_self_eq_true, ↓reduceIte, h10, Bool.false_eq_true]
        cases RModule.wireInP wmAgImpl (extIn k) (out2 k) (0 : Fin 2) <;> rfl
      · exfalso; change _ < 2 at hj; omega)

/-! ## 5. Blackbox Macro Atom Composition & Quartz-vs-Netlist Compositional `RModule` Equivalence -/

/-- Nondeterministic blackbox macro atom (`RModule.ofOracleBlackbox`, 1-bit in → 1-bit out)
composed with `modA` via `RModule.par`! -/
private def bbAtom : RModule := RModule.ofOracleBlackbox lay1 lay1

private def wmWithBb (alt : Bool) : RModule.ParWireMap (modA alt) bbAtom where
  extNIn := 1
  extNOut := 2
  extInLayout := lay1
  extOutLayout := lay2_11
  inP := fun f => if f.val == 0 then .ext ⟨0, by decide⟩ else .peer ⟨0, by decide⟩
  inQ := fun _ => .peer ⟨0, by change 0 < lay2_11.fields.size; decide⟩
  extOut := fun e =>
    if e.val == 0 then .left ⟨1, by change 1 < lay2_11.fields.size; decide⟩
    else .right ⟨0, by decide⟩
  inP_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  inQ_width := by
    intro f; rcases f with ⟨_ | _, hf⟩
    · rfl
    · change _ < lay1.fields.size at hf; rw [lay1_sz] at hf; omega
  extOut_width := by
    intro e; rcases e with ⟨_ | _ | _, he⟩
    · rfl
    · rfl
    · rw [lay2_sz] at he; omega

private theorem acycWithBb (alt : Bool) :
    checkFieldAcyclic (RModule.parInternalEdges (modA alt) bbAtom (wmWithBb alt)) #[0, 0, 0] =
      true := by
  cases alt <;> decide

/-- Blackbox macro composition preserves refinement (`modA_impl ‖ BB ⊑ modA_spec ‖ BB`). -/
theorem blackbox_par_refines :
    RModule.Refines
      (RModule.par (modA true) bbAtom (wmWithBb true) #[0, 0, 0] (acycWithBb true))
      (RModule.par (modA false) bbAtom (wmWithBb false) #[0, 0, 0] (acycWithBb false))
      rfl rfl := by
  refine RModule.par_refines_congr (wmWithBb true) (wmWithBb false)
    (acycWithBb true) (acycWithBb false) rfl rfl rfl rfl rfl rfl
    (fun extIn out2 => by
      funext ⟨k, hk⟩; rcases k with _ | _ | _
      · exact (RModule.wireInP_eq_at (wmWithBb true) extIn out2 _
            ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).trans
          (RModule.wireInP_eq_at (wmWithBb false) (Bits.cast rfl extIn) (Bits.cast rfl out2) _
            ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl).symm
      · exact (RModule.wireInP_eq_at (wmWithBb true) extIn out2 _
            ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).trans
          (RModule.wireInP_eq_at (wmWithBb false) (Bits.cast rfl extIn) (Bits.cast rfl out2) _
            ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl).symm
      · change _ < 2 at hk; omega)
    (fun extIn out1 => by
      funext ⟨k, hk⟩; rcases k with _ | _
      · exact (RModule.wireInQ_eq_at (wmWithBb true) extIn out1 _
            ⟨0, by change 0 < lay1.fields.size; decide⟩ rfl).trans
          (RModule.wireInQ_eq_at (wmWithBb false) (Bits.cast rfl extIn) (Bits.cast rfl out1) _
            ⟨0, by change 0 < lay1.fields.size; decide⟩ rfl).symm
      · change _ < 1 at hk; omega)
    (fun out1 out2 => by
      funext ⟨k, hk⟩; rcases k with _ | _ | _
      · exact (RModule.wireExtOut_eq_at (wmWithBb true) out1 out2 _ ⟨0, by decide⟩ rfl).trans
          (RModule.wireExtOut_eq_at (wmWithBb false) (Bits.cast rfl out1) (Bits.cast rfl out2) _
            ⟨0, by decide⟩ rfl).symm
      · exact (RModule.wireExtOut_eq_at (wmWithBb true) out1 out2 _ ⟨1, by decide⟩ rfl).trans
          (RModule.wireExtOut_eq_at (wmWithBb false) (Bits.cast rfl out1) (Bits.cast rfl out2) _
            ⟨1, by decide⟩ rfl).symm
      · change _ < 2 at hk; omega)
    ?_ (RModule.Refines.refl bbAtom)
  intro trIn trOut ⟨trSt, hI, hS⟩
  refine ⟨trSt, hI, fun t => ⟨(hS t).1, ?_⟩⟩
  change trOut t = (circA false).outFn (trIn t) (trSt t)
  rw [(hS t).2]; funext j; rcases j with ⟨_ | _ | _, hj⟩ <;> first | simp [circA] | (exfalso; omega)

/-- Quartz reference stage 1 (`qStage1`): 2-bit input `(clk, en)`, 1-bit state `q`,
1-bit output `q`.
Flips `q` when `en = true` (Moore machine: output has 0 combinational input deps!). -/
private abbrev qfst {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (e : QExpr var fn (.pair a b)) : QExpr var fn a :=
  .get (.pairL .hole b) e .tt

private abbrev qsnd {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (e : QExpr var fn (.pair a b)) : QExpr var fn b :=
  .get (.pairR a .hole) e .tt

private def qStage1Step (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair .bool (.pair .bool .bool)) (.pair .bool .bool) :=
  .retFn "stage1_step" "si" fun si =>
    .letE "q" (qfst (.var si)) fun q =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "en" (qsnd (.var inp)) fun en =>
    .letE "nxt" (.binop .xor (.var q) (.var en)) fun nxt =>
    .ret (.binop .mkPair (.var nxt) (.var q))

private def qStage1 : QSeqModule (.pair .bool .bool) .bool .bool where
  name := "QStage1"
  initState := .det 0#1
  step := qStage1Step

private theorem qStage1_wf : qStage1.Wf := by quartz_wf

/-- Quartz reference stage 2 (`qStage2`): 2-bit input `(clk, x)`, 1-bit state `r`,
1-bit output `r ^ x`. -/
private def qStage2Step (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair .bool (.pair .bool .bool)) (.pair .bool .bool) :=
  .retFn "stage2_step" "si" fun si =>
    .letE "r" (qfst (.var si)) fun r =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "x" (qsnd (.var inp)) fun x =>
    .letE "y" (.binop .xor (.var r) (.var x)) fun y =>
    .ret (.binop .mkPair (.var x) (.var y))

private def qStage2 : QSeqModule (.pair .bool .bool) .bool .bool where
  name := "QStage2"
  initState := .det 0#1
  step := qStage2Step

private theorem qStage2_wf : qStage2.Wf := by quartz_wf

private def qStage1Aig : AigerSeq :=
  { I := 2, L := 1, O := 1, A := 3
  , latchNext := #[12]
  , latchReset := #[.zero]
  , outs := #[6]
  , ands := #[(2, 6), (3, 7), (9, 11)] }

private def qStage2Aig : AigerSeq :=
  { I := 2, L := 1, O := 1, A := 3
  , latchNext := #[2]
  , latchReset := #[.zero]
  , outs := #[12]
  , ands := #[(2, 6), (3, 7), (9, 11)] }

private theorem qStage1_comp : compileQSeqToAigSeq qStage1 = some qStage1Aig := by
  exact fastCompileQSeqToAigSeq_eq qStage1 (by decide)

private theorem qStage2_comp : compileQSeqToAigSeq qStage2 = some qStage2Aig := by
  exact fastCompileQSeqToAigSeq_eq qStage2 (by decide)

/-- Structural gate-level netlists implementing `qStage1` and `qStage2`. -/
private def stage1Elab : ElabNetlist where
  numNets := 4
  piIds := #[0, 1] -- 0=en (LSB of pair), 1=clk (MSB)
  poSigs := #[.net 2]
  flops := #[{ instName := "u_ff1", laneIdx := 0, qId := 2, dSig := .net 3
             , enConds := [], rst := {}, rootClock := .net 1, clkPol := .posedge }]
  drivers := [{ outId := 3, expr := .xor (.net 2) (.net 0) }]

private def stage2Elab : ElabNetlist where
  numNets := 4
  piIds := #[0, 1] -- 0=x, 1=clk
  poSigs := #[.net 3]
  flops := #[{ instName := "u_ff2", laneIdx := 0, qId := 2, dSig := .net 0
             , enConds := [], rst := {}, rootClock := .net 1, clkPol := .posedge }]
  drivers := [{ outId := 3, expr := .xor (.net 2) (.net 0) }]

private def stage1Aig : Aig := { A := 3, nodes := #[(6, 2), (7, 3), (9, 11)] }
private def stage2Aig : Aig := { A := 3, nodes := #[(6, 2), (7, 3), (9, 11)] }

private def lcStage1 : LoweredCircuit where
  elabNet := stage1Elab
  trace := { moduleName := "stage1", flops := [], asyncResetCount := 0,
             syncResetCount := 0, noResetCount := 0 }
  aig := stage1Aig
  nextLits := #[12]
  outLits := #[6]

private def lcStage2 : LoweredCircuit where
  elabNet := stage2Elab
  trace := { moduleName := "stage2", flops := [], asyncResetCount := 0,
             syncResetCount := 0, noResetCount := 0 }
  aig := stage2Aig
  nextLits := #[2]
  outLits := #[12]

private theorem lcStage1_aigWf : lcStage1.aig.Wf := by
  intro i hi
  rcases i with _ | _ | _ | _
  · simp [lcStage1, stage1Aig]
  · simp [lcStage1, stage1Aig]
  · simp [lcStage1, stage1Aig]
  · change _ < 3 at hi; omega

private theorem lcStage2_aigWf : lcStage2.aig.Wf := lcStage1_aigWf

private theorem stage1_step_eq (inp : Bits 2) (st : Bits 1) :
    lcStage1.toSeqCircuit.nextState inp st =
      ((flattenQSeq qStage1).toSeqCircuit []).nextState inp st ∧
    lcStage1.toSeqCircuit.outFn inp st =
      ((flattenQSeq qStage1).toSeqCircuit []).outFn inp st := by
  have hCirc := (compileWordToAigSeq_sound (flattenQSeq qStage1)
    (flattenQSeq_checkWf qStage1 qStage1_wf) qStage1_comp).2.2.2.2.2 []
  rw [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, SeqCircuit.mk.injEq] at hCirc
  rcases hCirc with ⟨_, _, _, _, _, hNxtH, hOutH, _⟩
  have hNxtF : (qStage1Aig.toSeqCircuit []).nextState =
      ((flattenQSeq qStage1).toSeqCircuit []).nextState := eq_of_heq hNxtH
  have hOutF : (qStage1Aig.toSeqCircuit []).outFn =
      ((flattenQSeq qStage1).toSeqCircuit []).outFn := eq_of_heq hOutH
  rw [← hNxtF, ← hOutF]
  have h0 : ∀ (a b s : Bool),
      let iv : Bits 2 := fun i => if i.val == 0 then a else b
      let sv : Bits 1 := fun _ => s
      lcStage1.toSeqCircuit.nextState iv sv ⟨0, by decide⟩ =
        (qStage1Aig.toSeqCircuit []).nextState iv sv ⟨0, by decide⟩ ∧
      lcStage1.toSeqCircuit.outFn iv sv ⟨0, by decide⟩ =
        (qStage1Aig.toSeqCircuit []).outFn iv sv ⟨0, by decide⟩ := by decide
  have hi : inp = fun i : Fin 2 => if i.val == 0 then inp 0 else inp 1 := by
    funext i; rcases i with ⟨_ | _ | _, hi⟩ <;> first | rfl | (exfalso; omega)
  have hs : st = fun _ : Fin 1 => st 0 := by
    funext i; rcases i with ⟨_ | _, hi⟩ <;> first | rfl | (exfalso; omega)
  obtain ⟨hn, ho⟩ := h0 (inp 0) (inp 1) (st 0)
  rw [hi, hs]
  constructor
  · funext i; rcases i with ⟨_ | _, hi0⟩
    · exact hn
    · exfalso; change _ < 1 at hi0; omega
  · funext j; rcases j with ⟨_ | _, hj0⟩
    · exact ho
    · exfalso; change _ < 1 at hj0; omega

private theorem stage2_step_eq (inp : Bits 2) (st : Bits 1) :
    lcStage2.toSeqCircuit.nextState inp st =
      ((flattenQSeq qStage2).toSeqCircuit []).nextState inp st ∧
    lcStage2.toSeqCircuit.outFn inp st =
      ((flattenQSeq qStage2).toSeqCircuit []).outFn inp st := by
  have hCirc := (compileWordToAigSeq_sound (flattenQSeq qStage2)
    (flattenQSeq_checkWf qStage2 qStage2_wf) qStage2_comp).2.2.2.2.2 []
  rw [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, SeqCircuit.mk.injEq] at hCirc
  rcases hCirc with ⟨_, _, _, _, _, hNxtH, hOutH, _⟩
  have hNxtF : (qStage2Aig.toSeqCircuit []).nextState =
      ((flattenQSeq qStage2).toSeqCircuit []).nextState := eq_of_heq hNxtH
  have hOutF : (qStage2Aig.toSeqCircuit []).outFn =
      ((flattenQSeq qStage2).toSeqCircuit []).outFn := eq_of_heq hOutH
  rw [← hNxtF, ← hOutF]
  have h0 : ∀ (a b s : Bool),
      let iv : Bits 2 := fun i => if i.val == 0 then a else b
      let sv : Bits 1 := fun _ => s
      lcStage2.toSeqCircuit.nextState iv sv ⟨0, by decide⟩ =
        (qStage2Aig.toSeqCircuit []).nextState iv sv ⟨0, by decide⟩ ∧
      lcStage2.toSeqCircuit.outFn iv sv ⟨0, by decide⟩ =
        (qStage2Aig.toSeqCircuit []).outFn iv sv ⟨0, by decide⟩ := by decide
  have hi : inp = fun i : Fin 2 => if i.val == 0 then inp 0 else inp 1 := by
    funext i; rcases i with ⟨_ | _ | _, hi⟩ <;> first | rfl | (exfalso; omega)
  have hs : st = fun _ : Fin 1 => st 0 := by
    funext i; rcases i with ⟨_ | _, hi⟩ <;> first | rfl | (exfalso; omega)
  obtain ⟨hn, ho⟩ := h0 (inp 0) (inp 1) (st 0)
  rw [hi, hs]
  constructor
  · funext i; rcases i with ⟨_ | _, hi0⟩
    · exact hn
    · exfalso; change _ < 1 at hi0; omega
  · funext j; rcases j with ⟨_ | _, hj0⟩
    · exact ho
    · exfalso; change _ < 1 at hj0; omega

private theorem stage1_traceEquiv :
    TraceEquiv ((flattenQSeq qStage1).toSeqCircuit []) lcStage1.toSeqCircuit rfl rfl
      (fun sG sI => Bits.cast rfl sI = sG) := by
  intro sG0 sI0 _ _ hR tr trI _ _ t
  have hS0 : sI0 = sG0 := hR
  subst hS0
  have hSt : ∀ k, stateAt lcStage1.toSeqCircuit sI0 trI k =
      stateAt ((flattenQSeq qStage1).toSeqCircuit []) sI0 tr k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change lcStage1.toSeqCircuit.nextState (tr k) (stateAt lcStage1.toSeqCircuit sI0 trI k) =
        ((flattenQSeq qStage1).toSeqCircuit []).nextState (tr k)
          (stateAt ((flattenQSeq qStage1).toSeqCircuit []) sI0 tr k)
      rw [ih]
      exact (stage1_step_eq (tr k) _).1
  change lcStage1.toSeqCircuit.outFn (tr t) (stateAt lcStage1.toSeqCircuit sI0 trI t) =
    ((flattenQSeq qStage1).toSeqCircuit []).outFn (tr t)
      (stateAt ((flattenQSeq qStage1).toSeqCircuit []) sI0 tr t)
  rw [hSt t]
  exact (stage1_step_eq (tr t) _).2

private theorem stage2_traceEquiv :
    TraceEquiv ((flattenQSeq qStage2).toSeqCircuit []) lcStage2.toSeqCircuit rfl rfl
      (fun sG sI => Bits.cast rfl sI = sG) := by
  intro sG0 sI0 _ _ hR tr trI _ _ t
  have hS0 : sI0 = sG0 := hR
  subst hS0
  have hSt : ∀ k, stateAt lcStage2.toSeqCircuit sI0 trI k =
      stateAt ((flattenQSeq qStage2).toSeqCircuit []) sI0 tr k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change lcStage2.toSeqCircuit.nextState (tr k) (stateAt lcStage2.toSeqCircuit sI0 trI k) =
        ((flattenQSeq qStage2).toSeqCircuit []).nextState (tr k)
          (stateAt ((flattenQSeq qStage2).toSeqCircuit []) sI0 tr k)
      rw [ih]
      exact (stage2_step_eq (tr k) _).1
  change lcStage2.toSeqCircuit.outFn (tr t) (stateAt lcStage2.toSeqCircuit sI0 trI t) =
    ((flattenQSeq qStage2).toSeqCircuit []).outFn (tr t)
      (stateAt ((flattenQSeq qStage2).toSeqCircuit []) sI0 tr t)
  rw [hSt t]
  exact (stage2_step_eq (tr t) _).2

private def qMod1 : RModule := RModule.ofQuartz qStage1 qStage1_wf qStage1_comp lay2_11 lay1
private def qMod2 : RModule := RModule.ofQuartz qStage2 qStage2_wf qStage2_comp lay2_11 lay1

private def nMod1 : RModule :=
  RModule.ofLoweredNetlistInit lcStage1 lcStage1_aigWf
    (fun sI => ((flattenQSeq qStage1).toSeqCircuit []).initOk (Bits.cast rfl sI)) lay2_11 lay1

private def nMod2 : RModule :=
  RModule.ofLoweredNetlistInit lcStage2 lcStage2_aigWf
    (fun sI => ((flattenQSeq qStage2).toSeqCircuit []).initOk (Bits.cast rfl sI)) lay2_11 lay1

private def wmStagesN : RModule.ParWireMap nMod1 nMod2 where
  extNIn := 1 -- shared clk
  extNOut := 1 -- stage2 output y
  extInLayout := lay1
  extOutLayout := lay1
  inP := fun f => if f.val == 0 then .peer ⟨0, by decide⟩ else .ext ⟨0, by decide⟩
  inQ := fun f => if f.val == 0 then .peer ⟨0, by decide⟩ else .ext ⟨0, by decide⟩
  extOut := fun _ => .right ⟨0, by decide⟩
  inP_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  inQ_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  extOut_width := by
    intro e; rcases e with ⟨_ | _, he⟩
    · rfl
    · rw [lay1_sz] at he; omega

private def wmStagesQ : RModule.ParWireMap qMod1 qMod2 where
  extNIn := 1
  extNOut := 1
  extInLayout := lay1
  extOutLayout := lay1
  inP := fun f => if f.val == 0 then .peer ⟨0, by decide⟩ else .ext ⟨0, by decide⟩
  inQ := fun f => if f.val == 0 then .peer ⟨0, by decide⟩ else .ext ⟨0, by decide⟩
  extOut := fun _ => .right ⟨0, by decide⟩
  inP_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  inQ_width := by
    intro f; rcases f with ⟨_ | _ | _, hf⟩
    · rfl
    · rfl
    · change _ < lay2_11.fields.size at hf; rw [lay2_sz] at hf; omega
  extOut_width := by
    intro e; rcases e with ⟨_ | _, he⟩
    · rfl
    · rw [lay1_sz] at he; omega

-- Automatic AIG field-mask extraction detects `qStage1`/`lcStage1` has NO comb dependency on
-- `en` (atom 3 is a flop `Q`, not an input atom), so `ranks = #[0, 1]` certifies acyclicity of
-- the bidirectional feedback loop!
private theorem stage1_aig_mask_zero (g : Aig) (hA : g.A = 3) :
    (Hier.computeSubFieldMasks g lay2_11 lay1 #[6]).getD 0 0 = 0 := by
  have hAt : (Hier.computeAigFieldMasks g (Hier.subAtomField lay2_11)).getD 3 0 = 0 := by
    rw [Hier.computeAigFieldMasks_atom g (Hier.subAtomField lay2_11) (by decide) (by omega)]
    simp [Hier.subAtomField]
  unfold Hier.computeSubFieldMasks
  have hSz : 0 < (Array.ofFn fun gIdx : Fin lay1.fields.size =>
      (List.range lay1.fields[gIdx].width).foldl
        (fun acc m =>
          acc |||
            (Hier.computeAigFieldMasks g (Hier.subAtomField lay2_11)).getD
              (((#[6] : Array UInt32).getD (lay1.fields[gIdx].offset + m) 0) >>> 1).toNat 0)
        0).size := by
    rw [Array.size_ofFn]; exact by decide
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hSz, Option.getD_some,
    Array.getElem_ofFn]
  change List.foldl
      (fun acc m =>
        acc |||
          (Hier.computeAigFieldMasks g (Hier.subAtomField lay2_11)).getD
            (((#[6] : Array UInt32).getD (0 + m) 0) >>> 1).toNat 0)
      0 (List.range 1) = 0
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero]
  have hLit : ((#[6] : Array UInt32).getD 0 0 >>> 1).toNat = 3 := rfl
  rw [hLit, hAt]
  simp

private theorem acycStages_of_no_dep (m1 m2 : RModule) (wm : RModule.ParWireMap m1 m2)
    (h1i : m1.inLayout.fields.size = 2) (h1o : m1.outLayout.fields.size = 1)
    (h2i : m2.inLayout.fields.size = 2) (h2o : m2.outLayout.fields.size = 1)
    (hNoDep0 : m1.awaitDep ⟨0, by omega⟩ ⟨0, by omega⟩ = false)
    (hNoDep1 : m1.awaitDep ⟨0, by omega⟩ ⟨1, by omega⟩ = false)
    (hWm2_0 : wm.inQ ⟨0, by omega⟩ = .peer ⟨0, by omega⟩)
    (hWm2_1 : ∃ e, wm.inQ ⟨1, by omega⟩ = .ext e) :
    checkFieldAcyclic (RModule.parInternalEdges m1 m2 wm) #[0, 1] = true := by
  have hFR1 : ∀ {n : Nat} (hn : n = 1), List.finRange n = [⟨0, by omega⟩] := by
    intro n hn; subst hn; rfl
  have hFR2 : ∀ {n : Nat} (hn : n = 2), List.finRange n = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
    intro n hn; subst hn; rfl
  unfold RModule.parInternalEdges
  rw [hFR1 h1o, hFR2 h1i, hFR1 h2o, hFR2 h2i]
  simp only [List.foldl_cons, List.foldl_nil, hNoDep0, hNoDep1, Bool.false_eq_true, ↓reduceIte]
  rcases hWm2_1 with ⟨e1, hE1⟩
  rw [hWm2_0, hE1]
  cases m2.awaitDep ⟨0, by omega⟩ ⟨0, by omega⟩ <;>
    cases m2.awaitDep ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
    simp [RModule.parLeftId, RModule.parRightId, h1o, checkFieldAcyclic, checkFieldAcyclicAux]

private theorem acycStagesN :
    checkFieldAcyclic (RModule.parInternalEdges nMod1 nMod2 wmStagesN) #[0, 1] = true :=
  acycStages_of_no_dep nMod1 nMod2 wmStagesN rfl rfl rfl rfl
    (by
      change ((Hier.computeSubFieldMasks stage1Aig lay2_11 lay1 #[6]).getD 0 0).testBit 0 = false
      rw [stage1_aig_mask_zero stage1Aig rfl]; rfl)
    (by
      change ((Hier.computeSubFieldMasks stage1Aig lay2_11 lay1 #[6]).getD 0 0).testBit 1 = false
      rw [stage1_aig_mask_zero stage1Aig rfl]; rfl)
    rfl ⟨⟨0, by decide⟩, rfl⟩

private theorem acycStagesQ :
    checkFieldAcyclic (RModule.parInternalEdges qMod1 qMod2 wmStagesQ) #[0, 1] = true :=
  acycStages_of_no_dep qMod1 qMod2 wmStagesQ rfl rfl rfl rfl
    (by
      rw [show qMod1.awaitDep ⟨0, by decide⟩ ⟨0, by decide⟩ =
            ((Hier.computeSubFieldMasks qStage1Aig.toAig lay2_11 lay1
                qStage1Aig.outs).getD 0 0).testBit 0
          from ofQuartz_awaitDep_eq qStage1 qStage1_wf qStage1_comp rfl rfl lay2_11 lay1
            ⟨0, by decide⟩ ⟨0, by decide⟩]
      change ((Hier.computeSubFieldMasks qStage1Aig.toAig lay2_11 lay1 #[6]).getD 0 0).testBit 0 =
        false
      rw [stage1_aig_mask_zero qStage1Aig.toAig rfl]; rfl)
    (by
      rw [show qMod1.awaitDep ⟨0, by decide⟩ ⟨1, by decide⟩ =
            ((Hier.computeSubFieldMasks qStage1Aig.toAig lay2_11 lay1
                qStage1Aig.outs).getD 0 0).testBit 1
          from ofQuartz_awaitDep_eq qStage1 qStage1_wf qStage1_comp rfl rfl lay2_11 lay1
            ⟨0, by decide⟩ ⟨1, by decide⟩]
      change ((Hier.computeSubFieldMasks qStage1Aig.toAig lay2_11 lay1 #[6]).getD 0 0).testBit 1 =
        false
      rw [stage1_aig_mask_zero qStage1Aig.toAig rfl]; rfl)
    rfl ⟨⟨0, by decide⟩, rfl⟩

/-- **Compositional Quartz-vs-Netlist `RModule` equivalence (`<= std3`):**
certifies `(nMod1 ‖ nMod2) ⊑ (qMod1 ‖ qMod2)` across a bidirectional feedback loop using
automatic AIG field masks extracted from `compileQSeqToAigSeq` and `lowerElabToAig`! -/
theorem quartz_vs_netlist_compositional_refines :
    RModule.Refines
      (RModule.par nMod1 nMod2 wmStagesN #[0, 1] acycStagesN)
      (RModule.par qMod1 qMod2 wmStagesQ #[0, 1] acycStagesQ)
      (by dsimp only [RModule.par, wmStagesN, wmStagesQ])
      (by dsimp only [RModule.par, wmStagesN, wmStagesQ]) := by
  exact quartz_par_netlist_refines qStage1 qStage1_wf qStage1_comp qStage2 qStage2_wf qStage2_comp
    lcStage1_aigWf lcStage2_aigWf rfl rfl rfl rfl rfl rfl
    lay2_11 lay1 lay2_11 lay1 lay2_11 lay1 lay2_11 lay1
    stage1_traceEquiv stage2_traceEquiv
    wmStagesN wmStagesQ acycStagesN acycStagesQ rfl rfl
    (fun extIn out2 => by
      funext ⟨k, hk⟩; rcases k with _ | _ | _
      · have h1 : RModule.wireInP wmStagesN extIn out2 ⟨0, by change 0 < 2; omega⟩ =
            out2 ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInP_eq_at wmStagesN extIn out2 _
            ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl
        have h2 : RModule.wireInP wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out2)
            ⟨0, by change 0 < 2; omega⟩ = out2 ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInP_eq_at wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out2) _
            ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl
        exact h1.trans h2.symm
      · have h1 : RModule.wireInP wmStagesN extIn out2 ⟨1, by change 1 < 2; omega⟩ =
            extIn ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInP_eq_at wmStagesN extIn out2 _
            ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl
        have h2 : RModule.wireInP wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out2)
            ⟨1, by change 1 < 2; omega⟩ = extIn ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInP_eq_at wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out2) _
            ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl
        exact h1.trans h2.symm
      · change _ < 2 at hk; omega)
    (fun extIn out1 => by
      funext ⟨k, hk⟩; rcases k with _ | _ | _
      · have h1 : RModule.wireInQ wmStagesN extIn out1 ⟨0, by change 0 < 2; omega⟩ =
            out1 ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInQ_eq_at wmStagesN extIn out1 _
            ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl
        have h2 : RModule.wireInQ wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out1)
            ⟨0, by change 0 < 2; omega⟩ = out1 ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInQ_eq_at wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out1) _
            ⟨0, by change 0 < lay2_11.fields.size; decide⟩ rfl
        exact h1.trans h2.symm
      · have h1 : RModule.wireInQ wmStagesN extIn out1 ⟨1, by change 1 < 2; omega⟩ =
            extIn ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInQ_eq_at wmStagesN extIn out1 _
            ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl
        have h2 : RModule.wireInQ wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out1)
            ⟨1, by change 1 < 2; omega⟩ = extIn ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireInQ_eq_at wmStagesQ (Bits.cast rfl extIn) (Bits.cast rfl out1) _
            ⟨1, by change 1 < lay2_11.fields.size; decide⟩ rfl
        exact h1.trans h2.symm
      · change _ < 2 at hk; omega)
    (fun out1 out2 => by
      funext ⟨k, hk⟩; rcases k with _ | _
      · have h1 : RModule.wireExtOut wmStagesN out1 out2 ⟨0, by change 0 < 1; omega⟩ =
            out2 ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireExtOut_eq_at wmStagesN out1 out2 _ ⟨0, by decide⟩ rfl
        have h2 : RModule.wireExtOut wmStagesQ (Bits.cast rfl out1) (Bits.cast rfl out2)
            ⟨0, by change 0 < 1; omega⟩ = out2 ⟨0, by change 0 < 1; omega⟩ :=
          RModule.wireExtOut_eq_at wmStagesQ (Bits.cast rfl out1) (Bits.cast rfl out2) _
            ⟨0, by decide⟩ rfl
        exact h1.trans h2.symm
      · change _ < 1 at hk; omega)

/-! ## 6. `#assert_std3` Kernel Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 LeanQbe.T.Examples.Cec.Netlist.traceClockSignal_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.traceClockSignalFast_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.traceClockCached_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.evalClockEdge_icgOutput
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.ClockNetActive.eq_evalClockEdge
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.clockTrace_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.checkSingleClockDomain_pairwise
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.elaborateModule_singleClockDomain
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlist_singleClockDomain
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.Hier.flattenAndLowerDesign_singleClockDomain
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.evalNetlistNextDomains_single_eq
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerElabToAigDomains_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlistSingleDomain_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerNetlistDomains_sound
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.par_refines_congr
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.hide_refines_congr
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.par_comm_refines
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.par_assoc_refines
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.par_circular_ag_prefix
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.par_circular_ag
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.par_assume_guarantee
#assert_std3 LeanQbe.T.Examples.Cec.Seq.RModule.par_noncircular_ag
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.aigerSeq_subFieldMasks_respectsField
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartz_par_netlist_refines
#assert_std3 nested3_handshake_hide_refines
#assert_std3 ag_dynamic_sibling_discharge
#assert_std3 ag_alur_henzinger_circular
#assert_std3 blackbox_par_refines
#assert_std3 quartz_vs_netlist_compositional_refines

end

end LeanQbeTest.T.CecRModuleClockTraceTest
