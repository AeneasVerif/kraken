/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioModuleCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
import Tier1.Host.None
meta import Lean
meta import LeanQbeAttest
meta import Tier1.Host.None
meta import Bao1xBioNetlist.BioElab
meta import Bao1xBioNetlist.BioModuleCec
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
meta import LeanQbe.T.Examples.Cec.Netlist.Parser

/-!
# CI-Safe Synthetic Unit Tests for BIO Per-Module Verified JIT CEC (`BioModuleCecTest`)

Exercises the full Layer L2 BIO per-module CEC stack (`BioElab` → `BioAlign` → `BioModuleCec` →
kernel-verified `520`-function QBE-IR `cecInterpRealization` under `Tier1.Host.None`) exclusively
on hand-written synthetic structural Verilog netlists (ZERO external netlist required, CI-safe):

1. **Single-clock BIO leaf (`synth_bio_unit`, `8` FF):** combines `MB4SRLSDFQD` banked flops,
   QN-only inverted `SDFQNOPTBAD` (`flag_reg`, auto-detected `inv = true`), async-set
   `MB2SRLSDFSNQD` (`mask_reg`), ICG-gated `SDFKCNQD` (`hold_bit_reg`), BIO-new `XNR3D`,
   post-CTS clock auto-aliasing, DFT zero-ties, and dead `LNQD` lockup-latch pruning:
   - Verified in `IO` via `checkBioModuleEquiv` (`cecInterpRealization`, `rc = 20` UNSAT).
   - Verified as a compile-time `MetaM` zero-gap theorem via `declareElabTraceEquivLive`:
     under `Tier1.Host.None`, declares `BioModuleCecTest.Live.synthBio_bv_traceEquiv_of_cecPost`
     (`<= std3`, `0` custom axioms) and runs `cecInterpRealization` (`rc = 20`) at compile time
     (`mode=std3_cond+verified_interp`); importing `Tier1.Host.CecX64` upgrades automatically to
     unconditional `synthBio_bv_traceEquiv` (`<= std3 + 1 _native_obs`).
   - PO-mutant negative control (`qSynthBioUnitMut`) rejected with `rc = 10` SAT.
   - FF next-state-only negative control (`qSynthBioUnitFfMut`, identical POs) rejected with
     `rc = 10` SAT.
2. **Dual-clock BIO CDC leaf (`synth_bio_cdc`, `3` FF, `clk_a` + `clk_b` + CTS alias):**
   verifies `multiClock := true` + `ticksToEnables` alignment (`rc = 20` UNSAT).
3. **Fail-closed alignment negative controls (`alignModule`):** verifies rejection of duplicate PO
   keys, unmapped extra Impl POs, and mismatched flop sets.
-/

set_option autoImplicit false
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 50000000

namespace BioModuleCecTest

open Lean Lean.Meta
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open Bao1xBioNetlist.BioElab
open Bao1xBioNetlist.BioModuleCec

public section

/-! ## 1. Synthetic Single-Clock Module (`synth_bio_unit`, 8 FF) -/

quartz_struct! SynthBioIn where
  rst_n : BitVec 1
  en    : BitVec 1
  a     : BitVec 3
  b     : BitVec 3

quartz_struct! SynthBioState where
  acc      : BitVec 4
  flag     : BitVec 1
  mask     : BitVec 2
  hold_bit : BitVec 1

quartz_struct! SynthBioOut where
  y : BitVec 4
  z : BitVec 1

@[expose] def qSynthBioUnit :
    QSeqModule SynthBioIn.qtype SynthBioState.qtype SynthBioOut.qtype :=
  mkSeq "synth_bio_unit" (quartz|
    fn step_synth_bio (arg : .pair SynthBioState.qtype SynthBioIn.qtype) :
        .pair SynthBioState.qtype SynthBioOut.qtype :=
      let (st, inp) := arg
      let a0 := inp.a[0]; let a1 := inp.a[1]; let a2 := inp.a[2]
      let b0 := inp.b[0]; let b1 := inp.b[1]; let b2 := inp.b[2]
      let d0 := if inp.rst_n then (a0 ^^^ b0) else false
      let d1 := if inp.rst_n then (a1 && b1) else false
      let d2 := if inp.rst_n then (a2 || b2) else false
      let d3 := if inp.rst_n then !(a0 ^^^ a1 ^^^ a2) else false
      let accN := d3 ++ d2 ++ d1 ++ d0
      let flagN := if !inp.rst_n then true else (a0 && b0)
      let maskN := if !inp.rst_n then 3#2 else inp.a[1:0]
      let holdN :=
        if inp.en then (if !inp.rst_n then false else (st.flag ^^^ b0)) else st.hold_bit
      let stN : SynthBioState :=
        { acc := accN, flag := flagN, mask := maskN, hold_bit := holdN }
      let zOut := st.flag ^^^ st.hold_bit ^^^ st.mask[0] ^^^ st.mask[1]
      let out : SynthBioOut := { y := st.acc, z := zOut }
      (stN, out))

theorem qSynthBioUnit_wf : qSynthBioUnit.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

@[expose] def qSynthBioUnitMut :
    QSeqModule SynthBioIn.qtype SynthBioState.qtype SynthBioOut.qtype :=
  mkSeq "synth_bio_unit_mut" (quartz|
    fn step_synth_bio_mut (arg : .pair SynthBioState.qtype SynthBioIn.qtype) :
        .pair SynthBioState.qtype SynthBioOut.qtype :=
      let (st, inp) := arg
      let a0 := inp.a[0]; let a1 := inp.a[1]; let a2 := inp.a[2]
      let b0 := inp.b[0]; let b1 := inp.b[1]; let b2 := inp.b[2]
      let d0 := if inp.rst_n then (a0 ^^^ b0) else false
      let d1 := if inp.rst_n then (a1 && b1) else false
      let d2 := if inp.rst_n then (a2 || b2) else false
      let d3 := if inp.rst_n then !(a0 ^^^ a1 ^^^ a2) else false
      let accN := d3 ++ d2 ++ d1 ++ d0
      let flagN := if !inp.rst_n then true else (a0 && b0)
      let maskN := if !inp.rst_n then 3#2 else inp.a[1:0]
      let holdN :=
        if inp.en then (if !inp.rst_n then false else (st.flag ^^^ b0)) else st.hold_bit
      let stN : SynthBioState :=
        { acc := accN, flag := flagN, mask := maskN, hold_bit := holdN }
      -- Mutant bug: drops `st.mask[1]` from `z`
      let zOut := st.flag ^^^ st.hold_bit ^^^ st.mask[0]
      let out : SynthBioOut := { y := st.acc, z := zOut }
      (stN, out))

/-- FF next-state-only mutant of `qSynthBioUnit`: POs (`y`, `z`) are identical to `qSynthBioUnit`,
while `hold_bit`'s next-state flips `st.flag ^^^ b0` to `!(st.flag ^^^ b0)`. Confirms the step
miter checks next-state flip-flops as well as primary outputs (`rc = 10` SAT). -/
@[expose] def qSynthBioUnitFfMut :
    QSeqModule SynthBioIn.qtype SynthBioState.qtype SynthBioOut.qtype :=
  mkSeq "synth_bio_unit_ff_mut" (quartz|
    fn step_synth_bio_ff_mut (arg : .pair SynthBioState.qtype SynthBioIn.qtype) :
        .pair SynthBioState.qtype SynthBioOut.qtype :=
      let (st, inp) := arg
      let a0 := inp.a[0]; let a1 := inp.a[1]; let a2 := inp.a[2]
      let b0 := inp.b[0]; let b1 := inp.b[1]; let b2 := inp.b[2]
      let d0 := if inp.rst_n then (a0 ^^^ b0) else false
      let d1 := if inp.rst_n then (a1 && b1) else false
      let d2 := if inp.rst_n then (a2 || b2) else false
      let d3 := if inp.rst_n then !(a0 ^^^ a1 ^^^ a2) else false
      let accN := d3 ++ d2 ++ d1 ++ d0
      let flagN := if !inp.rst_n then true else (a0 && b0)
      let maskN := if !inp.rst_n then 3#2 else inp.a[1:0]
      -- FF-only mutant bug: inverts next-state data of `hold_bit`
      let holdN :=
        if inp.en then (if !inp.rst_n then false else !(st.flag ^^^ b0)) else st.hold_bit
      let stN : SynthBioState :=
        { acc := accN, flag := flagN, mask := maskN, hold_bit := holdN }
      let zOut := st.flag ^^^ st.hold_bit ^^^ st.mask[0] ^^^ st.mask[1]
      let out : SynthBioOut := { y := st.acc, z := zOut }
      (stN, out))

@[expose] def synthBioUnitVerilog : String :=
"module synth_icg(CLK, EN, TE, ENCLK);
  input CLK; input EN; input TE; output ENCLK;
  CKLNQD u (.CP(CLK), .E(EN), .TE(TE), .Q(ENCLK));
endmodule

module synth_bio_unit(clk, clock_opt_cts_func1_ZCTSNET_0, rst_n, en, a, b, y, z,
                      test_se, test_si1, test_so1);
  input clk;
  input clock_opt_cts_func1_ZCTSNET_0;
  input rst_n;
  input en;
  input [2:0] a;
  input [2:0] b;
  output [3:0] y;
  output z;
  input test_se;
  input test_si1;
  output test_so1;
  wire gclk;
  wire x0, n1, o2, xn3;
  wire d0, d1, d2, d3;
  wire ab0_n, flag_d, flag_q;
  wire [1:0] mask_q;
  wire hold_d, hold_q;
  wire z1, z2, lock_q;
  synth_icg u_icg (.CLK(clock_opt_cts_func1_ZCTSNET_0), .EN(en), .TE(test_se), .ENCLK(gclk));
  XOR2D u_x0 (.A1(a[0]), .A2(b[0]), .Z(x0));
  AN2D  u_a1 (.A1(a[1]), .A2(b[1]), .Z(n1));
  OR2D  u_o2 (.A1(a[2]), .A2(b[2]), .Z(o2));
  XNR3D u_x3 (.A1(a[0]), .A2(a[1]), .A3(a[2]), .ZN(xn3));
  AN2D  u_d0 (.A1(rst_n), .A2(x0), .Z(d0));
  AN2D  u_d1 (.A1(rst_n), .A2(n1), .Z(d1));
  AN2D  u_d2 (.A1(rst_n), .A2(o2), .Z(d2));
  AN2D  u_d3 (.A1(rst_n), .A2(xn3), .Z(d3));
  MB4SRLSDFQD acc_reg_3_0_ (.CP(clk), .D1(d3), .D2(d2), .D3(d1), .D4(d0),
                            .Q1(y[3]), .Q2(y[2]), .Q3(y[1]), .Q4(y[0]),
                            .SE(test_se), .SI(test_si1));
  ND2D u_ab0 (.A1(a[0]), .A2(b[0]), .ZN(ab0_n));
  AN2D u_fd  (.A1(rst_n), .A2(ab0_n), .Z(flag_d));
  SDFQNOPTBAD flag_reg (.CP(clk), .D(flag_d), .SE(test_se), .SI(y[0]), .QN(flag_q));
  MB2SRLSDFSNQD mask_reg_1_0_ (.CP(clk), .SDN(rst_n), .D1(a[1]), .D2(a[0]),
                               .Q1(mask_q[1]), .Q2(mask_q[0]), .SE(test_se), .SI(flag_q));
  XOR2D u_hd (.A1(flag_q), .A2(b[0]), .Z(hold_d));
  SDFKCNQD hold_bit_reg (.CP(gclk), .D(hold_d), .CN(rst_n), .SE(test_se), .SI(mask_q[0]),
                         .Q(hold_q));
  XOR2D u_z1 (.A1(flag_q), .A2(hold_q), .Z(z1));
  XOR2D u_z2 (.A1(mask_q[0]), .A2(mask_q[1]), .Z(z2));
  XOR2D u_z  (.A1(z1), .A2(z2), .Z(z));
  LNQD LOCKUP0 (.D(hold_q), .EN(clk), .Q(lock_q));
  BUFFD u_so (.I(lock_q), .Z(test_so1));
endmodule
"

@[expose] def synthBioUnitSpec : BioModuleAlignSpec where
  label := "synth_bio_unit"
  clockPorts := ["clk"]
  flopMap := defaultLeafFlopMap

/-! ## 2. Synthetic Dual-Clock Module (`synth_bio_cdc`, 3 FF) -/

quartz_struct! SynthCdcIn where
  tick_a : BitVec 1
  tick_b : BitVec 1
  rst_n  : BitVec 1
  d_in   : BitVec 1

quartz_struct! SynthCdcState where
  s_a  : BitVec 1
  s_b0 : BitVec 1
  s_b1 : BitVec 1

quartz_struct! SynthCdcOut where
  q_out : BitVec 1

@[expose] def qSynthBioCdc :
    QSeqModule SynthCdcIn.qtype SynthCdcState.qtype SynthCdcOut.qtype :=
  mkSeq "synth_bio_cdc" (quartz|
    fn step_synth_cdc (arg : .pair SynthCdcState.qtype SynthCdcIn.qtype) :
        .pair SynthCdcState.qtype SynthCdcOut.qtype :=
      let (st, inp) := arg
      let saN := if !inp.rst_n then false else if inp.tick_a then inp.d_in else st.s_a
      let sb0N := if inp.tick_b then st.s_a else st.s_b0
      let sb1N := if inp.tick_b then st.s_b0 else st.s_b1
      let stN : SynthCdcState := { s_a := saN, s_b0 := sb0N, s_b1 := sb1N }
      let out : SynthCdcOut := { q_out := st.s_b1 ^^^ st.s_b0 }
      (stN, out))

@[expose] def synthBioCdcVerilog : String :=
"module synth_bio_cdc(clk_a, clk_b, clock_opt_cts_func1_ZCTSNET_0, rst_n, d_in, q_out,
                     test_se, test_si, test_so);
  input clk_a;
  input clk_b;
  input clock_opt_cts_func1_ZCTSNET_0;
  input rst_n;
  input d_in;
  output q_out;
  input test_se;
  input test_si;
  output test_so;
  wire sa, sb0, sb1;
  SDFCNQD s_a_reg (.CP(clk_a), .CDN(rst_n), .D(d_in), .SE(test_se), .SI(test_si), .Q(sa));
  SDFQD s_b0_reg (.CP(clk_b), .D(sa), .SE(test_se), .SI(sa), .Q(sb0));
  DFQD s_b1_reg (.CP(clock_opt_cts_func1_ZCTSNET_0), .D(sb0), .Q(sb1));
  XOR2D u_q (.A1(sb1), .A2(sb0), .Z(q_out));
  BUFFD u_so (.I(sb1), .Z(test_so));
endmodule
"

@[expose] def synthBioCdcSpec : BioModuleAlignSpec where
  label := "synth_bio_cdc"
  tickRules :=
    [ { clockPort := "clk_a", polarity := .posedge, goldPath := ["tick_a"] }
    , { clockPort := "clk_b", polarity := .posedge, goldPath := ["tick_b"] } ]
  clockPorts := ["clk_a", "clk_b"]
  flopMap := defaultLeafFlopMap

end

/-! ## 3. Compile-Time Zero-Gap `MetaM` Theorem Verification (`std3_cond+verified_interp` /
`native_obs`) -/

run_meta do
  let d ← IO.ofExcept (parseDesign synthBioUnitVerilog)
  let (c, _, _) ← IO.ofExcept (classifyBioDesign d true)
  let low ← IO.ofExcept <| lowerBioSubmoduleFromDesign d c "synth_bio_unit"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk", multiClock := false, rebuildIcg := false }
  let regKeys := disambiguateReportRegKeys low.report
  let al ← IO.ofExcept <| alignModule
    SynthBioIn.qtype SynthBioState.qtype SynthBioOut.qtype synthBioUnitSpec
    low.elabBase low.domains low.multiClock low.piBitKeysMsb low.poBitKeysMsb regKeys
  let nlGoldIo ← IO.ofExcept <|
    reorderElabToGoldIo SynthBioIn.qtype SynthBioOut.qtype low.elabNet al
  let some gGold := fastCompileQSeqToAigSeq qSynthBioUnit
    | throwError "BioModuleCecTest: fastCompileQSeqToAigSeq failed"
  let some gImpl := SeqBridge.fastElabToAigerSeq nlGoldIo
    | throwError "BioModuleCecTest: fastElabToAigerSeq failed"
  let (invArr, invCnt, simMis) := inferFlopPolarities gGold gImpl al.flopPerm []
  unless invCnt == 1 && simMis == 0 do
    throwError "BioModuleCecTest: expected invCnt=1, simMis=0, got ({invCnt}, {simMis})"
  let rm ← IO.ofExcept <| buildSignedRMap al.flopPerm invArr []
  let (thmName, thmMode) ← declareElabTraceEquivLive
    `BioModuleCecTest.Live "synthBio"
    ``SynthBioIn.qtype ``SynthBioState.qtype ``SynthBioOut.qtype
    ``qSynthBioUnit ``qSynthBioUnit_wf
    qSynthBioUnit nlGoldIo rm
  IO.println s!"BioModuleCecTest [MetaM]: declared `{thmName}` \
(8 FF, inv=1, mode={thmMode.describe})"

end BioModuleCecTest

public section

open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open Bao1xBioNetlist.BioElab
open Bao1xBioNetlist.BioModuleCec
open BioModuleCecTest

def main : IO UInt32 := do
  let sess ← VerifiedCecSession.loadInterp
  -- Test 1: Single-clock synthetic BIO unit (with inverted SDFQNOPTBAD + MB4 + MB2 + ICG + CTS)
  let d1 ← IO.ofExcept (parseDesign synthBioUnitVerilog)
  let (c1, _, _) ← IO.ofExcept (classifyBioDesign d1 true)
  let r1 ← checkBioModuleEquiv sess d1 c1 "synth_bio_unit"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk", multiClock := false, rebuildIcg := false }
    qSynthBioUnit synthBioUnitSpec
  unless r1.flopCount == 8 && r1.invFlopCount == 1 && r1.cecRc == 20 do
    throw <| IO.userError s!"BioModuleCecTest t1 unexpected report: {repr r1}"
  IO.println s!"  [OK] synth_bio_unit: UNSAT rc=20 (8 FF, inv=1 auto-detected, {r1.elapsedMs} ms)"
  -- Test 2a: PO negative-control mutant must return rc=10 (SAT)
  let rMut ← checkBioModuleEquiv sess d1 c1 "synth_bio_unit"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk", multiClock := false, rebuildIcg := false }
    qSynthBioUnitMut synthBioUnitSpec (expectSat := true)
  unless rMut.cecRc == 10 do
    throw <| IO.userError s!"BioModuleCecTest t2a mutant unexpected rc={rMut.cecRc}"
  IO.println s!"  [OK] synth_bio_unit_mut (PO): SAT rc=10 rejected cleanly ({rMut.elapsedMs} ms)"
  -- Test 2b: FF next-state-only mutant (identical POs) must return rc=10 (SAT)
  let rFfMut ← checkBioModuleEquiv sess d1 c1 "synth_bio_unit"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk", multiClock := false, rebuildIcg := false }
    qSynthBioUnitFfMut synthBioUnitSpec (expectSat := true)
  unless rFfMut.cecRc == 10 do
    throw <| IO.userError s!"BioModuleCecTest t2b FF-only mutant unexpected rc={rFfMut.cecRc}"
  IO.println s!"  [OK] synth_bio_unit_ff_mut (FF-only): SAT rc=10 rejected \
({rFfMut.elapsedMs} ms)"
  -- Test 3: Dual-clock synthetic BIO CDC unit (multiClock := true + ticksToEnables)
  let d2 ← IO.ofExcept (parseDesign synthBioCdcVerilog)
  let (c2, _, _) ← IO.ofExcept (classifyBioDesign d2 true)
  let r2 ← checkBioModuleEquiv sess d2 c2 "synth_bio_cdc"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk_b", multiClock := true }
    qSynthBioCdc synthBioCdcSpec
  unless r2.flopCount == 3 && r2.domains.size == 2 && r2.cecRc == 20 do
    throw <| IO.userError s!"BioModuleCecTest t3 unexpected report: {repr r2}"
  IO.println s!"  [OK] synth_bio_cdc (dual-clock): UNSAT rc=20 (3 FF, 2 doms, {r2.elapsedMs} ms)"
  -- Test 4: Fail-closed alignment negative controls (duplicate PO key, extra Impl PO, bad flop set)
  let low1 ← IO.ofExcept <| lowerBioSubmoduleFromDesign d1 c1 "synth_bio_unit"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk", multiClock := false, rebuildIcg := false }
  let regKeys1 := disambiguateReportRegKeys low1.report
  let dupPo := low1.poBitKeysMsb.push ("z", 0)
  match alignModule SynthBioIn.qtype SynthBioState.qtype SynthBioOut.qtype synthBioUnitSpec
      low1.elabBase low1.domains low1.multiClock low1.piBitKeysMsb dupPo regKeys1 with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "BioModuleCecTest t4a: expected duplicate PO key error"
  let extraPo := low1.poBitKeysMsb.push ("rogue_out", 0)
  match alignModule SynthBioIn.qtype SynthBioState.qtype SynthBioOut.qtype synthBioUnitSpec
      low1.elabBase low1.domains low1.multiClock low1.piBitKeysMsb extraPo regKeys1 with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "BioModuleCecTest t4b: expected unmapped extra Impl PO error"
  let shortRegs := regKeys1.extract 0 (regKeys1.size - 1)
  match alignModule SynthBioIn.qtype SynthBioState.qtype SynthBioOut.qtype synthBioUnitSpec
      low1.elabBase low1.domains low1.multiClock low1.piBitKeysMsb low1.poBitKeysMsb shortRegs with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "BioModuleCecTest t4c: expected flop count mismatch error"
  IO.println ("  [OK] alignModule negative controls: " ++
    "duplicate PO, extra Impl PO, flop mismatch rejected")
  IO.println "BioModuleCecTest: ALL SYNTHETIC VERIFIED CEC TESTS PASSED."
  return 0

end
