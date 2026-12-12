/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO AXI4-Lite Clock-Domain Crossing Wrapper (`axil_cdc`)

Silicon-configuration Quartz model of `$BIO_EXT/lib/axil_cdc.v`
(`DATA_WIDTH = 32`, `ADDR_WIDTH = 32`, `STRB_WIDTH = 4`), instantiated twice in `bio_bdma`:
- `mem_cdc` (`aclk` → `hclk`, `s_rst = m_rst = ~reset_n`, `clkmode = clocking_mode`): `330` FF.
- `peri_cdc` (`aclk` → `hclk`, `s_rst = m_rst = ~reset_n`, `clkmode = clocking_mode`; RTL port
  `.m_clk(dmaclk)` is tied to `hclk` in the silicon netlist): `330` FF.

### State Accounting (`330` FF = `170` `axil_cdc_wr_inst` + `160` `axil_cdc_rd_inst`)
- `s_clk` domain: `85` (wr) + `80` (rd) = `165` FF (`153` async-clear on `s_rst` + `12` no-reset).
- `m_clk` domain: `85` (wr) + `80` (rd) = `165` FF (`152` async-clear + `1` async-set
  `rd.m_axil_rvalid_reg` on `m_rst` + `12` no-reset).
- Total: `330` FF (`hasNoPadding = true`, `wf = true`), matching `ff_inventory.txt` 1:1.

Write and read channels share `ticks`, `clkmode`, `s_rst`, and `m_rst`, and are otherwise
completely decoupled (`stepCdc_split`, `cdcStateAt_split`), allowing all `CdcWr` and `CdcRd`
reset, payload-stability, FIFO safety, and eventual-delivery theorems to lift directly to
`qAxilCdc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd

public section

/-! ## 1. Per-Domain I/O and Combined State Schemas (`quartz_struct!`) -/

-- Independent two-clock tick enables for `axil_cdc`.
quartz_struct! AxilCdcTicks where
  tick_s_clk : BitVec 1
  tick_m_clk : BitVec 1

-- Slave-domain (`s_clk`) inputs to `axil_cdc` (`s_rst` + full `AxilReq`).
quartz_struct! AxilCdcSIn where
  s_rst : BitVec 1
  s     : AxilReq

-- Master-domain (`m_clk`) inputs to `axil_cdc` (`m_rst` + full `AxilRsp`).
quartz_struct! AxilCdcMIn where
  m_rst : BitVec 1
  m     : AxilRsp

-- Combined input bundle for `qAxilCdc`.
quartz_struct! AxilCdcIn where
  ticks   : AxilCdcTicks
  clkmode : BitVec 2
  s       : AxilCdcSIn
  m       : AxilCdcMIn

-- Combined output bundle for `qAxilCdc` (`s : AxilRsp`, `m : AxilReq`).
quartz_struct! AxilCdcOut where
  s : AxilRsp
  m : AxilReq

-- Combined `axil_cdc` state: `330` FF (`170` wr + `160` rd = `165` `s_clk` + `165` `m_clk`).
quartz_struct! AxilCdcState where
  wr : AxilCdcWrState
  rd : AxilCdcRdState

/-! ## 2. Exact State-Size & Padding-Freedom Lemmas -/

theorem axilCdcState_size : AxilCdcState.qtype.size = 330 := rfl

theorem axilCdc_exact_330_flops :
    AxilCdcWrState.qtype.size = 170 ∧
    AxilCdcRdState.qtype.size = 160 ∧
    AxilCdcWrSDomState.qtype.size + AxilCdcRdSDomState.qtype.size = 165 ∧
    AxilCdcWrMDomState.qtype.size + AxilCdcRdMDomState.qtype.size = 165 ∧
    AxilCdcState.qtype.size = 330 ∧
    AxilCdcState.qtype.wf = true ∧ AxilCdcState.qtype.hasNoPadding = true ∧
    AxilCdcIn.qtype.wf = true ∧ AxilCdcIn.qtype.hasNoPadding = true ∧
    AxilCdcOut.qtype.wf = true ∧ AxilCdcOut.qtype.hasNoPadding = true := by
  decide

/-! ## 3. Pure Moore Outputs, Sequential Module `qAxilCdc` & `.Wf` (`<= std3`) -/

/-- Pure Moore output bundle of `axil_cdc`. -/
@[expose] def axilCdcMooreOut {var fn}
    (st : QExpr var fn AxilCdcState.qtype) : QEExpr var fn AxilCdcOut.qtype :=
  (quartz|
    let st := $st
    let wrOut := $(axilCdcWrMooreOut (quartz| st.wr))
    let rdOut := $(axilCdcRdMooreOut (quartz| st.rd))
    { s := { awready := wrOut.s.awready,
             wready  := wrOut.s.wready,
             b       := wrOut.s.b,
             arready := rdOut.s.arready,
             r       := rdOut.s.r },
      m := { aw     := wrOut.m.aw,
             w      := wrOut.m.w,
             bready := wrOut.m.bready,
             ar     := rdOut.m.ar,
             rready := rdOut.m.rready } })

/-- Step function for `axil_cdc` composing `qAxilCdcWr` and `qAxilCdcRd` via `use`. -/
@[expose] def axilCdcStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair AxilCdcState.qtype AxilCdcIn.qtype)
                (.pair AxilCdcState.qtype AxilCdcOut.qtype) :=
  (quartz|
    use wrFn := qAxilCdcWr
    use rdFn := qAxilCdcRd
    fn step_axil_cdc (arg : .pair AxilCdcState.qtype AxilCdcIn.qtype) :
        .pair AxilCdcState.qtype AxilCdcOut.qtype :=
      let (st, inp) := arg
      let wrIn : AxilCdcWrIn := {
        ticks   := { tick_s_clk := inp.ticks.tick_s_clk, tick_m_clk := inp.ticks.tick_m_clk },
        clkmode := inp.clkmode,
        s       := { s_rst := inp.s.s_rst,
                     s     := { aw := inp.s.s.aw, w := inp.s.s.w, bready := inp.s.s.bready } },
        m       := { m_rst := inp.m.m_rst,
                     m     := { awready := inp.m.m.awready, wready := inp.m.m.wready,
                                b := inp.m.m.b } }
      }
      let rdIn : AxilCdcRdIn := {
        ticks   := { tick_s_clk := inp.ticks.tick_s_clk, tick_m_clk := inp.ticks.tick_m_clk },
        clkmode := inp.clkmode,
        s       := { s_rst := inp.s.s_rst,
                     s     := { ar := inp.s.s.ar, rready := inp.s.s.rready } },
        m       := { m_rst := inp.m.m_rst,
                     m     := { arready := inp.m.m.arready, r := inp.m.m.r } }
      }
      let (wrNext, wrOut) := wrFn((st.wr, wrIn))
      let (rdNext, rdOut) := rdFn((st.rd, rdIn))
      let out : AxilCdcOut := {
        s := { awready := wrOut.s.awready,
               wready  := wrOut.s.wready,
               b       := wrOut.s.b,
               arready := rdOut.s.arready,
               r       := rdOut.s.r },
        m := { aw     := wrOut.m.aw,
               w      := wrOut.m.w,
               bready := wrOut.m.bready,
               ar     := rdOut.m.ar,
               rready := rdOut.m.rready }
      }
      ({ wr := wrNext, rd := rdNext : AxilCdcState }, out))

/-- Canonical Quartz sequential module for `axil_cdc` (`330` FF). -/
@[expose] def qAxilCdc :
    QSeqModule AxilCdcIn.qtype AxilCdcState.qtype AxilCdcOut.qtype :=
  mkSeq "axil_cdc" (fun {var fn} => axilCdcStepFn var fn)

/-- Pure Moore output combinational module for `axil_cdc`. -/
@[expose] def qAxilCdcOut : QCombModule AxilCdcState.qtype AxilCdcOut.qtype :=
  mkCombE "axil_cdc_out" fun st => axilCdcMooreOut (.var st)

/-- Modular well-formedness certificate for `axilCdcStepFn` (`<= std3`). -/
theorem axilCdcStepFn_wf : QFns.Wf axilCdcStepFn := by
  intro var1 var2 fn1 fn2
  dsimp only [axilCdcStepFn]
  refine FastWf.QFnsRel.bindClosed qAxilCdcWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxilCdcRd_wf.1 fun _ _ => ?_
  fast_quartz_wf

/-- Well-formedness certificate for `qAxilCdc` (`<= std3`). -/
theorem qAxilCdc_wf : qAxilCdc.Wf :=
  ⟨axilCdcStepFn_wf, QSeqModule.wf_bads_nil⟩

/-- Well-formedness certificate for `qAxilCdcOut` (`<= std3`). -/
theorem qAxilCdcOut_wf : qAxilCdcOut.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qAxilCdcOut, mkCombE]
  fast_quartz_wf

/-- Single-domain `s_clk` step helper (`tick_s_clk = 1`, `tick_m_clk = 0`). -/
@[expose] def stepAxilCdcSClk (st : AxilCdcState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcSIn.qtype.interp) (mIn : AxilCdcMIn.qtype.interp) :
    AxilCdcState.qtype.interp × AxilCdcOut.qtype.interp :=
  qAxilCdc.stepFn st ((1#1, 0#1, ()), clkmode, sIn, mIn, ())

/-- Single-domain `m_clk` step helper (`tick_s_clk = 0`, `tick_m_clk = 1`). -/
@[expose] def stepAxilCdcMClk (st : AxilCdcState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcSIn.qtype.interp) (mIn : AxilCdcMIn.qtype.interp) :
    AxilCdcState.qtype.interp × AxilCdcOut.qtype.interp :=
  qAxilCdc.stepFn st ((0#1, 1#1, ()), clkmode, sIn, mIn, ())

/-! ## 4. Structural Decoupling & Full-CDC Safety, Stability, and Delivery Theorems (`<= std3`) -/

/-- Typed wrapper for `qAxilCdc.stepFn`. -/
@[expose] def stepCdc (st : AxilCdcState) (inp : AxilCdcIn) :
    AxilCdcState × AxilCdcOut :=
  let r := qAxilCdc.stepFn st.toQ inp.toQ
  (AxilCdcState.ofQ r.1, AxilCdcOut.ofQ r.2)

/-- Typed state at cycle `n` along input trace `tr : Nat → AxilCdcIn`. -/
@[expose] def cdcStateAt (s0 : AxilCdcState) (tr : Nat → AxilCdcIn) : Nat → AxilCdcState
  | 0 => s0
  | n + 1 => (stepCdc (cdcStateAt s0 tr n) (tr n)).1

/-- Typed output at cycle `n` along input trace `tr : Nat → AxilCdcIn`. -/
@[expose] def cdcOutAt (s0 : AxilCdcState) (tr : Nat → AxilCdcIn) (n : Nat) : AxilCdcOut :=
  (stepCdc (cdcStateAt s0 tr n) (tr n)).2

/-- Extract the write-channel input slice from `AxilCdcIn`. -/
@[expose] def cdcWrInOf (inp : AxilCdcIn) : AxilCdcWrIn :=
  { ticks   := { tick_s_clk := inp.ticks.tick_s_clk, tick_m_clk := inp.ticks.tick_m_clk },
    clkmode := inp.clkmode,
    s       := { s_rst := inp.s.s_rst,
                 s     := { aw := inp.s.s.aw, w := inp.s.s.w, bready := inp.s.s.bready } },
    m       := { m_rst := inp.m.m_rst,
                 m     := { awready := inp.m.m.awready, wready := inp.m.m.wready,
                            b := inp.m.m.b } } }

/-- Extract the read-channel input slice from `AxilCdcIn`. -/
@[expose] def cdcRdInOf (inp : AxilCdcIn) : AxilCdcRdIn :=
  { ticks   := { tick_s_clk := inp.ticks.tick_s_clk, tick_m_clk := inp.ticks.tick_m_clk },
    clkmode := inp.clkmode,
    s       := { s_rst := inp.s.s_rst,
                 s     := { ar := inp.s.s.ar, rready := inp.s.s.rready } },
    m       := { m_rst := inp.m.m_rst,
                 m     := { arready := inp.m.m.arready, r := inp.m.m.r } } }

/-- Combine write-channel and read-channel outputs into `AxilCdcOut`. -/
@[expose] def cdcOutOf (wo : AxilCdcWrOut) (ro : AxilCdcRdOut) : AxilCdcOut :=
  { s := { awready := wo.s.awready, wready := wo.s.wready, b := wo.s.b,
           arready := ro.s.arready, r := ro.s.r },
    m := { aw := wo.m.aw, w := wo.m.w, bready := wo.m.bready,
           ar := ro.m.ar, rready := ro.m.rready } }

/-- Pure Moore output of `axil_cdc`. -/
@[expose] def cdcOut (st : AxilCdcState) : AxilCdcOut :=
  cdcOutOf (wrOut st.wr) (rdOut st.rd)

/-- **Exact write/read channel decoupling:** one step of `qAxilCdc` decomposes identically into
independent steps of `qAxilCdcWr` (`170` FF) and `qAxilCdcRd` (`160` FF). -/
theorem stepCdc_split (st : AxilCdcState) (inp : AxilCdcIn) :
    stepCdc st inp =
      ({ wr := (stepCdcWr st.wr (cdcWrInOf inp)).1,
         rd := (stepCdcRd st.rd (cdcRdInOf inp)).1 },
       cdcOutOf (stepCdcWr st.wr (cdcWrInOf inp)).2 (stepCdcRd st.rd (cdcRdInOf inp)).2) := by
  dsimp only [stepCdc, stepCdcWr, stepCdcRd, QSeqModule.stepFn, qAxilCdc, mkSeq, axilCdcStepFn]
  rw [bindQFns_interp, bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    AxilCdcState.qtype, AxilCdcOut.qtype, AxilCdcWrIn.qtype, AxilCdcWrTicks.qtype,
    AxilCdcWrSIn.qtype, AxilCdcWrMIn.qtype, AxilCdcRdIn.qtype, AxilCdcRdTicks.qtype,
    AxilCdcRdSIn.qtype, AxilCdcRdMIn.qtype, AxilReq.qtype, AxilRsp.qtype,
    AxilWrReq.qtype, AxilWrRsp.qtype, AxilRdReq.qtype, AxilRdRsp.qtype,
    AxilAddr.qtype, AxilW.qtype, AxilB.qtype, AxilR.qtype,
    AxilCdcState.toQ, AxilCdcIn.toQ, AxilCdcTicks.toQ, AxilCdcSIn.toQ, AxilCdcMIn.toQ,
    AxilReq.toQ, AxilRsp.toQ, AxilAddr.toQ, AxilW.toQ, AxilB.toQ, AxilR.toQ,
    AxilCdcWrIn.toQ, AxilCdcWrTicks.toQ, AxilCdcWrSIn.toQ, AxilCdcWrMIn.toQ,
    AxilWrReq.toQ, AxilWrRsp.toQ,
    AxilCdcRdIn.toQ, AxilCdcRdTicks.toQ, AxilCdcRdSIn.toQ, AxilCdcRdMIn.toQ,
    AxilRdReq.toQ, AxilRdRsp.toQ,
    AxilCdcState.ofQ, AxilCdcOut.ofQ, AxilCdcWrOut.ofQ, AxilCdcRdOut.ofQ,
    AxilReq.ofQ, AxilRsp.ofQ, AxilWrReq.ofQ, AxilWrRsp.ofQ, AxilRdReq.ofQ, AxilRdRsp.ofQ,
    AxilAddr.ofQ, AxilW.ofQ, AxilB.ofQ, AxilR.ofQ,
    cdcWrInOf, cdcRdInOf, cdcOutOf]
  rfl

/-- Trace-level decoupling: `cdcStateAt` projects identically onto `cdcWrStateAt` and
`cdcRdStateAt`. -/
theorem cdcStateAt_split (s0 : AxilCdcState) (tr : Nat → AxilCdcIn) (n : Nat) :
    (cdcStateAt s0 tr n).wr = cdcWrStateAt s0.wr (fun k => cdcWrInOf (tr k)) n ∧
    (cdcStateAt s0 tr n).rd = cdcRdStateAt s0.rd (fun k => cdcRdInOf (tr k)) n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    dsimp only [cdcStateAt, cdcWrStateAt, cdcRdStateAt]
    rw [stepCdc_split, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- `cdcStateAt` agrees with `qAxilCdc.stateAt` under `toQ`/`ofQ`. -/
theorem cdcStateAt_toQ (s0 : AxilCdcState) (tr : Nat → AxilCdcIn) (n : Nat) :
    (cdcStateAt s0 tr n).toQ = qAxilCdc.stateAt s0.toQ (fun k => (tr k).toQ) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [cdcStateAt, stepCdc, QSeqModule.stateAt]
    rw [AxilCdcState.toQ_ofQ, ih]

/-- Combined 4-phase invariant for `axil_cdc`. -/
@[expose] def CdcInv (mode : BitVec 2) (st : AxilCdcState) (wPh : WrPhase) (rPh : RdPhase) : Prop :=
  CdcWrInv mode st.wr wPh ∧ CdcRdInv mode st.rd rPh

/-- Combined single-step protocol compliance for `axil_cdc`. -/
@[expose] def CdcStepOk (mode : BitVec 2) (st : AxilCdcState) (inp : AxilCdcIn) : Prop :=
  WrStepOk mode st.wr (cdcWrInOf inp) ∧ RdStepOk mode st.rd (cdcRdInOf inp)

/-- **Full-CDC reset + synchronizer-flush reachability (`330` FF):**
from ANY arbitrary state `st0`, holding `s_rst = 1, m_rst = 1, clkmode = mode` across 3 ticks
reaches `CdcInv mode st3 (.idle none) (.idle none)`. -/
theorem cdc_reset_reaches_inv (st0 : AxilCdcState) (mode : BitVec 2)
    (sReq : AxilReq) (mRsp : AxilRsp) :
    let rstIn : AxilCdcIn :=
      { ticks := { tick_s_clk := 1#1, tick_m_clk := 1#1 },
        clkmode := mode,
        s := { s_rst := 1#1, s := sReq },
        m := { m_rst := 1#1, m := mRsp } }
    let st1 := (stepCdc st0 rstIn).1
    let st2 := (stepCdc st1 rstIn).1
    let st3 := (stepCdc st2 rstIn).1
    CdcInv mode st3 (.idle none) (.idle none) ∧
    (cdcOut st3).s.awready = 1#1 ∧
    (cdcOut st3).s.wready = 1#1 ∧
    (cdcOut st3).s.arready = 1#1 ∧
    (cdcOut st3).s.b.valid = 0#1 ∧
    (cdcOut st3).s.r.valid = 0#1 ∧
    (cdcOut st3).m.rready = 0#1 ∧
    (cdcOut st3).m.bready = 1#1 := by
  dsimp only
  rw [stepCdc_split, stepCdc_split, stepCdc_split]
  dsimp only [CdcInv, cdcOut, cdcOutOf]
  have hw := cdcWr_reset_reaches_inv st0.wr mode
    { aw := sReq.aw, w := sReq.w, bready := sReq.bready }
    { awready := mRsp.awready, wready := mRsp.wready, b := mRsp.b }
  have hr := cdcRd_reset_reaches_inv st0.rd mode
    { ar := sReq.ar, rready := sReq.rready }
    { arready := mRsp.arready, r := mRsp.r }
  exact ⟨⟨hw.1, hr.1⟩, hw.2.1, hw.2.2.1, hr.2.1, hw.2.2.2.1, hr.2.2.1, hr.2.2.2.2,
    hw.2.2.2.2.2.2⟩

/-- **Full-CDC trace safety across all 5 AXI4-Lite channels (`AW`, `W`, `B`, `AR`, `R`):**
along ANY compliant trace starting from `CdcInv mode s0 (.idle none) (.idle none)`, every
delivered `m_aw`, `m_w`, `s_b`, `m_ar`, `s_r` sequence is the exact FIFO prefix of its
corresponding accepted sequence with at most 1 transaction per channel in flight. -/
theorem cdc_trace_safety (mode : BitVec 2) (s0 : AxilCdcState) (tr : Nat → AxilCdcIn)
    (hInit : CdcInv mode s0 (.idle none) (.idle none))
    (hOk : ∀ t, CdcStepOk mode (cdcStateAt s0 tr t) (tr t)) (n : Nat) :
    let wTr := fun k => cdcWrInOf (tr k)
    let rTr := fun k => cdcRdInOf (tr k)
    let wPh := wrPhaseAt mode s0.wr wTr (.idle none) n
    let rPh := rdPhaseAt mode s0.rd rTr (.idle none) n
    CdcInv mode (cdcStateAt s0 tr n) wPh rPh ∧
    CdcWr.eventHist sAwEvent s0.wr wTr n = CdcWr.eventHist mAwEvent s0.wr wTr n ++ wPh.pendingAw ∧
    CdcWr.eventHist sWEvent  s0.wr wTr n = CdcWr.eventHist mWEvent  s0.wr wTr n ++ wPh.pendingW ∧
    CdcWr.eventHist mBEvent  s0.wr wTr n = CdcWr.eventHist sBEvent  s0.wr wTr n ++ wPh.pendingB ∧
    CdcRd.eventHist sArEvent s0.rd rTr n = CdcRd.eventHist mArEvent s0.rd rTr n ++ rPh.pendingReq ∧
    CdcRd.eventHist mREvent  s0.rd rTr n =
      CdcRd.eventHist sREvent s0.rd rTr n ++ rPh.pendingRsp := by
  have hWrOk : ∀ t, WrStepOk mode (cdcWrStateAt s0.wr (fun k => cdcWrInOf (tr k)) t)
      (cdcWrInOf (tr t)) := fun t => by
    have := (hOk t).1
    rwa [(cdcStateAt_split s0 tr t).1] at this
  have hRdOk : ∀ t, RdStepOk mode (cdcRdStateAt s0.rd (fun k => cdcRdInOf (tr k)) t)
      (cdcRdInOf (tr t)) := fun t => by
    have := (hOk t).2
    rwa [(cdcStateAt_split s0 tr t).2] at this
  have ⟨hwInv, hAw, hW, hB⟩ := cdcWr_trace_safety mode s0.wr _ hInit.1 hWrOk n
  have ⟨hrInv, hAr, hR⟩ := cdcRd_trace_safety mode s0.rd _ hInit.2 hRdOk n
  have ⟨hEqW, hEqR⟩ := cdcStateAt_split s0 tr n
  exact ⟨⟨by rwa [hEqW], by rwa [hEqR]⟩, hAw, hW, hB, hAr, hR⟩

/-- **Full-CDC payload stability:** from any reachable state `CdcInv`, no cross-domain payload
register in either the write or read channel can change on a cycle where the opposite clock
domain samples it. -/
theorem cdc_payload_stable_on_sample (mode : BitVec 2) (st : AxilCdcState) (inp : AxilCdcIn)
    (wPh : WrPhase) (rPh : RdPhase)
    (hInv : CdcInv mode st wPh rPh) (hOk : CdcStepOk mode st inp) :
    (inp.ticks.tick_m_clk = 1#1 → st.wr.mDom.m_state_reg = 0#2 →
      CdcWr.syncTap st.wr.mDom.s_clkmode_1 st.wr.mDom.s_flag_sync_reg_2
        st.wr.mDom.s_flag_sync_reg_1 st.wr.sDom.s_flag_reg = 1#1 →
      (stepCdc st inp).1.wr.sDom.s_axil_awaddr_reg = st.wr.sDom.s_axil_awaddr_reg ∧
      (stepCdc st inp).1.wr.sDom.s_axil_awprot_reg = st.wr.sDom.s_axil_awprot_reg ∧
      (stepCdc st inp).1.wr.sDom.s_axil_wdata_reg  = st.wr.sDom.s_axil_wdata_reg ∧
      (stepCdc st inp).1.wr.sDom.s_axil_wstrb_reg  = st.wr.sDom.s_axil_wstrb_reg) ∧
    (inp.ticks.tick_s_clk = 1#1 → st.wr.sDom.s_state_reg = 1#2 →
      CdcWr.syncTap st.wr.sDom.m_clkmode_1 st.wr.sDom.m_flag_sync_reg_2
        st.wr.sDom.m_flag_sync_reg_1 st.wr.mDom.m_flag_reg = 1#1 →
      (stepCdc st inp).1.wr.mDom.m_axil_bresp_reg = st.wr.mDom.m_axil_bresp_reg) ∧
    (inp.ticks.tick_m_clk = 1#1 → st.rd.mDom.m_state_reg = 0#2 →
      CdcRd.syncTap st.rd.mDom.s_clkmode_1 st.rd.mDom.s_flag_sync_reg_2
        st.rd.mDom.s_flag_sync_reg_1 st.rd.sDom.s_flag_reg = 1#1 →
      (stepCdc st inp).1.rd.sDom.s_axil_araddr_reg = st.rd.sDom.s_axil_araddr_reg ∧
      (stepCdc st inp).1.rd.sDom.s_axil_arprot_reg = st.rd.sDom.s_axil_arprot_reg) ∧
    (inp.ticks.tick_s_clk = 1#1 → st.rd.sDom.s_state_reg = 1#2 →
      CdcRd.syncTap st.rd.sDom.m_clkmode_1 st.rd.sDom.m_flag_sync_reg_2
        st.rd.sDom.m_flag_sync_reg_1 st.rd.mDom.m_flag_reg = 1#1 →
      (stepCdc st inp).1.rd.mDom.m_axil_rdata_reg = st.rd.mDom.m_axil_rdata_reg ∧
      (stepCdc st inp).1.rd.mDom.m_axil_rresp_reg = st.rd.mDom.m_axil_rresp_reg) := by
  rw [stepCdc_split]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm hst htap
    have h := cdcWr_req_payload_stable_on_sample mode st.wr (cdcWrInOf inp) wPh
      hInv.1 hOk.1 hm ⟨hst, htap⟩
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro hs hst htap
    exact (cdcWr_rsp_payload_stable_on_sample mode st.wr (cdcWrInOf inp) wPh
      hInv.1 hOk.1 hs ⟨hst, htap⟩).1
  · intro hm hst htap
    have h := cdcRd_req_payload_stable_on_sample mode st.rd (cdcRdInOf inp) rPh
      hInv.2 hOk.2 hm ⟨hst, htap⟩
    exact ⟨h.1, h.2.1⟩
  · intro hs hst htap
    have h := cdcRd_rsp_payload_stable_on_sample mode st.rd (cdcRdInOf inp) rPh
      hInv.2 hOk.2 hs ⟨hst, htap⟩
    exact ⟨h.1, h.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
