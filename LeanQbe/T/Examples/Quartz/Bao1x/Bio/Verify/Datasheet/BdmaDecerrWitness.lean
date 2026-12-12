/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation

/-!
# Baochip-1x BIO Layer L4: End-to-End BDMA `DECERR` & Conservation Non-Vacuity Witnesses
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness`)

Constructs concrete, infinite-horizon traces `bdmaDecerrRdTr` (core 0 unmapped read at
`0x2000_0000`) and `bdmaDecerrWrTr` (core 0 unmapped write at `0x2000_0004`) over the **actual
composed `stepBdmaSys` / `bdmaSysStateAt` / `bdmaSysOutAt` transition system** starting from
`bdmaDecerrInit`:

1. **`bdma_unmapped_decerr_witness`** (`<= std3`):
   - Explicitly discharges **every** hypothesis of `bdma_crossbar_window_and_decerr_trace`
     (Part 2a on `bdmaDecerrWrTr` and Part 2b on `bdmaDecerrRdTr`, including `∀ k, out.s.r.valid =
     1#1 → (xbarInAt k).s.rready = 1#1` for ALL `k : Nat` via a cycle-8 exact fixed point!).
   - Exhibits concrete cycle `t = 5` `DECERR` responses on the **actual `bdmaSysOutAt` trace**:
     - Read: `s.r = { data := 0#32, resp := axilRespDecerr, valid := 1#1 }` at cycle `5`,
       `adapterOut.mem.mem_ready = 1#1` at cycle `6`, and `arb.dma_active = 0#1` with
       **`(xbarInAt ... 7).s.rready = 0#1`** at cycle `7`.
     - Write: `s.b = { resp := axilRespDecerr, valid := 1#1 }` at cycle `5`, `mem_ready = 1#1` at
       cycle `6`, `arb.dma_active = 0#1` at cycle `7`, and **`∀ k, (xbarInAt ... k).s.rready = 0`**.
2. **`bdma_conservation_nonvacuous_witness`** (`<= std3`):
   - Explicitly discharges **all 15 hypotheses** of `bdma_crossbar_and_cdc_conservation_trace` on
     BOTH `(bdmaDecerrInit, bdmaDecerrRdTr)` and `(bdmaDecerrInit, bdmaDecerrWrTr)` for all `k`,
     witnessing `1`-to-`1` completed handshakes (`AR`/`R` = `1`, `AW`/`W`/`w_drop`/`B` = `1`) on
     the actual `bdmaSysStateAt` / `bdmaSysOutAt` traces.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation

public section

/-! ## 1. Idle `axil_cdc` Invariant (`CdcIdle0`) & Pure `aclk` Step Bridge -/

/-- Canonical post-reset idle state of `axil_cdc` (`clkmode = 0#2`). -/
@[expose] def cdcIdleReset : AxilCdcState :=
  { wr :=
      { sDom := { s_state_reg := 0#2, s_flag_reg := 0#1, s_axil_awaddr_reg := 0#32,
                  s_axil_awprot_reg := 0#3, s_axil_awvalid_reg := 0#1, s_axil_wdata_reg := 0#32,
                  s_axil_wstrb_reg := 0#4, s_axil_wvalid_reg := 0#1, s_axil_bresp_reg := 0#2,
                  s_axil_bvalid_reg := 0#1, m_flag_sync_reg_1 := 0#1, m_flag_sync_reg_2 := 0#1,
                  m_clkmode_0 := 0#2, m_clkmode_1 := 0#2 }
      , mDom := { m_state_reg := 0#2, m_flag_reg := 0#1, m_axil_awaddr_reg := 0#32,
                  m_axil_awprot_reg := 0#3, m_axil_awvalid_reg := 0#1, m_axil_wdata_reg := 0#32,
                  m_axil_wstrb_reg := 0#4, m_axil_wvalid_reg := 0#1, m_axil_bresp_reg := 0#2,
                  m_axil_bvalid_reg := 0#1, s_flag_sync_reg_1 := 0#1, s_flag_sync_reg_2 := 0#1,
                  s_clkmode_0 := 0#2, s_clkmode_1 := 0#2 } }
  , rd :=
      { sDom := { s_state_reg := 0#2, s_flag_reg := 0#1, s_axil_araddr_reg := 0#32,
                  s_axil_arprot_reg := 0#3, s_axil_arvalid_reg := 0#1, s_axil_rdata_reg := 0#32,
                  s_axil_rresp_reg := 0#2, s_axil_rvalid_reg := 0#1, m_flag_sync_reg_1 := 0#1,
                  m_flag_sync_reg_2 := 0#1, m_clkmode_0 := 0#2, m_clkmode_1 := 0#2 }
      , mDom := { m_state_reg := 0#2, m_flag_reg := 0#1, m_axil_araddr_reg := 0#32,
                  m_axil_arprot_reg := 0#3, m_axil_arvalid_reg := 0#1, m_axil_rdata_reg := 0#32,
                  m_axil_rresp_reg := 0#2, m_axil_rvalid_reg := 1#1, s_flag_sync_reg_1 := 0#1,
                  s_flag_sync_reg_2 := 0#1, s_clkmode_0 := 0#2, s_clkmode_1 := 0#2 } } }

/-- Idle-CDC predicate matching `cdcIdleReset` on all control/valid/flag/sync/clkmode/mDom fields
while leaving the 6 unused `sDom` payload staging registers unconstrained. -/
private def CdcIdle0 (st : AxilCdcState) : Prop :=
  st.wr.sDom.s_state_reg = 0#2 ∧ st.wr.sDom.s_flag_reg = 0#1 ∧
  st.wr.sDom.s_axil_awvalid_reg = 0#1 ∧ st.wr.sDom.s_axil_wvalid_reg = 0#1 ∧
  st.wr.sDom.s_axil_bresp_reg = 0#2 ∧ st.wr.sDom.s_axil_bvalid_reg = 0#1 ∧
  st.wr.sDom.m_flag_sync_reg_1 = 0#1 ∧ st.wr.sDom.m_flag_sync_reg_2 = 0#1 ∧
  st.wr.sDom.m_clkmode_0 = 0#2 ∧ st.wr.sDom.m_clkmode_1 = 0#2 ∧
  st.wr.mDom = cdcIdleReset.wr.mDom ∧
  st.rd.sDom.s_state_reg = 0#2 ∧ st.rd.sDom.s_flag_reg = 0#1 ∧
  st.rd.sDom.s_axil_arvalid_reg = 0#1 ∧ st.rd.sDom.s_axil_rdata_reg = 0#32 ∧
  st.rd.sDom.s_axil_rresp_reg = 0#2 ∧ st.rd.sDom.s_axil_rvalid_reg = 0#1 ∧
  st.rd.sDom.m_flag_sync_reg_1 = 0#1 ∧ st.rd.sDom.m_flag_sync_reg_2 = 0#1 ∧
  st.rd.sDom.m_clkmode_0 = 0#2 ∧ st.rd.sDom.m_clkmode_1 = 0#2 ∧
  st.rd.mDom = cdcIdleReset.rd.mDom

private theorem cdcIdleReset_is_idle0 : CdcIdle0 cdcIdleReset := by
  simp [CdcIdle0, cdcIdleReset]

private theorem cdcIdleReset_inv : CdcInv 0#2 cdcIdleReset (.idle none) (.idle none) := by
  simp [cdcIdleReset, CdcInv, CdcWrInv, CdcRdInv,
        CdcWr.ClkModeSettled, CdcRd.ClkModeSettled,
        CdcWr.SBMatches, CdcRd.SRspMatches, CdcWr.SyncLow, CdcRd.SyncLow]

private theorem cdcIdle0_out_s {st : AxilCdcState} (h : CdcIdle0 st) :
    (cdcOut st).s = defaultAxilRsp := by
  rcases h with ⟨_, _, h1, h2, h3, h4, _, _, _, _, _, _, _, h5, h6, h7, h8, _, _, _, _, _⟩
  simp [cdcOut, cdcOutOf, wrOut, rdOut, defaultAxilRsp, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem cdcIdle0_step_idle {st : AxilCdcState} (h : CdcIdle0 st) (inp : AxilCdcIn)
    (htS : inp.ticks.tick_s_clk = 1#1) (htM : inp.ticks.tick_m_clk = 0#1)
    (hMode : inp.clkmode = 0#2) (hSRst : inp.s.s_rst = 0#1) (hMRst : inp.m.m_rst = 0#1)
    (hAw : inp.s.s.aw.valid = 0#1) (hW : inp.s.s.w.valid = 0#1) (hAr : inp.s.s.ar.valid = 0#1) :
    CdcIdle0 (stepCdc st inp).1 := by
  rcases h with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, wm,
                 r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm⟩
  rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec]
  simp [CdcIdle0, cdcWrInOf, cdcRdInOf, wrSNext, wrMNext, rdSNext, rdMNext,
        CdcWr.syncTap, CdcRd.syncTap, cdcIdleReset,
        w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, wm,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm,
        htS, htM, hMode, hSRst, hMRst, hAw, hW, hAr]

/-- Pure Lean core-0 single-step spec of `qDmaArbGlue`. -/
@[expose] def dmaArbCore0Pure (act dr : BitVec 1) (mv : BitVec 4)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) : DmaArbState × DmaArbOut :=
  let nextAct : BitVec 1 :=
    if act == 0#1 then (if mv == 1#4 then 1#1 else 0#1) else if dr == 1#1 then 0#1 else 1#1
  let av : BitVec 1 := if act == 1#1 && mv == 1#4 then 1#1 else 0#1
  ({ dma_owner := 0#2, dma_active := nextAct },
   { dma_owner := 0#2, dma_active := act, adapter_mem_valid := av, adapter_mem_instr := 0#1,
     adapter_mem_addr := addr, adapter_mem_wdata := wdata, adapter_mem_wstrb := wstrb })

private theorem dmaArb_step_core0 (act dr : BitVec 1) (mv : BitVec 4)
    (addr wdata : BitVec 32) (wstrb : BitVec 4)
    (hReq : (mv = 0#4 ∧ addr = 0#32 ∧ wdata = 0#32 ∧ wstrb = 0#4) ∨
            (mv = 1#4 ∧ addr = 0x20000000#32 ∧ wdata = 0#32 ∧ wstrb = 0#4) ∨
            (mv = 1#4 ∧ addr = 0x20000004#32 ∧ wdata = 0xDEADBEEF#32 ∧ wstrb = 0xF#4)) :
    let st : DmaArbState := { dma_owner := 0#2, dma_active := act }
    let inp : DmaArbIn :=
      { reset_n := 1#1, mem_valid := mv, mem_ready := 0#4, ext_addr := mv, mem_instr := 0#4,
        mem_addr := .cons addr (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil))),
        mem_wdata := .cons wdata (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil))),
        mem_wstrb := .cons wstrb (.cons 0#4 (.cons 0#4 (.cons 0#4 .nil))),
        dma_ready := dr }
    let res := qDmaArbGlue.stepFn st.toQ inp.toQ
    let p := dmaArbCore0Pure act dr mv addr wdata wstrb
    DmaArbState.ofQ res.1 = p.1 ∧ DmaArbOut.ofQ res.2 = p.2 := by
  have hb : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
  rcases hReq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hb act with rfl | rfl <;> rcases hb dr with rfl | rfl <;>
    exact ⟨by dsimp only [dmaArbCore0Pure, DmaArbState.ofQ]; congr 1 <;> decide,
           by dsimp only [dmaArbCore0Pure, DmaArbOut.ofQ]; congr 1 <;> decide⟩

/-- Compact 3-module `aclk`-domain BDMA state (`DmaArbGlue` + `PicoAxilAdapter` + `Crossbar`). -/
structure BdmaCore3 where
  arb     : DmaArbState
  adapter : PicoAxilAdapterState
  xbar    : CrossbarState

/-- Core-0 active `BdmaSysIn` (`tick_aclk = 1, tick_pclk = 0, tick_hclk = 0, reset_n = 1`). -/
@[expose] def mkCore0BdmaIn (mv : BitVec 4) (addr wdata : BitVec 32) (wstrb : BitVec 4) :
    BdmaSysIn :=
  { tick_pclk := 0#1, tick_aclk := 1#1, tick_hclk := 0#1, reset_n := 1#1
  , sfrIn := { defaultMainSfrIn with resetn := 1#1 }
  , mem_valid := mv, mem_ready := 0#4, ext_addr := mv, mem_instr := 0#4
  , mem_addr := .cons addr (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil)))
  , mem_wdata := .cons wdata (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil)))
  , mem_wstrb := .cons wstrb (.cons 0#4 (.cons 0#4 (.cons 0#4 .nil)))
  , axim_rsp := defaultAxilRsp, peri_rsp := defaultAxilRsp }

/-- Pure Lean single-cycle `aclk` evaluator matching `stepBdmaSys` on core-0 unmapped traffic. -/
@[expose] def pureStepBdmaAclk (c : BdmaCore3) (mv : BitVec 4) (addr wdata : BitVec 32)
    (wstrb : BitVec 4) : BdmaCore3 × CrossbarIn × CrossbarOut × PicoAxilAdapterOut :=
  let arbP := dmaArbCore0Pure c.arb.dma_active c.adapter.mem_ready_reg mv addr wdata wstrb
  let memReq : PicoMemReq :=
    { mem_valid := arbP.2.adapter_mem_valid, mem_instr := arbP.2.adapter_mem_instr,
      mem_addr := arbP.2.adapter_mem_addr, mem_wdata := arbP.2.adapter_mem_wdata,
      mem_wstrb := arbP.2.adapter_mem_wstrb }
  let probeIn : PicoAxilAdapterIn :=
    { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
      mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
      mem_axi_rdata := 0#32, mem := memReq }
  let xIn : CrossbarIn :=
    { rst := 0#1, s := (adapterStepSpec c.adapter probeIn).2.axi,
      m0 := defaultAxilRsp, m1 := defaultAxilRsp }
  let xRes := crossbarStepSpec c.xbar xIn
  let adIn : PicoAxilAdapterIn :=
    { resetn := 1#1, mem_axi_awready := xRes.2.s.awready, mem_axi_wready := xRes.2.s.wready,
      mem_axi_bvalid := xRes.2.s.b.valid, mem_axi_arready := xRes.2.s.arready,
      mem_axi_rvalid := xRes.2.s.r.valid, mem_axi_rdata := xRes.2.s.r.data, mem := memReq }
  let adRes := adapterStepSpec c.adapter adIn
  ({ arb := arbP.1, adapter := adRes.1, xbar := xRes.1 }, xIn, xRes.2, adRes.2)

private theorem qCrossbar_step_eq_spec (st : CrossbarState) (inp : CrossbarIn) :
    let res := qCrossbar.stepFn st.toQ inp.toQ
    (CrossbarState.ofQ res.1, CrossbarOut.ofQ res.2) = crossbarStepSpec st inp := by
  have hD := qCrossbar_step_decomposes st inp
  have hW := qCrossbarWr_step_eq st.wr (crossbarInToWr inp)
  have hR := qCrossbarRd_step_eq st.rd (crossbarInToRd inp)
  have hW1 := congrArg Prod.fst hW; have hW2 := congrArg Prod.snd hW
  have hR1 := congrArg Prod.fst hR; have hR2 := congrArg Prod.snd hR
  dsimp only [crossbarStepSpec] at hD hW1 hW2 hR1 hR2 ⊢
  rw [hD.1, hD.2, hW1, hW2, hR1, hR2]

/-- Matching relation between full `BdmaSysState` and compact `BdmaCore3` with idle CDCs. -/
private def BdmaMatchesCore3 (sfr0 : MainSfrState) (c : BdmaCore3) (st : BdmaSysState) : Prop :=
  st.sfr = sfr0 ∧ st.arb = c.arb ∧ st.adapter = c.adapter ∧ st.xbar = c.xbar ∧
  CdcIdle0 st.memCdc ∧ CdcIdle0 st.periCdc

private theorem stepBdmaSys_matchesCore3 (sfr0 : MainSfrState) (c : BdmaCore3) (st : BdmaSysState)
    (mv : BitVec 4) (addr wdata : BitVec 32) (wstrb : BitVec 4)
    (hReq : (mv = 0#4 ∧ addr = 0#32 ∧ wdata = 0#32 ∧ wstrb = 0#4) ∨
            (mv = 1#4 ∧ addr = 0x20000000#32 ∧ wdata = 0#32 ∧ wstrb = 0#4) ∨
            (mv = 1#4 ∧ addr = 0x20000004#32 ∧ wdata = 0xDEADBEEF#32 ∧ wstrb = 0xF#4))
    (hMatch : BdmaMatchesCore3 sfr0 c st) (hOwn0 : c.arb.dma_owner = 0#2)
    (hClk0 : sfr0.coreFifo.config.extractLsb' 8 2 = 0#2)
    (hNoM :
      let xOut := (pureStepBdmaAclk c mv addr wdata wstrb).2.2.1
      xOut.m0.aw.valid = 0#1 ∧ xOut.m0.w.valid = 0#1 ∧ xOut.m0.ar.valid = 0#1 ∧
      xOut.m1.aw.valid = 0#1 ∧ xOut.m1.w.valid = 0#1 ∧ xOut.m1.ar.valid = 0#1) :
    let inp := mkCore0BdmaIn mv addr wdata wstrb
    let p := pureStepBdmaAclk c mv addr wdata wstrb
    let r := stepBdmaSys st inp
    BdmaMatchesCore3 sfr0 p.1 r.1 ∧
    r.2.xbarOut = p.2.2.1 ∧
    r.2.adapterOut = p.2.2.2 ∧
    r.2.sfrOut.clockingMode = 0#2 ∧
    (let arbIn : DmaArbIn :=
       { reset_n := inp.reset_n, mem_valid := inp.mem_valid, mem_ready := inp.mem_ready,
         ext_addr := inp.ext_addr, mem_instr := inp.mem_instr, mem_addr := inp.mem_addr,
         mem_wdata := inp.mem_wdata, mem_wstrb := inp.mem_wstrb,
         dma_ready := st.adapter.mem_ready_reg }
     let arbOut := DmaArbOut.ofQ (qDmaArbGlue.stepFn st.arb.toQ arbIn.toQ).2
     let memReq : PicoMemReq :=
       { mem_valid := arbOut.adapter_mem_valid, mem_instr := arbOut.adapter_mem_instr,
         mem_addr := arbOut.adapter_mem_addr, mem_wdata := arbOut.adapter_mem_wdata,
         mem_wstrb := arbOut.adapter_mem_wstrb }
     let probeIn : PicoAxilAdapterIn :=
       { resetn := inp.reset_n, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
         mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
         mem_axi_rdata := 0#32, mem := memReq }
     ({ rst := BitVec.ofBool (inp.reset_n == 0#1)
      , s := (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn st.adapter.toQ probeIn.toQ).2).axi
      , m0 := (cdcOut st.periCdc).s, m1 := (cdcOut st.memCdc).s } : CrossbarIn) = p.2.1) := by
  rcases hMatch with ⟨hSfrEq, hArbEq, hAdEq0, hXbEq0, hMemI, hPeriI⟩
  cases st with | mk sfr arb adapter xbar memCdc periCdc =>
  dsimp only at hSfrEq hArbEq hAdEq0 hXbEq0 hMemI hPeriI
  cases hSfrEq; cases hArbEq; cases hAdEq0; cases hXbEq0
  cases c with | mk arb' adapter' xbar' =>
  cases arb' with | mk own act =>
  dsimp only at hOwn0; subst hOwn0
  let inp := mkCore0BdmaIn mv addr wdata wstrb
  have hSfr := mainSfrOut_filter_fields sfr0 { inp.sfrIn with resetn := 1#1 }
  have hClk : (MainSfrOut.ofQ (qBioMainSfrBank.stepFn sfr0.toQ
      ({ inp.sfrIn with resetn := 1#1 } : MainSfrIn).toQ).2).clockingMode = 0#2 :=
    hSfr.2.2.2.2.trans hClk0
  have hArb := dmaArb_step_core0 act adapter'.mem_ready_reg mv addr wdata wstrb hReq
  let arbP := dmaArbCore0Pure act adapter'.mem_ready_reg mv addr wdata wstrb
  let memReq : PicoMemReq :=
    { mem_valid := arbP.2.adapter_mem_valid, mem_instr := arbP.2.adapter_mem_instr,
      mem_addr := arbP.2.adapter_mem_addr, mem_wdata := arbP.2.adapter_mem_wdata,
      mem_wstrb := arbP.2.adapter_mem_wstrb }
  let probeIn : PicoAxilAdapterIn :=
    { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
      mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
      mem_axi_rdata := 0#32, mem := memReq }
  have hProbeEq := congrArg Prod.snd (qPicoAxilAdapter_step_eq adapter' probeIn)
  dsimp only at hProbeEq
  have hMemOutS := cdcIdle0_out_s hMemI
  have hPeriOutS := cdcIdle0_out_s hPeriI
  let xIn : CrossbarIn :=
    { rst := 0#1, s := (adapterStepSpec adapter' probeIn).2.axi,
      m0 := defaultAxilRsp, m1 := defaultAxilRsp }
  have hXbEq := qCrossbar_step_eq_spec xbar' xIn
  have hXb1 := congrArg Prod.fst hXbEq; have hXb2 := congrArg Prod.snd hXbEq
  dsimp only at hXb1 hXb2
  let xRes := crossbarStepSpec xbar' xIn
  let adIn : PicoAxilAdapterIn :=
    { resetn := 1#1, mem_axi_awready := xRes.2.s.awready, mem_axi_wready := xRes.2.s.wready,
      mem_axi_bvalid := xRes.2.s.b.valid, mem_axi_arready := xRes.2.s.arready,
      mem_axi_rvalid := xRes.2.s.r.valid, mem_axi_rdata := xRes.2.s.r.data, mem := memReq }
  have hAdEq := qPicoAxilAdapter_step_eq adapter' adIn
  have hAd1 := congrArg Prod.fst hAdEq; have hAd2 := congrArg Prod.snd hAdEq
  dsimp only at hAd1 hAd2
  have hP01 : (0#1 : BitVec 1) ≠ 1#1 := by decide
  have hR10 : (1#1 : BitVec 1) ≠ 0#1 := by decide
  dsimp only [pureStepBdmaAclk] at hNoM ⊢
  dsimp only [stepBdmaSys, BdmaMatchesCore3, mkCore0BdmaIn]
  simp only [hP01, hR10, or_self, ↓reduceIte, hMemOutS, hPeriOutS]
  rw [hArb.1, hArb.2]
  have hAxReq : (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn adapter'.toQ
      probeIn.toQ).2).axi = (adapterStepSpec adapter' probeIn).2.axi :=
    congrArg PicoAxilAdapterOut.axi hProbeEq
  dsimp only [probeIn, memReq, arbP] at hAxReq
  dsimp only [xIn, probeIn, memReq, arbP] at hXb1 hXb2
  dsimp only [adIn, xRes, xIn, probeIn, memReq, arbP] at hAd1 hAd2
  rw [show BitVec.ofBool (1#1 == 0#1) = 0#1 from rfl, hAxReq, hXb1, hXb2, hAd1, hAd2]
  refine ⟨⟨trivial, rfl, rfl, rfl, ?_, ?_⟩, rfl, rfl, hClk, rfl⟩
  · exact cdcIdle0_step_idle hMemI _ rfl rfl hClk rfl rfl
      hNoM.2.2.2.1 hNoM.2.2.2.2.1 hNoM.2.2.2.2.2
  · exact cdcIdle0_step_idle hPeriI _ rfl rfl hClk rfl rfl hNoM.1 hNoM.2.1 hNoM.2.2.1

/-! ## 2. Concrete Unmapped Read & Write Traces + Explicit Depth-1 Normalized States -/

/-- SFR state for the end-to-end unmapped `DECERR` witness (`sfr_config = 0#10`, `clkmode = 0`). -/
@[expose] def bdmaDecerrSfr : MainSfrState :=
  { defaultMainSfrState with coreFifo := { defaultMainSfrState.coreFifo with config := 0#10 } }

/-- Initial 3-module core state (`arb` idle, `adapter` idle, `xbar` at `crossbarResetState`). -/
@[expose] def core3Init : BdmaCore3 :=
  { arb := { dma_owner := 0#2, dma_active := 0#1 }
  , adapter := adapterIdleState
  , xbar := crossbarResetState }

/-- Initial full `BdmaSysState` for the end-to-end unmapped `DECERR` & conservation witnesses. -/
@[expose] def bdmaDecerrInit : BdmaSysState :=
  { sfr := bdmaDecerrSfr, arb := core3Init.arb, adapter := core3Init.adapter,
    xbar := core3Init.xbar, memCdc := cdcIdleReset, periCdc := cdcIdleReset }

/-- Quiescent `aclk` tick input (`mem_valid = 0#4`). -/
@[expose] def bdmaIdleAclkIn : BdmaSysIn :=
  mkCore0BdmaIn 0#4 0#32 0#32 0#4

/-- Infinite-horizon trace where core 0 issues an unmapped read at `0x2000_0000` (cycles `0..6`),
receives `DECERR` at cycle `5` (`mem_ready = 1` at cycle `6`), and releases DMA (cycles `≥ 7`). -/
@[expose] def bdmaDecerrRdTr (k : Nat) : BdmaSysIn :=
  if k ≤ 6 then mkCore0BdmaIn 1#4 0x20000000#32 0#32 0#4 else bdmaIdleAclkIn

/-- Infinite-horizon trace where core 0 issues an unmapped write at `0x2000_0004` (cycles `0..6`),
receives `DECERR` at cycle `5` (`mem_ready = 1` at cycle `6`), and releases DMA (cycles `≥ 7`). -/
@[expose] def bdmaDecerrWrTr (k : Nat) : BdmaSysIn :=
  if k ≤ 6 then mkCore0BdmaIn 1#4 0x20000004#32 0xDEADBEEF#32 0xF#4 else bdmaIdleAclkIn

private def xbarRdSt1 : CrossbarRdState :=
  { crossbarRdResetState with
    sReg := { crossbarRdResetState.sReg with m_axil_rready_reg := 1#1 }
  , m0   := { crossbarRdMasterResetState with
              reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } }
  , m1   := { crossbarRdMasterResetState with
              reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } } }

private def xbarWrSt1 : CrossbarWrState :=
  { crossbarWrResetState with
    sReg := { crossbarWrResetState.sReg with m_axil_bready_reg := 1#1 }
  , m0   := { crossbarWrMasterResetState with
              reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 },
                       w  := { crossbarWrMasterResetState.reg.w  with s_axil_wready_reg := 1#1 } } }
  , m1   := { crossbarWrMasterResetState with
              reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 },
                       w  := { crossbarWrMasterResetState.reg.w with
                               s_axil_wready_reg := 1#1 } } } }

private def xbarRdWithAddr (s : CrossbarRdState) (a : BitVec 32) : CrossbarRdState :=
  { s with
    m0 := { s.m0 with reg := { s.m0.reg with m_axil_aaddr_reg := a } }
  , m1 := { s.m1 with reg := { s.m1.reg with m_axil_aaddr_reg := a } } }

private def xbarWrWithReq (s : CrossbarWrState) (a d : BitVec 32) (strb : BitVec 4) :
    CrossbarWrState :=
  { s with
    m0 := { s.m0 with reg :=
      { aw := { s.m0.reg.aw with m_axil_aaddr_reg := a },
        w  := { s.m0.reg.w  with m_axil_wdata_reg := d, m_axil_wstrb_reg := strb } } }
  , m1 := { s.m1 with reg :=
      { aw := { s.m1.reg.aw with m_axil_aaddr_reg := a },
        w  := { s.m1.reg.w  with m_axil_wdata_reg := d, m_axil_wstrb_reg := strb } } } }

private def fifoDecerr0 : QVec (BitVec 1) 32 :=
  (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1)

-- Explicit depth-1 normalized states for `bdmaDecerrRdTr` (`rdC 0 .. rdC 8`, fixed point at `8`)
private def rdC : Nat → BdmaCore3
  | 0 => core3Init
  | 1 => { arb := { dma_owner := 0#2, dma_active := 1#1 }, adapter := adapterIdleState,
           xbar := { wr := xbarWrSt1, rd := xbarRdSt1 } }
  | 2 => { arb := { dma_owner := 0#2, dma_active := 1#1 }, adapter := adapterIdleState,
           xbar := { wr := xbarWrWithReq xbarWrSt1 0x20000000#32 0#32 0#4
                   , rd := { xbarRdWithAddr xbarRdSt1 0x20000000#32 with
                             sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_rc_valid_reg := 1#1 } } } }
  | 3 => { arb := { dma_owner := 0#2, dma_active := 1#1 }, adapter := adapterIdleState,
           xbar := { wr := xbarWrWithReq xbarWrSt1 0x20000000#32 0#32 0#4
                   , rd := { xbarRdWithAddr xbarRdSt1 0x20000000#32 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_decerr := fifoDecerr0 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 } } } }
  | 4 => { arb := { dma_owner := 0#2, dma_active := 1#1 }
         , adapter := { adapterIdleState with ack_arvalid := 1#1 }
         , xbar := { wr := xbarWrWithReq xbarWrSt1 0x20000000#32 0#32 0#4
                   , rd := { xbarRdWithAddr xbarRdSt1 0x20000000#32 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 1#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 } } } }
  | 5 => { arb := { dma_owner := 0#2, dma_active := 1#1 }
         , adapter := { adapterIdleState with ack_arvalid := 1#1 }
         , xbar := { wr := xbarWrWithReq xbarWrSt1 0x20000000#32 0#32 0#4
                   , rd := { xbarRdWithAddr xbarRdSt1 0x20000000#32 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 }
                           , sReg  := { xbarRdSt1.sReg with
                                        s_axil_rresp_reg := 3#2, s_axil_rvalid_reg := 1#1 } } } }
  | 6 => { arb := { dma_owner := 0#2, dma_active := 1#1 }
         , adapter := { adapterIdleState with ack_arvalid := 1#1, mem_ready_reg := 1#1 }
         , xbar := { wr := xbarWrWithReq xbarWrSt1 0x20000000#32 0#32 0#4
                   , rd := { xbarRdWithAddr xbarRdSt1 0x20000000#32 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 }
                           , sReg  := { xbarRdSt1.sReg with
                                        s_axil_rresp_reg := 3#2, s_axil_rvalid_reg := 0#1 } } } }
  | 7 => { arb := { dma_owner := 0#2, dma_active := 0#1 }
         , adapter := { adapterIdleState with ack_arvalid := 1#1, xfer_done := 1#1 }
         , xbar := { wr := xbarWrWithReq xbarWrSt1 0x20000000#32 0#32 0#4
                   , rd := { xbarRdWithAddr xbarRdSt1 0x20000000#32 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 }
                           , sReg  := { xbarRdSt1.sReg with
                                        s_axil_rresp_reg := 3#2, s_axil_rvalid_reg := 0#1 } } } }
  | _ => { arb := { dma_owner := 0#2, dma_active := 0#1 }
         , adapter := adapterIdleState
         , xbar := { wr := xbarWrSt1
                   , rd := { xbarRdSt1 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 }
                           , sReg  := { xbarRdSt1.sReg with
                                        s_axil_rresp_reg := 3#2, s_axil_rvalid_reg := 0#1 } } } }

-- Explicit depth-1 normalized states for `bdmaDecerrWrTr` (`wrC 0 .. wrC 8`, fixed point at `8`)
private def wrC : Nat → BdmaCore3
  | 0 => core3Init
  | 1 => { arb := { dma_owner := 0#2, dma_active := 1#1 }, adapter := adapterIdleState,
           xbar := { wr := xbarWrSt1, rd := xbarRdSt1 } }
  | 2 => { arb := { dma_owner := 0#2, dma_active := 1#1 }, adapter := adapterIdleState,
           xbar := { rd := xbarRdWithAddr xbarRdSt1 0x20000004#32
                   , wr := { xbarWrWithReq xbarWrSt1 0x20000004#32 0xDEADBEEF#32 0xF#4 with
                             sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_wc_valid_reg := 1#1,
                                        m_rc_valid_reg := 1#1 } } } }
  | 3 => { arb := { dma_owner := 0#2, dma_active := 1#1 }, adapter := adapterIdleState,
           xbar := { rd := xbarRdWithAddr xbarRdSt1 0x20000004#32
                   , wr := { xbarWrWithReq xbarWrSt1 0x20000004#32 0xDEADBEEF#32 0xF#4 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_decerr := fifoDecerr0 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                                        m_rc_valid_reg := 0#1 }
                           , sWCtl := { w_select_reg := 0#1, w_drop_reg := 1#1,
                                        w_select_valid_reg := 1#1 } } } }
  | 4 => { arb := { dma_owner := 0#2, dma_active := 1#1 }
         , adapter := { adapterIdleState with ack_awvalid := 1#1, ack_wvalid := 1#1 }
         , xbar := { rd := xbarRdWithAddr xbarRdSt1 0x20000004#32
                   , wr := { xbarWrWithReq xbarWrSt1 0x20000004#32 0xDEADBEEF#32 0xF#4 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 1#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                                        m_rc_valid_reg := 0#1 } } } }
  | 5 => { arb := { dma_owner := 0#2, dma_active := 1#1 }
         , adapter := { adapterIdleState with ack_awvalid := 1#1, ack_wvalid := 1#1 }
         , xbar := { rd := xbarRdWithAddr xbarRdSt1 0x20000004#32
                   , wr := { xbarWrWithReq xbarWrSt1 0x20000004#32 0xDEADBEEF#32 0xF#4 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                                        m_rc_valid_reg := 0#1 }
                           , sReg  := { m_axil_bready_reg := 0#1,
                                        s_axil_bresp_reg := 3#2, s_axil_bvalid_reg := 1#1 } } } }
  | 6 => { arb := { dma_owner := 0#2, dma_active := 1#1 }
         , adapter := { adapterIdleState with ack_awvalid := 1#1, ack_wvalid := 1#1,
                                              mem_ready_reg := 1#1 }
         , xbar := { rd := xbarRdWithAddr xbarRdSt1 0x20000004#32
                   , wr := { xbarWrWithReq xbarWrSt1 0x20000004#32 0xDEADBEEF#32 0xF#4 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                                        m_rc_valid_reg := 0#1 }
                           , sReg  := { m_axil_bready_reg := 1#1,
                                        s_axil_bresp_reg := 3#2, s_axil_bvalid_reg := 0#1 } } } }
  | 7 => { arb := { dma_owner := 0#2, dma_active := 0#1 }
         , adapter := { adapterIdleState with ack_awvalid := 1#1, ack_wvalid := 1#1,
                                              xfer_done := 1#1 }
         , xbar := { rd := xbarRdWithAddr xbarRdSt1 0x20000004#32
                   , wr := { xbarWrWithReq xbarWrSt1 0x20000004#32 0xDEADBEEF#32 0xF#4 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                                        m_rc_valid_reg := 0#1 }
                           , sReg  := { m_axil_bready_reg := 1#1,
                                        s_axil_bresp_reg := 3#2, s_axil_bvalid_reg := 0#1 } } } }
  | _ => { arb := { dma_owner := 0#2, dma_active := 0#1 }
         , adapter := adapterIdleState
         , xbar := { rd := xbarRdSt1
                   , wr := { xbarWrSt1 with
                             sFifo := { slaveRespFifoResetState with
                                        fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6,
                                        fifo_decerr := fifoDecerr0,
                                        fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 0#1 }
                           , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1,
                                        m_select_reg := 0#1, m_axil_avalid_reg := 0#1,
                                        m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                                        m_rc_valid_reg := 0#1 }
                           , sReg  := { m_axil_bready_reg := 1#1,
                                        s_axil_bresp_reg := 3#2, s_axil_bvalid_reg := 0#1 } } } }

private def rdParams (k : Nat) : BitVec 4 × BitVec 32 × BitVec 32 × BitVec 4 :=
  if k ≤ 6 then (1#4, 0x20000000#32, 0#32, 0#4) else (0#4, 0#32, 0#32, 0#4)

private def wrParams (k : Nat) : BitVec 4 × BitVec 32 × BitVec 32 × BitVec 4 :=
  if k ≤ 6 then (1#4, 0x20000004#32, 0xDEADBEEF#32, 0xF#4) else (0#4, 0#32, 0#32, 0#4)

private theorem rdC_step (k : Nat) :
    let q := rdParams k
    let p := pureStepBdmaAclk (rdC k) q.1 q.2.1 q.2.2.1 q.2.2.2
    p.1 = rdC (k + 1) ∧
    (rdC k).arb.dma_owner = 0#2 ∧
    p.2.2.1.m0.aw.valid = 0#1 ∧ p.2.2.1.m0.w.valid = 0#1 ∧ p.2.2.1.m0.ar.valid = 0#1 ∧
    p.2.2.1.m1.aw.valid = 0#1 ∧ p.2.2.1.m1.w.valid = 0#1 ∧ p.2.2.1.m1.ar.valid = 0#1 := by
  have hG := bv6_fifo_ground_extracts
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [rdParams, pureStepBdmaAclk, dmaArbCore0Pure, adapterStepSpec, crossbarStepSpec,
      crossbarInToWr, crossbarInToRd, combineCrossbarOut, crossbarWrStepSpec, crossbarRdStepSpec,
      crossbarWrMasterSpec, crossbarRdMasterSpec, crossbarAddrWrSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, rSkidSliceEco13Spec, rdC, core3Init, adapterIdleState, defaultAxilRsp,
      crossbarResetState, crossbarWrResetState, crossbarRdResetState, crossbarWrMasterResetState,
      crossbarRdMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState, xbarRdSt1, xbarWrSt1, xbarRdWithAddr, xbarWrWithReq, fifoDecerr0]
    simp only [hG]; rfl
  | k + 8 =>
    have hGe6 : ¬ (k + 8 ≤ 6) := by omega
    have hC1 : rdC (k + 8) = rdC 8 := rfl
    have hC2 : rdC (k + 8 + 1) = rdC 8 := rfl
    dsimp only [rdParams]; simp only [hGe6, ↓reduceIte, hC1, hC2]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [pureStepBdmaAclk, dmaArbCore0Pure, adapterStepSpec, crossbarStepSpec,
      crossbarInToWr, crossbarInToRd, combineCrossbarOut, crossbarWrStepSpec, crossbarRdStepSpec,
      crossbarWrMasterSpec, crossbarRdMasterSpec, crossbarAddrWrSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, rSkidSliceEco13Spec, rdC, adapterIdleState, defaultAxilRsp,
      crossbarWrResetState, crossbarRdResetState, crossbarWrMasterResetState,
      crossbarRdMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState, xbarRdSt1, xbarWrSt1, fifoDecerr0]
    simp only [hG]; rfl

private theorem wrC_step (k : Nat) :
    let q := wrParams k
    let p := pureStepBdmaAclk (wrC k) q.1 q.2.1 q.2.2.1 q.2.2.2
    p.1 = wrC (k + 1) ∧
    (wrC k).arb.dma_owner = 0#2 ∧
    p.2.2.1.m0.aw.valid = 0#1 ∧ p.2.2.1.m0.w.valid = 0#1 ∧ p.2.2.1.m0.ar.valid = 0#1 ∧
    p.2.2.1.m1.aw.valid = 0#1 ∧ p.2.2.1.m1.w.valid = 0#1 ∧ p.2.2.1.m1.ar.valid = 0#1 := by
  have hG := bv6_fifo_ground_extracts
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [wrParams, pureStepBdmaAclk, dmaArbCore0Pure, adapterStepSpec, crossbarStepSpec,
      crossbarInToWr, crossbarInToRd, combineCrossbarOut, crossbarWrStepSpec, crossbarRdStepSpec,
      crossbarWrMasterSpec, crossbarRdMasterSpec, crossbarAddrWrSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, rSkidSliceEco13Spec, wrC, core3Init, adapterIdleState, defaultAxilRsp,
      crossbarResetState, crossbarWrResetState, crossbarRdResetState, crossbarWrMasterResetState,
      crossbarRdMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState, xbarRdSt1, xbarWrSt1, xbarRdWithAddr, xbarWrWithReq, fifoDecerr0]
    simp only [hG]; rfl
  | k + 8 =>
    have hGe6 : ¬ (k + 8 ≤ 6) := by omega
    have hC1 : wrC (k + 8) = wrC 8 := rfl
    have hC2 : wrC (k + 8 + 1) = wrC 8 := rfl
    dsimp only [wrParams]; simp only [hGe6, ↓reduceIte, hC1, hC2]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [pureStepBdmaAclk, dmaArbCore0Pure, adapterStepSpec, crossbarStepSpec,
      crossbarInToWr, crossbarInToRd, combineCrossbarOut, crossbarWrStepSpec, crossbarRdStepSpec,
      crossbarWrMasterSpec, crossbarRdMasterSpec, crossbarAddrWrSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, rSkidSliceEco13Spec, wrC, adapterIdleState, defaultAxilRsp,
      crossbarWrResetState, crossbarRdResetState, crossbarWrMasterResetState,
      crossbarRdMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState, xbarRdSt1, xbarWrSt1, fifoDecerr0]
    simp only [hG]; rfl

private theorem rd_sys_eq (k : Nat) :
    let q := rdParams k
    let p := pureStepBdmaAclk (rdC k) q.1 q.2.1 q.2.2.1 q.2.2.2
    BdmaMatchesCore3 bdmaDecerrSfr (rdC k) (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k) ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut = p.2.2.1 ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).adapterOut = p.2.2.2 ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).sfrOut.clockingMode = 0#2 ∧
    xbarInAt bdmaDecerrInit bdmaDecerrRdTr k = p.2.1 := by
  have hReq : ∀ n,
      ((rdParams n).1 = 0#4 ∧ (rdParams n).2.1 = 0#32 ∧ (rdParams n).2.2.1 = 0#32 ∧
        (rdParams n).2.2.2 = 0#4) ∨
      ((rdParams n).1 = 1#4 ∧ (rdParams n).2.1 = 0x20000000#32 ∧ (rdParams n).2.2.1 = 0#32 ∧
        (rdParams n).2.2.2 = 0#4) ∨
      ((rdParams n).1 = 1#4 ∧ (rdParams n).2.1 = 0x20000004#32 ∧
        (rdParams n).2.2.1 = 0xDEADBEEF#32 ∧ (rdParams n).2.2.2 = 0xF#4) := fun n => by
    dsimp only [rdParams]; split
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  have hTrEq : ∀ n, bdmaDecerrRdTr n =
      mkCore0BdmaIn (rdParams n).1 (rdParams n).2.1 (rdParams n).2.2.1 (rdParams n).2.2.2 :=
    fun n => by dsimp only [bdmaDecerrRdTr, rdParams, bdmaIdleAclkIn]; split <;> rfl
  have hMatch : ∀ n,
      BdmaMatchesCore3 bdmaDecerrSfr (rdC n) (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl, rfl, cdcIdleReset_is_idle0, cdcIdleReset_is_idle0⟩
    | succ m ih =>
      have hS := rdC_step m
      have hM := (stepBdmaSys_matchesCore3 bdmaDecerrSfr (rdC m) _
        (rdParams m).1 (rdParams m).2.1 (rdParams m).2.2.1 (rdParams m).2.2.2
        (hReq m) ih hS.2.1 rfl hS.2.2).1
      dsimp only [bdmaSysStateAt]; rw [hTrEq m, ← hS.1]; exact hM
  have hS := rdC_step k
  have hM := stepBdmaSys_matchesCore3 bdmaDecerrSfr (rdC k) _
    (rdParams k).1 (rdParams k).2.1 (rdParams k).2.2.1 (rdParams k).2.2.2
    (hReq k) (hMatch k) hS.2.1 rfl hS.2.2
  refine ⟨hMatch k, ?_, ?_, ?_, ?_⟩
  · dsimp only [bdmaSysOutAt]; rw [hTrEq k]; exact hM.2.1
  · dsimp only [bdmaSysOutAt]; rw [hTrEq k]; exact hM.2.2.1
  · dsimp only [bdmaSysOutAt]; rw [hTrEq k]; exact hM.2.2.2.1
  · dsimp only [xbarInAt]; rw [hTrEq k]; exact hM.2.2.2.2

private theorem wr_sys_eq (k : Nat) :
    let q := wrParams k
    let p := pureStepBdmaAclk (wrC k) q.1 q.2.1 q.2.2.1 q.2.2.2
    BdmaMatchesCore3 bdmaDecerrSfr (wrC k) (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k) ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut = p.2.2.1 ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).adapterOut = p.2.2.2 ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).sfrOut.clockingMode = 0#2 ∧
    xbarInAt bdmaDecerrInit bdmaDecerrWrTr k = p.2.1 := by
  have hReq : ∀ n,
      ((wrParams n).1 = 0#4 ∧ (wrParams n).2.1 = 0#32 ∧ (wrParams n).2.2.1 = 0#32 ∧
        (wrParams n).2.2.2 = 0#4) ∨
      ((wrParams n).1 = 1#4 ∧ (wrParams n).2.1 = 0x20000000#32 ∧ (wrParams n).2.2.1 = 0#32 ∧
        (wrParams n).2.2.2 = 0#4) ∨
      ((wrParams n).1 = 1#4 ∧ (wrParams n).2.1 = 0x20000004#32 ∧
        (wrParams n).2.2.1 = 0xDEADBEEF#32 ∧ (wrParams n).2.2.2 = 0xF#4) := fun n => by
    dsimp only [wrParams]; split
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  have hTrEq : ∀ n, bdmaDecerrWrTr n =
      mkCore0BdmaIn (wrParams n).1 (wrParams n).2.1 (wrParams n).2.2.1 (wrParams n).2.2.2 :=
    fun n => by dsimp only [bdmaDecerrWrTr, wrParams, bdmaIdleAclkIn]; split <;> rfl
  have hMatch : ∀ n,
      BdmaMatchesCore3 bdmaDecerrSfr (wrC n) (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl, rfl, cdcIdleReset_is_idle0, cdcIdleReset_is_idle0⟩
    | succ m ih =>
      have hS := wrC_step m
      have hM := (stepBdmaSys_matchesCore3 bdmaDecerrSfr (wrC m) _
        (wrParams m).1 (wrParams m).2.1 (wrParams m).2.2.1 (wrParams m).2.2.2
        (hReq m) ih hS.2.1 rfl hS.2.2).1
      dsimp only [bdmaSysStateAt]; rw [hTrEq m, ← hS.1]; exact hM
  have hS := wrC_step k
  have hM := stepBdmaSys_matchesCore3 bdmaDecerrSfr (wrC k) _
    (wrParams k).1 (wrParams k).2.1 (wrParams k).2.2.1 (wrParams k).2.2.2
    (hReq k) (hMatch k) hS.2.1 rfl hS.2.2
  refine ⟨hMatch k, ?_, ?_, ?_, ?_⟩
  · dsimp only [bdmaSysOutAt]; rw [hTrEq k]; exact hM.2.1
  · dsimp only [bdmaSysOutAt]; rw [hTrEq k]; exact hM.2.2.1
  · dsimp only [bdmaSysOutAt]; rw [hTrEq k]; exact hM.2.2.2.1
  · dsimp only [xbarInAt]; rw [hTrEq k]; exact hM.2.2.2.2

private theorem rd_tickA (k : Nat) : (bdmaDecerrRdTr k).tick_aclk = 1#1 := by
  dsimp only [bdmaDecerrRdTr]; split <;> rfl

private theorem wr_tickA (k : Nat) : (bdmaDecerrWrTr k).tick_aclk = 1#1 := by
  dsimp only [bdmaDecerrWrTr]; split <;> rfl

private theorem rd_noRst (k : Nat) : (bdmaDecerrRdTr k).reset_n = 1#1 := by
  dsimp only [bdmaDecerrRdTr]; split <;> rfl

private theorem wr_noRst (k : Nat) : (bdmaDecerrWrTr k).reset_n = 1#1 := by
  dsimp only [bdmaDecerrWrTr]; split <;> rfl

private theorem rd_unmapped (k : Nat) :
    (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.ar.valid = 1#1 →
    inAnyWindow (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.ar.addr = false := by
  rw [(rd_sys_eq k).2.2.2.2]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 =>
    have hGe6 : ¬ (k + 8 ≤ 6) := by omega
    have hC : rdC (k + 8) = rdC 8 := rfl
    dsimp only [rdParams]; simp only [hGe6, ↓reduceIte, hC]; decide

private theorem rd_noEco (k : Nat) :
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut.s.r.valid = 1#1 →
    (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.rready = 1#1 := by
  rw [(rd_sys_eq k).2.1, (rd_sys_eq k).2.2.2.2]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 =>
    have hGe6 : ¬ (k + 8 ≤ 6) := by omega
    have hC : rdC (k + 8) = rdC 8 := rfl
    dsimp only [rdParams]; simp only [hGe6, ↓reduceIte, hC]; decide

private theorem wr_unmapped (k : Nat) :
    (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.aw.valid = 1#1 →
    inAnyWindow (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.aw.addr = false := by
  rw [(wr_sys_eq k).2.2.2.2]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 =>
    have hGe6 : ¬ (k + 8 ≤ 6) := by omega
    have hC : wrC (k + 8) = wrC 8 := rfl
    dsimp only [wrParams]; simp only [hGe6, ↓reduceIte, hC]; decide

private theorem wr_rready_zero (k : Nat) :
    (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.rready = 0#1 := by
  rw [(wr_sys_eq k).2.2.2.2]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | k + 8 =>
    have hGe6 : ¬ (k + 8 ≤ 6) := by omega
    have hC : wrC (k + 8) = wrC 8 := rfl
    dsimp only [wrParams]; simp only [hGe6, ↓reduceIte, hC]; rfl

private theorem wr_noEco (k : Nat) :
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.s.r.valid = 1#1 →
    (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.rready = 1#1 := by
  rw [(wr_sys_eq k).2.1, (wr_sys_eq k).2.2.2.2]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 =>
    have hGe6 : ¬ (k + 8 ≤ 6) := by omega
    have hC : wrC (k + 8) = wrC 8 := rfl
    dsimp only [wrParams]; simp only [hGe6, ↓reduceIte, hC]; decide

/-! ## 3. Headline Non-Vacuity Witnesses (`<= std3`) -/

/-- **End-to-End `bdmaSysStateAt`/`bdmaSysOutAt` Unmapped `DECERR` Non-Vacuity Witness
(`<= std3`):**
Literally instantiates ALL hypotheses of `bdma_crossbar_window_and_decerr_trace` (Part 2a on
`bdmaDecerrWrTr` and Part 2b on `bdmaDecerrRdTr`) on the full composed `stepBdmaSys` system, AND
exhibits concrete cycle `t = 5` `DECERR` responses on BOTH read and write transactions. -/
theorem bdma_unmapped_decerr_witness :
    -- 1. Read DECERR trace on actual `bdmaSysStateAt` / `bdmaSysOutAt`
    (∀ k, (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.ar.valid = 1#1 →
      inAnyWindow (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.ar.addr = false) ∧
    (∀ k, (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut.s.r.valid = 1#1 →
      (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.rready = 1#1) ∧
    (∀ k, (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut.m0.ar.valid = 0#1 ∧
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut.m1.ar.valid = 0#1) ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr 5).xbarOut.s.r =
      { data := 0#32, resp := axilRespDecerr, valid := 1#1 } ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr 6).adapterOut.mem.mem_ready = 1#1 ∧
    (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr 7).arb.dma_active = 0#1 ∧
    (xbarInAt bdmaDecerrInit bdmaDecerrRdTr 7).s.rready = 0#1 ∧
    -- 2. Write DECERR trace on actual `bdmaSysStateAt` / `bdmaSysOutAt` (with `s.rready = 0` ∀ k!)
    (∀ k, (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.aw.valid = 1#1 →
      inAnyWindow (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.aw.addr = false) ∧
    (∀ k, (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.rready = 0#1) ∧
    (∀ k, (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.m0.aw.valid = 0#1 ∧
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.m0.w.valid = 0#1 ∧
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.m1.aw.valid = 0#1 ∧
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.m1.w.valid = 0#1) ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr 5).xbarOut.s.b =
      { resp := axilRespDecerr, valid := 1#1 } ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr 6).adapterOut.mem.mem_ready = 1#1 ∧
    (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr 7).arb.dma_active = 0#1 := by
  have hRdThm := (bdma_crossbar_window_and_decerr_trace bdmaDecerrInit bdmaDecerrRdTr
    rfl rd_tickA).2.2 rd_unmapped rd_noEco
  have hWrThm := (bdma_crossbar_window_and_decerr_trace bdmaDecerrInit bdmaDecerrWrTr
    rfl wr_tickA).2.1 wr_unmapped
  refine ⟨rd_unmapped, rd_noEco, fun k => ⟨(hRdThm k).1, (hRdThm k).2.1⟩, ?_, ?_, ?_, ?_,
    wr_unmapped, wr_rready_zero,
    fun k => ⟨(hWrThm k).1, (hWrThm k).2.1, (hWrThm k).2.2.1, (hWrThm k).2.2.2.1⟩,
    ?_, ?_, ?_⟩
  · rw [(rd_sys_eq 5).2.1]; rfl
  · rw [(rd_sys_eq 6).2.2.1]; rfl
  · rw [(rd_sys_eq 7).1.2.1]; rfl
  · rw [(rd_sys_eq 7).2.2.2.2]; rfl
  · rw [(wr_sys_eq 5).2.1]; rfl
  · rw [(wr_sys_eq 6).2.2.1]; rfl
  · rw [(wr_sys_eq 7).1.2.1]; rfl

private theorem filter_rsp_idle (s : AxilReq) (cfg : AxilFilterCfg) :
    (evalFilter { s := s, m := defaultAxilRsp, cfg := cfg }).s.b.valid = 0#1 ∧
    (evalFilter { s := s, m := defaultAxilRsp, cfg := cfg }).s.r.valid = 0#1 := by
  rw [evalFilter_spec]; exact ⟨rfl, rfl⟩

private theorem cdcStepOk_idle_of_rsp (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (k : Nat)
    (hRst : (tr k).reset_n = 1#1)
    (hClk : (bdmaSysOutAt s0 tr k).sfrOut.clockingMode = 0#2)
    (hAxim : (tr k).axim_rsp = defaultAxilRsp)
    (hPeri : (tr k).peri_rsp = defaultAxilRsp) :
    CdcStepOk 0#2 (bdmaSysStateAt s0 tr k).memCdc (memCdcInAt s0 tr k) ∧
    CdcStepOk 0#2 (bdmaSysStateAt s0 tr k).periCdc (periCdcInAt s0 tr k) := by
  have hF := stepBdmaSys_filter_outs (bdmaSysStateAt s0 tr k) (tr k)
  have hMb : (bdmaSysOutAt s0 tr k).memFilterOut.s.b.valid = 0#1 ∧
      (bdmaSysOutAt s0 tr k).memFilterOut.s.r.valid = 0#1 := by
    dsimp only [bdmaSysOutAt]; rw [hF.1, hAxim]; exact filter_rsp_idle _ _
  have hPb : (bdmaSysOutAt s0 tr k).periFilterOut.s.b.valid = 0#1 ∧
      (bdmaSysOutAt s0 tr k).periFilterOut.s.r.valid = 0#1 := by
    dsimp only [bdmaSysOutAt]; rw [hF.2.1, hPeri]; exact filter_rsp_idle _ _
  have hRstHi : BitVec.ofBool ((tr k).reset_n == 0#1) = 0#1 := by rw [hRst]; rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨hRstHi, hRstHi, hClk, fun hv => ?_⟩
    dsimp only [cdcWrInOf, memCdcInAt] at hv; rw [hMb.1] at hv; exact absurd hv (by decide)
  · refine ⟨hRstHi, hRstHi, hClk, fun _ _ => ?_⟩
    dsimp only [cdcRdInOf, memCdcInAt]; exact hMb.2
  · refine ⟨hRstHi, hRstHi, hClk, fun hv => ?_⟩
    dsimp only [cdcWrInOf, periCdcInAt] at hv; rw [hPb.1] at hv; exact absurd hv (by decide)
  · refine ⟨hRstHi, hRstHi, hClk, fun _ _ => ?_⟩
    dsimp only [cdcRdInOf, periCdcInAt]; exact hPb.2

private theorem rd_stable :
    axilCrossbarAddrStable crossbarResetState (xbarInAt bdmaDecerrInit bdmaDecerrRdTr) := by
  have hOut : ∀ k, CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
      (fun i => (xbarInAt bdmaDecerrInit bdmaDecerrRdTr i).toQ) k) =
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut := fun k =>
    (bdmaSysOutAt_xbar bdmaDecerrInit bdmaDecerrRdTr rfl rd_tickA k).symm
  refine ⟨?_, ?_⟩
  · intro k _ hv hr
    rw [hOut k, (rd_sys_eq k).2.1] at hr
    rw [(rd_sys_eq k).2.2.2.2] at hv ⊢
    rw [(rd_sys_eq (k + 1)).2.2.2.2]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => revert hv hr; decide
    | k + 8 =>
      have hGe6 : ¬ (k + 8 ≤ 6) := by omega
      have hC : rdC (k + 8) = rdC 8 := rfl
      dsimp only [rdParams] at hv; simp only [hGe6, ↓reduceIte, hC] at hv
      exact absurd hv (by decide)
  · intro k _ hv _
    rw [(rd_sys_eq k).2.2.2.2] at hv
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact absurd hv (by decide)
    | k + 8 =>
      have hGe6 : ¬ (k + 8 ≤ 6) := by omega
      have hC : rdC (k + 8) = rdC 8 := rfl
      dsimp only [rdParams] at hv; simp only [hGe6, ↓reduceIte, hC] at hv
      exact absurd hv (by decide)

private theorem wr_stable :
    axilCrossbarAddrStable crossbarResetState (xbarInAt bdmaDecerrInit bdmaDecerrWrTr) := by
  have hOut : ∀ k, CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
      (fun i => (xbarInAt bdmaDecerrInit bdmaDecerrWrTr i).toQ) k) =
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut := fun k =>
    (bdmaSysOutAt_xbar bdmaDecerrInit bdmaDecerrWrTr rfl wr_tickA k).symm
  refine ⟨?_, ?_⟩
  · intro k _ hv _
    rw [(wr_sys_eq k).2.2.2.2] at hv
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact absurd hv (by decide)
    | k + 8 =>
      have hGe6 : ¬ (k + 8 ≤ 6) := by omega
      have hC : wrC (k + 8) = wrC 8 := rfl
      dsimp only [wrParams] at hv; simp only [hGe6, ↓reduceIte, hC] at hv
      exact absurd hv (by decide)
  · intro k _ hv hr
    rw [hOut k, (wr_sys_eq k).2.1] at hr
    rw [(wr_sys_eq k).2.2.2.2] at hv ⊢
    rw [(wr_sys_eq (k + 1)).2.2.2.2]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => revert hv hr; decide
    | k + 8 =>
      have hGe6 : ¬ (k + 8 ≤ 6) := by omega
      have hC : wrC (k + 8) = wrC 8 := rfl
      dsimp only [wrParams] at hv; simp only [hGe6, ↓reduceIte, hC] at hv
      exact absurd hv (by decide)

/-- **End-to-End Conservation & R95 Immunity Non-Vacuity Witness on `bdmaSysStateAt`
(`<= std3`):**
Instantiates ALL 15 hypotheses of `bdma_crossbar_and_cdc_conservation_trace` on BOTH
`(bdmaDecerrInit, bdmaDecerrRdTr)` and `(bdmaDecerrInit, bdmaDecerrWrTr)`, and exhibits non-trivial
`1`-to-`1` completed handshakes by cycle `6` (`AR`/`R` = `1` on read; `AW`/`W`/`w_drop`/`B` = `1`
on write, with `s.rready = 0` throughout the write!). -/
theorem bdma_conservation_nonvacuous_witness :
    let rdOut (k : Nat) := (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut
    let rdIn  (k : Nat) := xbarInAt bdmaDecerrInit bdmaDecerrRdTr k
    let wrSt  (k : Nat) := (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).xbar
    let wrOut (k : Nat) := (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut
    let wrIn  (k : Nat) := xbarInAt bdmaDecerrInit bdmaDecerrWrTr k
    countHandshakes (fun k => (rdIn k).s.ar.valid == 1#1 && (rdOut k).s.arready == 1#1) 6 = 1 ∧
    countHandshakes (fun k => (rdOut k).s.r.valid == 1#1 && (rdIn k).s.rready == 1#1) 6 = 1 ∧
    countHandshakes (fun k => (wrIn k).s.aw.valid == 1#1 && (wrOut k).s.awready == 1#1) 6 = 1 ∧
    countHandshakes (fun k => (wrIn k).s.w.valid == 1#1 && (wrOut k).s.wready == 1#1) 6 = 1 ∧
    countHandshakes (fun k => (wrIn k).s.w.valid == 1#1 &&
      (wrSt k).wr.sWCtl.w_drop_reg == 1#1) 6 = 1 ∧
    countHandshakes (fun k => (wrOut k).s.b.valid == 1#1 && (wrIn k).s.bready == 1#1) 6 = 1 := by
  have hRdSingleRd : ∀ k, let st := (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).xbar.rd
      rdActiveTxn st > 0 → st.sAddr.state_reg = 0#1 → st.sAddr.s_axil_aready_reg = 0#1 →
      (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.ar.valid = 0#1 := fun k => by
    rw [(rd_sys_eq k).1.2.2.2.1, (rd_sys_eq k).2.2.2.2]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | k + 8 =>
      have hGe6 : ¬ (k + 8 ≤ 6) := by omega
      have hC : rdC (k + 8) = rdC 8 := rfl
      dsimp only [rdParams]; simp only [hGe6, ↓reduceIte, hC]; decide
  have hRdSingleWr : ∀ k, let st := (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).xbar.wr
      (wrActiveTxn st > 0 ∨ st.sWCtl.w_select_valid_reg = 1#1 ∨ st.sAddr.m_wc_valid_reg = 1#1 ∨
       st.sAddr.m_axil_avalid_reg = 1#1 ∨ st.m0.arb.grant_reg = 1#1 ∨ st.m1.arb.grant_reg = 1#1) →
      st.sAddr.state_reg = 0#1 → st.sAddr.s_axil_aready_reg = 0#1 →
      (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.aw.valid = 0#1 :=
    fun k _ _ _ => by
      rw [(rd_sys_eq k).2.2.2.2]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      | k + 8 =>
        have hGe6 : ¬ (k + 8 ≤ 6) := by omega
        have hC : rdC (k + 8) = rdC 8 := rfl
        dsimp only [rdParams]; simp only [hGe6, ↓reduceIte, hC]; rfl
  have hRdCdcOk : ∀ k,
      CdcStepOk 0#2 (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).memCdc
        (memCdcInAt bdmaDecerrInit bdmaDecerrRdTr k) ∧
      CdcStepOk 0#2 (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).periCdc
        (periCdcInAt bdmaDecerrInit bdmaDecerrRdTr k) := fun k =>
    cdcStepOk_idle_of_rsp bdmaDecerrInit bdmaDecerrRdTr k
      (rd_noRst k) (rd_sys_eq k).2.2.2.1
      (by dsimp only [bdmaDecerrRdTr]; split <;> rfl)
      (by dsimp only [bdmaDecerrRdTr]; split <;> rfl)
  have hRdCons := bdma_crossbar_and_cdc_conservation_trace bdmaDecerrInit bdmaDecerrRdTr
    rfl rd_tickA rd_noRst rd_stable rd_noEco hRdSingleRd hRdSingleWr
    (fun k _ => by rw [(rd_sys_eq k).2.2.2.2]; rfl)
    (fun k _ => by rw [(rd_sys_eq k).2.2.2.2]; rfl)
    (fun k _ => by rw [(rd_sys_eq k).2.2.2.2]; rfl)
    (fun k _ => by rw [(rd_sys_eq k).2.2.2.2]; rfl)
    0#2 cdcIdleReset_inv cdcIdleReset_inv (fun k => (hRdCdcOk k).1) (fun k => (hRdCdcOk k).2) 6
  have hWrSingleRd : ∀ k, let st := (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).xbar.rd
      rdActiveTxn st > 0 → st.sAddr.state_reg = 0#1 → st.sAddr.s_axil_aready_reg = 0#1 →
      (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.ar.valid = 0#1 := fun k _ _ _ => by
    rw [(wr_sys_eq k).2.2.2.2]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | k + 8 =>
      have hGe6 : ¬ (k + 8 ≤ 6) := by omega
      have hC : wrC (k + 8) = wrC 8 := rfl
      dsimp only [wrParams]; simp only [hGe6, ↓reduceIte, hC]; rfl
  have hWrSingleWr : ∀ k, let st := (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).xbar.wr
      (wrActiveTxn st > 0 ∨ st.sWCtl.w_select_valid_reg = 1#1 ∨ st.sAddr.m_wc_valid_reg = 1#1 ∨
       st.sAddr.m_axil_avalid_reg = 1#1 ∨ st.m0.arb.grant_reg = 1#1 ∨ st.m1.arb.grant_reg = 1#1) →
      st.sAddr.state_reg = 0#1 → st.sAddr.s_axil_aready_reg = 0#1 →
      (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.aw.valid = 0#1 :=
    fun k => by
      rw [(wr_sys_eq k).1.2.2.2.1, (wr_sys_eq k).2.2.2.2]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
      | k + 8 =>
        have hGe6 : ¬ (k + 8 ≤ 6) := by omega
        have hC : wrC (k + 8) = wrC 8 := rfl
        dsimp only [wrParams]; simp only [hGe6, ↓reduceIte, hC]; decide
  have hWrCdcOk : ∀ k,
      CdcStepOk 0#2 (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).memCdc
        (memCdcInAt bdmaDecerrInit bdmaDecerrWrTr k) ∧
      CdcStepOk 0#2 (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).periCdc
        (periCdcInAt bdmaDecerrInit bdmaDecerrWrTr k) := fun k =>
    cdcStepOk_idle_of_rsp bdmaDecerrInit bdmaDecerrWrTr k
      (wr_noRst k) (wr_sys_eq k).2.2.2.1
      (by dsimp only [bdmaDecerrWrTr]; split <;> rfl)
      (by dsimp only [bdmaDecerrWrTr]; split <;> rfl)
  have hWrCons := bdma_crossbar_and_cdc_conservation_trace bdmaDecerrInit bdmaDecerrWrTr
    rfl wr_tickA wr_noRst wr_stable wr_noEco hWrSingleRd hWrSingleWr
    (fun k _ => by rw [(wr_sys_eq k).2.2.2.2]; rfl)
    (fun k _ => by rw [(wr_sys_eq k).2.2.2.2]; rfl)
    (fun k _ => by rw [(wr_sys_eq k).2.2.2.2]; rfl)
    (fun k _ => by rw [(wr_sys_eq k).2.2.2.2]; rfl)
    0#2 cdcIdleReset_inv cdcIdleReset_inv (fun k => (hWrCdcOk k).1) (fun k => (hWrCdcOk k).2) 6
  have hAr : countHandshakes (fun k =>
      (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.ar.valid == 1#1 &&
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut.s.arready == 1#1) 6 = 1 := by
    simp only [countHandshakes, (rd_sys_eq _).2.1, (rd_sys_eq _).2.2.2.2]; decide
  have hR : countHandshakes (fun k =>
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut.s.r.valid == 1#1 &&
      (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.rready == 1#1) 6 = 1 := by
    have hBal := hRdCons.2.2.1
    dsimp only at hBal
    have hPre : preAcceptedRd (rdC 6).xbar.rd.sAddr = 0 := rfl
    have hSf : sFifoCount (rdC 6).xbar.rd.sFifo = 0 := by decide
    have hSr : sRegRdCount (rdC 6).xbar.rd.sReg = 0 := rfl
    rw [hAr, (rd_sys_eq 6).1.2.2.2.1, hPre, hSf, hSr] at hBal; omega
  have hAw : countHandshakes (fun k =>
      (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.aw.valid == 1#1 &&
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.s.awready == 1#1) 6 = 1 := by
    simp only [countHandshakes, (wr_sys_eq _).2.1, (wr_sys_eq _).2.2.2.2]; decide
  have hW : countHandshakes (fun k =>
      (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.w.valid == 1#1 &&
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.s.wready == 1#1) 6 = 1 := by
    simp only [countHandshakes, (wr_sys_eq _).2.1, (wr_sys_eq _).2.2.2.2]; decide
  have hWDrop : countHandshakes (fun k =>
      (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.w.valid == 1#1 &&
      (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).xbar.wr.sWCtl.w_drop_reg == 1#1) 6 = 1 := by
    simp only [countHandshakes, (wr_sys_eq _).1.2.2.2.1, (wr_sys_eq _).2.2.2.2]; decide
  have hB : countHandshakes (fun k =>
      (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.s.b.valid == 1#1 &&
      (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.bready == 1#1) 6 = 1 := by
    have hBal := hWrCons.2.2.2.1
    dsimp only at hBal
    have hPre : preAcceptedWr (wrC 6).xbar.wr.sAddr = 0 := rfl
    have hSf : sFifoCount (wrC 6).xbar.wr.sFifo = 0 := by decide
    have hSr : sRegWrCount (wrC 6).xbar.wr.sReg = 0 := rfl
    rw [hAw, (wr_sys_eq 6).1.2.2.2.1, hPre, hSf, hSr] at hBal; omega
  exact ⟨hAr, hR, hAw, hW, hWDrop, hB⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness
