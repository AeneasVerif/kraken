/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO Layer L4: 9-Cycle End-to-End Mapped BDMA Read → CDC → Filter Witness (`P2-11`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaMappedFilterWitness`)

Closes the multi-cycle end-to-end BDMA witness item of Audit R101 `P2-11` (`<= std3`):
executes `BdmaIsolation.stepBdmaSys` from reset (`mappedBdmaInit`, range 0 =
`[0x6000_0000, 0x6001_0000)`, `mem_gutter = 0x7FFF_FFFC`, `sfr_config = 0#10`) for 9 cycles
through ALL 5 pipeline stages (`qDmaArbGlue → qPicoAxilAdapter → qCrossbar m1 → 2-stage async
mem_cdc → mem_filter`), proving:
1. Allowed read `0x6000_0004` emerges at `xbarOut.m1.ar` (cycle `4`) and passes unchanged to
   `axim.ar` (cycle `9`: `0x6000_0004`).
2. Disallowed read `0x6001_0004` emerges at `xbarOut.m1.ar` (cycle `4`) and is redirected to
   `mem_gutter` at `axim.ar` (cycle `9`: `0x7FFF_FFFC`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaMappedFilterWitness

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-- SFR state for the 9-cycle mapped-read-through-CDC-to-filter witness: range 0 =
`[0x6000_0000, 0x6001_0000)`, `mem_gutter = 0x7FFF_FFFC`, `sfr_config = 0#10` (`disable_filter_mem
= 0`, `clocking_mode = 0#2` 2-stage async CDC). -/
@[expose] def mappedFilterSfr : MainSfrState :=
  { defaultMainSfrState with
    coreFifo := { defaultMainSfrState.coreFifo with config := 0x000#10 }
  , dmaFilter := { defaultMainSfrState.dmaFilter with
      memGutter := 0x7FFFFFFC#32
    , periGutter := 0x5FFFFFFC#32
    , filterBase := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil)))
    , filterBounds := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))) } }

/-- Initial reset `BdmaSysState` for the 9-cycle mapped-read-through-CDC-to-filter witness. -/
@[expose] def mappedBdmaInit : BdmaSysState :=
  { sfr := mappedFilterSfr, arb := { dma_owner := 0#2, dma_active := 0#1 }
  , adapter := adapterIdleState, xbar := crossbarResetState
  , memCdc := cdcIdleReset, periCdc := cdcIdleReset }

/-- Core-0 mapped read input ticking BOTH `aclk` and `hclk` (`tick_pclk = 0, reset_n = 1`),
with `axim_rsp.arready = 0#1` so the delivered master AR beat stays visible at cycle 9. -/
@[expose] def mkMappedRdIn (addr : BitVec 32) : BdmaSysIn :=
  { tick_pclk := 0#1, tick_aclk := 1#1, tick_hclk := 1#1, reset_n := 1#1
  , sfrIn := { defaultMainSfrIn with resetn := 1#1 }
  , mem_valid := 1#4, mem_ready := 0#4, ext_addr := 1#4, mem_instr := 0#4
  , mem_addr := .cons addr (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil)))
  , mem_wdata := .cons 0#32 (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil)))
  , mem_wstrb := .cons 0#4 (.cons 0#4 (.cons 0#4 (.cons 0#4 .nil)))
  , axim_rsp := { defaultAxilRsp with arready := 0#1 }, peri_rsp := defaultAxilRsp }

private def CdcIdle0M (st : AxilCdcState) : Prop :=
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

private theorem cdcIdle0M_reset : CdcIdle0M cdcIdleReset := by
  simp [CdcIdle0M, cdcIdleReset]

private theorem cdcIdle0M_out_s {st : AxilCdcState} (h : CdcIdle0M st) :
    (cdcOut st).s = defaultAxilRsp := by
  rcases h with ⟨_, _, h1, h2, h3, h4, _, _, _, _, _, _, _, h5, h6, h7, h8, _, _, _, _, _⟩
  simp [cdcOut, cdcOutOf, wrOut, rdOut, defaultAxilRsp, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem cdcIdle0M_step_both {st : AxilCdcState} (h : CdcIdle0M st) (inp : AxilCdcIn)
    (htS : inp.ticks.tick_s_clk = 1#1) (htM : inp.ticks.tick_m_clk = 1#1)
    (hMode : inp.clkmode = 0#2) (hSRst : inp.s.s_rst = 0#1) (hMRst : inp.m.m_rst = 0#1)
    (hAw : inp.s.s.aw.valid = 0#1) (hW : inp.s.s.w.valid = 0#1) (hAr : inp.s.s.ar.valid = 0#1)
    (hMb : inp.m.m.b = { resp := 0#2, valid := 0#1 }) :
    CdcIdle0M (stepCdc st inp).1 := by
  rcases h with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, wm,
                 r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm⟩
  rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec]
  simp [CdcIdle0M, cdcWrInOf, cdcRdInOf, wrSNext, wrMNext, rdSNext, rdMNext,
        CdcWr.syncTap, CdcRd.syncTap, cdcIdleReset,
        w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, wm,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm,
        htS, htM, hMode, hSRst, hMRst, hAw, hW, hAr, hMb]

private theorem mapped_dmaArb_core0 (act : BitVec 1) (addr : BitVec 32)
    (hAddr : addr = 0x60000004#32 ∨ addr = 0x60010004#32) :
    let st : DmaArbState := { dma_owner := 0#2, dma_active := act }
    let inp : DmaArbIn :=
      { reset_n := 1#1, mem_valid := 1#4, mem_ready := 0#4, ext_addr := 1#4, mem_instr := 0#4,
        mem_addr := .cons addr (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil))),
        mem_wdata := .cons 0#32 (.cons 0#32 (.cons 0#32 (.cons 0#32 .nil))),
        mem_wstrb := .cons 0#4 (.cons 0#4 (.cons 0#4 (.cons 0#4 .nil))),
        dma_ready := 0#1 }
    let res := qDmaArbGlue.stepFn st.toQ inp.toQ
    DmaArbState.ofQ res.1 = { dma_owner := 0#2, dma_active := 1#1 } ∧
    DmaArbOut.ofQ res.2 =
      { dma_owner := 0#2, dma_active := act, adapter_mem_valid := act, adapter_mem_instr := 0#1,
        adapter_mem_addr := addr, adapter_mem_wdata := 0#32, adapter_mem_wstrb := 0#4 } := by
  have hb : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
  rcases hAddr with rfl | rfl <;> rcases hb act with rfl | rfl <;>
    exact ⟨by dsimp only [DmaArbState.ofQ]; congr 1 <;> decide,
           by dsimp only [DmaArbOut.ofQ]; congr 1 <;> decide⟩

private def WrMasterQuiet (wr : CrossbarWrState) : Prop :=
  wrQuiescent wr ∧
  wr.m0.reg.aw.m_axil_avalid_reg = 0#1 ∧
  wr.m0.reg.w.m_axil_wvalid_reg = 0#1 ∧ wr.m0.reg.w.temp_m_axil_wvalid_reg = 0#1 ∧
  wr.m1.reg.aw.m_axil_avalid_reg = 0#1 ∧
  wr.m1.reg.w.m_axil_wvalid_reg = 0#1 ∧ wr.m1.reg.w.temp_m_axil_wvalid_reg = 0#1

private theorem wrMasterQuiet_reset : WrMasterQuiet crossbarWrResetState :=
  ⟨wrQuiescent_reset, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wrMasterQuiet_step (wr : CrossbarWrState) (inp : CrossbarWrIn)
    (hq : WrMasterQuiet wr) (hRst : inp.rst = 0#1) (hAw0 : inp.s.aw.valid = 0#1) :
    let res := crossbarWrStepSpec wr inp
    WrMasterQuiet res.1 ∧ res.2.s.awready = 0#1 ∧ res.2.s.wready = 0#1 ∧ res.2.s.b.valid = 0#1 ∧
    res.2.m0.aw.valid = 0#1 ∧ res.2.m0.w.valid = 0#1 ∧
    res.2.m1.aw.valid = 0#1 ∧ res.2.m1.w.valid = 0#1 := by
  rcases hq with ⟨hQ, h0A, h0W, h0T, h1A, h1W, h1T⟩
  have hS := wrQuiescent_idle_step wr inp hQ hRst hAw0
  rcases hQ with ⟨_, _, _, _, _, _, _, _, _, _, _, h0Gv, _, _, h1Gv, _, _, h0Wv, _, _, h1Wv, _⟩
  refine ⟨⟨hS.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hS.2.1, hS.2.2.1, hS.2.2.2,
    h0A, h0W, h1A, h1W⟩
  · dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec]
    simp [hRst, h0Gv, h0A]
  · dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec]
    simp [hRst, h0Wv, h0W, h0T]
  · dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec]
    simp [hRst, h0Wv, h0W, h0T]
  · dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec]
    simp [hRst, h1Gv, h1A]
  · dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec]
    simp [hRst, h1Wv, h1W, h1T]
  · dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec]
    simp [hRst, h1Wv, h1W, h1T]

private theorem stepBdmaSys_mappedRd_fields (st : BdmaSysState) (addr : BitVec 32) :
    let inp := mkMappedRdIn addr
    let arbIn : DmaArbIn :=
      { reset_n := 1#1, mem_valid := 1#4, mem_ready := 0#4, ext_addr := 1#4, mem_instr := 0#4,
        mem_addr := QVec.cons addr (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 .nil))),
        mem_wdata := QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 .nil))),
        mem_wstrb := QVec.cons 0#4 (QVec.cons 0#4 (QVec.cons 0#4 (QVec.cons 0#4 .nil))),
        dma_ready := st.adapter.mem_ready_reg }
    let arbRes := qDmaArbGlue.stepFn st.arb.toQ arbIn.toQ
    let arbOut := DmaArbOut.ofQ arbRes.2
    let memReq : PicoMemReq :=
      { mem_valid := arbOut.adapter_mem_valid, mem_instr := arbOut.adapter_mem_instr,
        mem_addr := arbOut.adapter_mem_addr, mem_wdata := arbOut.adapter_mem_wdata,
        mem_wstrb := arbOut.adapter_mem_wstrb }
    let adapterProbeIn : PicoAxilAdapterIn :=
      { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1, mem_axi_bvalid := 0#1,
        mem_axi_arready := 0#1, mem_axi_rvalid := 0#1, mem_axi_rdata := 0#32, mem := memReq }
    let xIn : CrossbarIn :=
      { rst := 0#1,
        s := (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn st.adapter.toQ
                adapterProbeIn.toQ).2).axi,
        m0 := (cdcOut st.periCdc).s, m1 := (cdcOut st.memCdc).s }
    let xRes := qCrossbar.stepFn st.xbar.toQ xIn.toQ
    let xOut := CrossbarOut.ofQ xRes.2
    let adapterIn : PicoAxilAdapterIn :=
      { resetn := 1#1, mem_axi_awready := xOut.s.awready, mem_axi_wready := xOut.s.wready,
        mem_axi_bvalid := xOut.s.b.valid, mem_axi_arready := xOut.s.arready,
        mem_axi_rvalid := xOut.s.r.valid, mem_axi_rdata := xOut.s.r.data, mem := memReq }
    let sfrOut := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st.sfr.toQ
        ({ defaultMainSfrIn with resetn := 1#1 } : MainSfrIn).toQ).2
    let memFiltIn : AxilFilterIn :=
      { s := (cdcOut st.memCdc).m
      , m := { defaultAxilRsp with arready := 0#1 }
      , cfg := memFilterCfgOf sfrOut }
    let periFiltIn : AxilFilterIn :=
      { s := (cdcOut st.periCdc).m
      , m := defaultAxilRsp
      , cfg := periFilterCfgOf sfrOut }
    let nxt := (stepBdmaSys st inp).1
    nxt.arb = DmaArbState.ofQ arbRes.1 ∧
    nxt.adapter = PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stepFn st.adapter.toQ
      adapterIn.toQ).1 ∧
    nxt.xbar = CrossbarState.ofQ xRes.1 ∧
    nxt.memCdc = (stepCdc st.memCdc
      { ticks := { tick_s_clk := 1#1, tick_m_clk := 1#1 }, clkmode := sfrOut.clockingMode,
        s := { s_rst := 0#1, s := xOut.m1 },
        m := { m_rst := 0#1, m := (evalFilter memFiltIn).s } }).1 ∧
    nxt.periCdc = (stepCdc st.periCdc
      { ticks := { tick_s_clk := 1#1, tick_m_clk := 1#1 }, clkmode := sfrOut.clockingMode,
        s := { s_rst := 0#1, s := xOut.m0 },
        m := { m_rst := 0#1, m := (evalFilter periFiltIn).s } }).1 := by
  have hRst0 : BitVec.ofBool ((1#1 : BitVec 1) == 0#1) = 0#1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [stepBdmaSys, mkMappedRdIn]
    simp only [hRst0, ↓reduceIte]

private def mappedRdS1 : CrossbarRdState :=
  { crossbarRdResetState with
    sReg := { crossbarRdResetState.sReg with m_axil_rready_reg := 1#1 }
  , m0   := { crossbarRdMasterResetState with
              reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } }
  , m1   := { crossbarRdMasterResetState with
              reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } } }

private def mappedRdS2 (addr : BitVec 32) : CrossbarRdState :=
  { mappedRdS1 with
    sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 1#1,
               m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
  , m0    := { mappedRdS1.m0 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                           m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 } }
  , m1    := { mappedRdS1.m1 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                           m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 } } }

private def mappedRdS3 (addr : BitVec 32) : CrossbarRdState :=
  { mappedRdS2 addr with
    sFifo := { slaveRespFifoResetState with
               fifo_wr_ptr_reg := 1#6,
               fifo_select := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1) }
  , sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 1#1,
               m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
  , m1    := { (mappedRdS2 addr).m1 with
               arb := { grant_reg := 1#1, grant_valid_reg := 1#1, grant_encoded_reg := 0#1 } } }

private def mappedRdS4 (addr : BitVec 32) : CrossbarRdState :=
  { mappedRdS3 addr with
    sFifo := { (mappedRdS3 addr).sFifo with
               fifo_rd_ptr_reg := 1#6, fifo_rd_select_reg := 1#1, fifo_rd_valid_reg := 1#1 }
  , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1, m_select_reg := 1#1,
               m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
  , m1    := { fifo := { masterFifoResetState with fifo_wr_ptr_reg := 1#6 }
             , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
             , reg  := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr,
                         m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 1#1 } } }

private def mappedRdStep4 (addr : BitVec 32) : Nat → CrossbarRdState
  | 0 => crossbarRdResetState
  | 1 => mappedRdS1
  | 2 => mappedRdS2 addr
  | 3 => mappedRdS3 addr
  | _ => mappedRdS4 addr

private def mappedRdTr (addr : BitVec 32) : Nat → BdmaSysIn :=
  fun _ => mkMappedRdIn addr

private theorem mapped_bdma_sfr_const (addr : BitVec 32) (k : Nat) :
    (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).sfr = mappedFilterSfr := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hP01 : (0#1 : BitVec 1) ≠ 1#1 := by decide
    have hR10 : (1#1 : BitVec 1) ≠ 0#1 := by decide
    dsimp only [bdmaSysStateAt, stepBdmaSys, mappedRdTr, mkMappedRdIn]
    simp only [hP01, hR10, or_self, ↓reduceIte]; exact ih

private theorem mapped_bdma_step4 (addr : BitVec 32)
    (hAddr : addr = 0x60000004#32 ∨ addr = 0x60010004#32) :
    ∀ k ≤ 4,
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).arb =
        { dma_owner := 0#2, dma_active := if k = 0 then 0#1 else 1#1 } ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).adapter = adapterIdleState ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).xbar.rd = mappedRdStep4 addr k ∧
      WrMasterQuiet (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).xbar.wr ∧
      CdcIdle0M (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).memCdc ∧
      CdcIdle0M (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).periCdc := by
  have hMem : inMemWindow addr = true := by rcases hAddr with rfl | rfl <;> decide
  have hNotPeri : inPeriWindow addr = false := by rcases hAddr with rfl | rfl <;> decide
  have hG := bv6_fifo_ground_extracts
  have hSfrC := mapped_bdma_sfr_const addr
  intro k hk
  induction k with
  | zero =>
    exact ⟨rfl, rfl, rfl, wrMasterQuiet_reset, cdcIdle0M_reset, cdcIdle0M_reset⟩
  | succ m ih =>
    obtain ⟨hArbM, hAdM, hRdM, hWrQM, hMemM, hPeriM⟩ := ih (Nat.le_of_succ_le hk)
    have hArbS := mapped_dmaArb_core0 (if m = 0 then 0#1 else 1#1) addr hAddr
    have hMemS := cdcIdle0M_out_s hMemM
    have hPeriS := cdcIdle0M_out_s hPeriM
    let stM := bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) m
    let memReqM : PicoMemReq :=
      { mem_valid := if m = 0 then 0#1 else 1#1, mem_instr := 0#1,
        mem_addr := addr, mem_wdata := 0#32, mem_wstrb := 0#4 }
    let probeM : PicoAxilAdapterIn :=
      { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1, mem_axi_bvalid := 0#1,
        mem_axi_arready := 0#1, mem_axi_rvalid := 0#1, mem_axi_rdata := 0#32, mem := memReqM }
    have hPrEq := congrArg Prod.snd (qPicoAxilAdapter_step_eq adapterIdleState probeM)
    dsimp only at hPrEq
    let xInM : CrossbarIn :=
      { rst := 0#1, s := (adapterStepSpec adapterIdleState probeM).2.axi,
        m0 := defaultAxilRsp, m1 := defaultAxilRsp }
    have hXbDec := qCrossbar_step_decomposes stM.xbar xInM
    have hRdEq := qCrossbarRd_step_eq stM.xbar.rd (crossbarInToRd xInM)
    have hWrEq := qCrossbarWr_step_eq stM.xbar.wr (crossbarInToWr xInM)
    have hWrS := wrMasterQuiet_step stM.xbar.wr (crossbarInToWr xInM) hWrQM rfl
      (by dsimp only [crossbarInToWr, xInM, adapterStepSpec, probeM, memReqM]; simp)
    have hRdStep : (crossbarRdStepSpec (mappedRdStep4 addr m) (crossbarInToRd xInM)).1 =
          mappedRdStep4 addr (m + 1) ∧
        (crossbarRdStepSpec (mappedRdStep4 addr m) (crossbarInToRd xInM)).2.s.arready = 0#1 ∧
        (crossbarRdStepSpec (mappedRdStep4 addr m) (crossbarInToRd xInM)).2.s.r.valid = 0#1 ∧
        (crossbarRdStepSpec (mappedRdStep4 addr m) (crossbarInToRd xInM)).2.m0.ar.valid = 0#1 ∧
        (crossbarRdStepSpec (mappedRdStep4 addr m) (crossbarInToRd xInM)).2.m1.ar.valid =
          0#1 := by
      have hmLt : m < 4 := Nat.lt_of_succ_le hk
      dsimp only [crossbarInToRd, xInM, probeM, memReqM]
      match m with
      | 0 | 1 | 2 | 3 =>
        dsimp only [mappedRdStep4, mappedRdS1, mappedRdS2, mappedRdS3, mappedRdS4,
          crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
          slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
          rSkidSliceEco13Spec, adapterStepSpec, adapterIdleState, defaultAxilRsp,
          crossbarRdResetState, crossbarRdMasterResetState,
          slaveRespFifoResetState, masterFifoResetState]
        simp only [hG, hMem, hNotPeri]
        exact ⟨rfl, trivial, trivial, trivial, trivial⟩
      | m + 4 => omega
    have hAdStep : (adapterStepSpec adapterIdleState
        { resetn := 1#1,
          mem_axi_awready := (crossbarWrStepSpec stM.xbar.wr (crossbarInToWr xInM)).2.s.awready,
          mem_axi_wready := (crossbarWrStepSpec stM.xbar.wr (crossbarInToWr xInM)).2.s.wready,
          mem_axi_bvalid := (crossbarWrStepSpec stM.xbar.wr (crossbarInToWr xInM)).2.s.b.valid,
          mem_axi_arready := (crossbarRdStepSpec stM.xbar.rd (crossbarInToRd xInM)).2.s.arready,
          mem_axi_rvalid := (crossbarRdStepSpec stM.xbar.rd (crossbarInToRd xInM)).2.s.r.valid,
          mem_axi_rdata := (crossbarRdStepSpec stM.xbar.rd (crossbarInToRd xInM)).2.s.r.data,
          mem := memReqM }).1 = adapterIdleState := by
      dsimp only [adapterStepSpec, memReqM]
      rw [hRdM, hRdStep.2.1, hRdStep.2.2.1, hWrS.2.2.2.1]
      by_cases hm0 : m = 0 <;> simp [hm0, adapterIdleState]
    have hXbIn :
        ({ rst := 0#1
         , s := (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn adapterIdleState.toQ
             probeM.toQ).2).axi
         , m0 := defaultAxilRsp, m1 := defaultAxilRsp } : CrossbarIn) = xInM := by
      dsimp only [xInM]; rw [congrArg PicoAxilAdapterOut.axi hPrEq]
    have hXb1 : CrossbarState.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).1 =
        { wr := (crossbarWrStepSpec stM.xbar.wr (crossbarInToWr xInM)).1
        , rd := (crossbarRdStepSpec stM.xbar.rd (crossbarInToRd xInM)).1 } := by
      have hW1 := congrArg Prod.fst hWrEq
      have hR1 := congrArg Prod.fst hRdEq
      dsimp only at hW1 hR1
      rw [hXbDec.1, hW1, hR1]
    have hXb2 : CrossbarOut.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).2 =
        combineCrossbarOut (crossbarWrStepSpec stM.xbar.wr (crossbarInToWr xInM)).2
          (crossbarRdStepSpec stM.xbar.rd (crossbarInToRd xInM)).2 := by
      have hW2 := congrArg Prod.snd hWrEq
      have hR2 := congrArg Prod.snd hRdEq
      dsimp only at hW2 hR2
      rw [hXbDec.2, hW2, hR2]
    have hAdNextEq := congrArg Prod.fst (qPicoAxilAdapter_step_eq adapterIdleState
      { resetn := 1#1
      , mem_axi_awready := (CrossbarOut.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).2).s.awready
      , mem_axi_wready := (CrossbarOut.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).2).s.wready
      , mem_axi_bvalid := (CrossbarOut.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).2).s.b.valid
      , mem_axi_arready := (CrossbarOut.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).2).s.arready
      , mem_axi_rvalid := (CrossbarOut.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).2).s.r.valid
      , mem_axi_rdata := (CrossbarOut.ofQ (qCrossbar.stepFn stM.xbar.toQ xInM.toQ).2).s.r.data
      , mem := memReqM })
    dsimp only at hAdNextEq
    have hFlds := stepBdmaSys_mappedRd_fields stM addr
    dsimp only at hFlds
    have hSys1 : bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) (m + 1) =
        (stepBdmaSys stM (mkMappedRdIn addr)).1 := rfl
    have hAdRdy : adapterIdleState.mem_ready_reg = 0#1 := rfl
    rw [hSys1, hFlds.1, hFlds.2.1, hFlds.2.2.1, hFlds.2.2.2.1, hFlds.2.2.2.2]
    rw [hArbM, hAdM, hAdRdy, hMemS, hPeriS]
    rw [hArbS.1, hArbS.2]
    have hStepAll :
        ({ dma_owner := 0#2, dma_active := 1#1 } : DmaArbState) =
          { dma_owner := 0#2, dma_active := if m + 1 = 0 then 0#1 else 1#1 } := rfl
    refine ⟨hStepAll, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hXbIn, hAdNextEq, hXb2]; exact hAdStep
    · rw [hXbIn, hXb1, hRdM]; exact hRdStep.1
    · rw [hXbIn, hXb1]; exact hWrS.1
    · rw [hXbIn, hXb2]
      refine cdcIdle0M_step_both hMemM _ rfl rfl ?_ rfl rfl
        hWrS.2.2.2.2.2.2.1 hWrS.2.2.2.2.2.2.2 (by rw [hRdM]; exact hRdStep.2.2.2.2) ?_
      · dsimp only
        rw [(mainSfrOut_filter_fields stM.sfr _).2.2.2.2,
            show stM.sfr = mappedFilterSfr from hSfrC m]; rfl
      · dsimp only; rw [evalFilter_spec]; rfl
    · rw [hXbIn, hXb2]
      refine cdcIdle0M_step_both hPeriM _ rfl rfl ?_ rfl rfl
        hWrS.2.2.2.2.1 hWrS.2.2.2.2.2.1 (by rw [hRdM]; exact hRdStep.2.2.2.1) ?_
      · dsimp only
        rw [(mainSfrOut_filter_fields stM.sfr _).2.2.2.2,
            show stM.sfr = mappedFilterSfr from hSfrC m]; rfl
      · dsimp only; rw [evalFilter_spec]; rfl

private theorem mapped_bdma_9cycle (addr : BitVec 32)
    (hAddr : addr = 0x60000004#32 ∨ addr = 0x60010004#32) :
    (bdmaSysOutAt mappedBdmaInit (mappedRdTr addr) 4).xbarOut.m1.ar =
      { addr := addr, prot := 0#3, valid := 1#1 } ∧
    (bdmaSysOutAt mappedBdmaInit (mappedRdTr addr) 9).axim.ar =
      { addr := filterAddr addr (memFilterCfgOfState mappedFilterSfr)
      , prot := 0#3, valid := 1#1 } := by
  have hSfrC := mapped_bdma_sfr_const addr
  have hClkM : ∀ k, (bdmaSysOutAt mappedBdmaInit (mappedRdTr addr) k).sfrOut.clockingMode = 0#2 :=
    fun k => by
      dsimp only [bdmaSysOutAt, stepBdmaSys]
      exact (mainSfrOut_filter_fields _ _).2.2.2.2.trans (by rw [hSfrC k]; rfl)
  obtain ⟨_, _, hRd4, _, hMem4, _⟩ := mapped_bdma_step4 addr hAddr 4 (Nat.le_refl 4)
  have hOut4 : (bdmaSysOutAt mappedBdmaInit (mappedRdTr addr) 4).xbarOut.m1.ar =
      { addr := addr, prot := 0#3, valid := 1#1 } := by
    dsimp only [bdmaSysOutAt, stepBdmaSys]
    rw [(qCrossbar_step_decomposes _ _).2]
    have hR := congrArg Prod.snd
      (qCrossbarRd_step_eq (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 4).xbar.rd
        (crossbarInToRd (xbarInAt mappedBdmaInit (mappedRdTr addr) 4)))
    dsimp only [xbarInAt, combineCrossbarOut] at hR ⊢
    rw [hR]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec]
    rw [hRd4]; rfl
  have hRdStepCdc : ∀ k, (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) (k + 1)).memCdc.rd =
      { sDom := rdSNext 1#1 0#2
          { s_rst := 0#1
          , s := { ar := (bdmaSysOutAt mappedBdmaInit (mappedRdTr addr) k).xbarOut.m1.ar
                 , rready := (bdmaSysOutAt mappedBdmaInit (mappedRdTr addr) k).xbarOut.m1.rready } }
          (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).memCdc.rd.sDom
          (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).memCdc.rd.mDom
      , mDom := rdMNext 1#1 0#2
          { m_rst := 0#1
          , m := { arready := 0#1, r := defaultAxilRsp.r } }
          (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).memCdc.rd.sDom
          (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) k).memCdc.rd.mDom } := by
    intro k
    have hCk := hClkM k
    have hEval : ∀ (s : AxilReq) (m : AxilRsp) (cfg : AxilFilterCfg),
        (evalFilter { s := s, m := m, cfg := cfg }).s.arready = m.arready ∧
        (evalFilter { s := s, m := m, cfg := cfg }).s.r = m.r := fun s m cfg => by
      rw [evalFilter_spec]; exact ⟨rfl, rfl⟩
    dsimp only [bdmaSysStateAt, bdmaSysOutAt, stepBdmaSys] at hCk ⊢
    rw [stepCdc_split, stepCdcRd_spec]
    dsimp only [cdcRdInOf]
    rw [hCk, (hEval _ _ _).1, (hEval _ _ _).2]
    rfl
  rcases hMem4 with ⟨_, _, _, _, _, _, _, _, _, _, _,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm⟩
  have h5 := hRdStepCdc 4
  have hs5 :
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.s_state_reg = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.s_flag_reg = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.s_axil_araddr_reg = addr ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.s_axil_arprot_reg = 0#3 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.s_axil_arvalid_reg = 1#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.mDom.m_state_reg = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.mDom.s_flag_sync_reg_1 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.mDom.s_flag_sync_reg_2 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.mDom.s_clkmode_0 = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.mDom.s_clkmode_1 = 0#2 := by
    rw [h5, hOut4]
    simp [rdSNext, rdMNext, CdcRd.syncTap, cdcIdleReset,
          r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm]
  have h6 := hRdStepCdc 5
  have hs6 :
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.s_flag_reg = 1#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.s_axil_araddr_reg = addr ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.s_axil_arprot_reg = 0#3 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.s_axil_arvalid_reg = 1#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.s_state_reg = 1#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.m_flag_sync_reg_1 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.m_flag_sync_reg_2 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.m_clkmode_0 = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.sDom.m_clkmode_1 = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.mDom.m_state_reg = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.mDom.m_flag_reg = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.mDom.s_flag_sync_reg_1 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.mDom.s_flag_sync_reg_2 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.mDom.s_clkmode_0 = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 6).memCdc.rd.mDom.s_clkmode_1 = 0#2 := by
    have hm5 : (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.mDom.m_flag_reg = 0#1 ∧
        (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.m_flag_sync_reg_1 = 0#1 ∧
        (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.m_flag_sync_reg_2 = 0#1 ∧
        (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.m_clkmode_0 = 0#2 ∧
        (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 5).memCdc.rd.sDom.m_clkmode_1 = 0#2 := by
      rw [h5]; simp [rdSNext, rdMNext, CdcRd.syncTap, cdcIdleReset,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm]
    rw [h6]
    simp [rdSNext, rdMNext, CdcRd.syncTap,
          hs5.1, hs5.2.1, hs5.2.2.1, hs5.2.2.2.1, hs5.2.2.2.2.1, hs5.2.2.2.2.2.1,
          hs5.2.2.2.2.2.2.1, hs5.2.2.2.2.2.2.2.1, hs5.2.2.2.2.2.2.2.2.1, hs5.2.2.2.2.2.2.2.2.2,
          hm5.1, hm5.2.1, hm5.2.2.1, hm5.2.2.2.1, hm5.2.2.2.2]
  have h7 := hRdStepCdc 6
  have hs7 :
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.s_flag_reg = 1#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.s_axil_araddr_reg = addr ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.s_axil_arprot_reg = 0#3 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.s_axil_arvalid_reg = 1#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.s_state_reg = 1#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.m_flag_sync_reg_1 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.m_flag_sync_reg_2 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.m_clkmode_0 = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.sDom.m_clkmode_1 = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.mDom.m_state_reg = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.mDom.m_flag_reg = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.mDom.s_flag_sync_reg_1 = 1#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.mDom.s_flag_sync_reg_2 = 0#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.mDom.s_clkmode_0 = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 7).memCdc.rd.mDom.s_clkmode_1 = 0#2 := by
    rw [h7]
    simp [rdSNext, rdMNext, CdcRd.syncTap,
          hs6.1, hs6.2.1, hs6.2.2.1, hs6.2.2.2.1, hs6.2.2.2.2.1, hs6.2.2.2.2.2.1,
          hs6.2.2.2.2.2.2.1, hs6.2.2.2.2.2.2.2.1, hs6.2.2.2.2.2.2.2.2.1, hs6.2.2.2.2.2.2.2.2.2.1,
          hs6.2.2.2.2.2.2.2.2.2.2.1, hs6.2.2.2.2.2.2.2.2.2.2.2.1, hs6.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hs6.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs6.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have h8 := hRdStepCdc 7
  have hs8 :
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 8).memCdc.rd.sDom.s_axil_araddr_reg = addr ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 8).memCdc.rd.sDom.s_axil_arprot_reg = 0#3 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 8).memCdc.rd.mDom.m_state_reg = 0#2 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 8).memCdc.rd.mDom.s_flag_sync_reg_2 = 1#1 ∧
      (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 8).memCdc.rd.mDom.s_clkmode_1 = 0#2 := by
    rw [h8]
    simp [rdSNext, rdMNext, CdcRd.syncTap,
          hs7.1, hs7.2.1, hs7.2.2.1, hs7.2.2.2.1, hs7.2.2.2.2.1, hs7.2.2.2.2.2.1,
          hs7.2.2.2.2.2.2.1, hs7.2.2.2.2.2.2.2.1, hs7.2.2.2.2.2.2.2.2.1, hs7.2.2.2.2.2.2.2.2.2.1,
          hs7.2.2.2.2.2.2.2.2.2.2.1, hs7.2.2.2.2.2.2.2.2.2.2.2.1, hs7.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hs7.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs7.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have h9 := hRdStepCdc 8
  have hmAr9 : (cdcOut (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 9).memCdc).m.ar =
      { addr := addr, prot := 0#3, valid := 1#1 } := by
    dsimp only [cdcOut, cdcOutOf, rdOut]; rw [h9]
    simp [rdMNext, CdcRd.syncTap, hs8.1, hs8.2.1, hs8.2.2.1, hs8.2.2.2.1, hs8.2.2.2.2]
  refine ⟨hOut4, ?_⟩
  have hF9 :=
    (stepBdmaSys_filter_outs (bdmaSysStateAt mappedBdmaInit (mappedRdTr addr) 9)
      (mappedRdTr addr 9)).2.2.1
  dsimp only [bdmaSysOutAt]
  rw [hF9, evalFilter_spec, hSfrC 9, hmAr9]

/-- **R101 `P2-11` Multi-Cycle End-to-End `stepBdmaSys` Mapped Read → CDC → Filter Witness
(`<= std3`):**
Executes `stepBdmaSys` for 9 cycles from reset (`mappedBdmaInit`, range 0 = `[0x6000_0000,
0x6001_0000)`, `mem_gutter = 0x7FFF_FFFC`, `sfr_config = 0#10`) through ALL 5 pipeline stages
(`DmaArbGlue → PicoAxilAdapter → Crossbar m1 → 2-stage async mem_cdc → mem_filter`):
1. Allowed read `0x6000_0004` emerges at `xbarOut.m1.ar` (cycle `4`) and passes through
   `mem_filter` unchanged at `axim.ar` (cycle `9`: `0x6000_0004`).
2. Disallowed read `0x6001_0004` emerges at `xbarOut.m1.ar` (cycle `4`) and is redirected by
   `mem_filter` to `mem_gutter` at `axim.ar` (cycle `9`: `0x7FFF_FFFC`). -/
theorem bdma_multicycle_mapped_filter_witness :
    let trAllow : Nat → BdmaSysIn := fun _ => mkMappedRdIn 0x60000004#32
    let trDeny  : Nat → BdmaSysIn := fun _ => mkMappedRdIn 0x60010004#32
    (bdmaSysOutAt mappedBdmaInit trAllow 4).xbarOut.m1.ar =
      { addr := 0x60000004#32, prot := 0#3, valid := 1#1 } ∧
    (bdmaSysOutAt mappedBdmaInit trAllow 9).axim.ar =
      { addr := 0x60000004#32, prot := 0#3, valid := 1#1 } ∧
    (bdmaSysOutAt mappedBdmaInit trDeny 4).xbarOut.m1.ar =
      { addr := 0x60010004#32, prot := 0#3, valid := 1#1 } ∧
    (bdmaSysOutAt mappedBdmaInit trDeny 9).axim.ar =
      { addr := 0x7FFFFFFC#32, prot := 0#3, valid := 1#1 } := by
  have hAllow := mapped_bdma_9cycle 0x60000004#32 (Or.inl rfl)
  have hDeny := mapped_bdma_9cycle 0x60010004#32 (Or.inr rfl)
  have hCfg : memFilterCfgOfState mappedFilterSfr =
      { base := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        length := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        gutter := 0x7FFFFFFC#32, disable_filter := 0#1 } := by
    dsimp only [memFilterCfgOfState, mappedFilterSfr]; congr 1
  dsimp only at hAllow hDeny ⊢
  rw [hCfg] at hAllow hDeny
  exact ⟨hAllow.1, hAllow.2.trans (by congr 1), hDeny.1, hDeny.2.trans (by congr 1)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaMappedFilterWitness
