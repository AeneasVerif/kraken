/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO Closed-Loop `/prv_axil ↔ /axil_demux` Bridge Step Lemmas (`P1-6`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridgeStep`)

Core definitions, 5-phase closed-loop invariant, and single-step transition lemmas supporting
`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge` (which re-exports this
module and proves the multi-cycle headline theorems):

1. **`qPicoAxilAdapter_satisfies_noEco13Backpressure`**: proves that over ANY multi-cycle trace
   of idle, read, and write transactions (even though `/prv_axil` drives `s.rready = 0#1` on
   every idle cycle and every write cycle!), `(st t).xbar.rd.sReg.s_axil_rvalid_reg = 1#1 →
   (coupledXbarIn (st t) (tr t)).s.rready = 1#1`, and hence `rdNoEco13Backpressure` holds at
   EVERY cycle `t : Nat`.
2. **`qAdapterCrossbar_discharges_single_outstanding_immunity`**: proves that the coupled
   `/prv_axil ↔ /axil_demux` trace discharges ALL preconditions of AND yields:
   - `qCrossbarRd_single_outstanding_immune` (R95 `P0-10` read immunity),
   - `qCrossbarWr_single_outstanding_immune` (R95 `P0-10` & `P0-11` write immunity),
   - `axilCrossbarAddrStable`, `qCrossbar_bdma_isolation_trace`,
     `qCrossbar_req_rsp_conservation_trace_safe`, and `qCrossbar_master_and_w_conservation_trace`.
3. **`qAdapterCrossbar_bridge_nonvacuous`**: concrete multi-cycle execution on
   `stepAdapterCrossbar` from `adapterCrossbarResetState` exercising idle (`s.rready = 0`) →
   mapped read (`0x4000_0000`, `s.rready = 1`) → release idle (`s.rready = 0`) → mapped write
   (`0x6000_0000`, `s.rready = 0` throughout!) → release idle (`s.rready = 0`), instantiating
   every bridge hypothesis (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. Exact Closed-Loop `/prv_axil ↔ /axil_demux` Coupling (`624` FF) -/

/-- Combined state of `/prv_axil` (`5` FF) coupled to `/axil_demux` (`619` FF). -/
structure AdapterCrossbarState where
  adapter : PicoAxilAdapterState
  xbar    : CrossbarState

/-- External inputs to the coupled `/prv_axil ↔ /axil_demux` fabric. -/
structure AdapterCrossbarIn where
  resetn : BitVec 1
  mem    : PicoMemReq
  m0     : AxilRsp
  m1     : AxilRsp

/-- Observable outputs of the coupled `/prv_axil ↔ /axil_demux` fabric. -/
structure AdapterCrossbarOut where
  adapterOut : PicoAxilAdapterOut
  xbarOut    : CrossbarOut

/-- Canonical reset/idle state of the coupled `/prv_axil ↔ /axil_demux` fabric. -/
@[expose] def adapterCrossbarResetState : AdapterCrossbarState :=
  { adapter := adapterIdleState, xbar := crossbarResetState }

/-- Combinational AXI4-Lite request driven by `qPicoAxilAdapter` from `(st, mem)` (independent
of slave response signals `awready`/`wready`/`bvalid`/`arready`/`rvalid`/`rdata`). -/
@[expose] def adapterAxiReqOf (st : PicoAxilAdapterState) (mem : PicoMemReq) : AxilReq :=
  let probeIn : PicoAxilAdapterIn :=
    { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
      mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
      mem_axi_rdata := 0#32, mem := mem }
  (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn st.toQ probeIn.toQ).2).axi

/-- Crossbar input bundle driven by the coupled adapter and external masters `m0`/`m1`. -/
@[expose] def coupledXbarIn (st : AdapterCrossbarState) (inp : AdapterCrossbarIn) : CrossbarIn :=
  { rst := BitVec.ofBool (inp.resetn == 0#1)
  , s   := adapterAxiReqOf st.adapter inp.mem
  , m0  := inp.m0
  , m1  := inp.m1 }

/-- Adapter input bundle driven by the coupled crossbar's slave-side outputs. -/
@[expose] def coupledAdapterIn (st : AdapterCrossbarState) (inp : AdapterCrossbarIn) :
    PicoAxilAdapterIn :=
  let xOut := CrossbarOut.ofQ (qCrossbar.stepFn st.xbar.toQ (coupledXbarIn st inp).toQ).2
  { resetn          := inp.resetn
  , mem_axi_awready := xOut.s.awready
  , mem_axi_wready  := xOut.s.wready
  , mem_axi_bvalid  := xOut.s.b.valid
  , mem_axi_arready := xOut.s.arready
  , mem_axi_rvalid  := xOut.s.r.valid
  , mem_axi_rdata   := xOut.s.r.data
  , mem             := inp.mem }

/-- Exact single-cycle coupled step of `/prv_axil ↔ /axil_demux` (mirrors `BdmaIsolation`). -/
@[expose] def stepAdapterCrossbar (st : AdapterCrossbarState) (inp : AdapterCrossbarIn) :
    AdapterCrossbarState × AdapterCrossbarOut :=
  let xRes := qCrossbar.stepFn st.xbar.toQ (coupledXbarIn st inp).toQ
  let aRes := qPicoAxilAdapter.stepFn st.adapter.toQ (coupledAdapterIn st inp).toQ
  ({ adapter := PicoAxilAdapterState.ofQ aRes.1, xbar := CrossbarState.ofQ xRes.1 },
   { adapterOut := PicoAxilAdapterOut.ofQ aRes.2, xbarOut := CrossbarOut.ofQ xRes.2 })

/-- Multi-cycle state evolution of the coupled `/prv_axil ↔ /axil_demux` fabric. -/
@[expose] def adapterCrossbarStateAt (s0 : AdapterCrossbarState)
    (tr : Nat → AdapterCrossbarIn) : Nat → AdapterCrossbarState
  | 0 => s0
  | n + 1 => (stepAdapterCrossbar (adapterCrossbarStateAt s0 tr n) (tr n)).1

/-- Cycle-`t` outputs of the coupled `/prv_axil ↔ /axil_demux` fabric. -/
@[expose] def adapterCrossbarOutAt (s0 : AdapterCrossbarState)
    (tr : Nat → AdapterCrossbarIn) (t : Nat) : AdapterCrossbarOut :=
  (stepAdapterCrossbar (adapterCrossbarStateAt s0 tr t) (tr t)).2

/-- Induced `CrossbarIn` trace fed to `qCrossbar` on a coupled execution starting from reset. -/
@[expose] def coupledXbarTr (tr : Nat → AdapterCrossbarIn) (k : Nat) : CrossbarIn :=
  coupledXbarIn (adapterCrossbarStateAt adapterCrossbarResetState tr k) (tr k)

/-- Exact closed-loop algebraic identity for `adapterAxiReqOf`. -/
theorem adapterAxiReqOf_eq (st : PicoAxilAdapterState) (mem : PicoMemReq) :
    let isWrite := mem.mem_wstrb != 0#4
    let isRead  := !isWrite
    let mv      := mem.mem_valid == 1#1
    adapterAxiReqOf st mem =
      { aw     := { addr := mem.mem_addr, prot := 0#3,
                    valid := BitVec.ofBool (mv && isWrite && (st.ack_awvalid == 0#1)) }
      , w      := { data := mem.mem_wdata, strb := mem.mem_wstrb,
                    valid := BitVec.ofBool (mv && isWrite && (st.ack_wvalid == 0#1)) }
      , bready := BitVec.ofBool (mv && isWrite)
      , ar     := { addr := mem.mem_addr,
                    prot := if mem.mem_instr == 1#1 then 0b100#3 else 0b000#3,
                    valid := BitVec.ofBool (mv && isRead && (st.ack_arvalid == 0#1)) }
      , rready := BitVec.ofBool (mv && isRead) } := by
  dsimp only [adapterAxiReqOf]
  have h := congrArg Prod.snd (qPicoAxilAdapter_step_eq st
    { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
      mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
      mem_axi_rdata := 0#32, mem := mem })
  dsimp only at h; rw [h]; rfl

/-- Exact single-step functional specification equivalence for `stepAdapterCrossbar`. -/
theorem stepAdapterCrossbar_eq (st : AdapterCrossbarState) (inp : AdapterCrossbarIn) :
    let xIn := coupledXbarIn st inp
    let (xNxt, xOut) := crossbarStepSpec st.xbar xIn
    let aIn : PicoAxilAdapterIn :=
      { resetn := inp.resetn, mem_axi_awready := xOut.s.awready, mem_axi_wready := xOut.s.wready,
        mem_axi_bvalid := xOut.s.b.valid, mem_axi_arready := xOut.s.arready,
        mem_axi_rvalid := xOut.s.r.valid, mem_axi_rdata := xOut.s.r.data, mem := inp.mem }
    let (aNxt, aOut) := adapterStepSpec st.adapter aIn
    stepAdapterCrossbar st inp =
      ({ adapter := aNxt, xbar := xNxt }, { adapterOut := aOut, xbarOut := xOut }) := by
  dsimp only [stepAdapterCrossbar, coupledAdapterIn, crossbarStepSpec]
  have hX := qCrossbar_step_decomposes st.xbar (coupledXbarIn st inp)
  have hWr := qCrossbarWr_step_eq st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))
  have hRd := qCrossbarRd_step_eq st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))
  dsimp only at hX hWr hRd
  have hWr1 := congrArg Prod.fst hWr; have hWr2 := congrArg Prod.snd hWr
  have hRd1 := congrArg Prod.fst hRd; have hRd2 := congrArg Prod.snd hRd
  dsimp only at hWr1 hWr2 hRd1 hRd2
  have hX1 : CrossbarState.ofQ (qCrossbar.stepFn st.xbar.toQ (coupledXbarIn st inp).toQ).1 =
      { wr := (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).1
      , rd := (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).1 } := by
    rw [hX.1, hWr1, hRd1]
  have hX2 : CrossbarOut.ofQ (qCrossbar.stepFn st.xbar.toQ (coupledXbarIn st inp).toQ).2 =
      combineCrossbarOut
        (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).2
        (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).2 := by
    rw [hX.2, hWr2, hRd2]
  rw [hX1, hX2]
  have hA := qPicoAxilAdapter_step_eq st.adapter
    { resetn := inp.resetn
    , mem_axi_awready := (combineCrossbarOut
        (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).2
        (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).2).s.awready
    , mem_axi_wready := (combineCrossbarOut
        (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).2
        (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).2).s.wready
    , mem_axi_bvalid := (combineCrossbarOut
        (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).2
        (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).2).s.b.valid
    , mem_axi_arready := (combineCrossbarOut
        (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).2
        (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).2).s.arready
    , mem_axi_rvalid := (combineCrossbarOut
        (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).2
        (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).2).s.r.valid
    , mem_axi_rdata := (combineCrossbarOut
        (crossbarWrStepSpec st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))).2
        (crossbarRdStepSpec st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))).2).s.r.data
    , mem := inp.mem }
  have hA1 := congrArg Prod.fst hA; have hA2 := congrArg Prod.snd hA
  dsimp only at hA1 hA2
  rw [hA1, hA2]

/-- Exact projection of `adapterCrossbarStateAt` onto `qCrossbar.stateAt`. -/
theorem adapterCrossbar_xbarState_eq (tr : Nat → AdapterCrossbarIn) (k : Nat) :
    (adapterCrossbarStateAt adapterCrossbarResetState tr k).xbar =
      CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (coupledXbarTr tr i).toQ) k) := by
  induction k with
  | zero => simp [adapterCrossbarStateAt, adapterCrossbarResetState, qseq_stateAt_zero,
      CrossbarState.ofQ_toQ]
  | succ m ih =>
    simp only [adapterCrossbarStateAt, stepAdapterCrossbar, qseq_stateAt_succ]
    change CrossbarState.ofQ (qCrossbar.stepFn _ (coupledXbarTr tr m).toQ).1 = _
    rw [ih, CrossbarState.toQ_ofQ]

/-- Exact projection of `adapterCrossbarOutAt` onto `qCrossbar.outAt`. -/
theorem adapterCrossbar_xbarOut_eq (tr : Nat → AdapterCrossbarIn) (k : Nat) :
    (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut =
      CrossbarOut.ofQ
        (qCrossbar.outAt crossbarResetState.toQ (fun i => (coupledXbarTr tr i).toQ) k) := by
  simp only [adapterCrossbarOutAt, stepAdapterCrossbar, qseq_outAt_eq]
  change CrossbarOut.ofQ (qCrossbar.stepFn _ (coupledXbarTr tr k).toQ).2 = _
  rw [adapterCrossbar_xbarState_eq tr k, CrossbarState.toQ_ofQ]

/-! ## 2. Native PicoRV32 Bus + AXI4-Lite Master Contract & 5-Phase Closed-Loop Invariant -/

/-- Standard closed-loop environment contract for `/prv_axil ↔ /axil_demux`:
1. `resetn = 1` (active run after reset release).
2. PicoRV32 native bus hold-until-ready (`mem_valid = 1 ∧ mem_ready = 0 → mem' = mem`).
   **Full-chip `a_restart[dma_owner]` hazard (Audit R100 `P1-12`):** while
   `DmaArbGlue.dmaArb_hold_until_ready` holds `dma_active = 1` and `dma_owner` constant until
   `dma_ready = 1`, `DmaArbGlue.lean:126` gates `adapter_mem_valid := selValid && st.dma_active`
   combinationally from the owning core's `mem_valid[dma_owner]`. Asserting per-core
   `sfr_ctrl.restart[dma_owner]` (`a_restart[j] = 1`) while global `reset_n = 1` and a DMA
   transfer is active (`dma_active = 1`) drops `core_resetn[j] = 0` → `mem_valid[j] = 0`
   mid-transaction — violating Conjunct 2, dropping `s.rready = 0` (re-exposing ECO 13), and
   clearing `ack_arvalid`/`ack_awvalid`/`ack_wvalid` (`Adapter.lean:86`, permitting a second
   overlapping AXI transaction that re-exposes R95 P0-10/P0-11). Full-chip integration into
   `bio_bdma.sv` / `BdmaIsolation.stepBdmaSys` therefore requires the explicit host/firmware
   precondition `a_restart[dma_owner] = 0` while `dma_active = 1`.
3. 1-cycle bus release after completion (`mem_ready = 1 → mem_valid' = 0`), enforced by
   `DmaArbGlue.dmaArb_hold_until_ready` clearing `dma_active := 0` on `dma_ready = 1` (which
   forces `adapter_mem_valid = 0` on the following cycle).
4. Masters `m0`/`m1` do not assert unsolicited `r.valid` when their read FIFO is empty.
5. Masters `m0`/`m1` obey AXI4-Lite §A3.3.1 write-response dependency (no `b.valid = 1` while
   their write FIFO is empty or the `W` beat has not yet entered the crossbar master slice). -/
@[expose] def CoupledFabricContract (tr : Nat → AdapterCrossbarIn) : Prop :=
  let st (k : Nat) := adapterCrossbarStateAt adapterCrossbarResetState tr k
  (∀ k, (tr k).resetn = 1#1) ∧
  (∀ k, (tr k).mem.mem_valid = 1#1 → (st k).adapter.mem_ready_reg = 0#1 →
    (tr (k + 1)).mem = (tr k).mem) ∧
  (∀ k, (st k).adapter.mem_ready_reg = 1#1 → (tr (k + 1)).mem.mem_valid = 0#1) ∧
  (∀ k, (st k).xbar.rd.m0.fifo.fifo_wr_ptr_reg = (st k).xbar.rd.m0.fifo.fifo_rd_ptr_reg →
    (tr k).m0.r.valid = 0#1) ∧
  (∀ k, (st k).xbar.rd.m1.fifo.fifo_wr_ptr_reg = (st k).xbar.rd.m1.fifo.fifo_rd_ptr_reg →
    (tr k).m1.r.valid = 0#1) ∧
  (∀ k, ((st k).xbar.wr.m0.fifo.fifo_wr_ptr_reg = (st k).xbar.wr.m0.fifo.fifo_rd_ptr_reg ∨
         (st k).xbar.wr.sAddr.m_wc_valid_reg = 1#1 ∨
         (st k).xbar.wr.sWCtl.w_select_valid_reg = 1#1) → (tr k).m0.b.valid = 0#1) ∧
  (∀ k, ((st k).xbar.wr.m1.fifo.fifo_wr_ptr_reg = (st k).xbar.wr.m1.fifo.fifo_rd_ptr_reg ∨
         (st k).xbar.wr.sAddr.m_wc_valid_reg = 1#1 ∨
         (st k).xbar.wr.sWCtl.w_select_valid_reg = 1#1) → (tr k).m1.b.valid = 0#1)

/-- Quiescent read-crossbar state (zero active reads, idle `sAddr`/`sFifo`/`sReg`/`m0`/`m1`). -/
@[expose] def rdQuiescent (rd : CrossbarRdState) : Prop :=
  rdActiveTxn rd = 0 ∧
  rd.sAddr.state_reg = 0#1 ∧ rd.sAddr.s_axil_aready_reg = 0#1 ∧
  rd.sAddr.m_rc_valid_reg = 0#1 ∧ rd.sAddr.m_axil_avalid_reg = 0#1 ∧
  mFifoCount rd.m0.fifo = 0 ∧ mFifoCount rd.m1.fifo = 0 ∧
  rd.m0.arb.grant_reg = 0#1 ∧ rd.m0.arb.grant_valid_reg = 0#1 ∧
  rd.m0.arb.grant_encoded_reg = 0#1 ∧
  rd.m1.arb.grant_reg = 0#1 ∧ rd.m1.arb.grant_valid_reg = 0#1 ∧
  rd.m1.arb.grant_encoded_reg = 0#1 ∧
  skidSliceInv rd.sReg.m_axil_rready_reg rd.sReg.s_axil_rvalid_reg
    rd.sReg.temp_s_axil_rvalid_reg ∧
  rd.sFifo.fifo_half_full_reg = 0#1

/-- Quiescent write-crossbar state (zero active writes, idle `sAddr`/`sWCtl`/`sFifo`/`sReg`/
`m0`/`m1`). -/
@[expose] def wrQuiescent (wr : CrossbarWrState) : Prop :=
  wrActiveTxn wr = 0 ∧
  wr.sAddr.state_reg = 0#1 ∧ wr.sAddr.s_axil_aready_reg = 0#1 ∧
  wr.sAddr.m_rc_valid_reg = 0#1 ∧ wr.sAddr.m_wc_valid_reg = 0#1 ∧
  wr.sAddr.m_axil_avalid_reg = 0#1 ∧
  wr.sWCtl.w_select_valid_reg = 0#1 ∧ wr.sWCtl.w_drop_reg = 0#1 ∧
  mFifoCount wr.m0.fifo = 0 ∧ mFifoCount wr.m1.fifo = 0 ∧
  wr.m0.arb.grant_reg = 0#1 ∧ wr.m0.arb.grant_valid_reg = 0#1 ∧
  wr.m0.arb.grant_encoded_reg = 0#1 ∧
  wr.m1.arb.grant_reg = 0#1 ∧ wr.m1.arb.grant_valid_reg = 0#1 ∧
  wr.m1.arb.grant_encoded_reg = 0#1 ∧
  wr.m0.wCtl.w_select_reg = 0#1 ∧ wr.m0.wCtl.w_select_valid_reg = 0#1 ∧
  wr.m0.wCtl.w_select_new_reg = 1#1 ∧
  wr.m1.wCtl.w_select_reg = 0#1 ∧ wr.m1.wCtl.w_select_valid_reg = 0#1 ∧
  wr.m1.wCtl.w_select_new_reg = 1#1 ∧
  simpleSliceInv wr.sReg.m_axil_bready_reg wr.sReg.s_axil_bvalid_reg ∧
  wr.sFifo.fifo_half_full_reg = 0#1

@[expose] def rdDecCnt (s : CrossbarRdState) : Nat :=
  (if s.sAddr.state_reg = 1#1 ∧ s.sAddr.m_decerr_reg = 1#1 ∧ s.sAddr.m_rc_valid_reg = 1#1
   then 1 else 0) + sFifoDec1 s.sFifo

@[expose] def wrDecCnt (s : CrossbarWrState) : Nat :=
  (if s.sAddr.state_reg = 1#1 ∧ s.sAddr.m_decerr_reg = 1#1 ∧ s.sAddr.m_rc_valid_reg = 1#1
   then 1 else 0) + sFifoDec1 s.sFifo

/-- Active single-read invariant linking `adapter` and `xbar.rd`. -/
@[expose] def rdActiveInv (a : PicoAxilAdapterState) (rd : CrossbarRdState) (mem : PicoMemReq) :
    Prop :=
  mem.mem_valid = 1#1 ∧ mem.mem_wstrb = 0#4 ∧
  a.ack_awvalid = 0#1 ∧ a.ack_wvalid = 0#1 ∧ a.xfer_done = 0#1 ∧ a.mem_ready_reg = 0#1 ∧
  rdActiveTxn rd = 1 ∧
  (rd.sAddr.state_reg = 0#1 →
    rd.sAddr.m_rc_valid_reg = 0#1 ∧ rd.sAddr.m_axil_avalid_reg = 0#1) ∧
  (rd.sAddr.state_reg = 1#1 → rd.sAddr.s_axil_aready_reg = 0#1) ∧
  (rd.sAddr.m_axil_avalid_reg = 1#1 → rd.sAddr.m_decerr_reg = 0#1) ∧
  rd.sFifo.fifo_half_full_reg = 0#1 ∧
  (rd.m0.arb.grant_valid_reg = rd.m0.arb.grant_reg ∧ rd.m0.arb.grant_encoded_reg = 0#1 ∧
   rd.m1.arb.grant_valid_reg = rd.m1.arb.grant_reg ∧ rd.m1.arb.grant_encoded_reg = 0#1) ∧
  (rd.m0.arb.grant_reg = 1#1 → rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 0#1) ∧
  (rd.m1.arb.grant_reg = 1#1 → rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 1#1) ∧
  skidSliceInv rd.sReg.m_axil_rready_reg rd.sReg.s_axil_rvalid_reg
    rd.sReg.temp_s_axil_rvalid_reg ∧
  mFifoCount rd.m0.fifo + mFifoCount rd.m1.fifo +
    (if rd.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
    rdDecCnt rd + sRegRdCount rd.sReg ≤ 1 ∧
  (a.ack_arvalid = 0#1 →
    (rd.sAddr.state_reg = 1#1 ∨ rd.sAddr.s_axil_aready_reg = 1#1) ∧
    sRegRdCount rd.sReg = 0 ∧
    (rd.sAddr.state_reg = 1#1 → rd.sAddr.m_rc_valid_reg = 1#1 ∨ rd.sAddr.m_axil_avalid_reg = 1#1)) ∧
  (a.ack_arvalid = 1#1 →
    rd.sAddr.state_reg = 0#1 ∧ rd.sAddr.s_axil_aready_reg = 0#1)

/-- Active single-write invariant linking `adapter` and `xbar.wr`. -/
@[expose] def wrActiveInv (a : PicoAxilAdapterState) (wr : CrossbarWrState) (mem : PicoMemReq) :
    Prop :=
  mem.mem_valid = 1#1 ∧ mem.mem_wstrb ≠ 0#4 ∧
  a.ack_arvalid = 0#1 ∧ a.xfer_done = 0#1 ∧ a.mem_ready_reg = 0#1 ∧
  wrActiveTxn wr = 1 ∧
  (wr.sAddr.state_reg = 0#1 →
    wr.sAddr.m_rc_valid_reg = 0#1 ∧ wr.sAddr.m_wc_valid_reg = 0#1 ∧
    wr.sAddr.m_axil_avalid_reg = 0#1) ∧
  (wr.sAddr.state_reg = 1#1 → wr.sAddr.s_axil_aready_reg = 0#1) ∧
  (wr.sAddr.m_axil_avalid_reg = 1#1 → wr.sAddr.m_decerr_reg = 0#1) ∧
  (wr.sAddr.m_wc_valid_reg = wr.sAddr.m_rc_valid_reg ∧
   (wr.sAddr.m_wc_valid_reg = 1#1 → wr.sWCtl.w_select_valid_reg = 0#1)) ∧
  (wr.sWCtl.w_select_valid_reg = 1#1 → wr.sWCtl.w_drop_reg = 0#1 → sFifoDec1 wr.sFifo = 0) ∧
  wr.sFifo.fifo_half_full_reg = 0#1 ∧
  simpleSliceInv wr.sReg.m_axil_bready_reg wr.sReg.s_axil_bvalid_reg ∧
  wrSingleWInv wr ∧
  (wr.m0.arb.grant_reg = 1#1 → wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 0#1) ∧
  (wr.m1.arb.grant_reg = 1#1 → wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 1#1) ∧
  (wr.m0.arb.grant_reg = 0#1 → wr.m0.wCtl.w_select_valid_reg = 0#1 →
    wr.m0.wCtl.w_select_new_reg = 1#1) ∧
  (wr.m1.arb.grant_reg = 0#1 → wr.m1.wCtl.w_select_valid_reg = 0#1 →
    wr.m1.wCtl.w_select_new_reg = 1#1) ∧
  mFifoCount wr.m0.fifo + mFifoCount wr.m1.fifo +
    (if wr.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
    wrDecCnt wr + sRegWrCount wr.sReg ≤ 1 ∧
  (a.ack_awvalid = 0#1 →
    (wr.sAddr.state_reg = 1#1 ∨ wr.sAddr.s_axil_aready_reg = 1#1) ∧
    sRegWrCount wr.sReg = 0 ∧
    (wr.sAddr.state_reg = 1#1 → wr.sAddr.m_rc_valid_reg = 1#1 ∨ wr.sAddr.m_axil_avalid_reg = 1#1)) ∧
  (a.ack_awvalid = 1#1 →
    wr.sAddr.state_reg = 0#1 ∧ wr.sAddr.s_axil_aready_reg = 0#1) ∧
  (a.ack_wvalid = 0#1 →
    (wr.sAddr.m_wc_valid_reg = 1#1 ∨ wr.sWCtl.w_select_valid_reg = 1#1) ∧
    sRegWrCount wr.sReg = 0 ∧
    (wr.sWCtl.w_drop_reg = 1#1 → wr.sFifo.fifo_rd_valid_reg = 0#1)) ∧
  (a.ack_wvalid = 1#1 →
    wr.sAddr.m_wc_valid_reg = 0#1 ∧ wr.sWCtl.w_select_valid_reg = 0#1 ∧
    wr.sWCtl.w_drop_reg = 0#1 ∧
    wr.m0.wCtl.w_select_valid_reg = 0#1 ∧ wr.m1.wCtl.w_select_valid_reg = 0#1)

/-- 5-phase closed-loop invariant for `/prv_axil ↔ /axil_demux`:
1. `Idle`: adapter idle + both crossbars quiescent.
2. `RdInFlight`: active native read (`mem_valid = 1, wstrb = 0`) + write crossbar quiescent.
3. `WrInFlight`: active native write (`mem_valid = 1, wstrb ≠ 0`) + read crossbar quiescent.
4. `DoneReady`: 1-cycle `mem_ready_reg = 1` completion pulse + both crossbars quiescent.
5. `DoneRelease`: 1-cycle post-completion release (`mem_valid = 0, mem_ready_reg = 0`) + both
   crossbars quiescent (next cycle unconditionally returns to `Idle`!). -/
@[expose] def CoupledInv (st : AdapterCrossbarState) (mem : PicoMemReq) : Prop :=
  (st.adapter = adapterIdleState ∧ rdQuiescent st.xbar.rd ∧ wrQuiescent st.xbar.wr) ∨
  (rdActiveInv st.adapter st.xbar.rd mem ∧ wrQuiescent st.xbar.wr) ∨
  (wrActiveInv st.adapter st.xbar.wr mem ∧ rdQuiescent st.xbar.rd) ∨
  (st.adapter.mem_ready_reg = 1#1 ∧ st.adapter.xfer_done = 0#1 ∧
   (mem.mem_valid = 1#1 →
     (mem.mem_wstrb = 0#4 → st.adapter.ack_arvalid = 1#1) ∧
     (mem.mem_wstrb ≠ 0#4 → st.adapter.ack_awvalid = 1#1 ∧ st.adapter.ack_wvalid = 1#1)) ∧
   rdQuiescent st.xbar.rd ∧ wrQuiescent st.xbar.wr) ∨
  (mem.mem_valid = 0#1 ∧ st.adapter.mem_ready_reg = 0#1 ∧
   rdQuiescent st.xbar.rd ∧ wrQuiescent st.xbar.wr)

/-! ## 3. Quiescent & Active-Phase Step Lemmas -/

theorem rdQuiescent_reset : rdQuiescent crossbarRdResetState := by
  simp only [rdQuiescent, crossbarRdResetState, crossbarRdMasterResetState,
    slaveRespFifoResetState, masterFifoResetState, rdActiveTxn, mFifoCount, sFifoCount,
    sRegRdCount, skidSliceInv]
  refine ⟨by decide, trivial, trivial, trivial, trivial, by decide, by decide, trivial, trivial,
    trivial, trivial, trivial, trivial,
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, trivial⟩

theorem wrQuiescent_reset : wrQuiescent crossbarWrResetState := by
  simp only [wrQuiescent, crossbarWrResetState, crossbarWrMasterResetState, wrMasterWResetState,
    slaveRespFifoResetState, masterFifoResetState, wrActiveTxn, mFifoCount, sFifoCount,
    sRegWrCount, simpleSliceInv]
  refine ⟨by decide, trivial, trivial, trivial, trivial, trivial, trivial, trivial, by decide,
    by decide, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, fun h => absurd h.1 (by decide), trivial⟩

theorem rdQuiescent_parts {rd : CrossbarRdState} (hq : rdQuiescent rd) :
    rd.sFifo.fifo_rd_ptr_reg = rd.sFifo.fifo_wr_ptr_reg ∧
    rd.sFifo.fifo_rd_valid_reg = 0#1 ∧
    rd.sReg.s_axil_rvalid_reg = 0#1 ∧
    rd.sReg.temp_s_axil_rvalid_reg = 0#1 ∧
    rd.m0.fifo.fifo_wr_ptr_reg = rd.m0.fifo.fifo_rd_ptr_reg ∧
    rd.m1.fifo.fifo_wr_ptr_reg = rd.m1.fifo.fifo_rd_ptr_reg := by
  rcases hq with ⟨hAct, _, _, _, _, hm0, hm1, _⟩
  dsimp only [rdActiveTxn, sFifoCount, sRegRdCount] at hAct
  have hSFEq : rd.sFifo.fifo_rd_ptr_reg = rd.sFifo.fifo_wr_ptr_reg :=
    (bv6_eq_of_sub_toNat_zero (by omega)).symm
  have hSFRv : rd.sFifo.fifo_rd_valid_reg = 0#1 := by
    rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with h | h; exact h; simp [h] at hAct
  have hSV : rd.sReg.s_axil_rvalid_reg = 0#1 := by
    rcases bv1_cases rd.sReg.s_axil_rvalid_reg with h | h; exact h; simp [h] at hAct
  have hTV : rd.sReg.temp_s_axil_rvalid_reg = 0#1 := by
    rcases bv1_cases rd.sReg.temp_s_axil_rvalid_reg with h | h; exact h; simp [h] at hAct
  exact ⟨hSFEq, hSFRv, hSV, hTV, bv6_eq_of_sub_toNat_zero hm0, bv6_eq_of_sub_toNat_zero hm1⟩

theorem wrQuiescent_parts {wr : CrossbarWrState} (hq : wrQuiescent wr) :
    wr.sFifo.fifo_rd_ptr_reg = wr.sFifo.fifo_wr_ptr_reg ∧
    wr.sFifo.fifo_rd_valid_reg = 0#1 ∧
    wr.sReg.s_axil_bvalid_reg = 0#1 ∧
    wr.m0.fifo.fifo_wr_ptr_reg = wr.m0.fifo.fifo_rd_ptr_reg ∧
    wr.m1.fifo.fifo_wr_ptr_reg = wr.m1.fifo.fifo_rd_ptr_reg := by
  rcases hq with ⟨hAct, _, _, _, _, _, _, _, hm0, hm1, _⟩
  dsimp only [wrActiveTxn, sFifoCount, sRegWrCount] at hAct
  have hSFEq : wr.sFifo.fifo_rd_ptr_reg = wr.sFifo.fifo_wr_ptr_reg :=
    (bv6_eq_of_sub_toNat_zero (by omega)).symm
  have hSFRv : wr.sFifo.fifo_rd_valid_reg = 0#1 := by
    rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h | h; exact h; simp [h] at hAct
  have hSV : wr.sReg.s_axil_bvalid_reg = 0#1 := by
    rcases bv1_cases wr.sReg.s_axil_bvalid_reg with h | h; exact h; simp [h] at hAct
  exact ⟨hSFEq, hSFRv, hSV, bv6_eq_of_sub_toNat_zero hm0, bv6_eq_of_sub_toNat_zero hm1⟩

/-- A quiescent read crossbar remains quiescent whenever `rst = 0` and `s.ar.valid = 0`
(unconditionally on `s.rready` — even when `s.rready = 0`!). -/
theorem rdQuiescent_idle_step (rd : CrossbarRdState) (inp : CrossbarRdIn)
    (hq : rdQuiescent rd) (hRst : inp.rst = 0#1) (hAr0 : inp.s.ar.valid = 0#1) :
    let res := crossbarRdStepSpec rd inp
    rdQuiescent res.1 ∧ res.2.s.arready = 0#1 ∧ res.2.s.r.valid = 0#1 := by
  obtain ⟨hSFEq, hSFRv, hSV, hTV, hm0Eq, hm1Eq⟩ := rdQuiescent_parts hq
  rcases hq with ⟨_, hSt, hArdy, hRc, hAv, _, _, h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge, _, hHf⟩
  have hRst' : ((0#1 : BitVec 1) == 1#1) = false := rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [rdQuiescent, crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, rSkidSliceEco13Spec, rdActiveTxn,
      mFifoCount, sFifoCount, sRegRdCount, skidSliceInv]
    rw [hRst, hAr0, hSt, hArdy, hRc, hAv, hSFEq, hSFRv, hSV, hTV, hm0Eq, hm1Eq,
      h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge, hHf]
    rcases bv1_cases rd.sReg.m_axil_rready_reg with hmr | hmr <;>
      rcases bv1_cases inp.s.rready with hrr | hrr <;>
      simp [hmr, hrr, hRst']
  · dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec]; exact hArdy
  · dsimp only [crossbarRdStepSpec, rSkidSliceEco13Spec]; exact hSV

/-- A quiescent write crossbar remains quiescent whenever `rst = 0` and `s.aw.valid = 0`
(unconditionally on `s.w` and `s.bready`!). -/
theorem wrQuiescent_idle_step (wr : CrossbarWrState) (inp : CrossbarWrIn)
    (hq : wrQuiescent wr) (hRst : inp.rst = 0#1) (hAw0 : inp.s.aw.valid = 0#1) :
    let res := crossbarWrStepSpec wr inp
    wrQuiescent res.1 ∧ res.2.s.awready = 0#1 ∧ res.2.s.wready = 0#1 ∧ res.2.s.b.valid = 0#1 := by
  obtain ⟨hSFEq, hSFRv, hSV, hm0Eq, hm1Eq⟩ := wrQuiescent_parts hq
  rcases hq with ⟨_, hSt, hArdy, hRc, hWc, hAv, hSwv, hSwd, _, _,
    h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge, h0Ws, h0Wv, h0Wn, h1Ws, h1Wv, h1Wn, _, hHf⟩
  have hRst' : ((0#1 : BitVec 1) == 1#1) = false := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [wrQuiescent, crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, bSimpleSliceSpec, wrActiveTxn,
      mFifoCount, sFifoCount, sRegWrCount, simpleSliceInv]
    rw [hRst, hAw0, hSt, hArdy, hRc, hWc, hAv, hSwv, hSwd, hSFEq, hSFRv, hSV, hm0Eq, hm1Eq,
      h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge, h0Ws, h0Wv, h0Wn, h1Ws, h1Wv, h1Wn, hHf]
    rcases bv1_cases wr.sReg.m_axil_bready_reg with hmr | hmr <;>
      rcases bv1_cases wr.sWCtl.w_select_reg with hsel | hsel <;>
      simp [hmr, hsel, hRst']
  · dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec]; exact hArdy
  · dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]
    rw [hSwd, h0Wv, h1Wv]; rcases bv1_cases wr.sWCtl.w_select_reg with h | h <;> simp [h]
  · dsimp only [crossbarWrStepSpec, bSimpleSliceSpec]; exact hSV

/-- Launching a fresh read from `rdQuiescent` enters `rdActiveInv` with `ack_arvalid = 0`. -/
theorem rdQuiescent_launch_step (rd : CrossbarRdState) (inp : CrossbarRdIn)
    (mem : PicoMemReq) (hq : rdQuiescent rd) (hRst : inp.rst = 0#1)
    (hMv : mem.mem_valid = 1#1) (hRd : mem.mem_wstrb = 0#4)
    (hAr1 : inp.s.ar.valid = 1#1) (hRr1 : inp.s.rready = 1#1) :
    let res := crossbarRdStepSpec rd inp
    rdActiveInv adapterIdleState res.1 mem ∧ res.2.s.arready = 0#1 ∧ res.2.s.r.valid = 0#1 := by
  obtain ⟨hSFEq, hSFRv, hSV, hTV, hm0Eq, hm1Eq⟩ := rdQuiescent_parts hq
  rcases hq with ⟨_, hSt, hArdy, hRc, hAv, _, _, h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge, _, hHf⟩
  have hSAddr : (crossbarRdStepSpec rd inp).1.sAddr =
      { state_reg := 1#1, s_axil_aready_reg := 0#1
      , m_select_reg := if inMemWindow inp.s.ar.addr then 1#1
                        else if inPeriWindow inp.s.ar.addr then 0#1 else rd.sAddr.m_select_reg
      , m_axil_avalid_reg := BitVec.ofBool (inPeriWindow inp.s.ar.addr || inMemWindow inp.s.ar.addr)
      , m_decerr_reg := BitVec.ofBool (!(inPeriWindow inp.s.ar.addr || inMemWindow inp.s.ar.addr))
      , m_rc_valid_reg := 1#1 } := by
    dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec]
    simp [hRst, hSt, hArdy, hAr1, hRc, hAv]
  have hSF : sFifoCount (crossbarRdStepSpec rd inp).1.sFifo = 0 ∧
      sFifoDec1 (crossbarRdStepSpec rd inp).1.sFifo = 0 ∧
      (crossbarRdStepSpec rd inp).1.sFifo.fifo_half_full_reg = 0#1 := by
    dsimp only [crossbarRdStepSpec, slaveRespFifoSpec, sFifoCount, sFifoDec1]
    simp [hRst, hRc, hSFEq, hSFRv]
  have hSR : sRegRdCount (crossbarRdStepSpec rd inp).1.sReg = 0 ∧
      skidSliceInv (crossbarRdStepSpec rd inp).1.sReg.m_axil_rready_reg
        (crossbarRdStepSpec rd inp).1.sReg.s_axil_rvalid_reg
        (crossbarRdStepSpec rd inp).1.sReg.temp_s_axil_rvalid_reg := by
    dsimp only [crossbarRdStepSpec, rSkidSliceEco13Spec, sRegRdCount, skidSliceInv]
    rcases bv1_cases rd.sReg.m_axil_rready_reg with hmr | hmr <;>
      simp [hRst, hRr1, hSFRv, hSV, hTV, hmr]
  have hM : mFifoCount (crossbarRdStepSpec rd inp).1.m0.fifo = 0 ∧
      mFifoCount (crossbarRdStepSpec rd inp).1.m1.fifo = 0 ∧
      (crossbarRdStepSpec rd inp).1.m0.arb =
        { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 } ∧
      (crossbarRdStepSpec rd inp).1.m1.arb =
        { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 } := by
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, masterFifoSpec, arbiter1StepSpec,
      mFifoCount]
    simp [hRst, hAv, hSFRv, hm0Eq, hm1Eq, h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge]
  refine ⟨?_, by dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec]; exact hArdy,
    by dsimp only [crossbarRdStepSpec, rSkidSliceEco13Spec]; exact hSV⟩
  dsimp only [rdActiveInv, adapterIdleState, rdActiveTxn, rdDecCnt]
  rw [hSAddr, hSF.1, hSF.2.1, hSF.2.2, hSR.1, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]
  dsimp only
  refine ⟨hMv, hRd, rfl, rfl, rfl, rfl, by simp, fun h => absurd h (by decide), fun _ => rfl,
    ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide),
    hSR.2, ?_, fun _ => ⟨Or.inl rfl, rfl, fun _ => Or.inl rfl⟩, fun h => absurd h (by decide)⟩
  · cases inPeriWindow inp.s.ar.addr <;> cases inMemWindow inp.s.ar.addr <;> simp
  · cases inPeriWindow inp.s.ar.addr <;> cases inMemWindow inp.s.ar.addr <;> simp

/-- Launching a fresh write from `wrQuiescent` enters `wrActiveInv` with `ack_aw = ack_w = 0`. -/
theorem wrQuiescent_launch_step (wr : CrossbarWrState) (inp : CrossbarWrIn)
    (mem : PicoMemReq) (hq : wrQuiescent wr) (hRst : inp.rst = 0#1)
    (hMv : mem.mem_valid = 1#1) (hWr : mem.mem_wstrb ≠ 0#4)
    (hAw1 : inp.s.aw.valid = 1#1) :
    let res := crossbarWrStepSpec wr inp
    wrActiveInv adapterIdleState res.1 mem ∧
    res.2.s.awready = 0#1 ∧ res.2.s.wready = 0#1 ∧ res.2.s.b.valid = 0#1 := by
  obtain ⟨hSFEq, hSFRv, hSV, hm0Eq, hm1Eq⟩ := wrQuiescent_parts hq
  rcases hq with ⟨_, hSt, hArdy, hRc, hWc, hAv, hSwv, hSwd, _, _,
    h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge, h0Ws, h0Wv, h0Wn, h1Ws, h1Wv, h1Wn, _, hHf⟩
  have hSAddr : (crossbarWrStepSpec wr inp).1.sAddr =
      { state_reg := 1#1, s_axil_aready_reg := 0#1
      , m_select_reg := if inMemWindow inp.s.aw.addr then 1#1
                        else if inPeriWindow inp.s.aw.addr then 0#1 else wr.sAddr.m_select_reg
      , m_axil_avalid_reg := BitVec.ofBool (inPeriWindow inp.s.aw.addr || inMemWindow inp.s.aw.addr)
      , m_decerr_reg := BitVec.ofBool (!(inPeriWindow inp.s.aw.addr || inMemWindow inp.s.aw.addr))
      , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 } := by
    dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec]
    simp [hRst, hSt, hArdy, hAw1, hRc, hWc, hAv]
  have hSF : sFifoCount (crossbarWrStepSpec wr inp).1.sFifo = 0 ∧
      sFifoDec1 (crossbarWrStepSpec wr inp).1.sFifo = 0 ∧
      (crossbarWrStepSpec wr inp).1.sFifo.fifo_half_full_reg = 0#1 := by
    dsimp only [crossbarWrStepSpec, slaveRespFifoSpec, sFifoCount, sFifoDec1]
    simp [hRst, hRc, hSFEq, hSFRv]
  have hSR : sRegWrCount (crossbarWrStepSpec wr inp).1.sReg = 0 ∧
      simpleSliceInv (crossbarWrStepSpec wr inp).1.sReg.m_axil_bready_reg
        (crossbarWrStepSpec wr inp).1.sReg.s_axil_bvalid_reg := by
    dsimp only [crossbarWrStepSpec, bSimpleSliceSpec, sRegWrCount, simpleSliceInv]
    rcases bv1_cases wr.sReg.m_axil_bready_reg with hmr | hmr <;>
      simp [hRst, hSFRv, hSV, hmr]
  have hSW : (crossbarWrStepSpec wr inp).1.sWCtl.w_select_valid_reg = 0#1 ∧
      (crossbarWrStepSpec wr inp).1.sWCtl.w_drop_reg = 0#1 := by
    dsimp only [crossbarWrStepSpec]; simp [hRst, hWc, hSwv, hSwd]
  have hM : mFifoCount (crossbarWrStepSpec wr inp).1.m0.fifo = 0 ∧
      mFifoCount (crossbarWrStepSpec wr inp).1.m1.fifo = 0 ∧
      (crossbarWrStepSpec wr inp).1.m0.arb =
        { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 } ∧
      (crossbarWrStepSpec wr inp).1.m1.arb =
        { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 } ∧
      (crossbarWrStepSpec wr inp).1.m0.wCtl = wrMasterWResetState ∧
      (crossbarWrStepSpec wr inp).1.m1.wCtl = wrMasterWResetState := by
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, masterFifoSpec, arbiter1StepSpec,
      mFifoCount, wrMasterWResetState]
    simp [hRst, hAv, hSFRv, hm0Eq, hm1Eq, h0G, h0Gv, h0Ge, h1G, h1Gv, h1Ge,
      h0Ws, h0Wv, h0Wn, h1Ws, h1Wv, h1Wn]
  refine ⟨?_, by dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec]; exact hArdy,
    by dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]; rw [hSwd, h0Wv, h1Wv]
       rcases bv1_cases wr.sWCtl.w_select_reg with h | h <;> simp [h],
    by dsimp only [crossbarWrStepSpec, bSimpleSliceSpec]; exact hSV⟩
  dsimp only [wrActiveInv, adapterIdleState, wrActiveTxn, wrDecCnt, wrSingleWInv]
  rw [hSAddr, hSF.1, hSF.2.1, hSF.2.2, hSR.1, hSW.1, hSW.2,
    hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2]
  dsimp only [wrMasterWResetState]
  refine ⟨hMv, hWr, rfl, rfl, rfl, by simp, fun h => absurd h (by decide), fun _ => rfl,
    ?_, ⟨rfl, fun _ => rfl⟩, fun h => absurd h (by decide), rfl, hSR.2,
    ⟨fun h => absurd h (by decide), ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
     fun h => absurd h (by decide), fun h => absurd h (by decide),
     fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide), ?_, ?_⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ _ => rfl, fun _ _ => rfl, ?_,
    fun _ => ⟨Or.inl rfl, rfl, fun _ => Or.inl rfl⟩, fun h => absurd h (by decide),
    fun _ => ⟨Or.inl rfl, rfl, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩
  · cases inPeriWindow inp.s.aw.addr <;> cases inMemWindow inp.s.aw.addr <;> simp
  · cases inPeriWindow inp.s.aw.addr <;> cases inMemWindow inp.s.aw.addr <;> simp
  · cases inPeriWindow inp.s.aw.addr <;> cases inMemWindow inp.s.aw.addr <;> simp
  · cases inPeriWindow inp.s.aw.addr <;> cases inMemWindow inp.s.aw.addr <;> simp

/-- Count-conservation helper for a single active-read crossbar step (`rdActiveTxn = 1`). -/
private theorem rdActiveInv_counts (rd : CrossbarRdState) (rdIn : CrossbarRdIn)
    (hRst : rdIn.rst = 0#1) (hRr1 : rdIn.s.rready = 1#1)
    (hTxn1 : rdActiveTxn rd = 1)
    (hIdle : rd.sAddr.state_reg = 0#1 →
      rd.sAddr.m_rc_valid_reg = 0#1 ∧ rd.sAddr.m_axil_avalid_reg = 0#1)
    (hHf0 : rd.sFifo.fifo_half_full_reg = 0#1)
    (h0E : rd.m0.arb.grant_encoded_reg = 0#1) (h1E : rd.m1.arb.grant_encoded_reg = 0#1)
    (hSkid : skidSliceInv rd.sReg.m_axil_rready_reg rd.sReg.s_axil_rvalid_reg
      rd.sReg.temp_s_axil_rvalid_reg)
    (hSumLe : mFifoCount rd.m0.fifo + mFifoCount rd.m1.fifo +
      (if rd.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) + rdDecCnt rd + sRegRdCount rd.sReg ≤ 1)
    (hNoNew : rd.sAddr.state_reg = 0#1 → rd.sAddr.s_axil_aready_reg = 0#1 →
      rdIn.s.ar.valid = 0#1)
    (hNU0 : rd.m0.fifo.fifo_wr_ptr_reg = rd.m0.fifo.fifo_rd_ptr_reg → rdIn.m0.r.valid = 0#1)
    (hNU1 : rd.m1.fifo.fifo_wr_ptr_reg = rd.m1.fifo.fifo_rd_ptr_reg → rdIn.m1.r.valid = 0#1) :
    let nxt := (crossbarRdStepSpec rd rdIn).1
    skidSliceInv nxt.sReg.m_axil_rready_reg nxt.sReg.s_axil_rvalid_reg
      nxt.sReg.temp_s_axil_rvalid_reg ∧
    sRegRdCount nxt.sReg + (if rd.sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) =
      sRegRdCount rd.sReg +
      (if BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
          else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) ∧
    rdActiveTxn nxt + (if rd.sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) = 1 ∧
    mFifoCount nxt.m0.fifo + mFifoCount nxt.m1.fifo +
      (if nxt.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
      rdDecCnt nxt + sRegRdCount nxt.sReg +
      (if rd.sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) ≤ 1 := by
  have hDQ : rdDecerrMasterQuiet rd rdIn := by
    intro hv hd
    have hDecGe : rdDecCnt rd ≥ 1 := by dsimp only [rdDecCnt, sFifoDec1]; simp [hv, hd]; omega
    have hm0z : mFifoCount rd.m0.fifo = 0 := by omega
    have hm1z : mFifoCount rd.m1.fifo = 0 := by omega
    exact ⟨hNU0 (bv6_eq_of_sub_toNat_zero hm0z), hNU1 (bv6_eq_of_sub_toNat_zero hm1z)⟩
  have hReg := sRegRdCount_step rd.sReg
    { data := if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then 0#32
              else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.data
              else rdIn.m0.r.data
    , resp := if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then 3#2
              else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.resp
              else rdIn.m0.r.resp
    , valid := BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
        else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
        else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) }
    rdIn.s.rready hSkid (fun ⟨_, _, hr0⟩ => by rw [hRr1] at hr0; exact absurd hr0 (by decide))
  have hSFBal := slaveRespFifo_count_step
    (BitVec.ofBool ((rd.sAddr.m_rc_valid_reg == 1#1) && (rd.sFifo.fifo_half_full_reg == 0#1)))
    rd.sAddr.m_select_reg rd.sAddr.m_decerr_reg
    (BitVec.ofBool (((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
      else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
      else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) &&
      (rd.sReg.m_axil_rready_reg == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)))
    rd.sFifo (by dsimp only [rdActiveTxn, sFifoCount] at hTxn1; omega)
  have hM0Step : mFifoCount (crossbarRdStepSpec rd rdIn).1.m0.fifo +
      (if rdIn.m0.r.valid = 1#1 ∧ rd.sFifo.fifo_rd_valid_reg = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 ∧ rd.sFifo.fifo_rd_select_reg = 0#1 then 1 else 0) =
      mFifoCount rd.m0.fifo +
      (if rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 0#1 ∧
          rd.m0.arb.grant_valid_reg = 1#1 ∧ rd.m0.reg.s_axil_aready_reg = 1#1 then 1 else 0) := by
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]; rw [hRst]
    have hC := masterFifo_count_step_lt32 rd.m0.fifo
      (BitVec.ofBool ((((rd.sAddr.m_axil_avalid_reg == 1#1 &&
        !(rd.sAddr.m_select_reg == 1#1)) && (rd.m0.arb.grant_valid_reg == 1#1)) &&
        (rd.m0.reg.s_axil_aready_reg == 1#1)) && (rd.m0.arb.grant_valid_reg == 1#1)))
      (BitVec.ofBool ((rdIn.m0.r.valid == 1#1) &&
        (BitVec.ofBool ((rd.sFifo.fifo_rd_valid_reg == 1#1) &&
          (rd.sReg.m_axil_rready_reg == 1#1) && !(rd.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
      (by omega) (fun hr heq => by have := hNU0 heq.symm; simp [this] at hr)
    have hW : (if BitVec.ofBool ((((rd.sAddr.m_axil_avalid_reg == 1#1 &&
        !(rd.sAddr.m_select_reg == 1#1)) && (rd.m0.arb.grant_valid_reg == 1#1)) &&
        (rd.m0.reg.s_axil_aready_reg == 1#1)) && (rd.m0.arb.grant_valid_reg == 1#1)) = 1#1
        then (1 : Nat) else 0) =
        (if rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 0#1 ∧
            rd.m0.arb.grant_valid_reg = 1#1 ∧ rd.m0.reg.s_axil_aready_reg = 1#1
         then 1 else 0) := by
      rcases bv1_cases rd.sAddr.m_axil_avalid_reg with h1 | h1 <;>
        rcases bv1_cases rd.sAddr.m_select_reg with h2 | h2 <;>
        rcases bv1_cases rd.m0.arb.grant_valid_reg with h3 | h3 <;>
        rcases bv1_cases rd.m0.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    have hR : (if BitVec.ofBool ((rdIn.m0.r.valid == 1#1) &&
        (BitVec.ofBool ((rd.sFifo.fifo_rd_valid_reg == 1#1) &&
          (rd.sReg.m_axil_rready_reg == 1#1) && !(rd.sFifo.fifo_rd_select_reg == 1#1)) == 1#1))
        = 1#1 then (1 : Nat) else 0) =
        (if rdIn.m0.r.valid = 1#1 ∧ rd.sFifo.fifo_rd_valid_reg = 1#1 ∧
            rd.sReg.m_axil_rready_reg = 1#1 ∧ rd.sFifo.fifo_rd_select_reg = 0#1
         then 1 else 0) := by
      rcases bv1_cases rdIn.m0.r.valid with h1 | h1 <;>
        rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with h2 | h2 <;>
        rcases bv1_cases rd.sReg.m_axil_rready_reg with h3 | h3 <;>
        rcases bv1_cases rd.sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
  have hM1Step : mFifoCount (crossbarRdStepSpec rd rdIn).1.m1.fifo +
      (if rdIn.m1.r.valid = 1#1 ∧ rd.sFifo.fifo_rd_valid_reg = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 ∧ rd.sFifo.fifo_rd_select_reg = 1#1 then 1 else 0) =
      mFifoCount rd.m1.fifo +
      (if rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 1#1 ∧
          rd.m1.arb.grant_valid_reg = 1#1 ∧ rd.m1.reg.s_axil_aready_reg = 1#1 then 1 else 0) := by
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]; rw [hRst]
    have hC := masterFifo_count_step_lt32 rd.m1.fifo
      (BitVec.ofBool ((((rd.sAddr.m_axil_avalid_reg == 1#1 &&
        (rd.sAddr.m_select_reg == 1#1)) && (rd.m1.arb.grant_valid_reg == 1#1)) &&
        (rd.m1.reg.s_axil_aready_reg == 1#1)) && (rd.m1.arb.grant_valid_reg == 1#1)))
      (BitVec.ofBool ((rdIn.m1.r.valid == 1#1) &&
        (BitVec.ofBool ((rd.sFifo.fifo_rd_valid_reg == 1#1) &&
          (rd.sReg.m_axil_rready_reg == 1#1) && (rd.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
      (by omega) (fun hr heq => by have := hNU1 heq.symm; simp [this] at hr)
    have hW : (if BitVec.ofBool ((((rd.sAddr.m_axil_avalid_reg == 1#1 &&
        (rd.sAddr.m_select_reg == 1#1)) && (rd.m1.arb.grant_valid_reg == 1#1)) &&
        (rd.m1.reg.s_axil_aready_reg == 1#1)) && (rd.m1.arb.grant_valid_reg == 1#1)) = 1#1
        then (1 : Nat) else 0) =
        (if rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 1#1 ∧
            rd.m1.arb.grant_valid_reg = 1#1 ∧ rd.m1.reg.s_axil_aready_reg = 1#1
         then 1 else 0) := by
      rcases bv1_cases rd.sAddr.m_axil_avalid_reg with h1 | h1 <;>
        rcases bv1_cases rd.sAddr.m_select_reg with h2 | h2 <;>
        rcases bv1_cases rd.m1.arb.grant_valid_reg with h3 | h3 <;>
        rcases bv1_cases rd.m1.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    have hR : (if BitVec.ofBool ((rdIn.m1.r.valid == 1#1) &&
        (BitVec.ofBool ((rd.sFifo.fifo_rd_valid_reg == 1#1) &&
          (rd.sReg.m_axil_rready_reg == 1#1) && (rd.sFifo.fifo_rd_select_reg == 1#1)) == 1#1))
        = 1#1 then (1 : Nat) else 0) =
        (if rdIn.m1.r.valid = 1#1 ∧ rd.sFifo.fifo_rd_valid_reg = 1#1 ∧
            rd.sReg.m_axil_rready_reg = 1#1 ∧ rd.sFifo.fifo_rd_select_reg = 1#1
         then 1 else 0) := by
      rcases bv1_cases rdIn.m1.r.valid with h1 | h1 <;>
        rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with h2 | h2 <;>
        rcases bv1_cases rd.sReg.m_axil_rready_reg with h3 | h3 <;>
        rcases bv1_cases rd.sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
  have hRcNext0 : (crossbarRdStepSpec rd rdIn).1.sAddr.m_rc_valid_reg = 0#1 := by
    dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec]; rw [hRst, hHf0]
    rcases bv1_cases rd.sAddr.state_reg with hS0 | hS1
    · rcases bv1_cases rd.sAddr.s_axil_aready_reg with hAr0 | hAr1
      · simp [hS0, hAr0, hNoNew hS0 hAr0]
      · simp [hS0, hAr1]
    · simp [hS1]
  have hTxnNext : rdActiveTxn (crossbarRdStepSpec rd rdIn).1 +
      (if rd.sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) = 1 := by
    dsimp only [rdActiveTxn] at hTxn1 ⊢; rw [hRcNext0]
    have hWrEq : (if BitVec.ofBool ((rd.sAddr.m_rc_valid_reg == 1#1) &&
        (rd.sFifo.fifo_half_full_reg == 0#1)) = 1#1 then (1 : Nat) else 0) =
        (if rd.sAddr.state_reg = 1#1 ∧ rd.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) := by
      rw [hHf0]
      rcases bv1_cases rd.sAddr.state_reg with hS0 | hS1
      · simp [hS0, (hIdle hS0).1]
      · rcases bv1_cases rd.sAddr.m_rc_valid_reg with h | h <;> simp [hS1, h]
    have hRdEq :
        (if BitVec.ofBool (((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
            else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) &&
            (rd.sReg.m_axil_rready_reg == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            rd.sFifo.fifo_rd_valid_reg = 1#1 then (1 : Nat) else 0) =
        (if BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
            else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
      rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with h1 | h1 <;>
        rcases bv1_cases rd.sReg.m_axil_rready_reg with h2 | h2 <;>
        cases hX : (if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
          else rdIn.m0.r.valid == 1#1) <;> simp [h1, h2]
    have hSFN : sFifoCount (crossbarRdStepSpec rd rdIn).1.sFifo +
        (if BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
            else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) =
        sFifoCount rd.sFifo +
        (if rd.sAddr.state_reg = 1#1 ∧ rd.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) := by
      dsimp only [crossbarRdStepSpec, sFifoCount] at hSFBal ⊢; rw [hRst]
      rw [hWrEq, hRdEq] at hSFBal; exact hSFBal
    have hR2 : sRegRdCount (crossbarRdStepSpec rd rdIn).1.sReg +
        (if rd.sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) =
        sRegRdCount rd.sReg +
        (if BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
            else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
      have h := hReg.2; dsimp only [crossbarRdStepSpec]; rw [hRst]; simpa [hRr1] using h
    simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, and_false, ↓reduceIte, Nat.zero_add]
    omega
  have hAvStep : (if (crossbarRdStepSpec rd rdIn).1.sAddr.m_axil_avalid_reg = 1#1 then (1 : Nat)
        else 0) +
      (if rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 0#1 ∧
          rd.m0.arb.grant_valid_reg = 1#1 ∧ rd.m0.reg.s_axil_aready_reg = 1#1 then 1 else 0) +
      (if rd.sAddr.m_axil_avalid_reg = 1#1 ∧ rd.sAddr.m_select_reg = 1#1 ∧
          rd.m1.arb.grant_valid_reg = 1#1 ∧ rd.m1.reg.s_axil_aready_reg = 1#1 then 1 else 0) =
      (if rd.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) := by
    dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec, crossbarRdMasterSpec]
    simp only [hRst, h0E, h1E]
    rcases bv1_cases rd.sAddr.state_reg with hS0 | hS1
    · rcases bv1_cases rd.sAddr.s_axil_aready_reg with hAr0 | hAr1
      · simp [hS0, hAr0, hNoNew hS0 hAr0, (hIdle hS0).2]
      · simp [hS0, hAr1, (hIdle hS0).2]
    · rcases bv1_cases rd.sAddr.m_axil_avalid_reg with h1 | h1 <;>
        rcases bv1_cases rd.sAddr.m_select_reg with h2 | h2 <;>
        rcases bv1_cases rd.m0.arb.grant_valid_reg with h3 | h3 <;>
        rcases bv1_cases rd.m0.reg.s_axil_aready_reg with h4 | h4 <;>
        rcases bv1_cases rd.m1.arb.grant_valid_reg with h5 | h5 <;>
        rcases bv1_cases rd.m1.reg.s_axil_aready_reg with h6 | h6 <;>
        simp [hS1, h1, h2, h3, h4, h5, h6]
  have hDecStep : rdDecCnt (crossbarRdStepSpec rd rdIn).1 +
      (if rd.sFifo.fifo_rd_valid_reg = 1#1 ∧ rd.sFifo.fifo_rd_decerr_reg = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) ≤ rdDecCnt rd := by
    have h01ne : (0#1 : BitVec 1) ≠ 1#1 := by decide
    dsimp only [rdDecCnt]
    simp only [hRcNext0, h01ne, and_false, ↓reduceIte, Nat.zero_add]
    dsimp only [crossbarRdStepSpec]; rw [hRst]
    have hD := sFifoDec1_step rd.sFifo
      (BitVec.ofBool ((rd.sAddr.m_rc_valid_reg == 1#1) && (rd.sFifo.fifo_half_full_reg == 0#1)))
      rd.sAddr.m_select_reg rd.sAddr.m_decerr_reg
      (BitVec.ofBool (((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
        else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
        else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) &&
        (rd.sReg.m_axil_rready_reg == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)))
      (by dsimp only [rdActiveTxn] at hTxn1; omega)
      (fun hw => by
        dsimp only [rdActiveTxn] at hTxn1
        rcases bv1_cases rd.sAddr.state_reg with hS0 | hS1
        · simp [(hIdle hS0).1] at hw
        · rcases bv1_cases rd.sAddr.m_rc_valid_reg with h0 | h1
          · simp [h0] at hw
          · simp [hS1, h1] at hTxn1; omega)
      (fun _ _ _ => trivial)
    have hW1 : (if BitVec.ofBool ((rd.sAddr.m_rc_valid_reg == 1#1) &&
        (rd.sFifo.fifo_half_full_reg == 0#1)) = 1#1 ∧ rd.sAddr.m_decerr_reg = 1#1
        then (1 : Nat) else 0) =
        (if rd.sAddr.state_reg = 1#1 ∧ rd.sAddr.m_decerr_reg = 1#1 ∧
            rd.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) := by
      rw [hHf0]
      rcases bv1_cases rd.sAddr.state_reg with hS0 | hS1
      · simp [hS0, (hIdle hS0).1]
      · rcases bv1_cases rd.sAddr.m_rc_valid_reg with h1 | h1 <;>
          rcases bv1_cases rd.sAddr.m_decerr_reg with h2 | h2 <;> simp [hS1, h1, h2]
    have hR1 : (if rd.sFifo.fifo_rd_valid_reg = 1#1 ∧ rd.sFifo.fifo_rd_decerr_reg = 1#1 ∧
        BitVec.ofBool (((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
          else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) &&
          (rd.sReg.m_axil_rready_reg == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1
        then (1 : Nat) else 0) =
        (if rd.sFifo.fifo_rd_valid_reg = 1#1 ∧ rd.sFifo.fifo_rd_decerr_reg = 1#1 ∧
            rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
      rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with h1 | h1 <;>
        rcases bv1_cases rd.sFifo.fifo_rd_decerr_reg with h2 | h2 <;>
        rcases bv1_cases rd.sReg.m_axil_rready_reg with h3 | h3 <;> simp [h1, h2, h3]
    rw [hW1, hR1] at hD; omega
  have hPopSplit :
      (if BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
          else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 then (1 : Nat) else 0) =
      (if rdIn.m0.r.valid = 1#1 ∧ rd.sFifo.fifo_rd_valid_reg = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 ∧ rd.sFifo.fifo_rd_select_reg = 0#1 then 1 else 0) +
      (if rdIn.m1.r.valid = 1#1 ∧ rd.sFifo.fifo_rd_valid_reg = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 ∧ rd.sFifo.fifo_rd_select_reg = 1#1 then 1 else 0) +
      (if rd.sFifo.fifo_rd_valid_reg = 1#1 ∧ rd.sFifo.fifo_rd_decerr_reg = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
    rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with hv | hv
    · simp [hv]
    · rcases bv1_cases rd.sFifo.fifo_rd_decerr_reg with hd | hd
      · rcases bv1_cases rd.sFifo.fifo_rd_select_reg with hs | hs <;>
          rcases bv1_cases rd.sReg.m_axil_rready_reg with hr | hr <;>
          rcases bv1_cases rdIn.m0.r.valid with h0 | h0 <;>
          rcases bv1_cases rdIn.m1.r.valid with h1 | h1 <;> simp [hv, hd, hs, hr, h0, h1]
      · obtain ⟨h0, h1⟩ := hDQ hv hd
        rcases bv1_cases rd.sFifo.fifo_rd_select_reg with hs | hs <;>
          rcases bv1_cases rd.sReg.m_axil_rready_reg with hr | hr <;>
          simp [hv, hd, hs, hr, h0, h1]
  have hReg2 : sRegRdCount (crossbarRdStepSpec rd rdIn).1.sReg +
      (if rd.sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) =
      sRegRdCount rd.sReg +
      (if BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then rdIn.m1.r.valid == 1#1
          else rdIn.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
    have hR2 := hReg.2; dsimp only [crossbarRdStepSpec]; rw [hRst]
    simpa [hRr1] using hR2
  refine ⟨by dsimp only [crossbarRdStepSpec]; rw [hRst]; exact hReg.1, hReg2, hTxnNext, ?_⟩
  rw [hPopSplit] at hReg2; omega

/-- Active read step: either stays in `rdActiveInv` (when `sReg.s_axil_rvalid_reg = 0`) or
drains cleanly to `rdQuiescent` + `DoneReady` (when `sReg.s_axil_rvalid_reg = 1`). -/
theorem rdActiveInv_step (a : PicoAxilAdapterState) (rd : CrossbarRdState)
    (inp : AdapterCrossbarIn) (memNxt : PicoMemReq)
    (hAct : rdActiveInv a rd inp.mem)
    (_hRst : inp.resetn = 1#1) (hMemNxt : memNxt = inp.mem)
    (hNU0 : rd.m0.fifo.fifo_wr_ptr_reg = rd.m0.fifo.fifo_rd_ptr_reg → inp.m0.r.valid = 0#1)
    (hNU1 : rd.m1.fifo.fifo_wr_ptr_reg = rd.m1.fifo.fifo_rd_ptr_reg → inp.m1.r.valid = 0#1) :
    let rdIn : CrossbarRdIn :=
      { rst := 0#1, s := { ar := (adapterAxiReqOf a inp.mem).ar,
                           rready := (adapterAxiReqOf a inp.mem).rready },
        m0 := { arready := inp.m0.arready, r := inp.m0.r },
        m1 := { arready := inp.m1.arready, r := inp.m1.r } }
    let (rdNxt, rdOut) := crossbarRdStepSpec rd rdIn
    let aIn : PicoAxilAdapterIn :=
      { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1, mem_axi_bvalid := 0#1,
        mem_axi_arready := rdOut.s.arready, mem_axi_rvalid := rdOut.s.r.valid,
        mem_axi_rdata := rdOut.s.r.data, mem := inp.mem }
    let aNxt := (adapterStepSpec a aIn).1
    rdActiveInv aNxt rdNxt memNxt ∨
    (aNxt.mem_ready_reg = 1#1 ∧ aNxt.xfer_done = 0#1 ∧ aNxt.ack_arvalid = 1#1 ∧
     rdQuiescent rdNxt) := by
  intro rdIn
  rcases hAct with ⟨hMv, hRd, hAaw, hAw, hXd, hMr, hTxn1, hIdle, hBusy, hMut, hHf0,
    ⟨h0G, h0E, h1G, h1E⟩, h0Gr, h1Gr, hSkid, hSumLe, hAck0, hAck1⟩
  have hReq := adapterAxiReqOf_eq a inp.mem
  have hArvEq : rdIn.s.ar.valid = BitVec.ofBool (a.ack_arvalid == 0#1) := by
    dsimp only [rdIn]; rw [hReq]; simp [hMv, hRd]
  have hRr1 : rdIn.s.rready = 1#1 := by
    dsimp only [rdIn]; rw [hReq]; simp [hMv, hRd]
  have hNoNew : rd.sAddr.state_reg = 0#1 → rd.sAddr.s_axil_aready_reg = 0#1 →
      rdIn.s.ar.valid = 0#1 := by
    intro hs0 har0
    rcases bv1_cases a.ack_arvalid with h0 | h1
    · rcases (hAck0 h0).1 with h | h
      · rw [hs0] at h; exact absurd h (by decide)
      · rw [har0] at h; exact absurd h (by decide)
    · rw [hArvEq, h1]; rfl
  obtain ⟨hSkidNext, hReg2, hTxnNext, hSumNext⟩ := rdActiveInv_counts rd rdIn rfl hRr1 hTxn1
    hIdle hHf0 h0E h1E hSkid hSumLe hNoNew hNU0 hNU1
  have hReg : skidSliceInv (crossbarRdStepSpec rd rdIn).1.sReg.m_axil_rready_reg
      (crossbarRdStepSpec rd rdIn).1.sReg.s_axil_rvalid_reg
      (crossbarRdStepSpec rd rdIn).1.sReg.temp_s_axil_rvalid_reg ∧
      sRegRdCount (crossbarRdStepSpec rd rdIn).1.sReg +
        (if rd.sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) =
      sRegRdCount rd.sReg +
      (if BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then inp.m1.r.valid == 1#1
          else inp.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
          rd.sReg.m_axil_rready_reg = 1#1 then 1 else 0) := ⟨hSkidNext, hReg2⟩
  have hArbInv :
      (crossbarRdStepSpec rd rdIn).1.m0.arb.grant_valid_reg =
        (crossbarRdStepSpec rd rdIn).1.m0.arb.grant_reg ∧
      (crossbarRdStepSpec rd rdIn).1.m0.arb.grant_encoded_reg = 0#1 ∧
      (crossbarRdStepSpec rd rdIn).1.m1.arb.grant_valid_reg =
        (crossbarRdStepSpec rd rdIn).1.m1.arb.grant_reg ∧
      (crossbarRdStepSpec rd rdIn).1.m1.arb.grant_encoded_reg = 0#1 := by
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, arbiter1StepSpec, rdIn]
    have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
    simp only [h01, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by split; exact h0G; rfl, by split; exact h0E; rfl,
            by split; exact h1G; rfl, by split; exact h1E; rfl⟩
  have hGr0Next : (crossbarRdStepSpec rd rdIn).1.m0.arb.grant_reg = 1#1 →
      (crossbarRdStepSpec rd rdIn).1.sAddr.m_axil_avalid_reg = 1#1 ∧
      (crossbarRdStepSpec rd rdIn).1.sAddr.m_select_reg = 0#1 := by
    intro hg'
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec, arbiter1StepSpec,
      rdIn] at hg' ⊢
    simp only [h0G, h0E] at hg' ⊢
    rcases bv1_cases rd.sAddr.state_reg with hS0 | hS1
    · have hAv0 := (hIdle hS0).2
      have hG0 : rd.m0.arb.grant_reg = 0#1 := by
        rcases bv1_cases rd.m0.arb.grant_reg with h | h; exact h
        have := (h0Gr h).1; rw [hAv0] at this; exact absurd this (by decide)
      simp [hAv0, hG0] at hg'
    · rcases bv1_cases rd.sAddr.m_axil_avalid_reg with hav | hav <;>
        rcases bv1_cases rd.sAddr.m_select_reg with hsel | hsel <;>
        rcases bv1_cases rd.m0.arb.grant_reg with hg | hg <;>
        rcases bv1_cases rd.m0.reg.s_axil_aready_reg with har | har <;>
        (simp [hS1, hav, hsel, hg, har] at hg' ⊢ <;>
         first | (have h := (h0Gr hg).1; rw [hav] at h; exact absurd h (by decide))
               | (have h := (h0Gr hg).2; rw [hsel] at h; exact absurd h (by decide)))
  have hGr1Next : (crossbarRdStepSpec rd rdIn).1.m1.arb.grant_reg = 1#1 →
      (crossbarRdStepSpec rd rdIn).1.sAddr.m_axil_avalid_reg = 1#1 ∧
      (crossbarRdStepSpec rd rdIn).1.sAddr.m_select_reg = 1#1 := by
    intro hg'
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec, arbiter1StepSpec,
      rdIn] at hg' ⊢
    simp only [h1G, h1E] at hg' ⊢
    rcases bv1_cases rd.sAddr.state_reg with hS0 | hS1
    · have hAv0 := (hIdle hS0).2
      have hG0 : rd.m1.arb.grant_reg = 0#1 := by
        rcases bv1_cases rd.m1.arb.grant_reg with h | h; exact h
        have := (h1Gr h).1; rw [hAv0] at this; exact absurd this (by decide)
      simp [hAv0, hG0] at hg'
    · rcases bv1_cases rd.sAddr.m_axil_avalid_reg with hav | hav <;>
        rcases bv1_cases rd.sAddr.m_select_reg with hsel | hsel <;>
        rcases bv1_cases rd.m1.arb.grant_reg with hg | hg <;>
        rcases bv1_cases rd.m1.reg.s_axil_aready_reg with har | har <;>
        (simp [hS1, hav, hsel, hg, har] at hg' ⊢ <;>
         first | (have h := (h1Gr hg).1; rw [hav] at h; exact absurd h (by decide))
               | (have h := (h1Gr hg).2; rw [hsel] at h; exact absurd h (by decide)))
  have hSkew := addrRdSkew_step rd.sAddr rdIn.s.ar
    (if (rd.sAddr.m_select_reg == 1#1) = true then
      (crossbarRdMasterSpec 0#1 rdIn.s.ar
        (BitVec.ofBool ((rd.sAddr.m_axil_avalid_reg == 1#1) && (rd.sAddr.m_select_reg == 1#1)))
        (BitVec.ofBool ((rd.sFifo.fifo_rd_valid_reg == 1#1) &&
          (rd.sReg.m_axil_rready_reg == 1#1) && (rd.sFifo.fifo_rd_select_reg == 1#1)))
        rdIn.m1 rd.m1).2.1
     else
      (crossbarRdMasterSpec 0#1 rdIn.s.ar
        (BitVec.ofBool ((rd.sAddr.m_axil_avalid_reg == 1#1) && !(rd.sAddr.m_select_reg == 1#1)))
        (BitVec.ofBool ((rd.sFifo.fifo_rd_valid_reg == 1#1) &&
          (rd.sReg.m_axil_rready_reg == 1#1) && !(rd.sFifo.fifo_rd_select_reg == 1#1)))
        rdIn.m0 rd.m0).2.1)
    (BitVec.ofBool (rd.sFifo.fifo_half_full_reg == 0#1)) hIdle hMut
  have hHfNext : (crossbarRdStepSpec rd rdIn).1.sFifo.fifo_half_full_reg = 0#1 := by
    dsimp only [crossbarRdStepSpec, slaveRespFifoSpec]
    exact bv6_halfFull_zero_of_le1 (by dsimp only [rdActiveTxn, sFifoCount] at hTxn1; omega)
  rcases bv1_cases rd.sReg.s_axil_rvalid_reg with hSv0 | hSv1
  · -- Stay in rdActiveInv!
    left
    have hTxnN1 : rdActiveTxn (crossbarRdStepSpec rd rdIn).1 = 1 := by
      simp [hSv0] at hTxnNext; exact hTxnNext
    have hSumN1 : mFifoCount (crossbarRdStepSpec rd rdIn).1.m0.fifo +
        mFifoCount (crossbarRdStepSpec rd rdIn).1.m1.fifo +
        (if (crossbarRdStepSpec rd rdIn).1.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
        rdDecCnt (crossbarRdStepSpec rd rdIn).1 +
        sRegRdCount (crossbarRdStepSpec rd rdIn).1.sReg ≤ 1 := by
      simp [hSv0] at hSumNext; exact hSumNext
    have hOutRv : (crossbarRdStepSpec rd rdIn).2.s.r.valid = 0#1 := hSv0
    have hA : (adapterStepSpec a
        { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1, mem_axi_bvalid := 0#1,
          mem_axi_arready := (crossbarRdStepSpec rd rdIn).2.s.arready,
          mem_axi_rvalid := (crossbarRdStepSpec rd rdIn).2.s.r.valid,
          mem_axi_rdata := (crossbarRdStepSpec rd rdIn).2.s.r.data, mem := inp.mem }).1 =
        { ack_awvalid := 0#1
        , ack_arvalid := if (rd.sAddr.s_axil_aready_reg == 1#1) && (a.ack_arvalid == 0#1)
                         then 1#1 else a.ack_arvalid
        , ack_wvalid := 0#1, xfer_done := 0#1, mem_ready_reg := 0#1 } := by
      dsimp only [adapterStepSpec]; rw [hOutRv, hMv, hRd, hAaw, hAw, hXd, hMr]
      change ({ ack_awvalid := _, ack_arvalid := _, ack_wvalid := _, xfer_done := _,
                mem_ready_reg := _ } : PicoAxilAdapterState) = _
      simp [crossbarRdStepSpec, crossbarAddrRdSpec]
    change rdActiveInv (adapterStepSpec a
        { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1, mem_axi_bvalid := 0#1,
          mem_axi_arready := (crossbarRdStepSpec rd rdIn).2.s.arready,
          mem_axi_rvalid := (crossbarRdStepSpec rd rdIn).2.s.r.valid,
          mem_axi_rdata := (crossbarRdStepSpec rd rdIn).2.s.r.data, mem := inp.mem }).1
      (crossbarRdStepSpec rd rdIn).1 memNxt
    rw [hA, hMemNxt]
    dsimp only [rdActiveInv]
    refine ⟨hMv, hRd, rfl, rfl, rfl, rfl, hTxnN1, hSkew.1, ?_, hSkew.2.1, hHfNext,
      hArbInv, hGr0Next, hGr1Next, hReg.1, hSumN1, ?_, ?_⟩
    · intro hs1'
      dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec, rdIn] at hs1' ⊢
      rcases bv1_cases rd.sAddr.state_reg with hS | hS
      · simp [hS]
      · simp only [hS, beq_self_eq_true, Bool.true_and, ↓reduceIte,
          show ((0#1 : BitVec 1) == 1#1) = false from rfl, Bool.false_eq_true] at hs1' ⊢
        revert hs1'; generalize (!_ && !_) = b; cases b <;> decide
    · intro hAckN0
      have hAck0' : a.ack_arvalid = 0#1 := by
        rcases bv1_cases a.ack_arvalid with h | h; exact h; simp [h] at hAckN0
      have hArdy0 : rd.sAddr.s_axil_aready_reg = 0#1 := by
        rcases bv1_cases rd.sAddr.s_axil_aready_reg with h | h; exact h; simp [h, hAck0'] at hAckN0
      obtain ⟨hOr, hSr0, hStNeed⟩ := hAck0 hAck0'
      have hSt1 : rd.sAddr.state_reg = 1#1 := by
        rcases hOr with h | h; exact h; rw [hArdy0] at h; exact absurd h (by decide)
      have hSrN0 : sRegRdCount (crossbarRdStepSpec rd rdIn).1.sReg = 0 := by
        have hPop0 : BitVec.ofBool ((if (rd.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (rd.sFifo.fifo_rd_select_reg == 1#1) = true then inp.m1.r.valid == 1#1
            else inp.m0.r.valid == 1#1) && (rd.sFifo.fifo_rd_valid_reg == 1#1)) = 0#1 := by
          rcases hStNeed hSt1 with hRc1 | hAv1
          · have hSFR0 : rd.sFifo.fifo_rd_valid_reg = 0#1 := by
              dsimp only [rdActiveTxn, sFifoCount] at hTxn1
              rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with h | h; exact h
              simp [hSt1, hRc1, h] at hTxn1; omega
            simp [hSFR0]
          · have hDec0 : rd.sFifo.fifo_rd_decerr_reg = 0#1 ∨ rd.sFifo.fifo_rd_valid_reg = 0#1 := by
              rcases bv1_cases rd.sFifo.fifo_rd_valid_reg with hv | hv
              · exact Or.inr hv
              · rcases bv1_cases rd.sFifo.fifo_rd_decerr_reg with hd | hd
                · exact Or.inl hd
                · have : rdDecCnt rd ≥ 1 := by
                    dsimp only [rdDecCnt, sFifoDec1]; simp [hv, hd]; omega
                  simp [hAv1] at hSumLe; omega
            have hm0z : mFifoCount rd.m0.fifo = 0 := by simp [hAv1] at hSumLe; omega
            have hm1z : mFifoCount rd.m1.fifo = 0 := by simp [hAv1] at hSumLe; omega
            have h0v := hNU0 (bv6_eq_of_sub_toNat_zero hm0z)
            have h1v := hNU1 (bv6_eq_of_sub_toNat_zero hm1z)
            rcases hDec0 with hd | hv
            · rcases bv1_cases rd.sFifo.fifo_rd_select_reg with hs | hs <;>
                simp [hd, hs, h0v, h1v]
            · simp [hv]
        have hR2 := hReg.2; dsimp only [rdIn] at hR2
        simp only [hSv0, hSr0, hPop0, show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and,
          ↓reduceIte, Nat.add_zero] at hR2
        exact hR2
      refine ⟨?_, hSrN0, ?_⟩
      · dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec, rdIn]
        simp only [hSt1, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.true_and,
          ↓reduceIte, show ((0#1 : BitVec 1) == 1#1) = false from rfl, Bool.false_eq_true]
        cases (!_ && !_) <;> simp
      · intro hs1'
        dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec, rdIn] at hs1' ⊢
        rw [hSt1, hHf0] at hs1' ⊢
        right
        rcases bv1_cases rd.sAddr.m_axil_avalid_reg with hav | hav
        · simp [hav] at hs1'
        · simp [hav] at hs1' ⊢; exact hs1'
    · intro hAckN1
      rcases bv1_cases a.ack_arvalid with h0 | h1
      · have hArdy1 : rd.sAddr.s_axil_aready_reg = 1#1 := by
          rcases bv1_cases rd.sAddr.s_axil_aready_reg with h | h; simp [h, h0] at hAckN1; exact h
        have hSt0 : rd.sAddr.state_reg = 0#1 := by
          rcases bv1_cases rd.sAddr.state_reg with h | h; exact h
          have := hBusy h; rw [hArdy1] at this; exact absurd this (by decide)
        dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec, rdIn]
        simp [hSt0, hArdy1]
      · obtain ⟨hSt0, hArdy0⟩ := hAck1 h1
        have hAr0 := hNoNew hSt0 hArdy0; dsimp only [rdIn] at hAr0
        dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec, rdIn]
        simp [hSt0, hArdy0, hAr0]
  · -- s_axil_rvalid_reg = 1 -> drains to DoneReady + rdQuiescent!
    right
    have hTxnN0 : rdActiveTxn (crossbarRdStepSpec rd rdIn).1 = 0 := by
      simp only [hSv1, ↓reduceIte] at hTxnNext; omega
    have hSumN0 : mFifoCount (crossbarRdStepSpec rd rdIn).1.m0.fifo +
        mFifoCount (crossbarRdStepSpec rd rdIn).1.m1.fifo +
        (if (crossbarRdStepSpec rd rdIn).1.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
        rdDecCnt (crossbarRdStepSpec rd rdIn).1 +
        sRegRdCount (crossbarRdStepSpec rd rdIn).1.sReg = 0 := by
      simp only [hSv1, ↓reduceIte] at hSumNext; omega
    have hAck1' : a.ack_arvalid = 1#1 := by
      rcases bv1_cases a.ack_arvalid with h0 | h1
      · have := (hAck0 h0).2.1; dsimp only [sRegRdCount] at this; simp [hSv1] at this
      · exact h1
    obtain ⟨hSt0, hArdy0⟩ := hAck1 hAck1'
    have hSAddrN : (crossbarRdStepSpec rd rdIn).1.sAddr.state_reg = 0#1 ∧
        (crossbarRdStepSpec rd rdIn).1.sAddr.s_axil_aready_reg = 0#1 ∧
        (crossbarRdStepSpec rd rdIn).1.sAddr.m_rc_valid_reg = 0#1 ∧
        (crossbarRdStepSpec rd rdIn).1.sAddr.m_axil_avalid_reg = 0#1 := by
      have hAr0 := hNoNew hSt0 hArdy0
      dsimp only [rdIn] at hAr0
      dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec, rdIn]
      have hI := hIdle hSt0; simp [hSt0, hArdy0, hAr0, hI.1, hI.2]
    have h0G0 : (crossbarRdStepSpec rd rdIn).1.m0.arb.grant_reg = 0#1 := by
      rcases bv1_cases (crossbarRdStepSpec rd rdIn).1.m0.arb.grant_reg with h | h; exact h
      have := (hGr0Next h).1; rw [hSAddrN.2.2.2] at this; exact absurd this (by decide)
    have h1G0 : (crossbarRdStepSpec rd rdIn).1.m1.arb.grant_reg = 0#1 := by
      rcases bv1_cases (crossbarRdStepSpec rd rdIn).1.m1.arb.grant_reg with h | h; exact h
      have := (hGr1Next h).1; rw [hSAddrN.2.2.2] at this; exact absurd this (by decide)
    have hm0Z : mFifoCount (crossbarRdStepSpec rd rdIn).1.m0.fifo = 0 := by omega
    have hm1Z : mFifoCount (crossbarRdStepSpec rd rdIn).1.m1.fifo = 0 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [adapterStepSpec, crossbarRdStepSpec, rSkidSliceEco13Spec]
      simp [hSv1, hRd]
    · dsimp only [adapterStepSpec]; rw [hMr]; simp
    · dsimp only [adapterStepSpec]; rw [hMv, hXd, hAck1']; simp
    · exact ⟨hTxnN0, hSAddrN.1, hSAddrN.2.1, hSAddrN.2.2.1, hSAddrN.2.2.2,
        hm0Z, hm1Z, h0G0, hArbInv.1.trans h0G0, hArbInv.2.1,
        h1G0, hArbInv.2.2.1.trans h1G0, hArbInv.2.2.2, hReg.1, hHfNext⟩

/-- Count-conservation helper for a single active-write crossbar step (`wrActiveTxn = 1`). -/
private theorem wrActiveInv_counts (wr : CrossbarWrState) (wrIn : CrossbarWrIn)
    (hRst : wrIn.rst = 0#1) (hBr1 : wrIn.s.bready = 1#1)
    (hTxn1 : wrActiveTxn wr = 1)
    (hIdle : wr.sAddr.state_reg = 0#1 →
      wr.sAddr.m_rc_valid_reg = 0#1 ∧ wr.sAddr.m_wc_valid_reg = 0#1 ∧
      wr.sAddr.m_axil_avalid_reg = 0#1)
    (hHf0 : wr.sFifo.fifo_half_full_reg = 0#1)
    (h0E : wr.m0.arb.grant_encoded_reg = 0#1) (h1E : wr.m1.arb.grant_encoded_reg = 0#1)
    (hSimp : simpleSliceInv wr.sReg.m_axil_bready_reg wr.sReg.s_axil_bvalid_reg)
    (hSumLe : mFifoCount wr.m0.fifo + mFifoCount wr.m1.fifo +
      (if wr.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) + wrDecCnt wr + sRegWrCount wr.sReg ≤ 1)
    (hNoNew : wr.sAddr.state_reg = 0#1 → wr.sAddr.s_axil_aready_reg = 0#1 →
      wrIn.s.aw.valid = 0#1)
    (hNU0 : wr.m0.fifo.fifo_wr_ptr_reg = wr.m0.fifo.fifo_rd_ptr_reg → wrIn.m0.b.valid = 0#1)
    (hNU1 : wr.m1.fifo.fifo_wr_ptr_reg = wr.m1.fifo.fifo_rd_ptr_reg → wrIn.m1.b.valid = 0#1) :
    let nxt := (crossbarWrStepSpec wr wrIn).1
    simpleSliceInv nxt.sReg.m_axil_bready_reg nxt.sReg.s_axil_bvalid_reg ∧
    sRegWrCount nxt.sReg + (if wr.sReg.s_axil_bvalid_reg = 1#1 then 1 else 0) =
      sRegWrCount wr.sReg +
      (if BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
          else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) ∧
    wrActiveTxn nxt + (if wr.sReg.s_axil_bvalid_reg = 1#1 then 1 else 0) = 1 ∧
    mFifoCount nxt.m0.fifo + mFifoCount nxt.m1.fifo +
      (if nxt.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
      wrDecCnt nxt + sRegWrCount nxt.sReg +
      (if wr.sReg.s_axil_bvalid_reg = 1#1 then 1 else 0) ≤ 1 ∧
    wrDecCnt nxt + (if wr.sFifo.fifo_rd_valid_reg = 1#1 ∧ wr.sFifo.fifo_rd_decerr_reg = 1#1 ∧
      wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) ≤ wrDecCnt wr := by
  have hDQ : wrDecerrMasterQuiet wr wrIn := by
    intro hv hd
    have hDecGe : wrDecCnt wr ≥ 1 := by dsimp only [wrDecCnt, sFifoDec1]; simp [hv, hd]; omega
    have hm0z : mFifoCount wr.m0.fifo = 0 := by omega
    have hm1z : mFifoCount wr.m1.fifo = 0 := by omega
    exact ⟨hNU0 (bv6_eq_of_sub_toNat_zero hm0z), hNU1 (bv6_eq_of_sub_toNat_zero hm1z)⟩
  have hRegStep :
      simpleSliceInv (crossbarWrStepSpec wr wrIn).1.sReg.m_axil_bready_reg
        (crossbarWrStepSpec wr wrIn).1.sReg.s_axil_bvalid_reg ∧
      sRegWrCount (crossbarWrStepSpec wr wrIn).1.sReg +
        (if wr.sReg.s_axil_bvalid_reg = 1#1 then 1 else 0) =
        sRegWrCount wr.sReg +
        (if BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
            else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
    dsimp only [crossbarWrStepSpec]; rw [hRst, hBr1]
    simp only [simpleSliceInv] at hSimp
    rcases bv1_cases wr.sReg.m_axil_bready_reg with hmr | hmr <;>
      rcases bv1_cases wr.sReg.s_axil_bvalid_reg with hsv | hsv <;>
      cases hX : ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
        else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
        else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) <;>
      simp_all [bSimpleSliceSpec, simpleSliceInv, sRegWrCount]
  have hSFBal := slaveRespFifo_count_step
    (BitVec.ofBool ((wr.sAddr.m_rc_valid_reg == 1#1) && (wr.sFifo.fifo_half_full_reg == 0#1)))
    wr.sAddr.m_select_reg wr.sAddr.m_decerr_reg
    (BitVec.ofBool (((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
      else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
      else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) &&
      (wr.sReg.m_axil_bready_reg == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)))
    wr.sFifo (by dsimp only [wrActiveTxn, sFifoCount] at hTxn1; omega)
  have hM0Step : mFifoCount (crossbarWrStepSpec wr wrIn).1.m0.fifo +
      (if wrIn.m0.b.valid = 1#1 ∧ wr.sFifo.fifo_rd_valid_reg = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 ∧ wr.sFifo.fifo_rd_select_reg = 0#1 then 1 else 0) =
      mFifoCount wr.m0.fifo +
      (if wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 0#1 ∧
          wr.m0.arb.grant_valid_reg = 1#1 ∧ wr.m0.reg.aw.s_axil_aready_reg = 1#1
       then 1 else 0) := by
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]; rw [hRst]
    have hC := masterFifo_count_step_lt32 wr.m0.fifo
      (BitVec.ofBool ((((wr.sAddr.m_axil_avalid_reg == 1#1 &&
        !(wr.sAddr.m_select_reg == 1#1)) && (wr.m0.arb.grant_valid_reg == 1#1)) &&
        (wr.m0.reg.aw.s_axil_aready_reg == 1#1)) && (wr.m0.arb.grant_valid_reg == 1#1)))
      (BitVec.ofBool ((wrIn.m0.b.valid == 1#1) &&
        (BitVec.ofBool ((wr.sFifo.fifo_rd_valid_reg == 1#1) &&
          (wr.sReg.m_axil_bready_reg == 1#1) && !(wr.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
      (by omega) (fun hr heq => by have := hNU0 heq.symm; simp [this] at hr)
    have hW : (if BitVec.ofBool ((((wr.sAddr.m_axil_avalid_reg == 1#1 &&
        !(wr.sAddr.m_select_reg == 1#1)) && (wr.m0.arb.grant_valid_reg == 1#1)) &&
        (wr.m0.reg.aw.s_axil_aready_reg == 1#1)) && (wr.m0.arb.grant_valid_reg == 1#1)) = 1#1
        then (1 : Nat) else 0) =
        (if wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 0#1 ∧
            wr.m0.arb.grant_valid_reg = 1#1 ∧ wr.m0.reg.aw.s_axil_aready_reg = 1#1
         then 1 else 0) := by
      rcases bv1_cases wr.sAddr.m_axil_avalid_reg with h1 | h1 <;>
        rcases bv1_cases wr.sAddr.m_select_reg with h2 | h2 <;>
        rcases bv1_cases wr.m0.arb.grant_valid_reg with h3 | h3 <;>
        rcases bv1_cases wr.m0.reg.aw.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    have hR : (if BitVec.ofBool ((wrIn.m0.b.valid == 1#1) &&
        (BitVec.ofBool ((wr.sFifo.fifo_rd_valid_reg == 1#1) &&
          (wr.sReg.m_axil_bready_reg == 1#1) && !(wr.sFifo.fifo_rd_select_reg == 1#1)) == 1#1))
        = 1#1 then (1 : Nat) else 0) =
        (if wrIn.m0.b.valid = 1#1 ∧ wr.sFifo.fifo_rd_valid_reg = 1#1 ∧
            wr.sReg.m_axil_bready_reg = 1#1 ∧ wr.sFifo.fifo_rd_select_reg = 0#1
         then 1 else 0) := by
      rcases bv1_cases wrIn.m0.b.valid with h1 | h1 <;>
        rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h2 | h2 <;>
        rcases bv1_cases wr.sReg.m_axil_bready_reg with h3 | h3 <;>
        rcases bv1_cases wr.sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
  have hM1Step : mFifoCount (crossbarWrStepSpec wr wrIn).1.m1.fifo +
      (if wrIn.m1.b.valid = 1#1 ∧ wr.sFifo.fifo_rd_valid_reg = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 ∧ wr.sFifo.fifo_rd_select_reg = 1#1 then 1 else 0) =
      mFifoCount wr.m1.fifo +
      (if wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 1#1 ∧
          wr.m1.arb.grant_valid_reg = 1#1 ∧ wr.m1.reg.aw.s_axil_aready_reg = 1#1
       then 1 else 0) := by
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]; rw [hRst]
    have hC := masterFifo_count_step_lt32 wr.m1.fifo
      (BitVec.ofBool ((((wr.sAddr.m_axil_avalid_reg == 1#1 &&
        (wr.sAddr.m_select_reg == 1#1)) && (wr.m1.arb.grant_valid_reg == 1#1)) &&
        (wr.m1.reg.aw.s_axil_aready_reg == 1#1)) && (wr.m1.arb.grant_valid_reg == 1#1)))
      (BitVec.ofBool ((wrIn.m1.b.valid == 1#1) &&
        (BitVec.ofBool ((wr.sFifo.fifo_rd_valid_reg == 1#1) &&
          (wr.sReg.m_axil_bready_reg == 1#1) && (wr.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
      (by omega) (fun hr heq => by have := hNU1 heq.symm; simp [this] at hr)
    have hW : (if BitVec.ofBool ((((wr.sAddr.m_axil_avalid_reg == 1#1 &&
        (wr.sAddr.m_select_reg == 1#1)) && (wr.m1.arb.grant_valid_reg == 1#1)) &&
        (wr.m1.reg.aw.s_axil_aready_reg == 1#1)) && (wr.m1.arb.grant_valid_reg == 1#1)) = 1#1
        then (1 : Nat) else 0) =
        (if wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 1#1 ∧
            wr.m1.arb.grant_valid_reg = 1#1 ∧ wr.m1.reg.aw.s_axil_aready_reg = 1#1
         then 1 else 0) := by
      rcases bv1_cases wr.sAddr.m_axil_avalid_reg with h1 | h1 <;>
        rcases bv1_cases wr.sAddr.m_select_reg with h2 | h2 <;>
        rcases bv1_cases wr.m1.arb.grant_valid_reg with h3 | h3 <;>
        rcases bv1_cases wr.m1.reg.aw.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    have hR : (if BitVec.ofBool ((wrIn.m1.b.valid == 1#1) &&
        (BitVec.ofBool ((wr.sFifo.fifo_rd_valid_reg == 1#1) &&
          (wr.sReg.m_axil_bready_reg == 1#1) && (wr.sFifo.fifo_rd_select_reg == 1#1)) == 1#1))
        = 1#1 then (1 : Nat) else 0) =
        (if wrIn.m1.b.valid = 1#1 ∧ wr.sFifo.fifo_rd_valid_reg = 1#1 ∧
            wr.sReg.m_axil_bready_reg = 1#1 ∧ wr.sFifo.fifo_rd_select_reg = 1#1
         then 1 else 0) := by
      rcases bv1_cases wrIn.m1.b.valid with h1 | h1 <;>
        rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h2 | h2 <;>
        rcases bv1_cases wr.sReg.m_axil_bready_reg with h3 | h3 <;>
        rcases bv1_cases wr.sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
    rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
  have hRcNext0 : (crossbarWrStepSpec wr wrIn).1.sAddr.m_rc_valid_reg = 0#1 := by
    dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec]; rw [hRst, hHf0]
    rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
    · rcases bv1_cases wr.sAddr.s_axil_aready_reg with hAr0 | hAr1
      · simp [hS0, hAr0, hNoNew hS0 hAr0]
      · simp [hS0, hAr1]
    · simp [hS1]
  have hTxnNext : wrActiveTxn (crossbarWrStepSpec wr wrIn).1 +
      (if wr.sReg.s_axil_bvalid_reg = 1#1 then 1 else 0) = 1 := by
    dsimp only [wrActiveTxn] at hTxn1 ⊢; rw [hRcNext0]
    have hWrEq : (if BitVec.ofBool ((wr.sAddr.m_rc_valid_reg == 1#1) &&
        (wr.sFifo.fifo_half_full_reg == 0#1)) = 1#1 then (1 : Nat) else 0) =
        (if wr.sAddr.state_reg = 1#1 ∧ wr.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) := by
      rw [hHf0]
      rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
      · simp [hS0, (hIdle hS0).1]
      · rcases bv1_cases wr.sAddr.m_rc_valid_reg with h | h <;> simp [hS1, h]
    have hRdEq :
        (if BitVec.ofBool (((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
            else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) &&
            (wr.sReg.m_axil_bready_reg == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            wr.sFifo.fifo_rd_valid_reg = 1#1 then (1 : Nat) else 0) =
        (if BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
            else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
      rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h1 | h1 <;>
        rcases bv1_cases wr.sReg.m_axil_bready_reg with h2 | h2 <;>
        cases hX : (if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
          else wrIn.m0.b.valid == 1#1) <;> simp [h1, h2]
    have hSFN : sFifoCount (crossbarWrStepSpec wr wrIn).1.sFifo +
        (if BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
            else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) =
        sFifoCount wr.sFifo +
        (if wr.sAddr.state_reg = 1#1 ∧ wr.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) := by
      dsimp only [crossbarWrStepSpec, sFifoCount] at hSFBal ⊢; rw [hRst]
      rw [hWrEq, hRdEq] at hSFBal; exact hSFBal
    have hR2 : sRegWrCount (crossbarWrStepSpec wr wrIn).1.sReg +
        (if wr.sReg.s_axil_bvalid_reg = 1#1 then 1 else 0) =
        sRegWrCount wr.sReg +
        (if BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
            else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
            wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) := hRegStep.2
    simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, and_false, ↓reduceIte, Nat.zero_add]
    omega
  have hAvStep : (if (crossbarWrStepSpec wr wrIn).1.sAddr.m_axil_avalid_reg = 1#1 then (1 : Nat)
        else 0) +
      (if wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 0#1 ∧
          wr.m0.arb.grant_valid_reg = 1#1 ∧ wr.m0.reg.aw.s_axil_aready_reg = 1#1 then 1 else 0) +
      (if wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 1#1 ∧
          wr.m1.arb.grant_valid_reg = 1#1 ∧ wr.m1.reg.aw.s_axil_aready_reg = 1#1 then 1 else 0) =
      (if wr.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) := by
    dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, crossbarWrMasterSpec]
    simp only [hRst, h0E, h1E]
    rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
    · rcases bv1_cases wr.sAddr.s_axil_aready_reg with hAr0 | hAr1
      · simp [hS0, hAr0, hNoNew hS0 hAr0, (hIdle hS0).2.2]
      · simp [hS0, hAr1, (hIdle hS0).2.2]
    · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with h1 | h1 <;>
        rcases bv1_cases wr.sAddr.m_select_reg with h2 | h2 <;>
        rcases bv1_cases wr.m0.arb.grant_valid_reg with h3 | h3 <;>
        rcases bv1_cases wr.m0.reg.aw.s_axil_aready_reg with h4 | h4 <;>
        rcases bv1_cases wr.m1.arb.grant_valid_reg with h5 | h5 <;>
        rcases bv1_cases wr.m1.reg.aw.s_axil_aready_reg with h6 | h6 <;>
        simp [hS1, h1, h2, h3, h4, h5, h6]
  have hDecStep : wrDecCnt (crossbarWrStepSpec wr wrIn).1 +
      (if wr.sFifo.fifo_rd_valid_reg = 1#1 ∧ wr.sFifo.fifo_rd_decerr_reg = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) ≤ wrDecCnt wr := by
    have h01ne : (0#1 : BitVec 1) ≠ 1#1 := by decide
    dsimp only [wrDecCnt]
    simp only [hRcNext0, h01ne, and_false, ↓reduceIte, Nat.zero_add]
    dsimp only [crossbarWrStepSpec]; rw [hRst]
    have hD := sFifoDec1_step wr.sFifo
      (BitVec.ofBool ((wr.sAddr.m_rc_valid_reg == 1#1) && (wr.sFifo.fifo_half_full_reg == 0#1)))
      wr.sAddr.m_select_reg wr.sAddr.m_decerr_reg
      (BitVec.ofBool (((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
        else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
        else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) &&
        (wr.sReg.m_axil_bready_reg == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)))
      (by dsimp only [wrActiveTxn] at hTxn1; omega)
      (fun hw => by
        dsimp only [wrActiveTxn] at hTxn1
        rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
        · simp [(hIdle hS0).1] at hw
        · rcases bv1_cases wr.sAddr.m_rc_valid_reg with h0 | h1
          · simp [h0] at hw
          · simp [hS1, h1] at hTxn1; omega)
      (fun _ _ _ => trivial)
    have hW1 : (if BitVec.ofBool ((wr.sAddr.m_rc_valid_reg == 1#1) &&
        (wr.sFifo.fifo_half_full_reg == 0#1)) = 1#1 ∧ wr.sAddr.m_decerr_reg = 1#1
        then (1 : Nat) else 0) =
        (if wr.sAddr.state_reg = 1#1 ∧ wr.sAddr.m_decerr_reg = 1#1 ∧
            wr.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) := by
      rw [hHf0]
      rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
      · simp [hS0, (hIdle hS0).1]
      · rcases bv1_cases wr.sAddr.m_rc_valid_reg with h1 | h1 <;>
          rcases bv1_cases wr.sAddr.m_decerr_reg with h2 | h2 <;> simp [hS1, h1, h2]
    have hR1 : (if wr.sFifo.fifo_rd_valid_reg = 1#1 ∧ wr.sFifo.fifo_rd_decerr_reg = 1#1 ∧
        BitVec.ofBool (((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
          else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) &&
          (wr.sReg.m_axil_bready_reg == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1
        then (1 : Nat) else 0) =
        (if wr.sFifo.fifo_rd_valid_reg = 1#1 ∧ wr.sFifo.fifo_rd_decerr_reg = 1#1 ∧
            wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
      rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h1 | h1 <;>
        rcases bv1_cases wr.sFifo.fifo_rd_decerr_reg with h2 | h2 <;>
        rcases bv1_cases wr.sReg.m_axil_bready_reg with h3 | h3 <;> simp [h1, h2, h3]
    rw [hW1, hR1] at hD; omega
  have hPopSplit :
      (if BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then wrIn.m1.b.valid == 1#1
          else wrIn.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 then (1 : Nat) else 0) =
      (if wrIn.m0.b.valid = 1#1 ∧ wr.sFifo.fifo_rd_valid_reg = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 ∧ wr.sFifo.fifo_rd_select_reg = 0#1 then 1 else 0) +
      (if wrIn.m1.b.valid = 1#1 ∧ wr.sFifo.fifo_rd_valid_reg = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 ∧ wr.sFifo.fifo_rd_select_reg = 1#1 then 1 else 0) +
      (if wr.sFifo.fifo_rd_valid_reg = 1#1 ∧ wr.sFifo.fifo_rd_decerr_reg = 1#1 ∧
          wr.sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
    rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with hv | hv
    · simp [hv]
    · rcases bv1_cases wr.sFifo.fifo_rd_decerr_reg with hd | hd
      · rcases bv1_cases wr.sFifo.fifo_rd_select_reg with hs | hs <;>
          rcases bv1_cases wr.sReg.m_axil_bready_reg with hr | hr <;>
          rcases bv1_cases wrIn.m0.b.valid with h0 | h0 <;>
          rcases bv1_cases wrIn.m1.b.valid with h1 | h1 <;> simp [hv, hd, hs, hr, h0, h1]
      · obtain ⟨h0, h1⟩ := hDQ hv hd
        rcases bv1_cases wr.sFifo.fifo_rd_select_reg with hs | hs <;>
          rcases bv1_cases wr.sReg.m_axil_bready_reg with hr | hr <;>
          simp [hv, hd, hs, hr, h0, h1]
  refine ⟨hRegStep.1, hRegStep.2, hTxnNext, ?_, hDecStep⟩
  have hR2 := hRegStep.2; rw [hPopSplit] at hR2; omega

/-- Arbiter & `w_select_new_reg` preservation helper for a single active-write step. -/
private theorem wrActiveInv_arb (wr : CrossbarWrState) (wrIn : CrossbarWrIn)
    (hRst : wrIn.rst = 0#1)
    (hIdle : wr.sAddr.state_reg = 0#1 →
      wr.sAddr.m_rc_valid_reg = 0#1 ∧ wr.sAddr.m_wc_valid_reg = 0#1 ∧
      wr.sAddr.m_axil_avalid_reg = 0#1)
    (h0G : wr.m0.arb.grant_valid_reg = wr.m0.arb.grant_reg)
    (h0E : wr.m0.arb.grant_encoded_reg = 0#1)
    (h1G : wr.m1.arb.grant_valid_reg = wr.m1.arb.grant_reg)
    (h1E : wr.m1.arb.grant_encoded_reg = 0#1)
    (h0Gr : wr.m0.arb.grant_reg = 1#1 →
      wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 0#1)
    (h1Gr : wr.m1.arb.grant_reg = 1#1 →
      wr.sAddr.m_axil_avalid_reg = 1#1 ∧ wr.sAddr.m_select_reg = 1#1) :
    let nxt := (crossbarWrStepSpec wr wrIn).1
    (nxt.m0.arb.grant_reg = 1#1 →
      nxt.sAddr.m_axil_avalid_reg = 1#1 ∧ nxt.sAddr.m_select_reg = 0#1) ∧
    (nxt.m1.arb.grant_reg = 1#1 →
      nxt.sAddr.m_axil_avalid_reg = 1#1 ∧ nxt.sAddr.m_select_reg = 1#1) ∧
    (nxt.m0.arb.grant_reg = 0#1 → nxt.m0.wCtl.w_select_valid_reg = 0#1 →
      nxt.m0.wCtl.w_select_new_reg = 1#1) ∧
    (nxt.m1.arb.grant_reg = 0#1 → nxt.m1.wCtl.w_select_valid_reg = 0#1 →
      nxt.m1.wCtl.w_select_new_reg = 1#1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hg'
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec, arbiter1StepSpec]
      at hg' ⊢
    simp only [hRst, h0G, h0E] at hg' ⊢
    rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
    · have hAv0 := (hIdle hS0).2.2
      have hG0 : wr.m0.arb.grant_reg = 0#1 := by
        rcases bv1_cases wr.m0.arb.grant_reg with h | h; exact h
        have := (h0Gr h).1; rw [hAv0] at this; exact absurd this (by decide)
      simp [hAv0, hG0] at hg'
    · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with hav | hav <;>
        rcases bv1_cases wr.sAddr.m_select_reg with hsel | hsel <;>
        rcases bv1_cases wr.m0.arb.grant_reg with hg | hg <;>
        rcases bv1_cases wr.m0.reg.aw.s_axil_aready_reg with har | har <;>
        (simp [hS1, hav, hsel, hg, har] at hg' ⊢ <;>
         first | (have h := (h0Gr hg).1; rw [hav] at h; exact absurd h (by decide))
               | (have h := (h0Gr hg).2; rw [hsel] at h; exact absurd h (by decide)))
  · intro hg'
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec, arbiter1StepSpec]
      at hg' ⊢
    simp only [hRst, h1G, h1E] at hg' ⊢
    rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
    · have hAv0 := (hIdle hS0).2.2
      have hG0 : wr.m1.arb.grant_reg = 0#1 := by
        rcases bv1_cases wr.m1.arb.grant_reg with h | h; exact h
        have := (h1Gr h).1; rw [hAv0] at this; exact absurd this (by decide)
      simp [hAv0, hG0] at hg'
    · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with hav | hav <;>
        rcases bv1_cases wr.sAddr.m_select_reg with hsel | hsel <;>
        rcases bv1_cases wr.m1.arb.grant_reg with hg | hg <;>
        rcases bv1_cases wr.m1.reg.aw.s_axil_aready_reg with har | har <;>
        (simp [hS1, hav, hsel, hg, har] at hg' ⊢ <;>
         first | (have h := (h1Gr hg).1; rw [hav] at h; exact absurd h (by decide))
               | (have h := (h1Gr hg).2; rw [hsel] at h; exact absurd h (by decide)))
  · intro hg0' hwv0'
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, arbiter1StepSpec] at hg0' hwv0' ⊢
    simp only [hRst, h0G] at hg0' hwv0' ⊢
    rcases bv1_cases wr.m0.arb.grant_reg with hg | hg
    · simp [hg]
    · rcases bv1_cases wr.m0.wCtl.w_select_valid_reg with hwv | hwv <;>
        rcases bv1_cases wr.m0.wCtl.w_select_new_reg with hwn | hwn
      · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with ha | ha <;>
          rcases bv1_cases wr.sAddr.m_select_reg with hs | hs <;>
          rcases bv1_cases wr.m0.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hg, hwv, hwn, ha, hs, har] at hg0' ⊢
      · simp [hg, hwv, hwn] at hwv0'
      · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with ha | ha <;>
          rcases bv1_cases wr.sAddr.m_select_reg with hs | hs <;>
          rcases bv1_cases wr.m0.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hg, hwv, hwn, ha, hs, har] at hg0' ⊢
      · simp [hg, hwv, hwn]
  · intro hg0' hwv0'
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, arbiter1StepSpec] at hg0' hwv0' ⊢
    simp only [hRst, h1G] at hg0' hwv0' ⊢
    rcases bv1_cases wr.m1.arb.grant_reg with hg | hg
    · simp [hg]
    · rcases bv1_cases wr.m1.wCtl.w_select_valid_reg with hwv | hwv <;>
        rcases bv1_cases wr.m1.wCtl.w_select_new_reg with hwn | hwn
      · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with ha | ha <;>
          rcases bv1_cases wr.sAddr.m_select_reg with hs | hs <;>
          rcases bv1_cases wr.m1.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hg, hwv, hwn, ha, hs, har] at hg0' ⊢
      · simp [hg, hwv, hwn] at hwv0'
      · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with ha | ha <;>
          rcases bv1_cases wr.sAddr.m_select_reg with hs | hs <;>
          rcases bv1_cases wr.m1.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hg, hwv, hwn, ha, hs, har] at hg0' ⊢
      · simp [hg, hwv, hwn]

/-- Active write step: either stays in `wrActiveInv` (when `sReg.s_axil_bvalid_reg = 0`) or
drains cleanly to `wrQuiescent` + `DoneReady` (when `sReg.s_axil_bvalid_reg = 1`). -/
theorem wrActiveInv_step (a : PicoAxilAdapterState) (wr : CrossbarWrState)
    (inp : AdapterCrossbarIn) (memNxt : PicoMemReq)
    (hAct : wrActiveInv a wr inp.mem)
    (_hRst : inp.resetn = 1#1) (hMemNxt : memNxt = inp.mem)
    (hNE0 : (wr.m0.fifo.fifo_wr_ptr_reg = wr.m0.fifo.fifo_rd_ptr_reg ∨
      wr.sAddr.m_wc_valid_reg = 1#1 ∨ wr.sWCtl.w_select_valid_reg = 1#1) → inp.m0.b.valid = 0#1)
    (hNE1 : (wr.m1.fifo.fifo_wr_ptr_reg = wr.m1.fifo.fifo_rd_ptr_reg ∨
      wr.sAddr.m_wc_valid_reg = 1#1 ∨ wr.sWCtl.w_select_valid_reg = 1#1) → inp.m1.b.valid = 0#1) :
    let wrIn : CrossbarWrIn :=
      { rst := 0#1, s := { aw := (adapterAxiReqOf a inp.mem).aw,
                           w := (adapterAxiReqOf a inp.mem).w,
                           bready := (adapterAxiReqOf a inp.mem).bready },
        m0 := { awready := inp.m0.awready, wready := inp.m0.wready, b := inp.m0.b },
        m1 := { awready := inp.m1.awready, wready := inp.m1.wready, b := inp.m1.b } }
    let (wrNxt, wrOut) := crossbarWrStepSpec wr wrIn
    let aIn : PicoAxilAdapterIn :=
      { resetn := 1#1, mem_axi_awready := wrOut.s.awready, mem_axi_wready := wrOut.s.wready,
        mem_axi_bvalid := wrOut.s.b.valid, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
        mem_axi_rdata := 0#32, mem := inp.mem }
    let aNxt := (adapterStepSpec a aIn).1
    wrActiveInv aNxt wrNxt memNxt ∨
    (aNxt.mem_ready_reg = 1#1 ∧ aNxt.xfer_done = 0#1 ∧
     aNxt.ack_awvalid = 1#1 ∧ aNxt.ack_wvalid = 1#1 ∧ wrQuiescent wrNxt) := by
  intro wrIn
  rcases hAct with ⟨hMv, hWr, hAar, hXd, hMr, hTxn1, hIdle, hBusy, hMut, hWcLink, hSwDec0, hHf0,
    hSimp, hWInv, h0Gr, h1Gr, h0New, h1New, hSumLe, hAw0, hAw1, hW0, hW1⟩
  have hWrB : (inp.mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hWr]
  have hReq := adapterAxiReqOf_eq a inp.mem
  have hAwvEq : wrIn.s.aw.valid = BitVec.ofBool (a.ack_awvalid == 0#1) := by
    dsimp only [wrIn]; rw [hReq]; simp [hMv, hWrB]
  have hWvEq : wrIn.s.w.valid = BitVec.ofBool (a.ack_wvalid == 0#1) := by
    dsimp only [wrIn]; rw [hReq]; simp [hMv, hWrB]
  have hBr1 : wrIn.s.bready = 1#1 := by
    dsimp only [wrIn]; rw [hReq]; simp [hMv, hWrB]
  have hNU0 : wr.m0.fifo.fifo_wr_ptr_reg = wr.m0.fifo.fifo_rd_ptr_reg → inp.m0.b.valid = 0#1 :=
    fun h => hNE0 (Or.inl h)
  have hNU1 : wr.m1.fifo.fifo_wr_ptr_reg = wr.m1.fifo.fifo_rd_ptr_reg → inp.m1.b.valid = 0#1 :=
    fun h => hNE1 (Or.inl h)
  have hNoNew : wr.sAddr.state_reg = 0#1 → wr.sAddr.s_axil_aready_reg = 0#1 →
      wrIn.s.aw.valid = 0#1 := by
    intro hs0 har0
    rcases bv1_cases a.ack_awvalid with h0 | h1
    · rcases (hAw0 h0).1 with h | h
      · rw [hs0] at h; exact absurd h (by decide)
      · rw [har0] at h; exact absurd h (by decide)
    · rw [hAwvEq, h1]; rfl
  have h0G := hWInv.2.1.1; have h0E := hWInv.2.1.2.1
  have h1G := hWInv.2.1.2.2.1; have h1E := hWInv.2.1.2.2.2
  have hWInvNext : wrSingleWInv (crossbarWrStepSpec wr wrIn).1 :=
    wrSingleWInv_step wr wrIn rfl hIdle (fun _ hs0 har0 => hNoNew hs0 har0) hWInv
  obtain ⟨hSimpNext, hReg2, hTxnNext, hSumNext, hDecStep⟩ := wrActiveInv_counts wr wrIn rfl hBr1
    hTxn1 hIdle hHf0 h0E h1E hSimp hSumLe hNoNew hNU0 hNU1
  have hRegStep := And.intro hSimpNext hReg2
  obtain ⟨hGr0Next, hGr1Next, h0NewNext, h1NewNext⟩ :=
    wrActiveInv_arb wr wrIn rfl hIdle h0G h0E h1G h1E h0Gr h1Gr
  have hWcNext0 : (crossbarWrStepSpec wr wrIn).1.sAddr.m_wc_valid_reg = 0#1 := by
    rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
    · have hWc0 := (hIdle hS0).2.1
      rcases bv1_cases wr.sAddr.s_axil_aready_reg with hAr0 | hAr1
      · have h0 := hNoNew hS0 hAr0; dsimp only [wrIn] at h0
        dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]; simp [hS0, hAr0, h0, hWc0]
      · dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]; simp [hS0, hAr1, hWc0]
    · rcases bv1_cases wr.sAddr.m_wc_valid_reg with hwc0 | hwc1
      · dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]; simp [hS1, hwc0]
      · dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]; simp [hS1, hwc1, hWcLink.2 hwc1]
  have hRcNext0 : (crossbarWrStepSpec wr wrIn).1.sAddr.m_rc_valid_reg = 0#1 := by
    rcases bv1_cases wr.sAddr.state_reg with hS0 | hS1
    · have hRc0 := (hIdle hS0).1
      rcases bv1_cases wr.sAddr.s_axil_aready_reg with hAr0 | hAr1
      · have h0 := hNoNew hS0 hAr0; dsimp only [wrIn] at h0
        dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]; simp [hS0, hAr0, h0, hHf0, hRc0]
      · dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]; simp [hS0, hAr1, hHf0, hRc0]
    · dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]; simp [hS1, hHf0]
  have hSwDecNext : (crossbarWrStepSpec wr wrIn).1.sWCtl.w_select_valid_reg = 1#1 →
      (crossbarWrStepSpec wr wrIn).1.sWCtl.w_drop_reg = 0#1 →
      sFifoDec1 (crossbarWrStepSpec wr wrIn).1.sFifo = 0 := by
    intro hswv' hswd'
    have hDecZ : wrDecCnt wr = 0 := by
      dsimp only [crossbarWrStepSpec, wrIn] at hswv' hswd'
      rcases bv1_cases wr.sWCtl.w_select_valid_reg with h0 | h1
      · have hwc1 : wr.sAddr.m_wc_valid_reg = 1#1 := by
          rcases bv1_cases wr.sAddr.m_wc_valid_reg with h | h
          · simp [h0, h] at hswv'
          · exact h
        have hdec0 : wr.sAddr.m_decerr_reg = 0#1 := by simp [h0, hwc1] at hswd'; exact hswd'
        have hrc1 : wr.sAddr.m_rc_valid_reg = 1#1 := hWcLink.1.symm.trans hwc1
        have hSt1 : wr.sAddr.state_reg = 1#1 := by
          rcases bv1_cases wr.sAddr.state_reg with hs0 | hs1
          · have := (hIdle hs0).1; rw [hrc1] at this; exact absurd this (by decide)
          · exact hs1
        have hSFZ : sFifoCount wr.sFifo = 0 := by
          dsimp only [wrActiveTxn] at hTxn1; simp [hSt1, hrc1] at hTxn1; omega
        have hSFDZ : sFifoDec1 wr.sFifo = 0 := by
          dsimp only [sFifoCount] at hSFZ; dsimp only [sFifoDec1]
          have hSub0 : (wr.sFifo.fifo_wr_ptr_reg - wr.sFifo.fifo_rd_ptr_reg).toNat = 0 := by omega
          have hEq := bv6_eq_of_sub_toNat_zero hSub0
          have hRv0 : wr.sFifo.fifo_rd_valid_reg = 0#1 := by
            rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h | h
            · exact h
            · rw [h] at hSFZ; simp at hSFZ
          simp [hEq, hRv0]
        dsimp only [wrDecCnt]; simp [hdec0, hSFDZ]
      · have hDr0 : wr.sWCtl.w_drop_reg = 0#1 := by
          rcases bv1_cases wr.sWCtl.w_drop_reg with h | h
          · exact h
          · simp [h1, h] at hswv' hswd'; rw [hswv'] at hswd'; exact absurd hswd' (by decide)
        have hSFDZ := hSwDec0 h1 hDr0
        have hRc0 : wr.sAddr.m_rc_valid_reg = 0#1 := by
          rcases bv1_cases wr.sAddr.m_rc_valid_reg with h | h
          · exact h
          · have := hWcLink.2 (hWcLink.1.trans h); rw [h1] at this; exact absurd this (by decide)
        dsimp only [wrDecCnt]; simp [hRc0, hSFDZ]
    dsimp only [wrDecCnt] at hDecStep; dsimp only [wrDecCnt] at hDecZ; omega
  have hHfNext : (crossbarWrStepSpec wr wrIn).1.sFifo.fifo_half_full_reg = 0#1 := by
    dsimp only [crossbarWrStepSpec, slaveRespFifoSpec]
    exact bv6_halfFull_zero_of_le1 (by dsimp only [wrActiveTxn, sFifoCount] at hTxn1; omega)
  have hWSafe : wrWReadySafe wr := fun h0 =>
    ⟨by rcases bv1_cases wr.m0.wCtl.w_select_valid_reg with h | h; exact h
        have h1 := (hWInv.2.2.2.1 h).1; rw [h0] at h1; exact absurd h1 (by decide),
     by rcases bv1_cases wr.m1.wCtl.w_select_valid_reg with h | h; exact h
        have h1 := (hWInv.2.2.2.2.1 h).1; rw [h0] at h1; exact absurd h1 (by decide)⟩
  have hSkew := addrWrSkew_step wr.sAddr wrIn.s.aw
    (if (wr.sAddr.m_select_reg == 1#1) = true then
      (crossbarWrMasterSpec 0#1 wrIn.s.aw wrIn.s.w
        (BitVec.ofBool ((wr.sAddr.m_axil_avalid_reg == 1#1) && (wr.sAddr.m_select_reg == 1#1)))
        (BitVec.ofBool (((wrIn.s.w.valid == 1#1) && (wr.sWCtl.w_select_valid_reg == 1#1) &&
          (wr.sWCtl.w_drop_reg == 0#1)) && (wr.sWCtl.w_select_reg == 1#1)))
        (BitVec.ofBool ((wr.sFifo.fifo_rd_valid_reg == 1#1) &&
          (wr.sReg.m_axil_bready_reg == 1#1) && (wr.sFifo.fifo_rd_select_reg == 1#1)))
        wrIn.m1 wr.m1).2.1.1
     else
      (crossbarWrMasterSpec 0#1 wrIn.s.aw wrIn.s.w
        (BitVec.ofBool ((wr.sAddr.m_axil_avalid_reg == 1#1) && !(wr.sAddr.m_select_reg == 1#1)))
        (BitVec.ofBool (((wrIn.s.w.valid == 1#1) && (wr.sWCtl.w_select_valid_reg == 1#1) &&
          (wr.sWCtl.w_drop_reg == 0#1)) && (wr.sWCtl.w_select_reg == 0#1)))
        (BitVec.ofBool ((wr.sFifo.fifo_rd_valid_reg == 1#1) &&
          (wr.sReg.m_axil_bready_reg == 1#1) && !(wr.sFifo.fifo_rd_select_reg == 1#1)))
        wrIn.m0 wr.m0).2.1.1)
    (BitVec.ofBool (wr.sWCtl.w_select_valid_reg == 0#1))
    (BitVec.ofBool (wr.sFifo.fifo_half_full_reg == 0#1)) hIdle hMut
  rcases bv1_cases wr.sReg.s_axil_bvalid_reg with hSv0 | hSv1
  · -- Stay in wrActiveInv!
    left
    have hTxnN1 : wrActiveTxn (crossbarWrStepSpec wr wrIn).1 = 1 := by
      simp [hSv0] at hTxnNext; exact hTxnNext
    have hSumN1 : mFifoCount (crossbarWrStepSpec wr wrIn).1.m0.fifo +
        mFifoCount (crossbarWrStepSpec wr wrIn).1.m1.fifo +
        (if (crossbarWrStepSpec wr wrIn).1.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
        wrDecCnt (crossbarWrStepSpec wr wrIn).1 +
        sRegWrCount (crossbarWrStepSpec wr wrIn).1.sReg ≤ 1 := by
      simp [hSv0] at hSumNext; exact hSumNext
    have hOutBv : (crossbarWrStepSpec wr wrIn).2.s.b.valid = 0#1 := hSv0
    have hA : (adapterStepSpec a
        { resetn := 1#1
        , mem_axi_awready := (crossbarWrStepSpec wr wrIn).2.s.awready
        , mem_axi_wready := (crossbarWrStepSpec wr wrIn).2.s.wready
        , mem_axi_bvalid := (crossbarWrStepSpec wr wrIn).2.s.b.valid
        , mem_axi_arready := 0#1, mem_axi_rvalid := 0#1, mem_axi_rdata := 0#32
        , mem := inp.mem }).1 =
        { ack_awvalid := if (wr.sAddr.s_axil_aready_reg == 1#1) && (a.ack_awvalid == 0#1)
                         then 1#1 else a.ack_awvalid
        , ack_arvalid := 0#1
        , ack_wvalid := if ((crossbarWrStepSpec wr wrIn).2.s.wready == 1#1) && (a.ack_wvalid == 0#1)
                        then 1#1 else a.ack_wvalid
        , xfer_done := 0#1, mem_ready_reg := 0#1 } := by
      dsimp only [adapterStepSpec]; rw [hOutBv, hMv, hWrB, hAar, hXd, hMr]
      change ({ ack_awvalid := _, ack_arvalid := _, ack_wvalid := _, xfer_done := _,
                mem_ready_reg := _ } : PicoAxilAdapterState) = _
      simp [crossbarWrStepSpec, crossbarAddrWrSpec]
    change wrActiveInv (adapterStepSpec a
        { resetn := 1#1
        , mem_axi_awready := (crossbarWrStepSpec wr wrIn).2.s.awready
        , mem_axi_wready := (crossbarWrStepSpec wr wrIn).2.s.wready
        , mem_axi_bvalid := (crossbarWrStepSpec wr wrIn).2.s.b.valid
        , mem_axi_arready := 0#1, mem_axi_rvalid := 0#1, mem_axi_rdata := 0#32
        , mem := inp.mem }).1
      (crossbarWrStepSpec wr wrIn).1 memNxt
    rw [hA, hMemNxt]
    dsimp only [wrActiveInv]
    refine ⟨hMv, hWr, rfl, rfl, rfl, hTxnN1, hSkew.1, ?_, hSkew.2.1,
      ⟨by rw [hWcNext0, hRcNext0], fun hw => by rw [hWcNext0] at hw; exact absurd hw (by decide)⟩,
      hSwDecNext, hHfNext, hRegStep.1, hWInvNext, hGr0Next, hGr1Next, h0NewNext, h1NewNext,
      hSumN1, ?_, ?_, ?_, ?_⟩
    · intro hs1'
      dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn] at hs1' ⊢
      rcases bv1_cases wr.sAddr.state_reg with hS | hS
      · simp [hS]
      · simp only [hS, beq_self_eq_true, Bool.true_and, ↓reduceIte,
          show ((0#1 : BitVec 1) == 1#1) = false from rfl, Bool.false_eq_true] at hs1' ⊢
        revert hs1'; generalize (!_ && !_ && !_) = b; cases b <;> decide
    · intro hAwN0
      have hAw0' : a.ack_awvalid = 0#1 := by
        rcases bv1_cases a.ack_awvalid with h | h; exact h; simp [h] at hAwN0
      have hArdy0 : wr.sAddr.s_axil_aready_reg = 0#1 := by
        rcases bv1_cases wr.sAddr.s_axil_aready_reg with h | h; exact h; simp [h, hAw0'] at hAwN0
      obtain ⟨hOr, hSr0, hStNeed⟩ := hAw0 hAw0'
      have hSt1 : wr.sAddr.state_reg = 1#1 := by
        rcases hOr with h | h; exact h; rw [hArdy0] at h; exact absurd h (by decide)
      have hSrN0 : sRegWrCount (crossbarWrStepSpec wr wrIn).1.sReg = 0 := by
        have hPop0 : BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then inp.m1.b.valid == 1#1
            else inp.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 0#1 := by
          rcases hStNeed hSt1 with hRc1 | hAv1
          · have hSFR0 : wr.sFifo.fifo_rd_valid_reg = 0#1 := by
              dsimp only [wrActiveTxn, sFifoCount] at hTxn1
              rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h | h; exact h
              simp [hSt1, hRc1, h] at hTxn1; omega
            simp [hSFR0]
          · have hDec0 : wr.sFifo.fifo_rd_decerr_reg = 0#1 ∨ wr.sFifo.fifo_rd_valid_reg = 0#1 := by
              rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with hv | hv
              · exact Or.inr hv
              · rcases bv1_cases wr.sFifo.fifo_rd_decerr_reg with hd | hd
                · exact Or.inl hd
                · have : wrDecCnt wr ≥ 1 := by
                    dsimp only [wrDecCnt, sFifoDec1]; simp [hv, hd]; omega
                  simp [hAv1] at hSumLe; omega
            have hm0z : mFifoCount wr.m0.fifo = 0 := by simp [hAv1] at hSumLe; omega
            have hm1z : mFifoCount wr.m1.fifo = 0 := by simp [hAv1] at hSumLe; omega
            have h0v := hNU0 (bv6_eq_of_sub_toNat_zero hm0z)
            have h1v := hNU1 (bv6_eq_of_sub_toNat_zero hm1z)
            rcases hDec0 with hd | hv
            · rcases bv1_cases wr.sFifo.fifo_rd_select_reg with hs | hs <;>
                simp [hd, hs, h0v, h1v]
            · simp [hv]
        have hR2 := hRegStep.2; dsimp only [wrIn] at hR2
        simp only [hSv0, hSr0, hPop0, show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and,
          ↓reduceIte, Nat.add_zero] at hR2
        exact hR2
      refine ⟨?_, hSrN0, ?_⟩
      · dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]
        simp only [hSt1, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.true_and,
          ↓reduceIte, show ((0#1 : BitVec 1) == 1#1) = false from rfl, Bool.false_eq_true]
        cases (!_ && !_ && !_) <;> simp
      · intro hs1'
        dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn] at hs1' ⊢
        rw [hSt1, hHf0] at hs1' ⊢
        right
        rcases bv1_cases wr.sAddr.m_wc_valid_reg with hwc0 | hwc1
        · rcases bv1_cases wr.sAddr.m_axil_avalid_reg with hav | hav
          · simp [hwc0, hav] at hs1'
          · simp [hwc0, hav] at hs1' ⊢; exact hs1'
        · have hSw0 := hWcLink.2 hwc1
          rcases bv1_cases wr.sAddr.m_axil_avalid_reg with hav | hav
          · simp [hwc1, hSw0, hav] at hs1'
          · simp [hwc1, hSw0, hav] at hs1' ⊢; exact hs1'
    · intro hAwN1
      rcases bv1_cases a.ack_awvalid with h0 | h1
      · have hArdy1 : wr.sAddr.s_axil_aready_reg = 1#1 := by
          rcases bv1_cases wr.sAddr.s_axil_aready_reg with h | h; simp [h, h0] at hAwN1; exact h
        have hSt0 : wr.sAddr.state_reg = 0#1 := by
          rcases bv1_cases wr.sAddr.state_reg with h | h; exact h
          have := hBusy h; rw [hArdy1] at this; exact absurd this (by decide)
        dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]
        simp [hSt0, hArdy1]
      · obtain ⟨hSt0, hArdy0⟩ := hAw1 h1
        have hAw0' := hNoNew hSt0 hArdy0; dsimp only [wrIn] at hAw0'
        dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]
        simp [hSt0, hArdy0, hAw0']
    · intro hWN0
      have hW0' : a.ack_wvalid = 0#1 := by
        rcases bv1_cases a.ack_wvalid with h | h; exact h; simp [h] at hWN0
      have hWRdy0 : (crossbarWrStepSpec wr wrIn).2.s.wready = 0#1 := by
        rcases bv1_cases (crossbarWrStepSpec wr wrIn).2.s.wready with h | h; exact h
        simp [h, hW0'] at hWN0
      obtain ⟨hOr, hSr0, hDropRv0⟩ := hW0 hW0'
      have hDrop0 : wr.sWCtl.w_drop_reg = 0#1 := by
        rcases bv1_cases wr.sWCtl.w_drop_reg with h | h; exact h
        dsimp only [crossbarWrStepSpec] at hWRdy0; simp [h] at hWRdy0
      have hSrN0 : sRegWrCount (crossbarWrStepSpec wr wrIn).1.sReg = 0 := by
        have hPop0 : BitVec.ofBool ((if (wr.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if (wr.sFifo.fifo_rd_select_reg == 1#1) = true then inp.m1.b.valid == 1#1
            else inp.m0.b.valid == 1#1) && (wr.sFifo.fifo_rd_valid_reg == 1#1)) = 0#1 := by
          rcases hOr with hwc1 | hswv1
          · have hRc1 : wr.sAddr.m_rc_valid_reg = 1#1 := hWcLink.1.symm.trans hwc1
            have hSt1 : wr.sAddr.state_reg = 1#1 := by
              rcases bv1_cases wr.sAddr.state_reg with hs0 | hs1
              · have := (hIdle hs0).1; rw [hRc1] at this; exact absurd this (by decide)
              · exact hs1
            have hSFR0 : wr.sFifo.fifo_rd_valid_reg = 0#1 := by
              dsimp only [wrActiveTxn, sFifoCount] at hTxn1
              rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h | h; exact h
              simp [hSt1, hRc1, h] at hTxn1; omega
            simp [hSFR0]
          · have h0v := hNE0 (Or.inr (Or.inr hswv1))
            have h1v := hNE1 (Or.inr (Or.inr hswv1))
            have hDec0 : wr.sFifo.fifo_rd_valid_reg = 0#1 ∨ wr.sFifo.fifo_rd_decerr_reg = 0#1 := by
              rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with hv | hv
              · exact Or.inl hv
              · rcases bv1_cases wr.sFifo.fifo_rd_decerr_reg with hd | hd
                · exact Or.inr hd
                · have hZ := hSwDec0 hswv1 hDrop0
                  dsimp only [sFifoDec1] at hZ; simp [hv, hd] at hZ
            rcases hDec0 with hv | hd
            · simp [hv]
            · rcases bv1_cases wr.sFifo.fifo_rd_select_reg with hs | hs <;> simp [hd, hs, h0v, h1v]
        have hR2 := hRegStep.2; dsimp only [wrIn] at hR2
        simp only [hSv0, hSr0, hPop0, show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and,
          ↓reduceIte, Nat.add_zero] at hR2
        exact hR2
      refine ⟨?_, hSrN0, ?_⟩
      · right
        rcases hOr with hwc1 | hswv1
        · have hSw0 := hWcLink.2 hwc1
          dsimp only [crossbarWrStepSpec, wrIn]; simp [hwc1, hSw0]
        · dsimp only [crossbarWrStepSpec, wrIn] at hWRdy0 ⊢
          rw [hWRdy0]; simp [hswv1]
      · intro hDrN
        rcases hOr with hwc1 | hswv1
        · have hRc1 : wr.sAddr.m_rc_valid_reg = 1#1 := hWcLink.1.symm.trans hwc1
          have hSt1 : wr.sAddr.state_reg = 1#1 := by
            rcases bv1_cases wr.sAddr.state_reg with hs0 | hs1
            · have := (hIdle hs0).1; rw [hRc1] at this; exact absurd this (by decide)
            · exact hs1
          have hSFEq : wr.sFifo.fifo_rd_ptr_reg = wr.sFifo.fifo_wr_ptr_reg := by
            dsimp only [wrActiveTxn, sFifoCount] at hTxn1
            simp only [hSt1, hRc1, and_self, ↓reduceIte] at hTxn1
            exact (bv6_eq_of_sub_toNat_zero (by omega)).symm
          have hSFR0 : wr.sFifo.fifo_rd_valid_reg = 0#1 := by
            dsimp only [wrActiveTxn, sFifoCount] at hTxn1
            rcases bv1_cases wr.sFifo.fifo_rd_valid_reg with h | h; exact h
            simp [hSt1, hRc1, h] at hTxn1; omega
          dsimp only [crossbarWrStepSpec, slaveRespFifoSpec, wrIn]
          simp [hSFEq, hSFR0]
        · dsimp only [crossbarWrStepSpec, wrIn] at hDrN
          simp [hswv1, hDrop0] at hDrN
    · intro hWN1
      have hSwvN0 : (crossbarWrStepSpec wr wrIn).1.sWCtl.w_select_valid_reg = 0#1 := by
        rcases bv1_cases a.ack_wvalid with h0 | h1
        · have hWRdy1 : (crossbarWrStepSpec wr wrIn).2.s.wready = 1#1 := by
            rcases bv1_cases (crossbarWrStepSpec wr wrIn).2.s.wready with h | h
            simp [h, h0] at hWN1; exact h
          have hWv1 : wrIn.s.w.valid = 1#1 := by rw [hWvEq, h0]; rfl
          have hSwv1 : wr.sWCtl.w_select_valid_reg = 1#1 := by
            rcases bv1_cases wr.sWCtl.w_select_valid_reg with h | h
            · obtain ⟨hm0, hm1⟩ := hWSafe h
              have hDr0 : wr.sWCtl.w_drop_reg = 0#1 := by
                rcases bv1_cases wr.sWCtl.w_drop_reg with d | d; exact d
                have := hWInv.1 d; rw [h] at this; exact absurd this (by decide)
              dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, wrIn] at hWRdy1
              rw [hDr0, hm0, hm1] at hWRdy1
              rcases bv1_cases wr.sWCtl.w_select_reg with hs | hs <;> simp [hs] at hWRdy1
            · exact h
          dsimp only [wrIn] at hWv1
          dsimp only [crossbarWrStepSpec, wrIn] at hWRdy1 ⊢
          rw [hWRdy1]; simp [hSwv1, hWv1]
        · obtain ⟨hwc0, hsw0, _, _, _⟩ := hW1 h1
          dsimp only [crossbarWrStepSpec, wrIn]; simp [hwc0, hsw0]
      have hDrN0 : (crossbarWrStepSpec wr wrIn).1.sWCtl.w_drop_reg = 0#1 := by
        rcases bv1_cases (crossbarWrStepSpec wr wrIn).1.sWCtl.w_drop_reg with h | h; exact h
        have := hWInvNext.1 h; rw [hSwvN0] at this; exact absurd this (by decide)
      have hm0N0 : (crossbarWrStepSpec wr wrIn).1.m0.wCtl.w_select_valid_reg = 0#1 := by
        rcases bv1_cases (crossbarWrStepSpec wr wrIn).1.m0.wCtl.w_select_valid_reg with h | h
        · exact h
        have := (hWInvNext.2.2.2.1 h).1; rw [hSwvN0] at this; exact absurd this (by decide)
      have hm1N0 : (crossbarWrStepSpec wr wrIn).1.m1.wCtl.w_select_valid_reg = 0#1 := by
        rcases bv1_cases (crossbarWrStepSpec wr wrIn).1.m1.wCtl.w_select_valid_reg with h | h
        · exact h
        have := (hWInvNext.2.2.2.2.1 h).1; rw [hSwvN0] at this; exact absurd this (by decide)
      exact ⟨hWcNext0, hSwvN0, hDrN0, hm0N0, hm1N0⟩
  · -- s_axil_bvalid_reg = 1 -> drains to DoneReady + wrQuiescent!
    right
    have hTxnN0 : wrActiveTxn (crossbarWrStepSpec wr wrIn).1 = 0 := by
      simp only [hSv1, ↓reduceIte] at hTxnNext; omega
    have hSumN0 : mFifoCount (crossbarWrStepSpec wr wrIn).1.m0.fifo +
        mFifoCount (crossbarWrStepSpec wr wrIn).1.m1.fifo +
        (if (crossbarWrStepSpec wr wrIn).1.sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
        wrDecCnt (crossbarWrStepSpec wr wrIn).1 +
        sRegWrCount (crossbarWrStepSpec wr wrIn).1.sReg = 0 := by
      simp only [hSv1, ↓reduceIte] at hSumNext; omega
    have hAw1' : a.ack_awvalid = 1#1 := by
      rcases bv1_cases a.ack_awvalid with h0 | h1
      · have := (hAw0 h0).2.1; dsimp only [sRegWrCount] at this; simp [hSv1] at this
      · exact h1
    have hW1' : a.ack_wvalid = 1#1 := by
      rcases bv1_cases a.ack_wvalid with h0 | h1
      · have := (hW0 h0).2.1; dsimp only [sRegWrCount] at this; simp [hSv1] at this
      · exact h1
    obtain ⟨hSt0, hArdy0⟩ := hAw1 hAw1'
    obtain ⟨hwc0, hsw0, hswd0, _, _⟩ := hW1 hW1'
    have hSAddrN : (crossbarWrStepSpec wr wrIn).1.sAddr.state_reg = 0#1 ∧
        (crossbarWrStepSpec wr wrIn).1.sAddr.s_axil_aready_reg = 0#1 ∧
        (crossbarWrStepSpec wr wrIn).1.sAddr.m_rc_valid_reg = 0#1 ∧
        (crossbarWrStepSpec wr wrIn).1.sAddr.m_wc_valid_reg = 0#1 ∧
        (crossbarWrStepSpec wr wrIn).1.sAddr.m_axil_avalid_reg = 0#1 := by
      have hAw0' := hNoNew hSt0 hArdy0; dsimp only [wrIn] at hAw0'
      dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec, wrIn]
      have hI := hIdle hSt0; simp [hSt0, hArdy0, hAw0', hI.1, hI.2.1, hI.2.2]
    have hSwN0 : (crossbarWrStepSpec wr wrIn).1.sWCtl.w_select_valid_reg = 0#1 ∧
        (crossbarWrStepSpec wr wrIn).1.sWCtl.w_drop_reg = 0#1 := by
      dsimp only [crossbarWrStepSpec, wrIn]; simp [hwc0, hsw0, hswd0]
    have h0G0 : (crossbarWrStepSpec wr wrIn).1.m0.arb.grant_reg = 0#1 := by
      rcases bv1_cases (crossbarWrStepSpec wr wrIn).1.m0.arb.grant_reg with h | h; exact h
      have := (hGr0Next h).1; rw [hSAddrN.2.2.2.2] at this; exact absurd this (by decide)
    have h1G0 : (crossbarWrStepSpec wr wrIn).1.m1.arb.grant_reg = 0#1 := by
      rcases bv1_cases (crossbarWrStepSpec wr wrIn).1.m1.arb.grant_reg with h | h; exact h
      have := (hGr1Next h).1; rw [hSAddrN.2.2.2.2] at this; exact absurd this (by decide)
    have hm0Wv0 : (crossbarWrStepSpec wr wrIn).1.m0.wCtl.w_select_valid_reg = 0#1 := by
      rcases bv1_cases (crossbarWrStepSpec wr wrIn).1.m0.wCtl.w_select_valid_reg with h | h; exact h
      have := (hWInvNext.2.2.2.1 h).1; rw [hSwN0.1] at this; exact absurd this (by decide)
    have hm1Wv0 : (crossbarWrStepSpec wr wrIn).1.m1.wCtl.w_select_valid_reg = 0#1 := by
      rcases bv1_cases (crossbarWrStepSpec wr wrIn).1.m1.wCtl.w_select_valid_reg with h | h; exact h
      have := (hWInvNext.2.2.2.2.1 h).1; rw [hSwN0.1] at this; exact absurd this (by decide)
    have hm0Z : mFifoCount (crossbarWrStepSpec wr wrIn).1.m0.fifo = 0 := by omega
    have hm1Z : mFifoCount (crossbarWrStepSpec wr wrIn).1.m1.fifo = 0 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [adapterStepSpec, crossbarWrStepSpec, bSimpleSliceSpec]
      simp [hSv1, hWrB]
    · dsimp only [adapterStepSpec]; rw [hMr]; simp
    · dsimp only [adapterStepSpec]; rw [hMv, hXd, hAw1']; simp
    · dsimp only [adapterStepSpec]; rw [hMv, hXd, hW1']; simp
    · exact ⟨hTxnN0, hSAddrN.1, hSAddrN.2.1, hSAddrN.2.2.1, hSAddrN.2.2.2.1, hSAddrN.2.2.2.2,
        hSwN0.1, hSwN0.2, hm0Z, hm1Z,
        h0G0, hWInvNext.2.1.1.trans h0G0, hWInvNext.2.1.2.1,
        h1G0, hWInvNext.2.1.2.2.1.trans h1G0, hWInvNext.2.1.2.2.2,
        hWInvNext.2.2.1.1, hm0Wv0, h0NewNext h0G0 hm0Wv0,
        hWInvNext.2.2.1.2, hm1Wv0, h1NewNext h1G0 hm1Wv0,
        hRegStep.1, hHfNext⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge
