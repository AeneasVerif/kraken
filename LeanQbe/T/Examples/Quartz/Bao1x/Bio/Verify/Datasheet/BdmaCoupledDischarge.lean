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
# Baochip-1x BIO Layer L4: Closed-Loop `DmaArbGlue ↔ AdapterCrossbarBridge` Discharge (`P1-8`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCoupledDischarge`)

Closes Hourly Audit R101 **`P1-8`** (and the multi-cycle witness aspect of **`P2-11`**) by
bridging S6a's closed-loop `/prv_axil ↔ /axil_demux` theorems
(`AdapterCrossbarBridge.qPicoAxilAdapter_satisfies_noEco13Backpressure` and
`qAdapterCrossbar_discharges_single_outstanding_immunity`) directly into `BdmaIsolation.stepBdmaSys`
and `qDmaArbGlue` (`<= std3`):

1. **`bdma_coupled_discharges_fabric_contract`**:
   Under `BdmaHostCoreFabricContract s0 tr a_restart` — explicitly capturing:
   - `reset_n = 1#1` and `tick_aclk = 1#1` from reset (`adapterIdleState`, `crossbarResetState`),
   - **Host/firmware no-mid-DMA-restart precondition (Audit R100 `P1-12` / R101 `P1-8`):**
     `a_restart[dma_owner] = 0` whenever `dma_active = 1` (preventing core reset from dropping
     `mem_valid[dma_owner]` mid-DMA),
   - Owning-core PicoRV32 native bus hold-until-ready while `dma_ready = 0`, and
   - Master CDC (`peri_cdc` / `mem_cdc`) AXI4-Lite §A3.3.1 response discipline —
   proves that `DmaArbGlue` + `stepBdmaSys` automatically satisfy S6a's `CoupledFabricContract`.
2. **`bdma_coupled_discharges_isolation_decerr_and_conservation`**:
   Discharges ALL FOUR external preconditions (`hNoEco`, `hStable`, `hSingleRd`, `hSingleWr`) of
   `bdma_crossbar_window_and_decerr_trace` and `bdma_crossbar_and_cdc_conservation_trace` on
   `bdmaSysStateAt`/`bdmaSysOutAt`, yielding end-to-end window isolation, unmapped `DECERR`,
   R95 P0-10/P0-11 immunity, and slave/master/W/CDC conservation directly from
   `BdmaHostCoreFabricContract`!
3. **`bdma_coupled_bridge_nonvacuous`**:
   Concrete non-vacuity witness discharging `BdmaHostCoreFabricContract` (with `a_restart = 0#4`)
   on both `bdmaDecerrRdTr` and `bdmaDecerrWrTr` over `stepBdmaSys`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCoupledDischarge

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. Coupling Projections & Explicit Host/Core Silicon Contract (`<= std3`) -/

/-- Native `PicoMemReq` driven into `qPicoAxilAdapter` by `qDmaArbGlue` at cycle `k`. -/
@[expose] def bdmaAdapterMemReqAt (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (k : Nat) :
    PicoMemReq :=
  let o := (bdmaSysOutAt s0 tr k).arbOut
  { mem_valid := o.adapter_mem_valid
  , mem_instr := o.adapter_mem_instr
  , mem_addr  := o.adapter_mem_addr
  , mem_wdata := o.adapter_mem_wdata
  , mem_wstrb := o.adapter_mem_wstrb }

/-- Induced `AdapterCrossbarIn` stream driven into `qPicoAxilAdapter ↔ qCrossbar` by `stepBdmaSys`
at cycle `k`. -/
@[expose] def bdmaCoupledInAt (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (k : Nat) :
    AdapterCrossbarIn :=
  let st := bdmaSysStateAt s0 tr k
  { resetn := (tr k).reset_n
  , mem    := bdmaAdapterMemReqAt s0 tr k
  , m0     := (cdcOut st.periCdc).s
  , m1     := (cdcOut st.memCdc).s }

/-- Core `j`'s native PicoRV32 memory bus signals extracted from `BdmaSysIn`. -/
@[expose] def coreMemReqOf (inp : BdmaSysIn) (j : BitVec 2) : PicoMemReq :=
  { mem_valid := BitVec.ofBool (inp.mem_valid.getLsbD j.toNat)
  , mem_instr := BitVec.ofBool (inp.mem_instr.getLsbD j.toNat)
  , mem_addr  := inp.mem_addr.getD 0#32 j.toNat
  , mem_wdata := inp.mem_wdata.getD 0#32 j.toNat
  , mem_wstrb := inp.mem_wstrb.getD 0#4 j.toNat }

/-- **Full-Chip Host/Core/CDC BDMA Fabric Contract on `stepBdmaSys` (`P1-8`):**
Explicitly specifies the hardware/firmware boundary conditions under which `DmaArbGlue` +
`PicoAxilAdapter` + `Crossbar` form a closed-loop single-outstanding fabric immune to ECO 13
and Silicon Errata R95 `P0-10`/`P0-11`:
1. Fabric starts at reset (`s0.adapter = adapterIdleState`, `s0.xbar = crossbarResetState`).
2. Active `aclk` run after global reset release (`tick_aclk = 1#1 ∧ reset_n = 1#1`).
3. **Host/firmware no-mid-DMA-restart precondition (Audit R100 `P1-12` / R101 `P1-8`):**
   whenever `dma_active = 1#1`, the host keeps `a_restart[dma_owner] = 0` so the owning core's
   `core_resetn[dma_owner]` does not drop mid-DMA and deassert `mem_valid[dma_owner]`.
4. **Owning-core PicoRV32 hold-until-ready contract:** while core `j` owns an active DMA
   (`ownsDma arb j = true`), `a_restart[j] = 0`, `mem_valid[j] = 1#1`, and `dma_ready = 0#1`
   (`adapter.mem_ready_reg = 0#1`), core `j` holds its native bus `coreMemReqOf (tr k) j`
   unchanged into cycle `k + 1`.
5. **Master CDC (`peri_cdc`/`mem_cdc`) AXI4-Lite §A3.3.1 response discipline:** no unsolicited
   `r.valid` when `m{0,1}.fifo` is empty, and no `b.valid` while `m{0,1}.fifo` is empty or the
   write data beat has not yet entered the crossbar master slice. -/
@[expose] def BdmaHostCoreFabricContract (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (a_restart : Nat → BitVec 4) : Prop :=
  let st (k : Nat) := bdmaSysStateAt s0 tr k
  (s0.adapter = adapterIdleState ∧ s0.xbar = crossbarResetState) ∧
  (∀ k, (tr k).tick_aclk = 1#1 ∧ (tr k).reset_n = 1#1) ∧
  (∀ k, (st k).arb.dma_active = 1#1 → (a_restart k).getLsbD (st k).arb.dma_owner.toNat = false) ∧
  (∀ k (j : BitVec 2),
    ownsDma (st k).arb j = true →
    (a_restart k).getLsbD j.toNat = false →
    (coreMemReqOf (tr k) j).mem_valid = 1#1 →
    (st k).adapter.mem_ready_reg = 0#1 →
    coreMemReqOf (tr (k + 1)) j = coreMemReqOf (tr k) j) ∧
  (∀ k, (st k).xbar.rd.m0.fifo.fifo_wr_ptr_reg = (st k).xbar.rd.m0.fifo.fifo_rd_ptr_reg →
    (cdcOut (st k).periCdc).s.r.valid = 0#1) ∧
  (∀ k, (st k).xbar.rd.m1.fifo.fifo_wr_ptr_reg = (st k).xbar.rd.m1.fifo.fifo_rd_ptr_reg →
    (cdcOut (st k).memCdc).s.r.valid = 0#1) ∧
  (∀ k, ((st k).xbar.wr.m0.fifo.fifo_wr_ptr_reg = (st k).xbar.wr.m0.fifo.fifo_rd_ptr_reg ∨
         (st k).xbar.wr.sAddr.m_wc_valid_reg = 1#1 ∨
         (st k).xbar.wr.sWCtl.w_select_valid_reg = 1#1) →
    (cdcOut (st k).periCdc).s.b.valid = 0#1) ∧
  (∀ k, ((st k).xbar.wr.m1.fifo.fifo_wr_ptr_reg = (st k).xbar.wr.m1.fifo.fifo_rd_ptr_reg ∨
         (st k).xbar.wr.sAddr.m_wc_valid_reg = 1#1 ∨
         (st k).xbar.wr.sWCtl.w_select_valid_reg = 1#1) →
    (cdcOut (st k).memCdc).s.b.valid = 0#1)

/-! ## 2. Exact Lockstep Equivalence: `stepBdmaSys` ↔ `stepAdapterCrossbar` (`<= std3`) -/

private theorem bdmaSysStateAt_coupled_eq (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (hAd0 : s0.adapter = adapterIdleState) (hXb0 : s0.xbar = crossbarResetState)
    (hTickA : ∀ k, (tr k).tick_aclk = 1#1) (k : Nat) :
    (bdmaSysStateAt s0 tr k).adapter =
      (adapterCrossbarStateAt adapterCrossbarResetState (bdmaCoupledInAt s0 tr) k).adapter ∧
    (bdmaSysStateAt s0 tr k).xbar =
      (adapterCrossbarStateAt adapterCrossbarResetState (bdmaCoupledInAt s0 tr) k).xbar := by
  induction k with
  | zero => exact ⟨hAd0, hXb0⟩
  | succ m ih =>
    rcases ih with ⟨ihA, ihX⟩
    have hAxiEq :
        (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn (bdmaSysStateAt s0 tr m).adapter.toQ
          ({ resetn := (tr m).reset_n, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
             mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
             mem_axi_rdata := 0#32, mem := bdmaAdapterMemReqAt s0 tr m } :
             PicoAxilAdapterIn).toQ).2).axi =
        adapterAxiReqOf (bdmaSysStateAt s0 tr m).adapter (bdmaAdapterMemReqAt s0 tr m) :=
      adapterOut_axi_indep_of_rsp _ _ _ rfl
    dsimp only [bdmaSysStateAt, adapterCrossbarStateAt, stepBdmaSys, stepAdapterCrossbar,
      coupledXbarIn, coupledAdapterIn, bdmaCoupledInAt, bdmaAdapterMemReqAt, bdmaSysOutAt]
    simp only [hTickA m, ↓reduceIte]
    rw [← ihA, ← ihX]
    dsimp only [bdmaAdapterMemReqAt, bdmaSysOutAt, stepBdmaSys] at hAxiEq
    rw [hAxiEq]
    exact ⟨rfl, rfl⟩

private theorem xbarInAt_eq_coupledXbarTr (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (hAd0 : s0.adapter = adapterIdleState) (hXb0 : s0.xbar = crossbarResetState)
    (hTickA : ∀ k, (tr k).tick_aclk = 1#1) (k : Nat) :
    xbarInAt s0 tr k = coupledXbarTr (bdmaCoupledInAt s0 tr) k := by
  have hAd := (bdmaSysStateAt_coupled_eq s0 tr hAd0 hXb0 hTickA k).1
  have hAxiEq :
      (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn (bdmaSysStateAt s0 tr k).adapter.toQ
        ({ resetn := (tr k).reset_n, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
           mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
           mem_axi_rdata := 0#32, mem := bdmaAdapterMemReqAt s0 tr k } :
           PicoAxilAdapterIn).toQ).2).axi =
      adapterAxiReqOf (bdmaSysStateAt s0 tr k).adapter (bdmaAdapterMemReqAt s0 tr k) :=
    adapterOut_axi_indep_of_rsp _ _ _ rfl
  dsimp only [xbarInAt, coupledXbarTr, coupledXbarIn, bdmaCoupledInAt, bdmaAdapterMemReqAt,
    bdmaSysOutAt, stepBdmaSys] at hAxiEq ⊢
  rw [← hAd, hAxiEq]

private theorem bdmaSysOutAt_coupled_eq (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (hAd0 : s0.adapter = adapterIdleState) (hXb0 : s0.xbar = crossbarResetState)
    (hTickA : ∀ k, (tr k).tick_aclk = 1#1) (k : Nat) :
    (bdmaSysOutAt s0 tr k).xbarOut =
      (adapterCrossbarOutAt adapterCrossbarResetState (bdmaCoupledInAt s0 tr) k).xbarOut := by
  have hX := bdmaSysOutAt_xbar s0 tr hXb0 hTickA k
  have hC := adapterCrossbar_xbarOut_eq (bdmaCoupledInAt s0 tr) k
  rw [hX, hC]
  have hTr : (fun i => (xbarInAt s0 tr i).toQ) =
      (fun i => (coupledXbarTr (bdmaCoupledInAt s0 tr) i).toQ) :=
    funext fun i => congrArg CrossbarIn.toQ (xbarInAt_eq_coupledXbarTr s0 tr hAd0 hXb0 hTickA i)
  rw [hTr]

/-! ## 3. `DmaArbGlue` Hold/Release & Simultaneous 5-Phase Discharge (`<= std3`) -/

private theorem qvec4_decomp_c {α : Type} (v : QVec α 4) :
    ∃ a0 a1 a2 a3, v = .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))) := by
  cases v with
  | cons a0 r1 => cases r1 with | cons a1 r2 => cases r2 with
    | cons a2 r3 => cases r3 with | cons a3 r4 => cases r4; exact ⟨a0, a1, a2, a3, rfl⟩

private theorem bdmaAdapterMemReqAt_idle (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (k : Nat)
    (hAct0 : (bdmaSysStateAt s0 tr k).arb.dma_active = 0#1) :
    (bdmaAdapterMemReqAt s0 tr k).mem_valid = 0#1 := by
  dsimp only [bdmaAdapterMemReqAt, bdmaSysOutAt, stepBdmaSys]
  exact (dmaArb_adapter_mux (bdmaSysStateAt s0 tr k).arb _).1 hAct0

private theorem bdmaAdapterMemReqAt_eq_owner (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (k : Nat)
    (j : BitVec 2) (hOwn : ownsDma (bdmaSysStateAt s0 tr k).arb j = true) :
    bdmaAdapterMemReqAt s0 tr k = coreMemReqOf (tr k) j := by
  obtain ⟨a0, a1, a2, a3, ha⟩ := qvec4_decomp_c (tr k).mem_addr
  obtain ⟨w0, w1, w2, w3, hw⟩ := qvec4_decomp_c (tr k).mem_wdata
  obtain ⟨s0', s1, s2, s3, hs⟩ := qvec4_decomp_c (tr k).mem_wstrb
  dsimp only [bdmaAdapterMemReqAt, bdmaSysOutAt, stepBdmaSys, coreMemReqOf]
  have hMux := (dmaArb_adapter_mux (bdmaSysStateAt s0 tr k).arb
    { reset_n := (tr k).reset_n, mem_valid := (tr k).mem_valid, mem_ready := (tr k).mem_ready,
      ext_addr := (tr k).ext_addr, mem_instr := (tr k).mem_instr, mem_addr := (tr k).mem_addr,
      mem_wdata := (tr k).mem_wdata, mem_wstrb := (tr k).mem_wstrb,
      dma_ready := (bdmaSysStateAt s0 tr k).adapter.mem_ready_reg }).2
    a0 a1 a2 a3 w0 w1 w2 w3 s0' s1 s2 s3 ha hw hs
  have hjCases : j = 0#2 ∨ j = 1#2 ∨ j = 2#2 ∨ j = 3#2 :=
    (by decide : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2) j
  rcases hjCases with rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hMux.1 hOwn
    rw [h1, h2, h3, h4, h5, ha, hw, hs]; rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hMux.2.1 hOwn
    rw [h1, h2, h3, h4, h5, ha, hw, hs]; rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hMux.2.2.1 hOwn
    rw [h1, h2, h3, h4, h5, ha, hw, hs]; rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hMux.2.2.2 hOwn
    rw [h1, h2, h3, h4, h5, ha, hw, hs]; rfl

private theorem arb_active_of_memValid1 (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (k : Nat)
    (hMv : (bdmaAdapterMemReqAt s0 tr k).mem_valid = 1#1) :
    (bdmaSysStateAt s0 tr k).arb.dma_active = 1#1 := by
  rcases bv1_cases (bdmaSysStateAt s0 tr k).arb.dma_active with h0 | h1
  · have h := bdmaAdapterMemReqAt_idle s0 tr k h0; rw [h] at hMv; exact absurd hMv (by decide)
  · exact h1

private theorem arb_hold_and_mem_stable (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (a_restart : Nat → BitVec 4) (hC : BdmaHostCoreFabricContract s0 tr a_restart) (k : Nat)
    (hMv : (bdmaAdapterMemReqAt s0 tr k).mem_valid = 1#1)
    (hMr0 : (bdmaSysStateAt s0 tr k).adapter.mem_ready_reg = 0#1) :
    (bdmaSysStateAt s0 tr (k + 1)).arb.dma_active = 1#1 ∧
    bdmaAdapterMemReqAt s0 tr (k + 1) = bdmaAdapterMemReqAt s0 tr k := by
  have hAct1 := arb_active_of_memValid1 s0 tr k hMv
  let j := (bdmaSysStateAt s0 tr k).arb.dma_owner
  have hOwn : ownsDma (bdmaSysStateAt s0 tr k).arb j = true := by
    simp [ownsDma, j, hAct1]
  have hStep := (dmaArb_hold_until_ready (bdmaSysStateAt s0 tr k).arb
    { reset_n := (tr k).reset_n, mem_valid := (tr k).mem_valid, mem_ready := (tr k).mem_ready,
      ext_addr := (tr k).ext_addr, mem_instr := (tr k).mem_instr, mem_addr := (tr k).mem_addr,
      mem_wdata := (tr k).mem_wdata, mem_wstrb := (tr k).mem_wstrb,
      dma_ready := (bdmaSysStateAt s0 tr k).adapter.mem_ready_reg }
    (hC.2.1 k).2 hAct1).1 hMr0
  have hNextArb : (bdmaSysStateAt s0 tr (k + 1)).arb.dma_active = 1#1 ∧
      (bdmaSysStateAt s0 tr (k + 1)).arb.dma_owner = j := by
    dsimp only [bdmaSysStateAt, stepBdmaSys]; simp only [(hC.2.1 k).1, ↓reduceIte]
    exact hStep
  have hOwn1 : ownsDma (bdmaSysStateAt s0 tr (k + 1)).arb j = true := by
    simp [ownsDma, hNextArb.1, hNextArb.2]
  have hNoRstJ : (a_restart k).getLsbD j.toNat = false := hC.2.2.1 k hAct1
  have hEqK := bdmaAdapterMemReqAt_eq_owner s0 tr k j hOwn
  have hEqK1 := bdmaAdapterMemReqAt_eq_owner s0 tr (k + 1) j hOwn1
  have hCoreMv : (coreMemReqOf (tr k) j).mem_valid = 1#1 := by rw [← hEqK]; exact hMv
  have hCoreHold := hC.2.2.2.1 k j hOwn hNoRstJ hCoreMv hMr0
  exact ⟨hNextArb.1, by rw [hEqK1, hCoreHold, ← hEqK]⟩

private theorem arb_release_memValid0 (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (a_restart : Nat → BitVec 4) (hC : BdmaHostCoreFabricContract s0 tr a_restart) (k : Nat)
    (hAct1 : (bdmaSysStateAt s0 tr k).arb.dma_active = 1#1)
    (hMr1 : (bdmaSysStateAt s0 tr k).adapter.mem_ready_reg = 1#1) :
    (bdmaAdapterMemReqAt s0 tr (k + 1)).mem_valid = 0#1 := by
  have hRel := (dmaArb_hold_until_ready (bdmaSysStateAt s0 tr k).arb
    { reset_n := (tr k).reset_n, mem_valid := (tr k).mem_valid, mem_ready := (tr k).mem_ready,
      ext_addr := (tr k).ext_addr, mem_instr := (tr k).mem_instr, mem_addr := (tr k).mem_addr,
      mem_wdata := (tr k).mem_wdata, mem_wstrb := (tr k).mem_wstrb,
      dma_ready := (bdmaSysStateAt s0 tr k).adapter.mem_ready_reg }
    (hC.2.1 k).2 hAct1).2 hMr1
  have hActN0 : (bdmaSysStateAt s0 tr (k + 1)).arb.dma_active = 0#1 := by
    dsimp only [bdmaSysStateAt, stepBdmaSys]; simp only [(hC.2.1 k).1, ↓reduceIte]
    exact hRel.1
  exact bdmaAdapterMemReqAt_idle s0 tr (k + 1) hActN0

/-- Single-step advancement of `CoupledInv` from local cycle-`k` hold/release facts (reuses all
public per-phase lemmas from `AdapterCrossbarBridgeStep`). -/
private theorem coupledInv_step_local (st : AdapterCrossbarState) (inp nextInp : AdapterCrossbarIn)
    (hInv : CoupledInv st inp.mem) (hRst : inp.resetn = 1#1)
    (hHold : inp.mem.mem_valid = 1#1 → st.adapter.mem_ready_reg = 0#1 → nextInp.mem = inp.mem)
    (hRel : st.adapter.mem_ready_reg = 1#1 → nextInp.mem.mem_valid = 0#1)
    (hNR0 : st.xbar.rd.m0.fifo.fifo_wr_ptr_reg = st.xbar.rd.m0.fifo.fifo_rd_ptr_reg →
      inp.m0.r.valid = 0#1)
    (hNR1 : st.xbar.rd.m1.fifo.fifo_wr_ptr_reg = st.xbar.rd.m1.fifo.fifo_rd_ptr_reg →
      inp.m1.r.valid = 0#1)
    (hNE0 : (st.xbar.wr.m0.fifo.fifo_wr_ptr_reg = st.xbar.wr.m0.fifo.fifo_rd_ptr_reg ∨
             st.xbar.wr.sAddr.m_wc_valid_reg = 1#1 ∨
             st.xbar.wr.sWCtl.w_select_valid_reg = 1#1) → inp.m0.b.valid = 0#1)
    (hNE1 : (st.xbar.wr.m1.fifo.fifo_wr_ptr_reg = st.xbar.wr.m1.fifo.fifo_rd_ptr_reg ∨
             st.xbar.wr.sAddr.m_wc_valid_reg = 1#1 ∨
             st.xbar.wr.sWCtl.w_select_valid_reg = 1#1) → inp.m1.b.valid = 0#1) :
    let nxt := (stepAdapterCrossbar st inp).1
    CoupledInv nxt nextInp.mem ∧
    (nxt.adapter.mem_ready_reg = 1#1 →
      inp.mem.mem_valid = 1#1 ∧ st.adapter.mem_ready_reg = 0#1) := by
  let xOut := (crossbarStepSpec st.xbar (coupledXbarIn st inp)).2
  let adIn : PicoAxilAdapterIn :=
    { resetn := inp.resetn, mem_axi_awready := xOut.s.awready, mem_axi_wready := xOut.s.wready,
      mem_axi_bvalid := xOut.s.b.valid, mem_axi_arready := xOut.s.arready,
      mem_axi_rvalid := xOut.s.r.valid, mem_axi_rdata := xOut.s.r.data, mem := inp.mem }
  have hStep : (stepAdapterCrossbar st inp).1 =
      { adapter := (adapterStepSpec st.adapter adIn).1
      , xbar := (crossbarStepSpec st.xbar (coupledXbarIn st inp)).1 } :=
    congrArg Prod.fst (stepAdapterCrossbar_eq st inp)
  dsimp only
  rw [hStep]
  have hRstX : (coupledXbarIn st inp).rst = 0#1 := by simp [coupledXbarIn, hRst]
  rcases hInv with ⟨hAd, hRdQ, hWrQ⟩ | ⟨hRdA, hWrQ⟩ | ⟨hWrA, hRdQ⟩ |
    ⟨hMr1, hXd0, hAckD, hRdQ, hWrQ⟩ | ⟨hMv0, hMr0, hRdQ, hWrQ⟩
  · -- Phase 1: Idle
    rcases bv1_cases inp.mem.mem_valid with hMv0 | hMv1
    · have hReq := adapterAxiReqOf_eq st.adapter inp.mem
      have hRdS := rdQuiescent_idle_step st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))
        hRdQ hRstX (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv0])
      have hWrS := wrQuiescent_idle_step st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))
        hWrQ hRstX (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv0])
      have hAdN : (adapterStepSpec st.adapter adIn).1 = adapterIdleState := by
        dsimp only [adIn, xOut, crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
        rw [hAd, hRst, hMv0, hRdS.2.2, hWrS.2.2.2]; simp [adapterIdleState]
      rw [hAdN]; dsimp only [crossbarStepSpec]
      exact ⟨Or.inl ⟨rfl, hRdS.1, hWrS.1⟩, fun h => absurd h (by decide)⟩
    · have hMemNxt : nextInp.mem = inp.mem := hHold hMv1 (by rw [hAd]; rfl)
      by_cases hIsR : inp.mem.mem_wstrb = 0#4
      · have hReq := adapterAxiReqOf_eq st.adapter inp.mem
        have hRdL := rdQuiescent_launch_step st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))
          inp.mem hRdQ hRstX hMv1 hIsR
          (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq, hAd]
              simp [adapterIdleState, hMv1, hIsR])
          (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq, hAd]; simp [hMv1, hIsR])
        have hWrS := wrQuiescent_idle_step st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))
          hWrQ hRstX (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv1, hIsR])
        have hAdN : (adapterStepSpec st.adapter adIn).1 = adapterIdleState := by
          dsimp only [adIn, xOut, crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
          rw [hAd, hRst, hMv1, hIsR, hRdL.2.1, hRdL.2.2, hWrS.2.1, hWrS.2.2.1, hWrS.2.2.2]
          simp [adapterIdleState]
        rw [hAdN, hMemNxt]; dsimp only [crossbarStepSpec]
        exact ⟨Or.inr (Or.inl ⟨hRdL.1, hWrS.1⟩), fun h => absurd h (by decide)⟩
      · have hWrB : (inp.mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hIsR]
        have hReq := adapterAxiReqOf_eq st.adapter inp.mem
        have hWrL := wrQuiescent_launch_step st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))
          inp.mem hWrQ hRstX hMv1 hIsR
          (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq, hAd]
              simp [adapterIdleState, hMv1, hWrB])
        have hRdS := rdQuiescent_idle_step st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))
          hRdQ hRstX (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv1, hWrB])
        have hAdN : (adapterStepSpec st.adapter adIn).1 = adapterIdleState := by
          dsimp only [adIn, xOut, crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
          rw [hAd, hRst, hMv1, hWrB, hRdS.2.1, hRdS.2.2, hWrL.2.1, hWrL.2.2.1, hWrL.2.2.2]
          simp [adapterIdleState]
        rw [hAdN, hMemNxt]; dsimp only [crossbarStepSpec]
        exact ⟨Or.inr (Or.inr (Or.inl ⟨hWrL.1, hRdS.1⟩)), fun h => absurd h (by decide)⟩
  · -- Phase 2: RdInFlight
    have hMv1 := hRdA.1; have hRd0 := hRdA.2.1; have hMr0 := hRdA.2.2.2.2.2.1
    have hMemNxt : nextInp.mem = inp.mem := hHold hMv1 hMr0
    have hReq := adapterAxiReqOf_eq st.adapter inp.mem
    have hWrS := wrQuiescent_idle_step st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))
      hWrQ hRstX (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv1, hRd0])
    have hRdSt := rdActiveInv_step st.adapter st.xbar.rd inp nextInp.mem
      hRdA hRst hMemNxt hNR0 hNR1
    have hRdInEq : crossbarInToRd (coupledXbarIn st inp) =
        { rst := 0#1
        , s := { ar := (adapterAxiReqOf st.adapter inp.mem).ar
               , rready := (adapterAxiReqOf st.adapter inp.mem).rready }
        , m0 := { arready := inp.m0.arready, r := inp.m0.r }
        , m1 := { arready := inp.m1.arready, r := inp.m1.r } } := by
      simp [crossbarInToRd, coupledXbarIn, hRst]
    have hAdEq : (adapterStepSpec st.adapter adIn).1 =
        (adapterStepSpec st.adapter
          { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1, mem_axi_bvalid := 0#1
          , mem_axi_arready := (crossbarRdStepSpec st.xbar.rd
              (crossbarInToRd (coupledXbarIn st inp))).2.s.arready
          , mem_axi_rvalid := (crossbarRdStepSpec st.xbar.rd
              (crossbarInToRd (coupledXbarIn st inp))).2.s.r.valid
          , mem_axi_rdata := (crossbarRdStepSpec st.xbar.rd
              (crossbarInToRd (coupledXbarIn st inp))).2.s.r.data
          , mem := inp.mem }).1 := by
      dsimp only [adIn, xOut, crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
      rw [hRst, hWrS.2.1, hWrS.2.2.1, hWrS.2.2.2, hRd0]
    rw [hAdEq]; dsimp only [crossbarStepSpec]; rw [hRdInEq]
    refine ⟨?_, fun _ => ⟨hMv1, hMr0⟩⟩
    rcases hRdSt with hStay | ⟨hmr1, hxd0, haar1, hrdq⟩
    · exact Or.inr (Or.inl ⟨hStay, hWrS.1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmr1, hxd0, fun _ =>
        ⟨fun _ => haar1,
         fun hne => absurd ((congrArg PicoMemReq.mem_wstrb hMemNxt).trans hRd0) hne⟩,
        hrdq, hWrS.1⟩)))
  · -- Phase 3: WrInFlight
    have hMv1 := hWrA.1; have hWrNe := hWrA.2.1; have hMr0 := hWrA.2.2.2.2.1
    have hWrB : (inp.mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hWrNe]
    have hMemNxt : nextInp.mem = inp.mem := hHold hMv1 hMr0
    have hReq := adapterAxiReqOf_eq st.adapter inp.mem
    have hRdS := rdQuiescent_idle_step st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))
      hRdQ hRstX (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv1, hWrB])
    have hWrSt := wrActiveInv_step st.adapter st.xbar.wr inp nextInp.mem
      hWrA hRst hMemNxt hNE0 hNE1
    have hWrInEq : crossbarInToWr (coupledXbarIn st inp) =
        { rst := 0#1
        , s := { aw := (adapterAxiReqOf st.adapter inp.mem).aw
               , w := (adapterAxiReqOf st.adapter inp.mem).w
               , bready := (adapterAxiReqOf st.adapter inp.mem).bready }
        , m0 := { awready := inp.m0.awready, wready := inp.m0.wready, b := inp.m0.b }
        , m1 := { awready := inp.m1.awready, wready := inp.m1.wready, b := inp.m1.b } } := by
      simp [crossbarInToWr, coupledXbarIn, hRst]
    have hAdEq : (adapterStepSpec st.adapter adIn).1 =
        (adapterStepSpec st.adapter
          { resetn := 1#1
          , mem_axi_awready := (crossbarWrStepSpec st.xbar.wr
              (crossbarInToWr (coupledXbarIn st inp))).2.s.awready
          , mem_axi_wready := (crossbarWrStepSpec st.xbar.wr
              (crossbarInToWr (coupledXbarIn st inp))).2.s.wready
          , mem_axi_bvalid := (crossbarWrStepSpec st.xbar.wr
              (crossbarInToWr (coupledXbarIn st inp))).2.s.b.valid
          , mem_axi_arready := 0#1, mem_axi_rvalid := 0#1, mem_axi_rdata := 0#32
          , mem := inp.mem }).1 := by
      dsimp only [adIn, xOut, crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
      rw [hRst, hRdS.2.1, hRdS.2.2, hWrB]
    rw [hAdEq]; dsimp only [crossbarStepSpec]; rw [hWrInEq]
    refine ⟨?_, fun _ => ⟨hMv1, hMr0⟩⟩
    rcases hWrSt with hStay | ⟨hmr1, hxd0, haaw1, haw1, hwrq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hStay, hRdS.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmr1, hxd0, fun _ =>
        ⟨fun heq => absurd ((congrArg PicoMemReq.mem_wstrb hMemNxt).symm.trans heq) hWrNe,
         fun _ => ⟨haaw1, haw1⟩⟩, hRdS.1, hwrq⟩)))
  · -- Phase 4: DoneReady -> DoneRelease
    have hMvN0 : nextInp.mem.mem_valid = 0#1 := hRel hMr1
    have hReq := adapterAxiReqOf_eq st.adapter inp.mem
    have hAr0 : (crossbarInToRd (coupledXbarIn st inp)).s.ar.valid = 0#1 := by
      dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]
      rcases bv1_cases inp.mem.mem_valid with h0 | h1
      · simp [h0]
      · by_cases hw : inp.mem.mem_wstrb = 0#4
        · have ha1 : st.adapter.ack_arvalid = 1#1 := (hAckD h1).1 hw; simp [h1, hw, ha1]
        · have hwb : (inp.mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hw]
          simp [h1, hwb]
    have hAw0 : (crossbarInToWr (coupledXbarIn st inp)).s.aw.valid = 0#1 := by
      dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]
      rcases bv1_cases inp.mem.mem_valid with h0 | h1
      · simp [h0]
      · by_cases hw : inp.mem.mem_wstrb = 0#4
        · simp [h1, hw]
        · have hwb : (inp.mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hw]
          have ha1 : st.adapter.ack_awvalid = 1#1 := ((hAckD h1).2 hw).1; simp [h1, hwb, ha1]
    have hRdS := rdQuiescent_idle_step st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))
      hRdQ hRstX hAr0
    have hWrS := wrQuiescent_idle_step st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))
      hWrQ hRstX hAw0
    have hMrN0 : (adapterStepSpec st.adapter adIn).1.mem_ready_reg = 0#1 := by
      dsimp only [adIn, xOut, crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
      rw [hRst, hRdS.2.2, hWrS.2.2.2]; simp
    dsimp only [crossbarStepSpec]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hMvN0, hMrN0, hRdS.1, hWrS.1⟩))),
           fun h => by rw [hMrN0] at h; exact absurd h (by decide)⟩
  · -- Phase 5: DoneRelease -> Idle
    have hReq := adapterAxiReqOf_eq st.adapter inp.mem
    have hRdS := rdQuiescent_idle_step st.xbar.rd (crossbarInToRd (coupledXbarIn st inp))
      hRdQ hRstX (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv0])
    have hWrS := wrQuiescent_idle_step st.xbar.wr (crossbarInToWr (coupledXbarIn st inp))
      hWrQ hRstX (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv0])
    have hAdN : (adapterStepSpec st.adapter adIn).1 = adapterIdleState := by
      dsimp only [adIn, xOut, crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
      rw [hRst, hMv0, hRdS.2.2, hWrS.2.2.2]; simp [adapterIdleState]
    rw [hAdN]; dsimp only [crossbarStepSpec]
    exact ⟨Or.inl ⟨rfl, hRdS.1, hWrS.1⟩, fun h => absurd h (by decide)⟩

/-- **R101 `P1-8` Headline 1 — `stepBdmaSys` + `DmaArbGlue` Discharges `CoupledFabricContract`
(`<= std3`):**
Proves simultaneously that `CoupledInv` holds and `adapter.mem_ready_reg = 1#1 → arb.dma_active =
1#1` at every cycle `k : Nat`, so `qDmaArbGlue` provably enforces both hold-until-ready (under
`a_restart[dma_owner] = 0` + owning-core bus stability) and 1-cycle release (`dma_active := 0`),
discharging S6a's `CoupledFabricContract (bdmaCoupledInAt s0 tr)` completely! -/
theorem bdma_coupled_discharges_fabric_contract
    (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (a_restart : Nat → BitVec 4)
    (hC : BdmaHostCoreFabricContract s0 tr a_restart) :
    CoupledFabricContract (bdmaCoupledInAt s0 tr) := by
  have hAd0 := hC.1.1; have hXb0 := hC.1.2
  have hTickA : ∀ k, (tr k).tick_aclk = 1#1 := fun k => (hC.2.1 k).1
  have hStEq := bdmaSysStateAt_coupled_eq s0 tr hAd0 hXb0 hTickA
  let cSt (k : Nat) := adapterCrossbarStateAt adapterCrossbarResetState (bdmaCoupledInAt s0 tr) k
  have hSim : ∀ k, CoupledInv (cSt k) (bdmaAdapterMemReqAt s0 tr k) ∧
      ((bdmaSysStateAt s0 tr k).adapter.mem_ready_reg = 1#1 →
        (bdmaSysStateAt s0 tr k).arb.dma_active = 1#1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Or.inl ⟨rfl, rdQuiescent_reset, wrQuiescent_reset⟩, fun h => ?_⟩
      dsimp only [bdmaSysStateAt] at h; rw [hAd0] at h; exact absurd h (by decide)
    | succ m ih =>
      rcases ih with ⟨hInvM, hMrActM⟩
      have hAdEq := (hStEq m).1; have hXbEq := (hStEq m).2
      have hHoldM : (bdmaCoupledInAt s0 tr m).mem.mem_valid = 1#1 →
          (cSt m).adapter.mem_ready_reg = 0#1 →
          (bdmaCoupledInAt s0 tr (m + 1)).mem = (bdmaCoupledInAt s0 tr m).mem := fun hmv hmr =>
        (arb_hold_and_mem_stable s0 tr a_restart hC m hmv (by rw [hAdEq]; exact hmr)).2
      have hRelM : (cSt m).adapter.mem_ready_reg = 1#1 →
          (bdmaCoupledInAt s0 tr (m + 1)).mem.mem_valid = 0#1 := fun hmr =>
        arb_release_memValid0 s0 tr a_restart hC m (hMrActM (by rw [hAdEq]; exact hmr))
          (by rw [hAdEq]; exact hmr)
      have hStep := coupledInv_step_local (cSt m) (bdmaCoupledInAt s0 tr m)
        (bdmaCoupledInAt s0 tr (m + 1)) hInvM (hC.2.1 m).2 hHoldM hRelM
        (fun h => hC.2.2.2.2.1 m (by rw [hXbEq]; exact h))
        (fun h => hC.2.2.2.2.2.1 m (by rw [hXbEq]; exact h))
        (fun h => hC.2.2.2.2.2.2.1 m (by rw [hXbEq]; exact h))
        (fun h => hC.2.2.2.2.2.2.2 m (by rw [hXbEq]; exact h))
      refine ⟨hStep.1, fun hMr1 => ?_⟩
      have hMrC : (cSt (m + 1)).adapter.mem_ready_reg = 1#1 := by
        rw [← (hStEq (m + 1)).1]; exact hMr1
      obtain ⟨hMv1, hMr0⟩ := hStep.2 hMrC
      exact (arb_hold_and_mem_stable s0 tr a_restart hC m hMv1 (by rw [hAdEq]; exact hMr0)).1
  refine ⟨fun k => (hC.2.1 k).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hMv hMr0
    exact (arb_hold_and_mem_stable s0 tr a_restart hC k hMv (by rw [(hStEq k).1]; exact hMr0)).2
  · intro k hMr1
    exact arb_release_memValid0 s0 tr a_restart hC k
      ((hSim k).2 (by rw [(hStEq k).1]; exact hMr1)) (by rw [(hStEq k).1]; exact hMr1)
  · intro k h; exact hC.2.2.2.2.1 k (by rw [(hStEq k).2]; exact h)
  · intro k h; exact hC.2.2.2.2.2.1 k (by rw [(hStEq k).2]; exact h)
  · intro k h; exact hC.2.2.2.2.2.2.1 k (by rw [(hStEq k).2]; exact h)
  · intro k h; exact hC.2.2.2.2.2.2.2 k (by rw [(hStEq k).2]; exact h)

/-! ## 4. End-to-End Discharged Isolation, `DECERR`, Immunity & Conservation (`P1-8`) -/

/-- **R101 `P1-8` Headline 2 — Full End-to-End BDMA Isolation, Unmapped `DECERR`, R95 Immunity,
and Conservation Discharged Directly from `BdmaHostCoreFabricContract` (`<= std3`):**
Requires **ZERO** external `hStable`, `hNoEco`, `hSingleRd`, or `hSingleWr` hypotheses!
Discharges all four automatically on `bdmaSysStateAt`/`bdmaSysOutAt` via
`bdma_coupled_discharges_fabric_contract` + S6a's `AdapterCrossbarBridge` theorems, and composes
with `bdma_crossbar_window_and_decerr_trace` and `cdc_trace_safety`. -/
theorem bdma_coupled_discharges_isolation_decerr_and_conservation
    (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (a_restart : Nat → BitVec 4)
    (hC : BdmaHostCoreFabricContract s0 tr a_restart) (t : Nat) :
    let xSt (k : Nat) := (bdmaSysStateAt s0 tr k).xbar
    let xOut (k : Nat) := (bdmaSysOutAt s0 tr k).xbarOut
    let xIn := xbarInAt s0 tr
    -- 1. Discharged ECO 13 non-backpressure (even while `s.rready = 0` on idle & write cycles!)
    ((xOut t).s.r.valid = 1#1 → (xIn t).s.rready = 1#1) ∧
    rdNoEco13Backpressure (xSt t).rd.sReg (xIn t).s.rready ∧
    -- 2. Discharged R95 P0-10 & P0-11 single-outstanding erratum immunity
    rdActiveTxn (xSt t).rd ≤ 1 ∧
    rdDecerrMasterQuiet (xSt t).rd (crossbarInToRd (xIn t)) ∧
    wrActiveTxn (xSt t).wr ≤ 1 ∧
    wrDecerrMasterQuiet (xSt t).wr (crossbarInToWr (xIn t)) ∧
    wrWReadySafe (xSt t).wr ∧
    -- 3. Discharged crossbar window isolation (NO external `hStable`!)
    ((xOut t).m0.ar.valid = 1#1 → inPeriWindow (xOut t).m0.ar.addr = true) ∧
    ((xOut t).m1.ar.valid = 1#1 → inMemWindow (xOut t).m1.ar.addr = true) ∧
    ((xOut t).m0.aw.valid = 1#1 → inPeriWindow (xOut t).m0.aw.addr = true) ∧
    ((xOut t).m1.aw.valid = 1#1 → inMemWindow (xOut t).m1.aw.addr = true) ∧
    -- 4. Discharged unmapped read & write DECERR (NO external `hNoEco`!)
    ((∀ k, (xIn k).s.ar.valid = 1#1 → inAnyWindow (xIn k).s.ar.addr = false) →
      (xOut t).m0.ar.valid = 0#1 ∧ (xOut t).m1.ar.valid = 0#1 ∧
      ((xOut t).s.r.valid = 1#1 → (xOut t).s.r.resp = axilRespDecerr ∧ (xOut t).s.r.data = 0#32)) ∧
    ((∀ k, (xIn k).s.aw.valid = 1#1 → inAnyWindow (xIn k).s.aw.addr = false) →
      (xOut t).m0.aw.valid = 0#1 ∧ (xOut t).m0.w.valid = 0#1 ∧
      (xOut t).m1.aw.valid = 0#1 ∧ (xOut t).m1.w.valid = 0#1 ∧
      ((xOut t).s.b.valid = 1#1 → (xOut t).s.b.resp = axilRespDecerr)) ∧
    -- 5. Discharged 1:1 slave AR/R, AW/B, and W-channel beat conservation
    countHandshakes (fun k => (xIn k).s.ar.valid == 1#1 && (xOut k).s.arready == 1#1) t +
      preAcceptedRd (xSt t).rd.sAddr =
      sFifoCount (xSt t).rd.sFifo + sRegRdCount (xSt t).rd.sReg +
      countHandshakes (fun k => (xOut k).s.r.valid == 1#1 && (xIn k).s.rready == 1#1) t ∧
    countHandshakes (fun k => (xIn k).s.aw.valid == 1#1 && (xOut k).s.awready == 1#1) t +
      preAcceptedWr (xSt t).wr.sAddr =
      sFifoCount (xSt t).wr.sFifo + sRegWrCount (xSt t).wr.sReg +
      countHandshakes (fun k => (xOut k).s.b.valid == 1#1 && (xIn k).s.bready == 1#1) t ∧
    countHandshakes (fun k => (xIn k).s.w.valid == 1#1 && (xOut k).s.wready == 1#1) t =
      countHandshakes (fun k => (xIn k).s.w.valid == 1#1 &&
        (xSt k).wr.sWCtl.w_drop_reg == 1#1) t +
      wSkidCount (xSt t).wr.m0.reg.w +
      countHandshakes (fun k => (xOut k).m0.w.valid == 1#1 && (xIn k).m0.wready == 1#1) t +
      wSkidCount (xSt t).wr.m1.reg.w +
      countHandshakes (fun k => (xOut k).m1.w.valid == 1#1 && (xIn k).m1.wready == 1#1) t := by
  have hAd0 := hC.1.1; have hXb0 := hC.1.2
  have hTickA : ∀ k, (tr k).tick_aclk = 1#1 := fun k => (hC.2.1 k).1
  have hFab := bdma_coupled_discharges_fabric_contract s0 tr a_restart hC
  have hStEq := bdmaSysStateAt_coupled_eq s0 tr hAd0 hXb0 hTickA
  have hOutEq := bdmaSysOutAt_coupled_eq s0 tr hAd0 hXb0 hTickA
  have hInEq := xbarInAt_eq_coupledXbarTr s0 tr hAd0 hXb0 hTickA
  have hNoEcoAll : ∀ k, (bdmaSysOutAt s0 tr k).xbarOut.s.r.valid = 1#1 →
      (xbarInAt s0 tr k).s.rready = 1#1 := by
    intro k hv
    have hE := qPicoAxilAdapter_satisfies_noEco13Backpressure (bdmaCoupledInAt s0 tr) hFab k
    rw [hInEq k]; apply hE.1
    have hS := congrArg (fun p => p.2.xbarOut.s.r.valid)
      (stepAdapterCrossbar_eq
        (adapterCrossbarStateAt adapterCrossbarResetState (bdmaCoupledInAt s0 tr) k)
        (bdmaCoupledInAt s0 tr k))
    dsimp only [crossbarStepSpec, crossbarRdStepSpec, combineCrossbarOut,
      rSkidSliceEco13Spec] at hS
    change (adapterCrossbarOutAt adapterCrossbarResetState
      (bdmaCoupledInAt s0 tr) k).xbarOut.s.r.valid = _ at hS
    rw [← hS, ← hOutEq k]; exact hv
  have hE := qPicoAxilAdapter_satisfies_noEco13Backpressure (bdmaCoupledInAt s0 tr) hFab t
  have hD := qAdapterCrossbar_discharges_single_outstanding_immunity (bdmaCoupledInAt s0 tr) hFab t
  have hDec := bdma_crossbar_window_and_decerr_trace s0 tr hXb0 hTickA
  dsimp only at hE hD hDec ⊢
  refine ⟨hNoEcoAll t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hStEq t).2, hInEq t]; exact hE.2
  · rw [(hStEq t).2]; exact hD.1
  · rw [(hStEq t).2, hInEq t]; exact hD.2.1
  · rw [(hStEq t).2]; exact hD.2.2.1
  · rw [(hStEq t).2, hInEq t]; exact hD.2.2.2.1
  · rw [(hStEq t).2]; exact hD.2.2.2.2.1
  · rw [hOutEq t]; exact hD.2.2.2.2.2.1
  · rw [hOutEq t]; exact hD.2.2.2.2.2.2.1
  · rw [hOutEq t]; exact hD.2.2.2.2.2.2.2.1
  · rw [hOutEq t]; exact hD.2.2.2.2.2.2.2.2.1
  · intro hUnmRd; exact hDec.2.2 hUnmRd hNoEcoAll t
  · intro hUnmWr; exact hDec.2.1 hUnmWr t
  · simp only [(hStEq _).2, hInEq, hOutEq]; exact hD.2.2.2.2.2.2.2.2.2.1
  · simp only [(hStEq _).2, hInEq, hOutEq]; exact hD.2.2.2.2.2.2.2.2.2.2.1
  · simp only [(hStEq _).2, hInEq, hOutEq]; exact hD.2.2.2.2.2.2.2.2.2.2.2

/-! ## 5. Concrete Non-Vacuity Witnesses (`P1-8` Coupled Bridge + `P2-11` Multi-Cycle Filter) -/

private def CdcIdle0C (st : AxilCdcState) : Prop :=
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

private theorem cdcIdle0C_reset : CdcIdle0C cdcIdleReset := by
  simp [CdcIdle0C, cdcIdleReset]

private theorem cdcIdle0C_out_s {st : AxilCdcState} (h : CdcIdle0C st) :
    (cdcOut st).s = defaultAxilRsp := by
  rcases h with ⟨_, _, h1, h2, h3, h4, _, _, _, _, _, _, _, h5, h6, h7, h8, _, _, _, _, _⟩
  simp [cdcOut, cdcOutOf, wrOut, rdOut, defaultAxilRsp, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem cdcIdle0C_step {st : AxilCdcState} (h : CdcIdle0C st) (inp : AxilCdcIn)
    (htS : inp.ticks.tick_s_clk = 1#1) (htM : inp.ticks.tick_m_clk = 0#1)
    (hMode : inp.clkmode = 0#2) (hSRst : inp.s.s_rst = 0#1) (hMRst : inp.m.m_rst = 0#1)
    (hAw : inp.s.s.aw.valid = 0#1) (hW : inp.s.s.w.valid = 0#1) (hAr : inp.s.s.ar.valid = 0#1) :
    CdcIdle0C (stepCdc st inp).1 := by
  rcases h with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, wm,
                 r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm⟩
  rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec]
  simp [CdcIdle0C, cdcWrInOf, cdcRdInOf, wrSNext, wrMNext, rdSNext, rdMNext,
        CdcWr.syncTap, CdcRd.syncTap, cdcIdleReset,
        w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, wm,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rm,
        htS, htM, hMode, hSRst, hMRst, hAw, hW, hAr]

private theorem bdmaSysStateAt_sfr_const (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (hP : ∀ k, (tr k).tick_pclk = 0#1) (hR : ∀ k, (tr k).reset_n = 1#1) (k : Nat) :
    (bdmaSysStateAt s0 tr k).sfr = s0.sfr := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hP01 : (0#1 : BitVec 1) ≠ 1#1 := by decide
    have hR10 : (1#1 : BitVec 1) ≠ 0#1 := by decide
    dsimp only [bdmaSysStateAt, stepBdmaSys]
    simp only [hP m, hR m, hP01, hR10, or_self, ↓reduceIte, ih]

private theorem cdc_idle_trace_of_no_master (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (hClk0 : s0.sfr.coreFifo.config.extractLsb' 8 2 = 0#2)
    (hMem0 : CdcIdle0C s0.memCdc) (hPeri0 : CdcIdle0C s0.periCdc)
    (hP : ∀ k, (tr k).tick_pclk = 0#1) (hA : ∀ k, (tr k).tick_aclk = 1#1)
    (hH : ∀ k, (tr k).tick_hclk = 0#1) (hR : ∀ k, (tr k).reset_n = 1#1)
    (hNoM : ∀ k,
      let o := (bdmaSysOutAt s0 tr k).xbarOut
      o.m0.aw.valid = 0#1 ∧ o.m0.w.valid = 0#1 ∧ o.m0.ar.valid = 0#1 ∧
      o.m1.aw.valid = 0#1 ∧ o.m1.w.valid = 0#1 ∧ o.m1.ar.valid = 0#1) (k : Nat) :
    CdcIdle0C (bdmaSysStateAt s0 tr k).memCdc ∧ CdcIdle0C (bdmaSysStateAt s0 tr k).periCdc := by
  induction k with
  | zero => exact ⟨hMem0, hPeri0⟩
  | succ m ih =>
    have hSfrM := bdmaSysStateAt_sfr_const s0 tr hP hR m
    have hClkM : (bdmaSysOutAt s0 tr m).sfrOut.clockingMode = 0#2 := by
      dsimp only [bdmaSysOutAt, stepBdmaSys]
      exact (mainSfrOut_filter_fields _ _).2.2.2.2.trans (by rw [hSfrM]; exact hClk0)
    have hRstHi : BitVec.ofBool ((tr m).reset_n == 0#1) = 0#1 := by rw [hR m]; rfl
    have hNM := hNoM m
    dsimp only [bdmaSysStateAt, stepBdmaSys]
    exact ⟨cdcIdle0C_step ih.1 _ (hA m) (hH m) hClkM hRstHi hRstHi
             hNM.2.2.2.1 hNM.2.2.2.2.1 hNM.2.2.2.2.2,
           cdcIdle0C_step ih.2 _ (hA m) (hH m) hClkM hRstHi hRstHi
             hNM.1 hNM.2.1 hNM.2.2.1⟩

private theorem memReadyReg_eq_adapterOut (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (k : Nat) :
    (bdmaSysOutAt s0 tr k).adapterOut.mem.mem_ready =
      (bdmaSysStateAt s0 tr k).adapter.mem_ready_reg := by
  let xOut := (bdmaSysOutAt s0 tr k).xbarOut
  let adIn : PicoAxilAdapterIn :=
    { resetn := (tr k).reset_n, mem_axi_awready := xOut.s.awready, mem_axi_wready := xOut.s.wready,
      mem_axi_bvalid := xOut.s.b.valid, mem_axi_arready := xOut.s.arready,
      mem_axi_rvalid := xOut.s.r.valid, mem_axi_rdata := xOut.s.r.data,
      mem := bdmaAdapterMemReqAt s0 tr k }
  have hS := congrArg (fun p => p.2.mem.mem_ready)
    (qPicoAxilAdapter_step_eq (bdmaSysStateAt s0 tr k).adapter adIn)
  exact hS

private theorem bdmaDecerrRd_satisfies_contract :
    BdmaHostCoreFabricContract bdmaDecerrInit bdmaDecerrRdTr (fun _ => 0#4) := by
  have hTick : ∀ k, (bdmaDecerrRdTr k).tick_aclk = 1#1 ∧ (bdmaDecerrRdTr k).reset_n = 1#1 :=
    fun k => by dsimp only [bdmaDecerrRdTr]; split <;> exact ⟨rfl, rfl⟩
  have hDec := bdma_unmapped_decerr_witness
  have hAw0 : ∀ k, (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.aw.valid = 0#1 := by
    intro k
    have hReq := congrArg Prod.snd (qPicoAxilAdapter_step_eq
      (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).adapter
      { resetn := (bdmaDecerrRdTr k).reset_n, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
        mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
        mem_axi_rdata := 0#32, mem := bdmaAdapterMemReqAt bdmaDecerrInit bdmaDecerrRdTr k })
    rcases bv1_cases (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).arb.dma_active with h0 | h1
    · have hMv0 := bdmaAdapterMemReqAt_idle bdmaDecerrInit bdmaDecerrRdTr k h0
      dsimp only [xbarInAt, bdmaAdapterMemReqAt, bdmaSysOutAt, stepBdmaSys] at hReq hMv0 ⊢
      rw [hReq]; simp [adapterStepSpec, hMv0]
    · let j := (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).arb.dma_owner
      have hOwn : ownsDma (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).arb j = true := by
        simp [ownsDma, j, h1]
      have hWstrb0 : (bdmaAdapterMemReqAt bdmaDecerrInit bdmaDecerrRdTr k).mem_wstrb = 0#4 := by
        rw [bdmaAdapterMemReqAt_eq_owner bdmaDecerrInit bdmaDecerrRdTr k j hOwn]
        have hjCases : j = 0#2 ∨ j = 1#2 ∨ j = 2#2 ∨ j = 3#2 :=
          (by decide : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2) j
        dsimp only [coreMemReqOf, bdmaDecerrRdTr, mkCore0BdmaIn, bdmaIdleAclkIn]
        split <;> (rcases hjCases with hj | hj | hj | hj <;> rw [hj] <;> rfl)
      dsimp only [xbarInAt, bdmaAdapterMemReqAt, bdmaSysOutAt, stepBdmaSys] at hReq hWstrb0 ⊢
      rw [hReq]; simp [adapterStepSpec, hWstrb0]
  have hWrZero := (bdma_crossbar_window_and_decerr_trace bdmaDecerrInit bdmaDecerrRdTr
    rfl (fun k => (hTick k).1)).2.1 (fun k hv => by rw [hAw0 k] at hv; exact absurd hv (by decide))
  have hCdc := cdc_idle_trace_of_no_master bdmaDecerrInit bdmaDecerrRdTr rfl
    cdcIdle0C_reset cdcIdle0C_reset
    (fun k => by dsimp only [bdmaDecerrRdTr]; split <;> rfl)
    (fun k => (hTick k).1)
    (fun k => by dsimp only [bdmaDecerrRdTr]; split <;> rfl)
    (fun k => (hTick k).2)
    (fun k => ⟨(hWrZero k).1, (hWrZero k).2.1, (hDec.2.2.1 k).1,
               (hWrZero k).2.2.1, (hWrZero k).2.2.2.1, (hDec.2.2.1 k).2⟩)
  have hHold : ∀ k (j : BitVec 2),
      ownsDma (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).arb j = true →
      (0#4 : BitVec 4).getLsbD j.toNat = false →
      (coreMemReqOf (bdmaDecerrRdTr k) j).mem_valid = 1#1 →
      (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr k).adapter.mem_ready_reg = 0#1 →
      coreMemReqOf (bdmaDecerrRdTr (k + 1)) j = coreMemReqOf (bdmaDecerrRdTr k) j := by
    intro k j _ _ hMv hMr0
    by_cases hk5 : k ≤ 5
    · have hk6 : k ≤ 6 := by omega
      have hk16 : k + 1 ≤ 6 := by omega
      dsimp only [bdmaDecerrRdTr]; simp only [hk6, hk16, ↓reduceIte]
    · by_cases hk6 : k = 6
      · subst hk6
        have hMr6 :
            (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr 6).adapter.mem_ready_reg = 1#1 := by
          rw [← memReadyReg_eq_adapterOut]; exact hDec.2.2.2.2.1
        rw [hMr6] at hMr0; exact absurd hMr0 (by decide)
      · have hGt6 : ¬ (k ≤ 6) := by omega
        dsimp only [coreMemReqOf, bdmaDecerrRdTr, bdmaIdleAclkIn, mkCore0BdmaIn] at hMv
        simp only [hGt6, ↓reduceIte, BitVec.getLsbD_zero] at hMv
        exact absurd hMv (by decide)
  refine ⟨⟨rfl, rfl⟩, hTick, fun _ _ => BitVec.getLsbD_zero, hHold,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).2]; rfl,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).1]; rfl,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).2]; rfl,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).1]; rfl⟩

private theorem bdmaDecerrWr_satisfies_contract :
    BdmaHostCoreFabricContract bdmaDecerrInit bdmaDecerrWrTr (fun _ => 0#4) := by
  have hTick : ∀ k, (bdmaDecerrWrTr k).tick_aclk = 1#1 ∧ (bdmaDecerrWrTr k).reset_n = 1#1 :=
    fun k => by dsimp only [bdmaDecerrWrTr]; split <;> exact ⟨rfl, rfl⟩
  have hDec := bdma_unmapped_decerr_witness
  have hAr0 : ∀ k, (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.ar.valid = 0#1 := by
    intro k
    have hRr0 : (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.rready = 0#1 :=
      hDec.2.2.2.2.2.2.2.2.1 k
    have hReq := congrArg Prod.snd (qPicoAxilAdapter_step_eq
      (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).adapter
      { resetn := (bdmaDecerrWrTr k).reset_n, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
        mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
        mem_axi_rdata := 0#32, mem := bdmaAdapterMemReqAt bdmaDecerrInit bdmaDecerrWrTr k })
    dsimp only [xbarInAt, bdmaAdapterMemReqAt, bdmaSysOutAt, stepBdmaSys] at hReq hRr0 ⊢
    rw [hReq] at hRr0 ⊢
    dsimp only [adapterStepSpec] at hRr0 ⊢
    cases h : ((DmaArbOut.ofQ _).adapter_mem_valid == 1#1 &&
        !((DmaArbOut.ofQ _).adapter_mem_wstrb != 0#4)) <;> simp [h] at hRr0 ⊢
  have hRdZero := (bdma_crossbar_window_and_decerr_trace bdmaDecerrInit bdmaDecerrWrTr
    rfl (fun k => (hTick k).1)).2.2
    (fun k hv => by rw [hAr0 k] at hv; exact absurd hv (by decide))
    (fun k hv => by
      -- Since `s.ar.valid = 0` everywhere, `s.r.valid = 0` everywhere; use `qCrossbarRd` directly!
      exfalso
      have hX := bdmaSysOutAt_xbar bdmaDecerrInit bdmaDecerrWrTr rfl (fun i => (hTick i).1) k
      rw [hX, qCrossbar_outAt_decomposes] at hv
      have h0 : ∀ n, (CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
          (fun i => (crossbarInToRd (xbarInAt bdmaDecerrInit bdmaDecerrWrTr i)).toQ) n)).s.r.valid
          = 0#1 := by
        intro n
        have hQ : rdQuiescent (CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
            (fun i => (crossbarInToRd (xbarInAt bdmaDecerrInit bdmaDecerrWrTr i)).toQ) n)) := by
          induction n with
          | zero => simpa [qseq_stateAt_zero, CrossbarRdState.ofQ_toQ] using rdQuiescent_reset
          | succ m ihm =>
            have hS := congrArg Prod.fst (qCrossbarRd_step_eq
              (CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
                (fun i => (crossbarInToRd (xbarInAt bdmaDecerrInit bdmaDecerrWrTr i)).toQ) m))
              (crossbarInToRd (xbarInAt bdmaDecerrInit bdmaDecerrWrTr m)))
            dsimp only at hS
            simp only [qseq_stateAt_succ]
            rw [← CrossbarRdState.toQ_ofQ (qCrossbarRd.stateAt _ _ m), hS]
            exact (rdQuiescent_idle_step _ _ ihm
              (by dsimp only [crossbarInToRd, xbarInAt]; rw [(hTick m).2]; rfl) (hAr0 m)).1
        have hO := congrArg Prod.snd (qCrossbarRd_step_eq
          (CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
            (fun i => (crossbarInToRd (xbarInAt bdmaDecerrInit bdmaDecerrWrTr i)).toQ) n))
          (crossbarInToRd (xbarInAt bdmaDecerrInit bdmaDecerrWrTr n)))
        dsimp only at hO; simp only [qseq_outAt_eq]
        rw [← CrossbarRdState.toQ_ofQ (qCrossbarRd.stateAt _ _ n), hO]
        exact (rdQuiescent_parts hQ).2.2.1
      dsimp only [combineCrossbarOut, crossbarResetState] at hv
      rw [h0 k] at hv; exact absurd hv (by decide))
  have hWrOut0 := hDec.2.2.2.2.2.2.2.2.2.1
  have hCdc := cdc_idle_trace_of_no_master bdmaDecerrInit bdmaDecerrWrTr rfl
    cdcIdle0C_reset cdcIdle0C_reset
    (fun k => by dsimp only [bdmaDecerrWrTr]; split <;> rfl)
    (fun k => (hTick k).1)
    (fun k => by dsimp only [bdmaDecerrWrTr]; split <;> rfl)
    (fun k => (hTick k).2)
    (fun k => ⟨(hWrOut0 k).1, (hWrOut0 k).2.1, (hRdZero k).1,
               (hWrOut0 k).2.2.1, (hWrOut0 k).2.2.2, (hRdZero k).2.1⟩)
  have hHold : ∀ k (j : BitVec 2),
      ownsDma (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).arb j = true →
      (0#4 : BitVec 4).getLsbD j.toNat = false →
      (coreMemReqOf (bdmaDecerrWrTr k) j).mem_valid = 1#1 →
      (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr k).adapter.mem_ready_reg = 0#1 →
      coreMemReqOf (bdmaDecerrWrTr (k + 1)) j = coreMemReqOf (bdmaDecerrWrTr k) j := by
    intro k j _ _ hMv hMr0
    by_cases hk5 : k ≤ 5
    · have hk6 : k ≤ 6 := by omega
      have hk16 : k + 1 ≤ 6 := by omega
      dsimp only [bdmaDecerrWrTr]; simp only [hk6, hk16, ↓reduceIte]
    · by_cases hk6 : k = 6
      · subst hk6
        have hMr6 :
            (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr 6).adapter.mem_ready_reg = 1#1 := by
          rw [← memReadyReg_eq_adapterOut]; exact hDec.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hMr6] at hMr0; exact absurd hMr0 (by decide)
      · have hGt6 : ¬ (k ≤ 6) := by omega
        dsimp only [coreMemReqOf, bdmaDecerrWrTr, bdmaIdleAclkIn, mkCore0BdmaIn] at hMv
        simp only [hGt6, ↓reduceIte, BitVec.getLsbD_zero] at hMv
        exact absurd hMv (by decide)
  refine ⟨⟨rfl, rfl⟩, hTick, fun _ _ => BitVec.getLsbD_zero, hHold,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).2]; rfl,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).1]; rfl,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).2]; rfl,
    fun k _ => by rw [cdcIdle0C_out_s (hCdc k).1]; rfl⟩

/-- **R101 `P1-8` Non-Vacuity Witness — Closed-Loop `BdmaHostCoreFabricContract` Instantiation on
`stepBdmaSys` (`<= std3`):**
Witnesses `BdmaHostCoreFabricContract` (with explicit `a_restart := fun _ => 0#4`) on BOTH
unmapped read (`bdmaDecerrRdTr`) and unmapped write (`bdmaDecerrWrTr`) traces over `stepBdmaSys`,
directly discharging `bdma_coupled_discharges_isolation_decerr_and_conservation` and exhibiting
concrete cycle-5 `DECERR` responses + `1:1` completed `AR/R` and `AW/W/w_drop/B` handshakes! -/
theorem bdma_coupled_bridge_nonvacuous :
    BdmaHostCoreFabricContract bdmaDecerrInit bdmaDecerrRdTr (fun _ => 0#4) ∧
    BdmaHostCoreFabricContract bdmaDecerrInit bdmaDecerrWrTr (fun _ => 0#4) ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr 5).xbarOut.s.r =
      { data := 0#32, resp := axilRespDecerr, valid := 1#1 } ∧
    (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr 5).xbarOut.s.b =
      { resp := axilRespDecerr, valid := 1#1 } ∧
    (∀ t, rdActiveTxn (bdmaSysStateAt bdmaDecerrInit bdmaDecerrRdTr t).xbar.rd ≤ 1 ∧
          wrActiveTxn (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr t).xbar.wr ≤ 1 ∧
          wrWReadySafe (bdmaSysStateAt bdmaDecerrInit bdmaDecerrWrTr t).xbar.wr) := by
  have hRdC := bdmaDecerrRd_satisfies_contract
  have hWrC := bdmaDecerrWr_satisfies_contract
  have hDec := bdma_unmapped_decerr_witness
  refine ⟨hRdC, hWrC, hDec.2.2.2.1, hDec.2.2.2.2.2.2.2.2.2.2.1, fun t => ?_⟩
  have hRdD := bdma_coupled_discharges_isolation_decerr_and_conservation
    bdmaDecerrInit bdmaDecerrRdTr (fun _ => 0#4) hRdC t
  have hWrD := bdma_coupled_discharges_isolation_decerr_and_conservation
    bdmaDecerrInit bdmaDecerrWrTr (fun _ => 0#4) hWrC t
  exact ⟨hRdD.2.2.1, hWrD.2.2.2.2.1, hWrD.2.2.2.2.2.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCoupledDischarge
