/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridgeStep
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO Closed-Loop `/prv_axil ↔ /axil_demux` Bridge (`P1-6`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge`)

Headline closed-loop theorems composing `qPicoAxilAdapter` (`/prv_axil`, `5` FF) with
`qCrossbar` (`/axil_demux`, `619` FF), closing Hourly Audit R97 `P1-6` (`<= std3`):
- `qPicoAxilAdapter_satisfies_noEco13Backpressure`
- `qAdapterCrossbar_discharges_single_outstanding_immunity`
- `qAdapterCrossbar_bridge_nonvacuous`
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

/-! ## 4. Closed-Loop 5-Phase Induction & R97 `P1-6` Headline Bridge Theorems (`<= std3`) -/

private theorem coupledInv_trace (tr : Nat → AdapterCrossbarIn)
    (hC : CoupledFabricContract tr) (t : Nat) :
    CoupledInv (adapterCrossbarStateAt adapterCrossbarResetState tr t) (tr t).mem := by
  rcases hC with ⟨hRst, hHold, hRel, hNR0, hNR1, hNE0, hNE1⟩
  let st (k : Nat) := adapterCrossbarStateAt adapterCrossbarResetState tr k
  induction t with
  | zero =>
    left
    exact ⟨rfl, rdQuiescent_reset, wrQuiescent_reset⟩
  | succ k ih =>
    have hStep : st (k + 1) =
        let xIn := coupledXbarIn (st k) (tr k)
        let (xNxt, xOut) := crossbarStepSpec (st k).xbar xIn
        let aIn : PicoAxilAdapterIn :=
          { resetn := (tr k).resetn, mem_axi_awready := xOut.s.awready,
            mem_axi_wready := xOut.s.wready, mem_axi_bvalid := xOut.s.b.valid,
            mem_axi_arready := xOut.s.arready, mem_axi_rvalid := xOut.s.r.valid,
            mem_axi_rdata := xOut.s.r.data, mem := (tr k).mem }
        { adapter := (adapterStepSpec (st k).adapter aIn).1, xbar := xNxt } :=
      congrArg Prod.fst (stepAdapterCrossbar_eq (st k) (tr k))
    change CoupledInv (st (k + 1)) (tr (k + 1)).mem
    rw [hStep]
    have hRstK := hRst k
    have hRstX : (coupledXbarIn (st k) (tr k)).rst = 0#1 := by
      simp [coupledXbarIn, hRstK]
    rcases ih with ⟨hAd, hRdQ, hWrQ⟩ | ⟨hRdA, hWrQ⟩ | ⟨hWrA, hRdQ⟩ |
      ⟨hMr1, hXd0, hAckD, hRdQ, hWrQ⟩ | ⟨hMv0, hMr0, hRdQ, hWrQ⟩
    · -- Phase 1: Idle
      rcases bv1_cases (tr k).mem.mem_valid with hMv0 | hMv1
      · left
        have hReq := adapterAxiReqOf_eq (st k).adapter (tr k).mem
        have hRdS := rdQuiescent_idle_step (st k).xbar.rd
          (crossbarInToRd (coupledXbarIn (st k) (tr k))) hRdQ hRstX
          (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv0])
        have hWrS := wrQuiescent_idle_step (st k).xbar.wr
          (crossbarInToWr (coupledXbarIn (st k) (tr k))) hWrQ hRstX
          (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv0])
        refine ⟨?_, hRdS.1, hWrS.1⟩
        dsimp only [crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
        rw [hAd, hRstK, hMv0, hRdS.2.2, hWrS.2.2.2]
        simp [adapterIdleState]
      · have hMemNxt : (tr (k + 1)).mem = (tr k).mem :=
          hHold k hMv1 (by rw [hAd]; rfl)
        by_cases hIsR : (tr k).mem.mem_wstrb = 0#4
        · right; left
          have hReq := adapterAxiReqOf_eq (st k).adapter (tr k).mem
          have hRdL := rdQuiescent_launch_step (st k).xbar.rd
            (crossbarInToRd (coupledXbarIn (st k) (tr k))) (tr k).mem hRdQ hRstX hMv1 hIsR
            (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq, hAd]
                simp [adapterIdleState, hMv1, hIsR])
            (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq, hAd]; simp [hMv1, hIsR])
          have hWrS := wrQuiescent_idle_step (st k).xbar.wr
            (crossbarInToWr (coupledXbarIn (st k) (tr k))) hWrQ hRstX
            (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv1, hIsR])
          have hAdN : (adapterStepSpec (st k).adapter
              { resetn := (tr k).resetn
              , mem_axi_awready :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.awready
              , mem_axi_wready :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.wready
              , mem_axi_bvalid :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.b.valid
              , mem_axi_arready :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.arready
              , mem_axi_rvalid :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.valid
              , mem_axi_rdata :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.data
              , mem := (tr k).mem }).1 = adapterIdleState := by
            dsimp only [crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
            rw [hAd, hRstK, hMv1, hIsR, hRdL.2.1, hRdL.2.2, hWrS.2.1, hWrS.2.2.1, hWrS.2.2.2]
            simp [adapterIdleState]
          dsimp only [crossbarStepSpec] at hAdN ⊢
          rw [hAdN, hMemNxt]; exact ⟨hRdL.1, hWrS.1⟩
        · right; right; left
          have hWrB : ((tr k).mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hIsR]
          have hReq := adapterAxiReqOf_eq (st k).adapter (tr k).mem
          have hWrL := wrQuiescent_launch_step (st k).xbar.wr
            (crossbarInToWr (coupledXbarIn (st k) (tr k))) (tr k).mem hWrQ hRstX hMv1 hIsR
            (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq, hAd]
                simp [adapterIdleState, hMv1, hWrB])
          have hRdS := rdQuiescent_idle_step (st k).xbar.rd
            (crossbarInToRd (coupledXbarIn (st k) (tr k))) hRdQ hRstX
            (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv1, hWrB])
          have hAdN : (adapterStepSpec (st k).adapter
              { resetn := (tr k).resetn
              , mem_axi_awready :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.awready
              , mem_axi_wready :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.wready
              , mem_axi_bvalid :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.b.valid
              , mem_axi_arready :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.arready
              , mem_axi_rvalid :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.valid
              , mem_axi_rdata :=
                  (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.data
              , mem := (tr k).mem }).1 = adapterIdleState := by
            dsimp only [crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
            rw [hAd, hRstK, hMv1, hWrB, hRdS.2.1, hRdS.2.2, hWrL.2.1, hWrL.2.2.1, hWrL.2.2.2]
            simp [adapterIdleState]
          dsimp only [crossbarStepSpec] at hAdN ⊢
          rw [hAdN, hMemNxt]; exact ⟨hWrL.1, hRdS.1⟩
    · -- Phase 2: RdInFlight
      have hMv1 := hRdA.1; have hRd0 := hRdA.2.1; have hMr0 := hRdA.2.2.2.2.2.1
      have hMemNxt : (tr (k + 1)).mem = (tr k).mem := hHold k hMv1 hMr0
      have hReq := adapterAxiReqOf_eq (st k).adapter (tr k).mem
      have hWrS := wrQuiescent_idle_step (st k).xbar.wr
        (crossbarInToWr (coupledXbarIn (st k) (tr k))) hWrQ hRstX
        (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv1, hRd0])
      have hRdSt := rdActiveInv_step (st k).adapter (st k).xbar.rd (tr k) (tr (k + 1)).mem
        hRdA hRstK hMemNxt (hNR0 k) (hNR1 k)
      have hRdInEq : crossbarInToRd (coupledXbarIn (st k) (tr k)) =
          { rst := 0#1
          , s := { ar := (adapterAxiReqOf (st k).adapter (tr k).mem).ar
                 , rready := (adapterAxiReqOf (st k).adapter (tr k).mem).rready }
          , m0 := { arready := (tr k).m0.arready, r := (tr k).m0.r }
          , m1 := { arready := (tr k).m1.arready, r := (tr k).m1.r } } := by
        simp [crossbarInToRd, coupledXbarIn, hRstK]
      have hAdEq : (adapterStepSpec (st k).adapter
          { resetn := (tr k).resetn
          , mem_axi_awready :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.awready
          , mem_axi_wready :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.wready
          , mem_axi_bvalid :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.b.valid
          , mem_axi_arready :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.arready
          , mem_axi_rvalid :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.valid
          , mem_axi_rdata :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.data
          , mem := (tr k).mem }).1 =
          (adapterStepSpec (st k).adapter
            { resetn := 1#1, mem_axi_awready := 0#1, mem_axi_wready := 0#1, mem_axi_bvalid := 0#1
            , mem_axi_arready := (crossbarRdStepSpec (st k).xbar.rd
                (crossbarInToRd (coupledXbarIn (st k) (tr k)))).2.s.arready
            , mem_axi_rvalid := (crossbarRdStepSpec (st k).xbar.rd
                (crossbarInToRd (coupledXbarIn (st k) (tr k)))).2.s.r.valid
            , mem_axi_rdata := (crossbarRdStepSpec (st k).xbar.rd
                (crossbarInToRd (coupledXbarIn (st k) (tr k)))).2.s.r.data
            , mem := (tr k).mem }).1 := by
        dsimp only [crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
        rw [hRstK, hWrS.2.1, hWrS.2.2.1, hWrS.2.2.2, hRd0]
      dsimp only [crossbarStepSpec] at hAdEq ⊢
      rw [hAdEq, hRdInEq]
      rcases hRdSt with hStay | ⟨hmr1, hxd0, haar1, hrdq⟩
      · right; left; exact ⟨hStay, hWrS.1⟩
      · right; right; right; left
        refine ⟨hmr1, hxd0, fun _ =>
          ⟨fun _ => haar1,
           fun hne => absurd ((congrArg PicoMemReq.mem_wstrb hMemNxt).trans hRd0) hne⟩,
          hrdq, hWrS.1⟩
    · -- Phase 3: WrInFlight
      have hMv1 := hWrA.1; have hWrNe := hWrA.2.1; have hMr0 := hWrA.2.2.2.2.1
      have hWrB : ((tr k).mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hWrNe]
      have hMemNxt : (tr (k + 1)).mem = (tr k).mem := hHold k hMv1 hMr0
      have hReq := adapterAxiReqOf_eq (st k).adapter (tr k).mem
      have hRdS := rdQuiescent_idle_step (st k).xbar.rd
        (crossbarInToRd (coupledXbarIn (st k) (tr k))) hRdQ hRstX
        (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv1, hWrB])
      have hWrSt := wrActiveInv_step (st k).adapter (st k).xbar.wr (tr k) (tr (k + 1)).mem
        hWrA hRstK hMemNxt (hNE0 k) (hNE1 k)
      have hWrInEq : crossbarInToWr (coupledXbarIn (st k) (tr k)) =
          { rst := 0#1
          , s := { aw := (adapterAxiReqOf (st k).adapter (tr k).mem).aw
                 , w := (adapterAxiReqOf (st k).adapter (tr k).mem).w
                 , bready := (adapterAxiReqOf (st k).adapter (tr k).mem).bready }
          , m0 := { awready := (tr k).m0.awready, wready := (tr k).m0.wready, b := (tr k).m0.b }
          , m1 := { awready := (tr k).m1.awready, wready := (tr k).m1.wready
                  , b := (tr k).m1.b } } := by
        simp [crossbarInToWr, coupledXbarIn, hRstK]
      have hAdEq : (adapterStepSpec (st k).adapter
          { resetn := (tr k).resetn
          , mem_axi_awready :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.awready
          , mem_axi_wready :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.wready
          , mem_axi_bvalid :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.b.valid
          , mem_axi_arready :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.arready
          , mem_axi_rvalid :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.valid
          , mem_axi_rdata :=
              (crossbarStepSpec (st k).xbar (coupledXbarIn (st k) (tr k))).2.s.r.data
          , mem := (tr k).mem }).1 =
          (adapterStepSpec (st k).adapter
            { resetn := 1#1
            , mem_axi_awready := (crossbarWrStepSpec (st k).xbar.wr
                (crossbarInToWr (coupledXbarIn (st k) (tr k)))).2.s.awready
            , mem_axi_wready := (crossbarWrStepSpec (st k).xbar.wr
                (crossbarInToWr (coupledXbarIn (st k) (tr k)))).2.s.wready
            , mem_axi_bvalid := (crossbarWrStepSpec (st k).xbar.wr
                (crossbarInToWr (coupledXbarIn (st k) (tr k)))).2.s.b.valid
            , mem_axi_arready := 0#1, mem_axi_rvalid := 0#1, mem_axi_rdata := 0#32
            , mem := (tr k).mem }).1 := by
        dsimp only [crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
        rw [hRstK, hRdS.2.1, hRdS.2.2, hWrB]
      dsimp only [crossbarStepSpec] at hAdEq ⊢
      rw [hAdEq, hWrInEq]
      rcases hWrSt with hStay | ⟨hmr1, hxd0, haaw1, haw1, hwrq⟩
      · right; right; left; exact ⟨hStay, hRdS.1⟩
      · right; right; right; left
        refine ⟨hmr1, hxd0, fun _ =>
          ⟨fun heq => absurd ((congrArg PicoMemReq.mem_wstrb hMemNxt).symm.trans heq) hWrNe,
           fun _ => ⟨haaw1, haw1⟩⟩, hRdS.1, hwrq⟩
    · -- Phase 4: DoneReady -> DoneRelease
      right; right; right; right
      have hMvN0 : (tr (k + 1)).mem.mem_valid = 0#1 := hRel k hMr1
      have hReq := adapterAxiReqOf_eq (st k).adapter (tr k).mem
      have hAr0 : (crossbarInToRd (coupledXbarIn (st k) (tr k))).s.ar.valid = 0#1 := by
        dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]
        rcases bv1_cases (tr k).mem.mem_valid with h0 | h1
        · simp [h0]
        · by_cases hw : (tr k).mem.mem_wstrb = 0#4
          · have ha1 : (st k).adapter.ack_arvalid = 1#1 := (hAckD h1).1 hw
            simp [h1, hw, ha1]
          · have hwb : ((tr k).mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hw]
            simp [h1, hwb]
      have hAw0 : (crossbarInToWr (coupledXbarIn (st k) (tr k))).s.aw.valid = 0#1 := by
        dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]
        rcases bv1_cases (tr k).mem.mem_valid with h0 | h1
        · simp [h0]
        · by_cases hw : (tr k).mem.mem_wstrb = 0#4
          · simp [h1, hw]
          · have hwb : ((tr k).mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hw]
            have ha1 : (st k).adapter.ack_awvalid = 1#1 := ((hAckD h1).2 hw).1
            simp [h1, hwb, ha1]
      have hRdS := rdQuiescent_idle_step (st k).xbar.rd
        (crossbarInToRd (coupledXbarIn (st k) (tr k))) hRdQ hRstX hAr0
      have hWrS := wrQuiescent_idle_step (st k).xbar.wr
        (crossbarInToWr (coupledXbarIn (st k) (tr k))) hWrQ hRstX hAw0
      refine ⟨hMvN0, ?_, hRdS.1, hWrS.1⟩
      dsimp only [crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
      rw [hRstK, hRdS.2.2, hWrS.2.2.2]; simp
    · -- Phase 5: DoneRelease -> Idle
      left
      have hReq := adapterAxiReqOf_eq (st k).adapter (tr k).mem
      have hRdS := rdQuiescent_idle_step (st k).xbar.rd
        (crossbarInToRd (coupledXbarIn (st k) (tr k))) hRdQ hRstX
        (by dsimp only [crossbarInToRd, coupledXbarIn]; rw [hReq]; simp [hMv0])
      have hWrS := wrQuiescent_idle_step (st k).xbar.wr
        (crossbarInToWr (coupledXbarIn (st k) (tr k))) hWrQ hRstX
        (by dsimp only [crossbarInToWr, coupledXbarIn]; rw [hReq]; simp [hMv0])
      refine ⟨?_, hRdS.1, hWrS.1⟩
      dsimp only [crossbarStepSpec, combineCrossbarOut, adapterStepSpec]
      rw [hRstK, hMv0, hRdS.2.2, hWrS.2.2.2]
      simp [adapterIdleState]

/-- **R97 `P1-6` Headline 1 — `qPicoAxilAdapter` Satisfies Silicon ECO #13 Non-Backpressure
(`<= std3`)**:
Over ANY multi-cycle execution of the coupled `/prv_axil ↔ /axil_demux` fabric obeying
`CoupledFabricContract` — across arbitrary interleaved idle, mapped/unmapped read, and
mapped/unmapped write transactions (EVEN THOUGH `qPicoAxilAdapter` drives `s.rready = 0#1` on
every idle cycle and every write cycle!):
1. Whenever `sReg.s_axil_rvalid_reg = 1#1` (equivalently `xbarOut.s.r.valid = 1#1`),
   `qPicoAxilAdapter` is provably driving `s.rready = 1#1`.
2. Therefore **`rdNoEco13Backpressure`** holds at **EVERY cycle `t : Nat`**! -/
theorem qPicoAxilAdapter_satisfies_noEco13Backpressure (tr : Nat → AdapterCrossbarIn)
    (hC : CoupledFabricContract tr) (t : Nat) :
    let st := adapterCrossbarStateAt adapterCrossbarResetState tr t
    let xIn := coupledXbarTr tr t
    (st.xbar.rd.sReg.s_axil_rvalid_reg = 1#1 → xIn.s.rready = 1#1) ∧
    rdNoEco13Backpressure st.xbar.rd.sReg xIn.s.rready := by
  have hInv := coupledInv_trace tr hC t
  have hImp : (adapterCrossbarStateAt adapterCrossbarResetState tr t).xbar.rd.sReg.s_axil_rvalid_reg
      = 1#1 → (coupledXbarTr tr t).s.rready = 1#1 := by
    intro hRv1
    rcases hInv with ⟨_, hRdQ, _⟩ | ⟨hRdA, _⟩ | ⟨_, hRdQ⟩ | ⟨_, _, _, hRdQ, _⟩ |
      ⟨_, _, hRdQ, _⟩
    · have h0 := (rdQuiescent_parts hRdQ).2.2.1; rw [h0] at hRv1; exact absurd hRv1 (by decide)
    · dsimp only [coupledXbarTr, coupledXbarIn]
      rw [adapterAxiReqOf_eq]; simp [hRdA.1, hRdA.2.1]
    · have h0 := (rdQuiescent_parts hRdQ).2.2.1; rw [h0] at hRv1; exact absurd hRv1 (by decide)
    · have h0 := (rdQuiescent_parts hRdQ).2.2.1; rw [h0] at hRv1; exact absurd hRv1 (by decide)
    · have h0 := (rdQuiescent_parts hRdQ).2.2.1; rw [h0] at hRv1; exact absurd hRv1 (by decide)
  exact ⟨hImp, fun ⟨_, hv, hr0⟩ => by rw [hImp hv] at hr0; exact absurd hr0 (by decide)⟩

/-- **R97 `P1-6` Headline 2 — Closed-Loop `/prv_axil ↔ /axil_demux` Discharges Single-Outstanding
Erratum Immunity, Window Isolation, and End-to-End Conservation (`<= std3`)**:
Over ANY multi-cycle trace `tr` satisfying `CoupledFabricContract`:
1. Discharges ALL preconditions of `qCrossbarRd_single_outstanding_immune` (yielding
   `rdActiveTxn ≤ 1` and `rdDecerrMasterQuiet` — Silicon Erratum R95 `P0-10` read immunity).
2. Discharges ALL preconditions of `qCrossbarWr_single_outstanding_immune` (yielding
   `wrActiveTxn ≤ 1`, `wrDecerrMasterQuiet`, and `wrWReadySafe` — Silicon Errata R95 `P0-10` &
   `P0-11` write immunity).
3. Discharges `axilCrossbarAddrStable` and `rdNoEco13Backpressure`, yielding full BDMA window
   isolation (`qCrossbar_bdma_isolation_trace`), 1:1 slave `AR/R` and `AW/B` credit conservation
   (`qCrossbar_req_rsp_conservation_trace_safe`), and master-FIFO + `W`-channel beat conservation
   (`qCrossbar_master_and_w_conservation_trace`) on the live coupled fabric! -/
theorem qAdapterCrossbar_discharges_single_outstanding_immunity (tr : Nat → AdapterCrossbarIn)
    (hC : CoupledFabricContract tr) (t : Nat) :
    let st (k : Nat) := adapterCrossbarStateAt adapterCrossbarResetState tr k
    let out (k : Nat) := adapterCrossbarOutAt adapterCrossbarResetState tr k
    let xTr := coupledXbarTr tr
    rdActiveTxn (st t).xbar.rd ≤ 1 ∧
    rdDecerrMasterQuiet (st t).xbar.rd (crossbarInToRd (xTr t)) ∧
    wrActiveTxn (st t).xbar.wr ≤ 1 ∧
    wrDecerrMasterQuiet (st t).xbar.wr (crossbarInToWr (xTr t)) ∧
    wrWReadySafe (st t).xbar.wr ∧
    ((out t).xbarOut.m0.ar.valid = 1#1 → inPeriWindow (out t).xbarOut.m0.ar.addr = true) ∧
    ((out t).xbarOut.m1.ar.valid = 1#1 → inMemWindow (out t).xbarOut.m1.ar.addr = true) ∧
    ((out t).xbarOut.m0.aw.valid = 1#1 → inPeriWindow (out t).xbarOut.m0.aw.addr = true) ∧
    ((out t).xbarOut.m1.aw.valid = 1#1 → inMemWindow (out t).xbarOut.m1.aw.addr = true) ∧
    countHandshakes (fun k => (xTr k).s.ar.valid == 1#1 && (out k).xbarOut.s.arready == 1#1) t +
      preAcceptedRd (st t).xbar.rd.sAddr =
      sFifoCount (st t).xbar.rd.sFifo + sRegRdCount (st t).xbar.rd.sReg +
      countHandshakes (fun k => (out k).xbarOut.s.r.valid == 1#1 && (xTr k).s.rready == 1#1) t ∧
    countHandshakes (fun k => (xTr k).s.aw.valid == 1#1 && (out k).xbarOut.s.awready == 1#1) t +
      preAcceptedWr (st t).xbar.wr.sAddr =
      sFifoCount (st t).xbar.wr.sFifo + sRegWrCount (st t).xbar.wr.sReg +
      countHandshakes (fun k => (out k).xbarOut.s.b.valid == 1#1 && (xTr k).s.bready == 1#1) t ∧
    countHandshakes (fun k => (xTr k).s.w.valid == 1#1 && (out k).xbarOut.s.wready == 1#1) t =
      countHandshakes (fun k => (xTr k).s.w.valid == 1#1 &&
        (st k).xbar.wr.sWCtl.w_drop_reg == 1#1) t +
      wSkidCount (st t).xbar.wr.m0.reg.w +
      countHandshakes (fun k => (out k).xbarOut.m0.w.valid == 1#1 && (xTr k).m0.wready == 1#1) t +
      wSkidCount (st t).xbar.wr.m1.reg.w +
      countHandshakes (fun k => (out k).xbarOut.m1.w.valid == 1#1 &&
        (xTr k).m1.wready == 1#1) t := by
  let xTr := coupledXbarTr tr
  have hXSt : ∀ k, (adapterCrossbarStateAt adapterCrossbarResetState tr k).xbar =
      CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (xTr i).toQ) k) :=
    adapterCrossbar_xbarState_eq tr
  have hXOut : ∀ k, (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut =
      CrossbarOut.ofQ
        (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k) :=
    adapterCrossbar_xbarOut_eq tr
  have hStD : ∀ k, CrossbarState.ofQ
      (qCrossbar.stateAt crossbarResetState.toQ (fun i => (xTr i).toQ) k) =
      { wr := CrossbarWrState.ofQ (qCrossbarWr.stateAt crossbarWrResetState.toQ
          (fun i => (crossbarInToWr (xTr i)).toQ) k)
      , rd := CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
          (fun i => (crossbarInToRd (xTr i)).toQ) k) } :=
    fun k => qCrossbar_stateAt_decomposes crossbarResetState xTr k
  have hRdStEq : ∀ k, (adapterCrossbarStateAt adapterCrossbarResetState tr k).xbar.rd =
      CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
        (fun i => (crossbarInToRd (xTr i)).toQ) k) := by
    intro k; rw [hXSt k, hStD k]
  have hWrStEq : ∀ k, (adapterCrossbarStateAt adapterCrossbarResetState tr k).xbar.wr =
      CrossbarWrState.ofQ (qCrossbarWr.stateAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (xTr i)).toQ) k) := by
    intro k; rw [hXSt k, hStD k]
  have hNoRst : ∀ k, (xTr k).rst = 0#1 := fun k => by
    simp [xTr, coupledXbarTr, coupledXbarIn, hC.1 k]
  have hNoEco : ∀ k,
      rdNoEco13Backpressure
        (CrossbarState.ofQ
          (qCrossbar.stateAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).rd.sReg
        (xTr k).s.rready := fun k => by
    rw [← hXSt k]; exact (qPicoAxilAdapter_satisfies_noEco13Backpressure tr hC k).2
  have hNoEcoRd : ∀ k,
      rdNoEco13Backpressure
        (CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
          (fun i => (crossbarInToRd (xTr i)).toQ) k)).sReg
        (crossbarInToRd (xTr k)).s.rready := fun k => by
    rw [← hRdStEq k]; exact (qPicoAxilAdapter_satisfies_noEco13Backpressure tr hC k).2
  have hRdSingle : ∀ k,
      let s := CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
        (fun i => (crossbarInToRd (xTr i)).toQ) k)
      rdActiveTxn s > 0 → s.sAddr.state_reg = 0#1 → s.sAddr.s_axil_aready_reg = 0#1 →
        (crossbarInToRd (xTr k)).s.ar.valid = 0#1 := by
    intro k; dsimp only; rw [← hRdStEq k]
    intro hGt hs0 har0
    rcases coupledInv_trace tr hC k with ⟨_, hQ, _⟩ | ⟨hA, _⟩ | ⟨_, hQ⟩ | ⟨_, _, _, hQ, _⟩ |
      ⟨_, _, hQ, _⟩
    · rw [hQ.1] at hGt; omega
    · dsimp only [crossbarInToRd, xTr, coupledXbarTr, coupledXbarIn]; rw [adapterAxiReqOf_eq]
      rcases bv1_cases
          (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.ack_arvalid with h0 | h1
      · rcases (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0).1 with h | h
        · rw [hs0] at h; exact absurd h (by decide)
        · rw [har0] at h; exact absurd h (by decide)
      · simp [h1]
    · rw [hQ.1] at hGt; omega
    · rw [hQ.1] at hGt; omega
    · rw [hQ.1] at hGt; omega
  have hWrSingle : ∀ k,
      let s := CrossbarWrState.ofQ (qCrossbarWr.stateAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (xTr i)).toQ) k)
      (wrActiveTxn s > 0 ∨ s.sWCtl.w_select_valid_reg = 1#1 ∨ s.sAddr.m_wc_valid_reg = 1#1 ∨
       s.sAddr.m_axil_avalid_reg = 1#1 ∨ s.m0.arb.grant_reg = 1#1 ∨ s.m1.arb.grant_reg = 1#1) →
      s.sAddr.state_reg = 0#1 → s.sAddr.s_axil_aready_reg = 0#1 →
        (crossbarInToWr (xTr k)).s.aw.valid = 0#1 := by
    intro k; dsimp only; rw [← hWrStEq k]
    intro hBusy hs0 har0
    have hNotQ : ¬wrQuiescent (adapterCrossbarStateAt adapterCrossbarResetState tr k).xbar.wr := by
      intro hQ
      rcases hBusy with h | h | h | h | h | h
      · rw [hQ.1] at h; omega
      · rw [hQ.2.2.2.2.2.2.1] at h; exact absurd h (by decide)
      · rw [hQ.2.2.2.2.1] at h; exact absurd h (by decide)
      · rw [hQ.2.2.2.2.2.1] at h; exact absurd h (by decide)
      · rw [hQ.2.2.2.2.2.2.2.2.2.2.1] at h; exact absurd h (by decide)
      · rw [hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; exact absurd h (by decide)
    rcases coupledInv_trace tr hC k with ⟨_, _, hQ⟩ | ⟨_, hQ⟩ | ⟨hA, _⟩ | ⟨_, _, _, _, hQ⟩ |
      ⟨_, _, _, hQ⟩
    · exact absurd hQ hNotQ
    · exact absurd hQ hNotQ
    · dsimp only [crossbarInToWr, xTr, coupledXbarTr, coupledXbarIn]; rw [adapterAxiReqOf_eq]
      rcases bv1_cases
          (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.ack_awvalid with h0 | h1
      · rcases (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0).1 with h | h
        · rw [hs0] at h; exact absurd h (by decide)
        · rw [har0] at h; exact absurd h (by decide)
      · simp [h1]
    · exact absurd hQ hNotQ
    · exact absurd hQ hNotQ
  have hRdImm := fun k => qCrossbarRd_single_outstanding_immune (fun i => crossbarInToRd (xTr i))
    hNoRst hNoEcoRd hRdSingle
    (fun i h => hC.2.2.2.1 i (by simpa [hRdStEq i] using h))
    (fun i h => hC.2.2.2.2.1 i (by simpa [hRdStEq i] using h)) k
  have hWrImm := fun k => qCrossbarWr_single_outstanding_immune (fun i => crossbarInToWr (xTr i))
    hNoRst hWrSingle
    (fun i h => hC.2.2.2.2.2.1 i (Or.inl (by simpa [hWrStEq i] using h)))
    (fun i h => hC.2.2.2.2.2.2 i (Or.inl (by simpa [hWrStEq i] using h))) k
  have hStable : axilCrossbarAddrStable crossbarResetState xTr := by
    constructor
    · intro k _ hArv hArr0
      have hInvK := coupledInv_trace tr hC k
      have hReqK := adapterAxiReqOf_eq
        (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter (tr k).mem
      dsimp only [xTr, coupledXbarTr, coupledXbarIn] at hArv
      rw [hReqK] at hArv
      have hMv1 : (tr k).mem.mem_valid = 1#1 := by
        rcases bv1_cases (tr k).mem.mem_valid with h | h; simp [h] at hArv; exact h
      have hRd0 : (tr k).mem.mem_wstrb = 0#4 := by
        by_cases hw : (tr k).mem.mem_wstrb = 0#4
        · exact hw
        · have hwb : ((tr k).mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hw]
          simp [hwb] at hArv
      have hAar0 : (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.ack_arvalid =
          0#1 := by
        rcases bv1_cases
            (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.ack_arvalid with h | h
        · exact h
        · simp [h] at hArv
      have hMr0 : (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.mem_ready_reg =
          0#1 := by
        rcases hInvK with ⟨hAd, _, _⟩ | ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, _, hAckD, _, _⟩ | ⟨h0, _, _, _⟩
        · rw [hAd]; rfl
        · exact hA.2.2.2.2.2.1
        · exact absurd hRd0 hA.2.1
        · have := (hAckD hMv1).1 hRd0; rw [hAar0] at this; exact absurd this (by decide)
        · rw [h0] at hMv1; exact absurd hMv1 (by decide)
      have hXd0 : (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.xfer_done =
          0#1 := by
        rcases hInvK with ⟨hAd, _, _⟩ | ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, h, _, _, _⟩ | ⟨h0, _, _, _⟩
        · rw [hAd]; rfl
        · exact hA.2.2.2.2.1
        · exact absurd hRd0 hA.2.1
        · exact h
        · rw [h0] at hMv1; exact absurd hMv1 (by decide)
      have hMemEq := hC.2.1 k hMv1 hMr0
      have hAarN0 :
          (adapterCrossbarStateAt adapterCrossbarResetState tr (k + 1)).adapter.ack_arvalid =
          0#1 := by
        have hS := congrArg (fun p => p.1.adapter.ack_arvalid)
          (stepAdapterCrossbar_eq (adapterCrossbarStateAt adapterCrossbarResetState tr k) (tr k))
        have hArr0' :
            (adapterCrossbarStateAt adapterCrossbarResetState tr
              k).xbar.rd.sAddr.s_axil_aready_reg = 0#1 := by
          have hO := congrArg (fun p => p.2.xbarOut.s.arready)
            (stepAdapterCrossbar_eq (adapterCrossbarStateAt adapterCrossbarResetState tr k) (tr k))
          dsimp only [crossbarStepSpec, crossbarWrStepSpec, crossbarRdStepSpec,
            combineCrossbarOut] at hO
          change (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.s.arready = _ at hO
          rw [← hO, hXOut k]; exact hArr0
        change (stepAdapterCrossbar _ _).1.adapter.ack_arvalid = 0#1
        rw [hS]
        dsimp only [crossbarStepSpec, crossbarWrStepSpec, crossbarRdStepSpec,
          combineCrossbarOut, adapterStepSpec]
        simp [hC.1 k, hMv1, hXd0, hAar0, hArr0']
      dsimp only [xTr, coupledXbarTr, coupledXbarIn]; rw [adapterAxiReqOf_eq, adapterAxiReqOf_eq]
      simp [hMemEq, hMv1, hRd0, hAarN0]
    · intro k _ hAwv hAwr0
      have hInvK := coupledInv_trace tr hC k
      have hReqK := adapterAxiReqOf_eq
        (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter (tr k).mem
      dsimp only [xTr, coupledXbarTr, coupledXbarIn] at hAwv
      rw [hReqK] at hAwv
      have hMv1 : (tr k).mem.mem_valid = 1#1 := by
        rcases bv1_cases (tr k).mem.mem_valid with h | h; simp [h] at hAwv; exact h
      have hWrNe : (tr k).mem.mem_wstrb ≠ 0#4 := by
        intro hw; simp [hw] at hAwv
      have hWrB : ((tr k).mem.mem_wstrb != 0#4) = true := by simp [bne_iff_ne, hWrNe]
      have hAaw0 : (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.ack_awvalid =
          0#1 := by
        rcases bv1_cases
            (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.ack_awvalid with h | h
        · exact h
        · simp [h] at hAwv
      have hMr0 : (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.mem_ready_reg =
          0#1 := by
        rcases hInvK with ⟨hAd, _, _⟩ | ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, _, hAckD, _, _⟩ | ⟨h0, _, _, _⟩
        · rw [hAd]; rfl
        · exact absurd hA.2.1 hWrNe
        · exact hA.2.2.2.2.1
        · have := ((hAckD hMv1).2 hWrNe).1; rw [hAaw0] at this; exact absurd this (by decide)
        · rw [h0] at hMv1; exact absurd hMv1 (by decide)
      have hXd0 : (adapterCrossbarStateAt adapterCrossbarResetState tr k).adapter.xfer_done =
          0#1 := by
        rcases hInvK with ⟨hAd, _, _⟩ | ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, h, _, _, _⟩ | ⟨h0, _, _, _⟩
        · rw [hAd]; rfl
        · exact absurd hA.2.1 hWrNe
        · exact hA.2.2.2.1
        · exact h
        · rw [h0] at hMv1; exact absurd hMv1 (by decide)
      have hMemEq := hC.2.1 k hMv1 hMr0
      have hAawN0 :
          (adapterCrossbarStateAt adapterCrossbarResetState tr (k + 1)).adapter.ack_awvalid =
          0#1 := by
        have hS := congrArg (fun p => p.1.adapter.ack_awvalid)
          (stepAdapterCrossbar_eq (adapterCrossbarStateAt adapterCrossbarResetState tr k) (tr k))
        have hAwr0' :
            (adapterCrossbarStateAt adapterCrossbarResetState tr
              k).xbar.wr.sAddr.s_axil_aready_reg = 0#1 := by
          have hO := congrArg (fun p => p.2.xbarOut.s.awready)
            (stepAdapterCrossbar_eq (adapterCrossbarStateAt adapterCrossbarResetState tr k) (tr k))
          dsimp only [crossbarStepSpec, crossbarWrStepSpec, crossbarRdStepSpec,
            combineCrossbarOut] at hO
          change (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.s.awready = _ at hO
          rw [← hO, hXOut k]; exact hAwr0
        change (stepAdapterCrossbar _ _).1.adapter.ack_awvalid = 0#1
        rw [hS]
        dsimp only [crossbarStepSpec, crossbarWrStepSpec, crossbarRdStepSpec,
          combineCrossbarOut, adapterStepSpec]
        simp [hC.1 k, hMv1, hXd0, hAaw0, hAwr0']
      dsimp only [xTr, coupledXbarTr, coupledXbarIn]; rw [adapterAxiReqOf_eq, adapterAxiReqOf_eq]
      simp [hMemEq, hMv1, hWrB, hAawN0]
  have hIso := qCrossbar_bdma_isolation_trace xTr hStable t
  have hCons := qCrossbar_req_rsp_conservation_trace_safe xTr hNoRst hStable hNoEco t
  have hMW := qCrossbar_master_and_w_conservation_trace xTr hNoRst
    (fun k => by rw [hStD k]; exact (hRdImm k).2.2)
    (fun k => by rw [hStD k]; exact (hWrImm k).2.1)
    (fun k => by rw [hStD k]; exact (hWrImm k).2.2)
    (fun k h => hC.2.2.2.1 k (by simpa [hXSt k] using h))
    (fun k h => hC.2.2.2.2.1 k (by simpa [hXSt k] using h))
    (fun k h => hC.2.2.2.2.2.1 k (Or.inl (by simpa [hXSt k] using h)))
    (fun k h => hC.2.2.2.2.2.2 k (Or.inl (by simpa [hXSt k] using h))) t
  dsimp only at hIso hCons hMW ⊢
  have hRdT := hRdImm t; have hWrT := hWrImm t
  dsimp only at hRdT hWrT
  rw [← hRdStEq t] at hRdT; rw [← hWrStEq t] at hWrT
  refine ⟨hRdT.1, hRdT.2.2, hWrT.1, hWrT.2.1, hWrT.2.2,
    by rw [hXOut t]; exact hIso.1, by rw [hXOut t]; exact hIso.2.1,
    by rw [hXOut t]; exact hIso.2.2.1, by rw [hXOut t]; exact hIso.2.2.2, ?_, ?_, ?_⟩
  · have hC1 := countHandshakes_congr_cc
      (fun k => (xTr k).s.ar.valid == 1#1 &&
        (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.s.arready == 1#1)
      (fun k => (xTr k).s.ar.valid == 1#1 &&
        (CrossbarOut.ofQ
          (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).s.arready == 1#1)
      (fun k => by rw [hXOut k]) t
    have hC2 := countHandshakes_congr_cc
      (fun k => (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.s.r.valid == 1#1 &&
        (xTr k).s.rready == 1#1)
      (fun k => (CrossbarOut.ofQ
          (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).s.r.valid == 1#1 &&
        (xTr k).s.rready == 1#1)
      (fun k => by rw [hXOut k]) t
    rw [hC1, hC2, hXSt t]; exact hCons.2.2.1
  · have hC1 := countHandshakes_congr_cc
      (fun k => (xTr k).s.aw.valid == 1#1 &&
        (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.s.awready == 1#1)
      (fun k => (xTr k).s.aw.valid == 1#1 &&
        (CrossbarOut.ofQ
          (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).s.awready == 1#1)
      (fun k => by rw [hXOut k]) t
    have hC2 := countHandshakes_congr_cc
      (fun k => (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.s.b.valid == 1#1 &&
        (xTr k).s.bready == 1#1)
      (fun k => (CrossbarOut.ofQ
          (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).s.b.valid == 1#1 &&
        (xTr k).s.bready == 1#1)
      (fun k => by rw [hXOut k]) t
    rw [hC1, hC2, hXSt t]; exact hCons.2.2.2
  · have hC1 := countHandshakes_congr_cc
      (fun k => (xTr k).s.w.valid == 1#1 &&
        (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.s.wready == 1#1)
      (fun k => (xTr k).s.w.valid == 1#1 &&
        (CrossbarOut.ofQ
          (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).s.wready == 1#1)
      (fun k => by rw [hXOut k]) t
    have hC2 := countHandshakes_congr_cc
      (fun k => (xTr k).s.w.valid == 1#1 &&
        (adapterCrossbarStateAt adapterCrossbarResetState tr k).xbar.wr.sWCtl.w_drop_reg == 1#1)
      (fun k => (xTr k).s.w.valid == 1#1 &&
        (CrossbarState.ofQ
          (qCrossbar.stateAt crossbarResetState.toQ
            (fun i => (xTr i).toQ) k)).wr.sWCtl.w_drop_reg == 1#1)
      (fun k => by rw [hXSt k]) t
    have hC3 := countHandshakes_congr_cc
      (fun k => (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.m0.w.valid == 1#1 &&
        (xTr k).m0.wready == 1#1)
      (fun k => (CrossbarOut.ofQ
          (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).m0.w.valid == 1#1 &&
        (xTr k).m0.wready == 1#1)
      (fun k => by rw [hXOut k]) t
    have hC4 := countHandshakes_congr_cc
      (fun k => (adapterCrossbarOutAt adapterCrossbarResetState tr k).xbarOut.m1.w.valid == 1#1 &&
        (xTr k).m1.wready == 1#1)
      (fun k => (CrossbarOut.ofQ
          (qCrossbar.outAt crossbarResetState.toQ (fun i => (xTr i).toQ) k)).m1.w.valid == 1#1 &&
        (xTr k).m1.wready == 1#1)
      (fun k => by rw [hXOut k]) t
    rw [hC1, hC2, hC3, hC4, hXSt t]; exact hMW.2.2.2.2.2

private def bwMkIn (mv : BitVec 1) (addr wdata : BitVec 32) (ws : BitVec 4)
    (m0rv m1bv : BitVec 1) : AdapterCrossbarIn :=
  { resetn := 1#1
  , mem := { mem_valid := mv, mem_instr := 0#1, mem_addr := addr,
             mem_wdata := wdata, mem_wstrb := ws }
  , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 },
            arready := 1#1, r := { data := 0xCAFEBABE#32, resp := 0#2, valid := m0rv } }
  , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := m1bv },
            arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }

private def bwTr (k : Nat) : AdapterCrossbarIn :=
  if k == 0 then bwMkIn 0#1 0#32 0#32 0#4 0#1 0#1
  else if k ≤ 3 then bwMkIn 1#1 0x40000000#32 0#32 0#4 0#1 0#1
  else if k == 4 then bwMkIn 1#1 0x40000000#32 0#32 0#4 1#1 0#1
  else if k ≤ 6 then bwMkIn 1#1 0x40000000#32 0#32 0#4 0#1 0#1
  else if k == 7 then bwMkIn 0#1 0#32 0#32 0#4 0#1 0#1
  else if k ≤ 11 then bwMkIn 1#1 0x60000000#32 0xDEADBEEF#32 0xF#4 0#1 0#1
  else if k == 12 then bwMkIn 1#1 0x60000000#32 0xDEADBEEF#32 0xF#4 0#1 1#1
  else if k ≤ 14 then bwMkIn 1#1 0x60000000#32 0xDEADBEEF#32 0xF#4 0#1 0#1
  else bwMkIn 0#1 0#32 0#32 0#4 0#1 0#1

private def bwV0 : QVec (BitVec 1) 32 := QVec.replicate 32 0#1
private def bwVS1 : QVec (BitVec 1) 32 := bwV0.modify 0 (fun _ => 1#1)

private def bwMkRd (saSt saAr saAv saRc : BitVec 1) (wr rd : BitVec 6) (rv mr sv : BitVec 1)
    (sd : BitVec 32) (w0 r0 : BitVec 6) (g0 ar0 av0 : BitVec 1) (a0 a1 : BitVec 32) :
    CrossbarRdState :=
  { sAddr := { state_reg := saSt, s_axil_aready_reg := saAr, m_select_reg := 0#1,
               m_axil_avalid_reg := saAv, m_decerr_reg := 0#1, m_rc_valid_reg := saRc }
  , sFifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_select := bwV0,
               fifo_decerr := bwV0, fifo_rd_select_reg := 0#1, fifo_rd_decerr_reg := 0#1,
               fifo_rd_valid_reg := rv, fifo_half_full_reg := 0#1 }
  , sReg  := { m_axil_rready_reg := mr, s_axil_rdata_reg := sd, s_axil_rresp_reg := 0#2,
               s_axil_rvalid_reg := sv, temp_s_axil_rdata_reg := 0#32,
               temp_s_axil_rresp_reg := 0#2, temp_s_axil_rvalid_reg := 0#1 }
  , m0    := { fifo := { fifo_wr_ptr_reg := w0, fifo_rd_ptr_reg := r0, fifo_half_full_reg := 0#1 }
             , arb  := { grant_reg := g0, grant_valid_reg := g0, grant_encoded_reg := 0#1 }
             , reg  := { s_axil_aready_reg := ar0, m_axil_aaddr_reg := a0,
                         m_axil_aprot_reg := 0#3, m_axil_avalid_reg := av0 } }
  , m1    := { fifo := { fifo_wr_ptr_reg := 0#6, fifo_rd_ptr_reg := 0#6,
                         fifo_half_full_reg := 0#1 }
             , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
             , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a1,
                         m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 } } }

private def bwMkWrM (wr rd : BitVec 6) (g wv wn ar av : BitVec 1) (aa : BitVec 32)
    (wmv : BitVec 1) (wd : BitVec 32) (ws : BitVec 4) : CrossbarWrMasterState :=
  { fifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_half_full_reg := 0#1 }
  , wCtl := { w_select_reg := 0#1, w_select_valid_reg := wv, w_select_new_reg := wn }
  , arb  := { grant_reg := g, grant_valid_reg := g, grant_encoded_reg := 0#1 }
  , reg  :=
      { aw := { s_axil_aready_reg := ar, m_axil_aaddr_reg := aa,
                m_axil_aprot_reg := 0#3, m_axil_avalid_reg := av }
      , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wd, m_axil_wstrb_reg := ws,
                m_axil_wvalid_reg := wmv, temp_m_axil_wdata_reg := 0#32,
                temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } } }

private def bwMkWr (saSt saAr saSel saAv saWc saRc : BitVec 1) (wr rd : BitVec 6)
    (rsel rv : BitVec 1) (vs : QVec (BitVec 1) 32) (sws swv bm bv : BitVec 1)
    (m0 m1 : CrossbarWrMasterState) : CrossbarWrState :=
  { sAddr := { state_reg := saSt, s_axil_aready_reg := saAr, m_select_reg := saSel,
               m_axil_avalid_reg := saAv, m_decerr_reg := 0#1,
               m_wc_valid_reg := saWc, m_rc_valid_reg := saRc }
  , sFifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_select := vs,
               fifo_decerr := bwV0, fifo_rd_select_reg := rsel, fifo_rd_decerr_reg := 0#1,
               fifo_rd_valid_reg := rv, fifo_half_full_reg := 0#1 }
  , sWCtl := { w_select_reg := sws, w_drop_reg := 0#1, w_select_valid_reg := swv }
  , sReg  := { m_axil_bready_reg := bm, s_axil_bresp_reg := 0#2, s_axil_bvalid_reg := bv }
  , m0 := m0, m1 := m1 }

private def bwWrIdl0 : CrossbarWrState :=
  bwMkWr 0#1 0#1 0#1 0#1 0#1 0#1 0#6 0#6 0#1 0#1 bwV0 0#1 0#1 1#1 0#1
    (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
    (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)

private def bwWrIdl4 : CrossbarWrState :=
  bwMkWr 0#1 0#1 0#1 0#1 0#1 0#1 0#6 0#6 0#1 0#1 bwV0 0#1 0#1 1#1 0#1
    (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0#32 0#4)
    (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0#32 0#4)

private def bwRdDone6 : CrossbarRdState :=
  bwMkRd 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 0#1 0xCAFEBABE#32 1#6 1#6 0#1 1#1 0#1
    0x40000000#32 0x40000000#32

private def bwRdIdl0 : CrossbarRdState :=
  bwMkRd 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 0#1 0xCAFEBABE#32 1#6 1#6 0#1 1#1 0#1 0#32 0#32

private def bwRdIdl6 : CrossbarRdState :=
  bwMkRd 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 0#1 0xCAFEBABE#32 1#6 1#6 0#1 1#1 0#1
    0x60000000#32 0x60000000#32

private def bwWrFin0 : CrossbarWrState :=
  bwMkWr 0#1 0#1 1#1 0#1 0#1 0#1 1#6 1#6 1#1 0#1 bwVS1 1#1 0#1 1#1 0#1
    (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
    (bwMkWrM 1#6 1#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)

private def bwExp : Nat → AdapterCrossbarState
  | 0  => adapterCrossbarResetState
  | 1  => { adapter := adapterIdleState
          , xbar := { wr := bwWrIdl0
                    , rd := bwMkRd 0#1 0#1 0#1 0#1 0#6 0#6 0#1 1#1 0#1 0#32
                              0#6 0#6 0#1 1#1 0#1 0#32 0#32 } }
  | 2  => { adapter := adapterIdleState
          , xbar := { wr := bwWrIdl4
                    , rd := bwMkRd 1#1 0#1 1#1 1#1 0#6 0#6 0#1 1#1 0#1 0xCAFEBABE#32
                              0#6 0#6 0#1 1#1 0#1 0x40000000#32 0x40000000#32 } }
  | 3  => { adapter := adapterIdleState
          , xbar := { wr := bwWrIdl4
                    , rd := bwMkRd 1#1 0#1 1#1 0#1 1#6 0#6 0#1 1#1 0#1 0xCAFEBABE#32
                              0#6 0#6 1#1 1#1 0#1 0x40000000#32 0x40000000#32 } }
  | 4  => { adapter := adapterIdleState
          , xbar := { wr := bwWrIdl4
                    , rd := bwMkRd 0#1 1#1 0#1 0#1 1#6 1#6 1#1 1#1 0#1 0xCAFEBABE#32
                              1#6 0#6 0#1 0#1 1#1 0x40000000#32 0x40000000#32 } }
  | 5  => { adapter := { adapterIdleState with ack_arvalid := 1#1 }
          , xbar := { wr := bwWrIdl4
                    , rd := bwMkRd 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 1#1 0xCAFEBABE#32
                              1#6 1#6 0#1 1#1 0#1 0x40000000#32 0x40000000#32 } }
  | 6  => { adapter := { adapterIdleState with ack_arvalid := 1#1, mem_ready_reg := 1#1 }
          , xbar := { wr := bwWrIdl4, rd := bwRdDone6 } }
  | 7  => { adapter := { adapterIdleState with ack_arvalid := 1#1, xfer_done := 1#1 }
          , xbar := { wr := bwWrIdl4, rd := bwRdDone6 } }
  | 8  => { adapter := adapterIdleState, xbar := { wr := bwWrIdl0, rd := bwRdIdl0 } }
  | 9  => { adapter := adapterIdleState
          , xbar := { wr := bwMkWr 1#1 0#1 1#1 1#1 1#1 1#1 0#6 0#6 0#1 0#1 bwV0 0#1 0#1 1#1 0#1
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                    , rd := bwRdIdl6 } }
  | 10 => { adapter := adapterIdleState
          , xbar := { wr := bwMkWr 1#1 0#1 1#1 1#1 0#1 0#1 1#6 0#6 0#1 0#1 bwVS1 1#1 1#1 1#1 0#1
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                              (bwMkWrM 0#6 0#6 1#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                    , rd := bwRdIdl6 } }
  | 11 => { adapter := adapterIdleState
          , xbar := { wr := bwMkWr 0#1 1#1 1#1 0#1 0#1 0#1 1#6 1#6 1#1 1#1 bwVS1 1#1 1#1 1#1 0#1
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                              (bwMkWrM 1#6 0#6 0#1 1#1 0#1 0#1 1#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                    , rd := bwRdIdl6 } }
  | 12 => { adapter := { adapterIdleState with ack_awvalid := 1#1, ack_wvalid := 1#1 }
          , xbar := { wr := bwMkWr 0#1 0#1 1#1 0#1 0#1 0#1 1#6 1#6 1#1 1#1 bwVS1 1#1 0#1 1#1 0#1
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                              (bwMkWrM 1#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 1#1 0xDEADBEEF#32 0xF#4)
                    , rd := bwRdIdl6 } }
  | 13 => { adapter := { adapterIdleState with ack_awvalid := 1#1, ack_wvalid := 1#1 }
          , xbar := { wr := bwMkWr 0#1 0#1 1#1 0#1 0#1 0#1 1#6 1#6 1#1 0#1 bwVS1 1#1 0#1 0#1 1#1
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                              (bwMkWrM 1#6 1#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                    , rd := bwRdIdl6 } }
  | 14 => { adapter := { ack_awvalid := 1#1, ack_arvalid := 0#1, ack_wvalid := 1#1,
                         xfer_done := 0#1, mem_ready_reg := 1#1 }
          , xbar := { wr := bwMkWr 0#1 0#1 1#1 0#1 0#1 0#1 1#6 1#6 1#1 0#1 bwVS1 1#1 0#1 1#1 0#1
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                              (bwMkWrM 1#6 1#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                    , rd := bwRdIdl6 } }
  | 15 => { adapter := { ack_awvalid := 1#1, ack_arvalid := 0#1, ack_wvalid := 1#1,
                         xfer_done := 1#1, mem_ready_reg := 0#1 }
          , xbar := { wr := bwMkWr 0#1 0#1 1#1 0#1 0#1 0#1 1#6 1#6 1#1 0#1 bwVS1 1#1 0#1 1#1 0#1
                              (bwMkWrM 0#6 0#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                              (bwMkWrM 1#6 1#6 0#1 0#1 1#1 1#1 0#1
                                0x60000000#32 0#1 0xDEADBEEF#32 0xF#4)
                    , rd := bwRdIdl6 } }
  | _  => { adapter := adapterIdleState, xbar := { wr := bwWrFin0, rd := bwRdIdl0 } }

private theorem bwGround :
    ((0#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
    ((0#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
    ((1#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
    ((1#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
    ((1#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
    ((1#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
    ((0#6 : BitVec 6).extractLsb' 0 5).toNat = 0 ∧
    inPeriWindow 0x40000000#32 = true ∧ inMemWindow 0x40000000#32 = false ∧
    inPeriWindow 0x60000000#32 = false ∧ inMemWindow 0x60000000#32 = true ∧
    inPeriWindow 0#32 = false ∧ inMemWindow 0#32 = false := by decide

private theorem bwMkEq {a1 a2 : PicoAxilAdapterState} {w1 w2 : CrossbarWrState}
    {r1 r2 : CrossbarRdState} (h1 : a1 = a2) (h2 : w1 = w2) (h3 : r1 = r2) :
    ({ adapter := a1, xbar := { wr := w1, rd := r1 } } : AdapterCrossbarState) =
    { adapter := a2, xbar := { wr := w2, rd := r2 } } := by rw [h1, h2, h3]

private theorem bwStep_lo (m : Nat) (hm : m < 8) :
    (stepAdapterCrossbar (bwExp m) (bwTr m)).1 = bwExp (m + 1) := by
  have hStep := congrArg Prod.fst (stepAdapterCrossbar_eq (bwExp m) (bwTr m))
  have hAx := adapterAxiReqOf_eq (bwExp m).adapter (bwTr m).mem
  have hG := bwGround
  have hMod0 : bwV0.modify 0 (fun _ => 0#1) = bwV0 := rfl
  rw [hStep]; dsimp only; dsimp only [coupledXbarIn]; simp only [hAx]
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (refine bwMkEq ?_ ?_ ?_
   · dsimp only [crossbarStepSpec, crossbarRdStepSpec, crossbarWrStepSpec,
       crossbarRdMasterSpec, crossbarWrMasterSpec, crossbarAddrRdSpec, crossbarAddrWrSpec,
       bSimpleSliceSpec, rSkidSliceEco13Spec, combineCrossbarOut, crossbarInToRd,
       crossbarInToWr, adapterStepSpec, adapterCrossbarResetState, adapterIdleState,
       crossbarResetState, crossbarRdResetState, crossbarWrResetState,
       crossbarRdMasterResetState, crossbarWrMasterResetState, wrMasterWResetState,
       slaveRespFifoResetState, masterFifoResetState, bwExp, bwTr, bwMkIn, bwMkRd, bwMkWr,
       bwMkWrM, bwWrIdl0, bwWrIdl4, bwRdDone6, bwRdIdl0]; rfl
   · dsimp only [crossbarStepSpec, crossbarWrStepSpec, crossbarWrMasterSpec,
       crossbarAddrWrSpec, slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec,
       addrSimpleSliceSpec, bSimpleSliceSpec, wSkidSliceSpec, crossbarInToWr,
       adapterCrossbarResetState, adapterIdleState, crossbarResetState, crossbarWrResetState,
       crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
       masterFifoResetState, bwExp, bwTr, bwMkIn, bwMkWr, bwMkWrM, bwWrIdl0, bwWrIdl4]
     simp only [hG, hMod0]; rfl
   · dsimp only [crossbarStepSpec, crossbarRdStepSpec, crossbarRdMasterSpec,
       crossbarAddrRdSpec, slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec,
       addrSimpleSliceSpec, rSkidSliceEco13Spec, crossbarInToRd,
       adapterCrossbarResetState, adapterIdleState, crossbarResetState, crossbarRdResetState,
       crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState,
       bwExp, bwTr, bwMkIn, bwMkRd, bwRdDone6, bwRdIdl0]
     simp only [hG, hMod0]; rfl)

private theorem bwStep_hi (m : Nat) (hm : 8 ≤ m ∧ m < 16) :
    (stepAdapterCrossbar (bwExp m) (bwTr m)).1 = bwExp (m + 1) := by
  have hStep := congrArg Prod.fst (stepAdapterCrossbar_eq (bwExp m) (bwTr m))
  have hAx := adapterAxiReqOf_eq (bwExp m).adapter (bwTr m).mem
  have hG := bwGround
  have hMod0 : bwV0.modify 0 (fun _ => 0#1) = bwV0 := rfl
  rw [hStep]; dsimp only; dsimp only [coupledXbarIn]; simp only [hAx]
  rcases (show m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (refine bwMkEq ?_ ?_ ?_
   · dsimp only [crossbarStepSpec, crossbarRdStepSpec, crossbarWrStepSpec,
       crossbarRdMasterSpec, crossbarWrMasterSpec, crossbarAddrRdSpec, crossbarAddrWrSpec,
       bSimpleSliceSpec, rSkidSliceEco13Spec, combineCrossbarOut, crossbarInToRd,
       crossbarInToWr, adapterStepSpec, adapterIdleState, bwExp, bwTr, bwMkIn, bwMkRd, bwMkWr,
       bwMkWrM, bwWrIdl0, bwRdIdl0, bwRdIdl6, bwWrFin0]; rfl
   · dsimp only [crossbarStepSpec, crossbarWrStepSpec, crossbarWrMasterSpec,
       crossbarAddrWrSpec, slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec,
       addrSimpleSliceSpec, bSimpleSliceSpec, wSkidSliceSpec, crossbarInToWr,
       adapterIdleState, bwExp, bwTr, bwMkIn, bwMkWr, bwMkWrM, bwWrIdl0, bwWrFin0]
     simp only [hG, hMod0]; rfl
   · dsimp only [crossbarStepSpec, crossbarRdStepSpec, crossbarRdMasterSpec,
       crossbarAddrRdSpec, slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec,
       addrSimpleSliceSpec, rSkidSliceEco13Spec, crossbarInToRd,
       adapterIdleState, bwExp, bwTr, bwMkIn, bwMkRd, bwRdIdl0, bwRdIdl6]
     simp only [hG]; rfl)

private theorem bwStep_idle (m : Nat) (hm : 16 ≤ m) :
    (stepAdapterCrossbar (bwExp m) (bwTr m)).1 = bwExp (m + 1) := by
  have hStep := congrArg Prod.fst (stepAdapterCrossbar_eq (bwExp m) (bwTr m))
  have hAx := adapterAxiReqOf_eq (bwExp m).adapter (bwTr m).mem
  have hG := bwGround
  rw [hStep]; dsimp only; dsimp only [coupledXbarIn]; simp only [hAx]
  have hIn : bwTr m = bwMkIn 0#1 0#32 0#32 0#4 0#1 0#1 := by
    simp [bwTr, show m ≠ 0 by omega, show ¬(m ≤ 3) by omega, show m ≠ 4 by omega,
      show ¬(m ≤ 6) by omega, show m ≠ 7 by omega, show ¬(m ≤ 11) by omega,
      show m ≠ 12 by omega, show ¬(m ≤ 14) by omega]
  have hExpM : bwExp m =
      { adapter := adapterIdleState, xbar := { wr := bwWrFin0, rd := bwRdIdl0 } } := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [Nat.add_comm]; rfl
  have hExpS : bwExp (m + 1) =
      { adapter := adapterIdleState, xbar := { wr := bwWrFin0, rd := bwRdIdl0 } } := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [show 16 + d + 1 = d + 17 by omega]; rfl
  rw [hIn, hExpM, hExpS]
  refine bwMkEq ?_ ?_ ?_
  · dsimp only [crossbarStepSpec, crossbarRdStepSpec, crossbarWrStepSpec,
      crossbarRdMasterSpec, crossbarWrMasterSpec, crossbarAddrRdSpec, crossbarAddrWrSpec,
      bSimpleSliceSpec, rSkidSliceEco13Spec, combineCrossbarOut, crossbarInToRd,
      crossbarInToWr, adapterStepSpec, adapterIdleState, bwMkIn, bwMkRd, bwMkWr, bwMkWrM,
      bwRdIdl0, bwWrFin0]; rfl
  · dsimp only [crossbarStepSpec, crossbarWrStepSpec, crossbarWrMasterSpec,
      crossbarAddrWrSpec, slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec,
      addrSimpleSliceSpec, bSimpleSliceSpec, wSkidSliceSpec, crossbarInToWr,
      adapterIdleState, bwMkIn, bwMkWr, bwMkWrM, bwWrFin0]
    simp only [hG]; rfl
  · dsimp only [crossbarStepSpec, crossbarRdStepSpec, crossbarRdMasterSpec,
      crossbarAddrRdSpec, slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec,
      addrSimpleSliceSpec, rSkidSliceEco13Spec, crossbarInToRd,
      adapterIdleState, bwMkIn, bwMkRd, bwRdIdl0]
    simp only [hG]; rfl

/-- **Concrete Closed-Loop Non-Vacuity Witness (`<= std3`)**:
Executes a real mixed sequence on `stepAdapterCrossbar` from `adapterCrossbarResetState`:
idle (`k = 0`, `s.rready = 0`) → mapped read (`k = 1..6`, `0x4000_0000` → `m0`, `s.rready = 1`,
returns `0xCAFEBABE`, `mem_ready = 1` at `k = 6`) → release idle (`k = 7`, `s.rready = 0`) →
mapped write (`k = 8..14`, `0x6000_0000` → `m1`, **`s.rready = 0` throughout!**, `W = 0xDEADBEEF`,
`mem_ready = 1` at `k = 14`) → release idle (`k = 15`, `s.rready = 0`) → steady idle (`k ≥ 16`),
instantiating EVERY hypothesis of `CoupledFabricContract` and verifying non-vacuity of both
`qPicoAxilAdapter_satisfies_noEco13Backpressure` and
`qAdapterCrossbar_discharges_single_outstanding_immunity`! -/
theorem qAdapterCrossbar_bridge_nonvacuous :
    let mkIn (mv : BitVec 1) (addr wdata : BitVec 32) (ws : BitVec 4)
        (m0rv m1bv : BitVec 1) : AdapterCrossbarIn :=
      { resetn := 1#1
      , mem := { mem_valid := mv, mem_instr := 0#1, mem_addr := addr,
                 mem_wdata := wdata, mem_wstrb := ws }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 },
                arready := 1#1, r := { data := 0xCAFEBABE#32, resp := 0#2, valid := m0rv } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := m1bv },
                arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let tr : Nat → AdapterCrossbarIn := fun k =>
      if k == 0 then mkIn 0#1 0#32 0#32 0#4 0#1 0#1
      else if k ≤ 3 then mkIn 1#1 0x40000000#32 0#32 0#4 0#1 0#1
      else if k == 4 then mkIn 1#1 0x40000000#32 0#32 0#4 1#1 0#1
      else if k ≤ 6 then mkIn 1#1 0x40000000#32 0#32 0#4 0#1 0#1
      else if k == 7 then mkIn 0#1 0#32 0#32 0#4 0#1 0#1
      else if k ≤ 11 then mkIn 1#1 0x60000000#32 0xDEADBEEF#32 0xF#4 0#1 0#1
      else if k == 12 then mkIn 1#1 0x60000000#32 0xDEADBEEF#32 0xF#4 0#1 1#1
      else if k ≤ 14 then mkIn 1#1 0x60000000#32 0xDEADBEEF#32 0xF#4 0#1 0#1
      else mkIn 0#1 0#32 0#32 0#4 0#1 0#1
    let st (k : Nat) := adapterCrossbarStateAt adapterCrossbarResetState tr k
    let out (k : Nat) := adapterCrossbarOutAt adapterCrossbarResetState tr k
    CoupledFabricContract tr ∧
    (coupledXbarTr tr 0).s.rready = 0#1 ∧
    (coupledXbarTr tr 10).s.rready = 0#1 ∧
    (out 4).xbarOut.s.arready = 1#1 ∧
    (out 5).xbarOut.s.r = { data := 0xCAFEBABE#32, resp := 0#2, valid := 1#1 } ∧
    (out 6).adapterOut.mem.mem_ready = 1#1 ∧
    (out 11).xbarOut.s.awready = 1#1 ∧
    (out 11).xbarOut.s.wready = 1#1 ∧
    (out 13).xbarOut.s.b = { resp := 0#2, valid := 1#1 } ∧
    (out 14).adapterOut.mem.mem_ready = 1#1 ∧
    ∀ t, rdNoEco13Backpressure (st t).xbar.rd.sReg (coupledXbarTr tr t).s.rready := by
  intro mkIn tr st out
  have hTrEq : tr = bwTr := rfl
  have hRun : ∀ k, adapterCrossbarStateAt adapterCrossbarResetState bwTr k = bwExp k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      change (stepAdapterCrossbar (adapterCrossbarStateAt adapterCrossbarResetState bwTr m)
        (bwTr m)).1 = bwExp (m + 1)
      rw [ih]
      by_cases h8 : m < 8
      · exact bwStep_lo m h8
      · by_cases h16 : m < 16
        · exact bwStep_hi m ⟨by omega, h16⟩
        · exact bwStep_idle m (by omega)
  have hOutEq : ∀ k, out k =
      let xIn := coupledXbarIn (bwExp k) (bwTr k)
      let xOut := (crossbarStepSpec (bwExp k).xbar xIn).2
      let aIn : PicoAxilAdapterIn :=
        { resetn := (bwTr k).resetn, mem_axi_awready := xOut.s.awready,
          mem_axi_wready := xOut.s.wready, mem_axi_bvalid := xOut.s.b.valid,
          mem_axi_arready := xOut.s.arready, mem_axi_rvalid := xOut.s.r.valid,
          mem_axi_rdata := xOut.s.r.data, mem := (bwTr k).mem }
      { adapterOut := (adapterStepSpec (bwExp k).adapter aIn).2, xbarOut := xOut } := by
    intro k
    have hS := congrArg Prod.snd
      (stepAdapterCrossbar_eq (adapterCrossbarStateAt adapterCrossbarResetState bwTr k) (bwTr k))
    change (stepAdapterCrossbar (adapterCrossbarStateAt adapterCrossbarResetState bwTr k)
      (bwTr k)).2 = _
    rw [hS, hRun k]; rfl
  have hTr16 : ∀ k, ¬(k < 16) → bwTr k = bwMkIn 0#1 0#32 0#32 0#4 0#1 0#1 := by
    intro k hk
    simp [bwTr, show k ≠ 0 by omega, show ¬(k ≤ 3) by omega, show k ≠ 4 by omega,
      show ¬(k ≤ 6) by omega, show k ≠ 7 by omega, show ¬(k ≤ 11) by omega,
      show k ≠ 12 by omega, show ¬(k ≤ 14) by omega]
  have hContract : CoupledFabricContract bwTr := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp only [bwTr]; repeat (first | rfl | split)
    · intro k; dsimp only; rw [hRun k]
      by_cases hk : k < 16
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
            k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [bwExp, bwTr, bwMkIn, adapterCrossbarResetState, adapterIdleState]
         intro h1 h2
         first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide))
      · rw [hTr16 k hk]; intro h; exact absurd h (by decide)
    · intro k; dsimp only; rw [hRun k]
      by_cases hk : k < 16
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
            k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [bwExp, bwTr, bwMkIn, adapterCrossbarResetState, adapterIdleState]; decide)
      · rw [hTr16 (k + 1) (by omega)]; intro _; rfl
    · intro k; dsimp only; rw [hRun k]
      by_cases hk : k < 16
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
            k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [bwExp, bwTr, bwMkIn, bwMkRd, adapterCrossbarResetState, crossbarResetState,
           crossbarRdResetState, crossbarRdMasterResetState, masterFifoResetState,
           bwRdDone6, bwRdIdl0, bwRdIdl6]; decide)
      · rw [hTr16 k hk]; intro _; rfl
    · intro k _; dsimp only [bwTr]; repeat (first | rfl | split)
    · intro k _; dsimp only [bwTr]; repeat (first | rfl | split)
    · intro k; dsimp only; rw [hRun k]
      by_cases hk : k < 16
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
            k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [bwExp, bwTr, bwMkIn, bwMkWr, bwMkWrM, adapterCrossbarResetState,
           crossbarResetState, crossbarWrResetState, crossbarWrMasterResetState,
           masterFifoResetState, bwWrIdl0, bwWrIdl4, bwWrFin0]; decide)
      · rw [hTr16 k hk]; intro _; rfl
  refine ⟨hContract,
    by dsimp only [coupledXbarTr, coupledXbarIn]; rw [hTrEq, hRun 0, adapterAxiReqOf_eq]; rfl,
    by dsimp only [coupledXbarTr, coupledXbarIn]; rw [hTrEq, hRun 10, adapterAxiReqOf_eq]; rfl,
    by rw [hOutEq 4]; rfl, by rw [hOutEq 5]; rfl, by rw [hOutEq 6]; rfl,
    by rw [hOutEq 11]; rfl, by rw [hOutEq 11]; rfl, by rw [hOutEq 13]; rfl,
    by rw [hOutEq 14]; rfl,
    fun t => (qPicoAxilAdapter_satisfies_noEco13Backpressure bwTr hContract t).2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.AdapterCrossbarBridge
