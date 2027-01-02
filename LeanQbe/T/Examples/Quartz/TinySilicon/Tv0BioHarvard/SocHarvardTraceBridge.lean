/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Auditor-Facing Multi-Cycle Trace Bridge, Closed-Loop SRAM Transfer & Master Silicon Certificate
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge`)

Pure Tier-0, ISA-free, solver-free, strictly `<= std3` (`0` `sorry`, `0` warnings, `#assert_std3`
on every public theorem) auditor-facing specification and post-P&R silicon trace bridge for the
**`TV0Bio-Harvard`** (`tt_um_tv0bio_harvard`) `4×2` Tiny Tapeout flagship (`50`-bit inputs = `18`
TT pads + `32` SRAM `A_DOUT`, `1,264` Pure-FFs = `171` AON + `1,093` clock-gated behind 1-level
`sg13g2_lgcp_1` ICGs, `104`-bit boundary outputs = `24` TT pads + `80` foundry
`RM_IHPSG13_1P_256x32` pins):
1. **Multi-Cycle `104`-Bit Boundary Trace Equivalence (`tv0BioHarvard_silicon_traceEquiv`).**
2. **Closed-Loop Foundry SRAM Coupling Transfer (`tv0BioHarvard_silicon_sram_coupled_equiv`):**
   couples `qTv0BioHarvardSoc` and post-P&R `siliconStep` against `SramModel.ihpSram1pStep`
   (`IhpSram1pState 8 32`) proving identical SRAM arrays, identical `A_DOUT`, identical `24` TT
   pads, and `StatesRelated` logic states across arbitrary external input streams!
3. **Post-P&R Silicon Safety Transfer Theorems (at EVERY cycle `t : Nat`):**
   - `tv0BioHarvard_silicon_rst_releases_uio` (**Silicon T2a**)
   - `tv0BioHarvard_silicon_dis_releases_uio` (**Silicon T2b**)
   - `tv0BioHarvard_silicon_sram_pins_ok` (**Silicon Foundry SRAM `A_DLY=1`, BIST=`0` Contract**)
   - `tv0BioHarvard_silicon_flash_read_only` (**Silicon T4** — Stock-QSPI `00` & Safe-Boot `11`).
4. **Master Auditor Certificate (`Tv0BioHarvardSiliconCert`, `mkTv0BioHarvardSiliconCert`,
   `mkTv0BioHarvardIhpSiliconCert`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge

open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard

@[expose] public section

/-! ## 1. Multi-Cycle Silicon Evaluators (`1,264` Pure-FFs, `104`-Bit Boundary) -/

/-- Physical post-P&R silicon transition function type for `TV0Bio-Harvard`
(`1,264` FFs, `50`-bit TT+SRAM input, `104`-bit TT+SRAM boundary output). -/
abbrev Tv0HarvardSiliconStep : Type :=
  BitVec tv0HarvardSocStateTy.size → Tv0HarvardSocIn.qtype.interp →
    BitVec tv0HarvardSocStateTy.size × BitVec Tv0HarvardBoundaryOut.qtype.size

/-- Decode raw `104`-bit packed boundary vector back to `Tv0HarvardBoundaryOut`. -/
def decodeTv0HarvardOut (bits : BitVec Tv0HarvardBoundaryOut.qtype.size) : Tv0HarvardBoundaryOut :=
  Tv0HarvardBoundaryOut.ofQ (Tv0HarvardBoundaryOut.qtype.unpack bits)

theorem decodeTv0HarvardOut_boundaryPack (qOut : Tv0HarvardSocOut.qtype.interp) :
    decodeTv0HarvardOut (tv0HarvardBoundaryPack qOut) = (Tv0HarvardSocOut.ofQ qOut).toBoundary := by
  unfold decodeTv0HarvardOut tv0HarvardBoundaryPack
  rw [QType.unpack_pack]
  exact Tv0HarvardBoundaryOut.ofQ_toQ _

/-- Multi-cycle flip-flop trajectory of a post-P&R `TV0Bio-Harvard` silicon step function. -/
def tv0HarvardSiliconStateAt (siliconStep : Tv0HarvardSiliconStep)
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) :
    Nat → BitVec tv0HarvardSocStateTy.size
  | 0 => a0
  | k + 1 => (siliconStep (tv0HarvardSiliconStateAt siliconStep a0 inputs k) (inputs k).toQ).1

/-- Raw `104`-bit physical + SRAM boundary output vector at cycle `t`. -/
def tv0HarvardSiliconOutBitsAt (siliconStep : Tv0HarvardSiliconStep)
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat) :
    BitVec Tv0HarvardBoundaryOut.qtype.size :=
  (siliconStep (tv0HarvardSiliconStateAt siliconStep a0 inputs t) (inputs t).toQ).2

/-- Structured `Tv0HarvardBoundaryOut` at cycle `t`. -/
def tv0HarvardSiliconOutAt (siliconStep : Tv0HarvardSiliconStep)
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat) :
    Tv0HarvardBoundaryOut :=
  decodeTv0HarvardOut (tv0HarvardSiliconOutBitsAt siliconStep a0 inputs t)

/-! ## 2. Multi-Cycle Trace Equivalence & Closed-Loop Foundry SRAM Transfer (`<= std3`) -/

/-- Fixed-initial-state multi-cycle bisimulation across all `1,264` FFs and `104` boundary pins. -/
theorem tv0BioHarvard_silicon_traceEquiv_of_related
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0HarvardSocIn) :
    ∀ t : Nat,
      StatesRelated rmap invBit
        (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t)
        (tv0HarvardSiliconStateAt siliconStep a0 inputs t) ∧
      tv0HarvardBoundaryPack (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t) =
        tv0HarvardSiliconOutBitsAt siliconStep a0 inputs t ∧
      (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t)).toBoundary =
        tv0HarvardSiliconOutAt siliconStep a0 inputs t := by
  have hSt : ∀ t : Nat,
      StatesRelated rmap invBit
        (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t)
        (tv0HarvardSiliconStateAt siliconStep a0 inputs t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih => exact (hStep _ _ (inputs k).toQ trivial ih).1
  intro t
  have hOutBits :
      tv0HarvardBoundaryPack (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t) =
        tv0HarvardSiliconOutBitsAt siliconStep a0 inputs t :=
    (hStep _ _ (inputs t).toQ trivial (hSt t)).2
  refine ⟨hSt t, hOutBits, ?_⟩
  unfold tv0HarvardSiliconOutAt
  rw [← hOutBits, decodeTv0HarvardOut_boundaryPack]

/-- **Multi-Cycle Post-P&R Trace Equivalence (`tv0BioHarvard_silicon_traceEquiv`, `<= std3`):**
For EVERY arbitrary power-on bitvector `a0 : BitVec 1264`, there exists a matching Quartz state
`q0` such that across EVERY infinite input stream and EVERY cycle `t : Nat`, Quartz and post-P&R
silicon stay `RMap`-related and all `104` TT+SRAM boundary pins match bit-for-bit. -/
theorem tv0BioHarvard_silicon_traceEquiv
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (bij : BijectiveRMap tv0HarvardSocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0HarvardSocStateTy.size) :
    ∃ q0 : tv0HarvardSocStateTy.interp,
      StatesRelated rmap invBit q0 a0 ∧
      ∀ (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
        StatesRelated rmap invBit
          (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t)
          (tv0HarvardSiliconStateAt siliconStep a0 inputs t) ∧
        (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t)).toBoundary =
          tv0HarvardSiliconOutAt siliconStep a0 inputs t := by
  obtain ⟨q0, hInit⟩ := exists_related_quartzInit tv0BioHarvard_layout.2.2.2.1 bij invBit a0
  refine ⟨q0, hInit, fun inputs t => ?_⟩
  have hTr := tv0BioHarvard_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t
  exact ⟨hTr.1, hTr.2.2⟩

/-- Assemble a `Tv0HarvardSocIn` from `18`-bit external Tiny Tapeout pins and SRAM `A_DOUT`. -/
def mkCoupledIn (ext : Tv0SocIn) (sramDout : BitVec 32) : Tv0HarvardSocIn where
  ui_in     := ext.ui_in
  uio_in    := ext.uio_in
  ena       := ext.ena
  rst_n     := ext.rst_n
  sram_dout := sramDout

/-- Closed-loop `n`-cycle execution of Quartz `qTv0BioHarvardSoc` coupled with foundry
`RM_IHPSG13_1P_256x32` (`IhpSram1pState 8 32`). -/
def quartzSramCoupledRun (extSeq : Nat → Tv0SocIn) :
    Nat → tv0HarvardSocStateTy.interp × IhpSram1pState 8 32 →
      tv0HarvardSocStateTy.interp × IhpSram1pState 8 32
  | 0, cur => cur
  | k + 1, (qst, ram) =>
    let inp := mkCoupledIn (extSeq k) ram.dout
    let r := qTv0BioHarvardSoc.stepFn qst inp.toQ
    let b := (Tv0HarvardSocOut.ofQ r.2).toBoundary
    quartzSramCoupledRun extSeq k (r.1, ihpSram1pStep ram b.toSramFullPins.toIhpSram1pCmd)

/-- Closed-loop `n`-cycle execution of post-P&R `siliconStep` coupled with foundry
`RM_IHPSG13_1P_256x32` (`IhpSram1pState 8 32`). -/
def siliconSramCoupledRun (siliconStep : Tv0HarvardSiliconStep) (extSeq : Nat → Tv0SocIn) :
    Nat → BitVec tv0HarvardSocStateTy.size × IhpSram1pState 8 32 →
      BitVec tv0HarvardSocStateTy.size × IhpSram1pState 8 32
  | 0, cur => cur
  | k + 1, (ast, ram) =>
    let inp := mkCoupledIn (extSeq k) ram.dout
    let r := siliconStep ast inp.toQ
    let b := decodeTv0HarvardOut r.2
    siliconSramCoupledRun siliconStep extSeq k
      (r.1, ihpSram1pStep ram b.toSramFullPins.toIhpSram1pCmd)

/-- **Closed-Loop Foundry SRAM Transfer Theorem
(`tv0BioHarvard_silicon_sram_coupled_equiv`, `<= std3`):**
For EVERY arbitrary power-on logic state `a0`, EVERY initial SRAM array
`ram0 : IhpSram1pState 8 32`,
EVERY external Tiny Tapeout pad stream `extSeq`, and EVERY cycle `n : Nat`, closed-loop execution
of `qTv0BioHarvardSoc` and post-P&R `siliconStep` coupled with `RM_IHPSG13_1P_256x32` produce
**identical** SRAM states and `RMap`-related logic states! -/
theorem tv0BioHarvard_silicon_sram_coupled_equiv
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (extSeq : Nat → Tv0SocIn) (n : Nat)
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (ram0 : IhpSram1pState 8 32) (hInit : StatesRelated rmap invBit q0 a0) :
    let rQ := quartzSramCoupledRun extSeq n (q0, ram0)
    let rS := siliconSramCoupledRun siliconStep extSeq n (a0, ram0)
    StatesRelated rmap invBit rQ.1 rS.1 ∧ rQ.2 = rS.2 := by
  induction n generalizing q0 a0 ram0 with
  | zero => exact ⟨hInit, rfl⟩
  | succ k ih =>
    dsimp only [quartzSramCoupledRun, siliconSramCoupledRun]
    have h1 := hStep q0 a0 (mkCoupledIn (extSeq k) ram0.dout).toQ trivial hInit
    have hB : (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn q0
        (mkCoupledIn (extSeq k) ram0.dout).toQ).2).toBoundary =
        decodeTv0HarvardOut (siliconStep a0 (mkCoupledIn (extSeq k) ram0.dout).toQ).2 := by
      rw [← h1.2, decodeTv0HarvardOut_boundaryPack]; rfl
    rw [← hB]
    exact ih _ _ _ h1.1

/-! ## 3. Direct Post-P&R Silicon Safety Transfer Theorems (T2, T4, Foundry SRAM) -/

/-- **Silicon Theorem T2a (`<= std3`, B2):**
Whenever the synchronized reset state holds (`tv0HRstSyncQ = 0#1`, entered asynchronously via
`RESET_B = rst_n` or on the cycle after `rst_n = 0#1`), silicon releases `uio_oe = 0`,
`uio_out = 0`, and suppresses SRAM write/read (`sram_wen = 0`, `sram_ren = 0`). -/
theorem tv0BioHarvard_silicon_rst_releases_uio
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRstSync : tv0HRstSyncQ (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 0#1) :
    let out := tv0HarvardSiliconOutAt siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 ∧ out.sram_wen = 0#1 ∧ out.sram_ren = 0#1 := by
  have hOutEq := (tv0BioHarvard_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t).2.2
  dsimp only
  rw [← hOutEq]
  have hR := tv0BioHarvard_rst_releases_uio
    (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hRstSync
  exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩

/-- **Silicon Theorem T2a-Next (`<= std3`, B2):** Any cycle with `rst_n = 0#1` unconditionally
drives `uio_oe = 0`, `uio_out = 0`, `sram_wen = 0`, `sram_ren = 0` on the following cycle
(and asynchronously in silicon via `RESET_B = rst_n`). -/
theorem tv0BioHarvard_silicon_rst_releases_uio_next
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (bij : BijectiveRMap tv0HarvardSocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 0#1) :
    let out := tv0HarvardSiliconOutAt siliconStep a0 inputs (t + 1)
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 ∧ out.sram_wen = 0#1 ∧ out.sram_ren = 0#1 := by
  obtain ⟨q0, hInit, _⟩ := tv0BioHarvard_silicon_traceEquiv bij hStep a0
  have hNext0 :
      tv0HRstSyncQ (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) (t + 1)) = 0#1 :=
    (tv0BioHarvard_async_rst_clears_state _ (inputs t) hRst).2
  exact tv0BioHarvard_silicon_rst_releases_uio hStep q0 a0 hInit inputs (t + 1) hNext0

/-- **Silicon Theorem T2b (`<= std3`):** Tile deselect `(inputs t).ena = 0#1` releases `uio_oe = 0`
and clears `uio_out = 0`. -/
theorem tv0BioHarvard_silicon_dis_releases_uio
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (bij : BijectiveRMap tv0HarvardSocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hDis : (inputs t).ena = 0#1) :
    let out := tv0HarvardSiliconOutAt siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 := by
  obtain ⟨q0, _, hTr⟩ := tv0BioHarvard_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  dsimp only
  rw [← hOutEq]
  exact tv0BioHarvard_dis_releases_uio
    (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hDis

/-- **Silicon Foundry SRAM Pin Contract (`<= std3`):** From EVERY arbitrary power-on state `a0`,
at EVERY cycle `t`, the post-P&R netlist unconditionally drives `A_DLY = 1#1` and disables all
BIST pins (`A_BIST_EN/MEN/WEN/REN = 0#1`) on `RM_IHPSG13_1P_256x32`. -/
theorem tv0BioHarvard_silicon_sram_pins_ok
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (bij : BijectiveRMap tv0HarvardSocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat) :
    IhpSram1pPinsOk (tv0HarvardSiliconOutAt siliconStep a0 inputs t).toSramFullPins := by
  obtain ⟨q0, _, hTr⟩ := tv0BioHarvard_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  rw [← hOutEq]
  exact (tv0BioHarvard_sram_pins_ok
    (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t)).1

/-- **Silicon Theorem T4 (`<= std3`):** In Stock QSPI Mode `00` or SRAM-free Safe-Boot Mode `11`
(`rst_n = 1`, `ena = 1`), active Flash `CS0#` (`uio_out[0] = 0#1`) implies strictly read-only
Flash (`isWrite = 0 ∧ rawActQ = 0`). -/
theorem tv0BioHarvard_silicon_flash_read_only
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRstSync : tv0HRstSyncQ (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 1#1)
    (hEna : (inputs t).ena = 1#1)
    (hMode0 : tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 0#2 ∨
              tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 3#2)
    (hCs : (tv0HarvardSiliconOutAt siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1) :
    let qst := QspiHarvardState.ofQ
      (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t).2.2.2.2.2.1
    qst.isWrite = 0#1 ∧ qst.rawActQ = 0#1 := by
  have hOutEq := (tv0BioHarvard_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t).2.2
  rw [← hOutEq] at hCs
  exact tv0BioHarvard_flash_read_only
    (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hRstSync hEna hMode0 hCs

/-! ## 4. Honest Synchronous + 1-Level ICG + 1-SRAM Modeling Assumptions & Master Certificate -/

/-- Explicit, honest synchronous-digital + 1-level ICG + 1-SRAM modeling boundary for
`TV0Bio-Harvard`. -/
structure Tv0BioHarvardAssumptions where
  singleRootClockAndIcgStaClean : Bool := true
  synchronizedInputs            : Bool := true
  pdkCellModelFaithful          : Bool := true
  sramBehavioralModelFaithful   : Bool := true
  blackboxMacroCount            : Nat  := 1
  icgStageDepth                 : Nat  := 1
  claimsPhysicalTamper          : Bool := false
  claimsPersistentNvmSecret     : Bool := false
  disclosures : List (String × String) :=
    [ ("CleanClockAndIcgSTA",
       "Root posedge clk + 1-level PDK ICGs (sg13g2_lgcp_1) meeting " ++
       "Split-OCV +/-10% setup/hold/CG STA.")
    , ("FoundrySramMacroModel",
       "1 cut blackbox macro (RM_IHPSG13_1P_256x32_c2_bm_bist) modeled by SramModel.ihpSram1pStep.")
    , ("SynchronizedInputs",
       "Async rst_n has 3-FF AON release sync; ui_in/uio_in have 2-FF syncs; QSPI/ena meet STA.")
    , ("NoPhysicalAnalogTamper",
       "Out of scope: analog/EMI/voltage/laser fault injection, power/EM SCA, physical tamper.")
    , ("NoPersistentNvmSecrets",
       "Out of scope: no on-chip NVM/OTP secret storage; " ++
       "external Quad Flash CS0# is read-only XIP.") ]
  deriving DecidableEq, Repr

def canonicalTv0BioHarvardAssumptions : Tv0BioHarvardAssumptions := {}

theorem canonicalTv0BioHarvardAssumptions_valid :
    canonicalTv0BioHarvardAssumptions.singleRootClockAndIcgStaClean = true ∧
    canonicalTv0BioHarvardAssumptions.synchronizedInputs = true ∧
    canonicalTv0BioHarvardAssumptions.pdkCellModelFaithful = true ∧
    canonicalTv0BioHarvardAssumptions.sramBehavioralModelFaithful = true ∧
    canonicalTv0BioHarvardAssumptions.blackboxMacroCount = 1 ∧
    canonicalTv0BioHarvardAssumptions.icgStageDepth = 1 ∧
    canonicalTv0BioHarvardAssumptions.claimsPhysicalTamper = false ∧
    canonicalTv0BioHarvardAssumptions.claimsPersistentNvmSecret = false ∧
    canonicalTv0BioHarvardAssumptions.disclosures.length = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Master auditor-facing post-P&R silicon correctness & safety certificate for **`TV0Bio-Harvard`**
(`1,264` Pure-FFs = `171` AON + `1,093` gated behind 1-level `sg13g2_lgcp_1` ICGs, `1` cut-blackbox
`RM_IHPSG13_1P_256x32` SRAM macro, `104` physical + SRAM boundary output pins). -/
structure Tv0BioHarvardSiliconCert
    (pdkAudit : Prop)
    (nlBs expectedSha256 vspBs : List UInt8)
    (w : ElabAigWire)
    (mutantProb : CecProb)
    (siliconStep : Tv0HarvardSiliconStep)
    (rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size)
    (invBit : Fin tv0HarvardSocStateTy.size → Bool) : Prop where
  pdkAuditOk : pdkAudit
  assumptionsOk : PropOf canonicalTv0BioHarvardAssumptions_valid
  nlSha256 : sha256Digest nlBs = expectedSha256
  layoutAndBijection :
    tv0HarvardSocStateTy.size = 1268 ∧
    tv0HarvardSocStateTy.hasNoPadding = true ∧
    Tv0HarvardSocIn.qtype.size = 50 ∧
    Tv0HarvardBoundaryOut.qtype.size = 104 ∧
    Nonempty (BijectiveRMap tv0HarvardSocStateTy.size rmap)
  stepEquiv :
    QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit
  byteSpanSat :
    ∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v
          (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))
  mutantNonEquiv : MiterNonEquiv mutantProb.toMiter
  traceEquiv :
    ∀ a0 : BitVec tv0HarvardSocStateTy.size,
      ∃ q0 : tv0HarvardSocStateTy.interp,
        StatesRelated rmap invBit q0 a0 ∧
        ∀ (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
          StatesRelated rmap invBit
            (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t)
            (tv0HarvardSiliconStateAt siliconStep a0 inputs t) ∧
          (Tv0HarvardSocOut.ofQ
            (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t)).toBoundary =
            tv0HarvardSiliconOutAt siliconStep a0 inputs t
  sramCoupledEquiv :
    ∀ (extSeq : Nat → Tv0SocIn) (n : Nat)
      (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
      (ram0 : IhpSram1pState 8 32),
      StatesRelated rmap invBit q0 a0 →
      let rQ := quartzSramCoupledRun extSeq n (q0, ram0)
      let rS := siliconSramCoupledRun siliconStep extSeq n (a0, ram0)
      StatesRelated rmap invBit rQ.1 rS.1 ∧ rQ.2 = rS.2
  rstReleasesUio :
    ∀ (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
      (inputs t).rst_n = 0#1 →
      let out := tv0HarvardSiliconOutAt siliconStep a0 inputs (t + 1)
      out.uio_oe = 0#8 ∧ out.uio_out = 0#8 ∧ out.sram_wen = 0#1 ∧ out.sram_ren = 0#1
  disReleasesUio :
    ∀ (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
      (inputs t).ena = 0#1 →
      let out := tv0HarvardSiliconOutAt siliconStep a0 inputs t
      out.uio_oe = 0#8 ∧ out.uio_out = 0#8
  sramPinsOk :
    ∀ (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
      IhpSram1pPinsOk (tv0HarvardSiliconOutAt siliconStep a0 inputs t).toSramFullPins

/-- Master Tier-0 (`<= std3`) constructor lifting any Zero-Gap (`cutBb := true`) witness tuple +
audited PDK bundle directly into `Tv0BioHarvardSiliconCert`. -/
theorem mkTv0BioHarvardSiliconCert
    {pdkAudit : Prop}
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hPdk : pdkAudit)
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0HarvardSocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioHarvardSiliconCert pdkAudit nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit := by
  rcases hBij with ⟨bij⟩
  exact
    { pdkAuditOk := hPdk
    , assumptionsOk := canonicalTv0BioHarvardAssumptions_valid
    , nlSha256 := hSha
    , layoutAndBijection :=
        ⟨tv0BioHarvard_layout.2.2.1, tv0BioHarvard_layout.2.2.2.1, tv0BioHarvard_layout.1,
         tv0BioHarvard_layout.2.2.2.2.2.2.1, ⟨bij⟩⟩
    , stepEquiv := hStep
    , byteSpanSat := hByteSpan
    , mutantNonEquiv := hMut
    , traceEquiv := fun a0 => tv0BioHarvard_silicon_traceEquiv bij hStep a0
    , sramCoupledEquiv := fun extSeq n q0 a0 ram0 hInit =>
        tv0BioHarvard_silicon_sram_coupled_equiv hStep extSeq n q0 a0 ram0 hInit
    , rstReleasesUio := fun a0 inputs t hRst =>
        tv0BioHarvard_silicon_rst_releases_uio_next bij hStep a0 inputs t hRst
    , disReleasesUio := fun a0 inputs t hDis =>
        tv0BioHarvard_silicon_dis_releases_uio bij hStep a0 inputs t hDis
    , sramPinsOk := fun a0 inputs t =>
        tv0BioHarvard_silicon_sram_pins_ok bij hStep a0 inputs t }

/-- Turnkey IHP SG13G2 specialization of `mkTv0BioHarvardSiliconCert`. -/
theorem mkTv0BioHarvardIhpSiliconCert
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0HarvardSocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioHarvardSiliconCert IhpPdkAuditBundle nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit :=
  mkTv0BioHarvardSiliconCert canonical_ihpPdkAuditBundle hSha hBij hStep hByteSpan hMut

/-! ## 5. Strict Tier-0 Axiom Hygiene Gate (`<= std3`) -/

#assert_std3 decodeTv0HarvardOut_boundaryPack
#assert_std3 tv0BioHarvard_silicon_traceEquiv_of_related
#assert_std3 tv0BioHarvard_silicon_traceEquiv
#assert_std3 tv0BioHarvard_silicon_sram_coupled_equiv
#assert_std3 tv0BioHarvard_silicon_rst_releases_uio
#assert_std3 tv0BioHarvard_silicon_rst_releases_uio_next
#assert_std3 tv0BioHarvard_silicon_dis_releases_uio
#assert_std3 tv0BioHarvard_silicon_sram_pins_ok
#assert_std3 tv0BioHarvard_silicon_flash_read_only
#assert_std3 canonicalTv0BioHarvardAssumptions_valid
#assert_std3 mkTv0BioHarvardSiliconCert
#assert_std3 mkTv0BioHarvardIhpSiliconCert

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
