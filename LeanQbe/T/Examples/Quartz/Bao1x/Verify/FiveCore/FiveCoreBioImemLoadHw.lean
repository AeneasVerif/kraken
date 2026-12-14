/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemLoadLift
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# FiveCore Closed-Loop 4-Core IMEM Hardware Loading (`11,849`-FF `qBioBdma ⊗ BioRams4`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioImemLoadHw`)

Proves real `11,849`-FF closed-loop IMEM loading (`runBioBdmaClosedLoop`) for all `25` instruction
words across all `4` FiveCore BIO cores (`bioProg0Words..bioProg3Words`) starting from arbitrary
power-on SRAM contents `initRams : BioRams4`, plus the lossless `Bioram1kx32State → Imem` bridge:

1. `stepBioBdmaClosedLoop_load_one_word`: 4-cycle single-word closed-loop IMEM write committing
   `(paddr, w)` into `(rams j).mem (paddr[11:2])`, preserving all other `1,023` words of `rams j`,
   preserving all 3 other cores' RAMs (`∀ k ≠ j, rams' k = st.rams k`), and restoring
   `BioBdmaImemLoadInv`.
2. `stepBioBdmaClosedLoop_readback_one_word`: 5-cycle APB IMEM readback on `apbx_imem[j]`.
3. `runBioBdmaClosedLoop_load_wordList`: inductive `4 * writes.length`-cycle multi-word loader.
4. `qBioBdma_closedLoop_loads_all_4_fiveCore_programs` (`100` active-`aclk` cycles) and
   `qBioBdma_closedLoop_readback_last_word` (`5`-cycle readback of `bioProg3Words[7]` on
   `apbx_imem[3]`).
5. `imemOfBioram`, `imemsOfBioRams4`, `FiveCoreProgLoaded`, and `fiveCoreProgLoaded_of_st100`.

Re-exported by `FiveCoreBioHardwareBridge`. Strictly Tier-0 (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

public section

/-! ## 1. Multi-Word 4-Core Closed-Loop IMEM Loading (`11,849`-FF `qBioBdma ⊗ BioRams4`) -/

/-- Host APB-to-IMEM synchronizer readiness predicate: `psel_sync0 = psel_sync1 = 0` and
`host_mem_wr_stb = 0` (weakened from `HostImemApbQuiescent` so consecutive 4-cycle writes and
5-cycle readbacks chain directly without an extra idle cycle). -/
@[expose] def HostImemApbSyncReady (pc : PerCoreGlueState) : Prop :=
  pc.psel_sync0 = 0#1 ∧ pc.psel_sync1 = 0#1 ∧ pc.host_mem_wr_stb = 0#1

theorem hostImemApbSyncReady_of_quiescent {pc : PerCoreGlueState}
    (h : HostImemApbQuiescent pc) : HostImemApbSyncReady pc :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Core `j`'s registered `mem_valid` bit inside `BioBdmaState`. -/
@[expose] def bioStateCoreMemValid (st : BioBdmaState.qtype.interp) (j : Fin 4) : BitVec 1 :=
  let _c := bioStateCore st j
  qget(_c.core.mem.mem_valid)

/-- 4-core closed-loop IMEM loading invariant on `11,849`-FF `BioBdmaFullState`:
all 4 cores disabled (`en_sync = 0`, `sfr_ctrl.en[3:0] = 0`), all 4 host IMEM APB sync pipelines
ready (`HostImemApbSyncReady`), and all 4 cores have `mem_valid = 0` (ensuring unselected cores'
`bioram1kx32` `cen = 1` so `rams' k = rams k` identically including `.q`). -/
@[expose] def BioBdmaImemLoadInv (st : BioBdmaFullState) : Prop :=
  (∀ c : CoreId, (bioStatePerCoreGlue st.chip c).en_sync = 0#1) ∧
  (bioStateMainSfr st.chip).coreFifo.ctrl.regularBits.extractLsb' 0 4 = 0#4 ∧
  (∀ c : CoreId, HostImemApbSyncReady (bioStatePerCoreGlue st.chip c)) ∧
  (∀ c : CoreId, bioStateCoreMemValid st.chip c = 0#1)

/-- Post-reset default `BioBdmaState` with ANY arbitrary power-on `initRams : BioRams4` satisfies
`BioBdmaImemLoadInv`. -/
theorem bioBdmaImemLoadInv_default (initRams : BioRams4) :
    BioBdmaImemLoadInv { chip := QType.default BioBdmaState.qtype, rams := initRams } := by
  have hPc : ∀ c : CoreId, bioStatePerCoreGlue (QType.default BioBdmaState.qtype) c =
      PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype) := fun c => by
    rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hMv : ∀ c : CoreId, bioStateCoreMemValid (QType.default BioBdmaState.qtype) c = 0#1 :=
    fun c => by
      rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hMs : bioStateMainSfr (QType.default BioBdmaState.qtype) =
      MainSfrState.ofQ (QType.default MainSfrState.qtype) := rfl
  refine ⟨fun c => by rw [hPc c]; rfl, by rw [hMs]; rfl,
    fun c => by rw [hPc c]; exact ⟨rfl, rfl, rfl⟩, hMv⟩

/-- Compositional shift lemma for `runBioBdmaClosedLoop`. -/
theorem runBioBdmaClosedLoop_add (f0 : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn)
    (a b : Nat) :
    runBioBdmaClosedLoop f0 tr (a + b) =
      runBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr a) (fun t => tr (a + t)) b := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr (a + m)) (tr (a + m))).1 =
      (stepBioBdmaClosedLoop
        (runBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr a) (fun t => tr (a + t)) m)
        (tr (a + m))).1
    rw [ih]

private def hwPcHostRdBit (p : PerCoreGlueState) : BitVec 1 :=
  p.psel_sync1 &&& (BitVec.ofBool (p.pwrite_sync1 == 0#1) &&& p.penable_sync1)

private structure HwPcSyncStep (pc pc' : PerCoreGlueState) (apb : ApbSlaveIn)
    (rbq : BitVec 32) (rstN ctrlBit : BitVec 1) : Prop where
  ps0   : pc'.psel_sync0 = apb.psel
  ps1   : pc'.psel_sync1 = pc.psel_sync0
  pw0   : pc'.pwrite_sync0 = apb.pwrite
  pw1   : pc'.pwrite_sync1 = pc.pwrite_sync0
  pe0   : pc'.penable_sync0 = apb.penable
  pe1   : pc'.penable_sync1 = pc.penable_sync0
  wd0   : pc'.host_mem_wdata_sync0 = apb.pwdata
  wd1   : pc'.host_mem_wdata_sync1 = pc.host_mem_wdata_sync0
  ad0   : pc'.host_mem_addr_sync0 = apb.paddr.extractLsb' 2 10
  ad1   : pc'.host_mem_addr_sync1 = pc.host_mem_addr_sync0
  hwr   : pc'.host_mem_wr = (pc.psel_sync1 &&& (pc.pwrite_sync1 &&& pc.penable_sync1))
  stb   : pc'.host_mem_wr_stb =
          ((pc.psel_sync1 &&& (pc.pwrite_sync1 &&& pc.penable_sync1)) &&&
            BitVec.ofBool (pc.host_mem_wr == 0#1))
  wdat  : pc'.host_mem_wdata =
          (if ((pc.psel_sync1 &&& (pc.pwrite_sync1 &&& pc.penable_sync1)) &&&
                BitVec.ofBool (pc.host_mem_wr == 0#1)) != 0#1
           then pc.host_mem_wdata_sync1 else pc.host_mem_wdata)
  cap   : pc'.host_mem_rdata_capture = rbq
  enDis : pc.en_sync = 0#1 → (rstN = 0#1 ∨ ctrlBit = 0#1) → pc'.en_sync = 0#1

private theorem hw_perCoreGlue_sync_step (p : PerCoreGlueState) (i : PerCoreGlueIn) :
    let p' := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn p.toQ i.toQ).1
    let _o := (qPerCoreGlue.stepFn p.toQ i.toQ).2
    HwPcSyncStep p p'
      { psel := i.apbs_imem_psel, paddr := i.apbs_imem_paddr, penable := i.apbs_imem_penable,
        pwrite := i.apbs_imem_pwrite, pwdata := i.apbs_imem_pwdata }
      i.ram_rd_data i.reset_n i.en ∧
    qget(_o.host_mem_rd) = hwPcHostRdBit p ∧
    qget(_o.host_mem_rdata_capture) = p.host_mem_rdata_capture ∧
    (p.en_sync = 0#1 → i.cmatpg = 0#1 → qget(_o.core_clk_en) = 0#1) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    rfl, rfl, ?_⟩
  · intro hDis hMode
    change (if BitVec.ofBool (i.reset_n == 0#1) != 0#1 then 0#1
      else if i.ctl_action_sync != 0#1 then i.en else p.en_sync) = 0#1
    rcases hMode with hR0 | hE0
    · rw [hR0]; rfl
    · rw [hE0, hDis]
      cases (BitVec.ofBool (i.reset_n == 0#1) != 0#1) <;>
        cases (i.ctl_action_sync != 0#1) <;> rfl
  · intro hDis hCm
    have hD := perCoreGlue_disabled_host_access_and_core_halted p i hDis
    have hEq : qget((qPerCoreGlue.stepFn p.toQ i.toQ).2 .core_clk_en) =
        (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn p.toQ i.toQ).2).core_clk_en := rfl
    rw [hEq]; exact hD.2.1 hCm

private theorem hw_coreAsyncRst_memValid (c : PicoRv32State.qtype.interp) :
    let _c' := evalQFns coreAsyncRstFn c
    qget(_c'.core.mem.mem_valid) = qget(c.core.mem.mem_valid) := by
  rcases c with ⟨lc, regs, mul, ⟨⟩⟩
  rcases regs with ⟨_, _, _, ⟨⟩⟩
  rfl

private theorem hw_coreSliceSpecOf_memValid_preserved
    (fCore : PicoRv32State.qtype.interp → PicoRv32In.qtype.interp →
      (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (sIn : CoreSliceIn.qtype.interp)
    (hTkA : qget(sIn.tick_aclk) = 1#1) (hCm : qget(sIn.cmatpg) = 0#1)
    (hDis : (PerCoreGlueState.ofQ qget(sIn.pcGlueSt)).en_sync = 0#1) :
    let _c' := (coreSliceSpecOf fCore sIn).1
    qget(_c'.core.mem.mem_valid) = qget(sIn.coreSt.core.mem.mem_valid) := by
  dsimp only [coreSliceSpecOf, coreSliceOfSteps]
  rw [hTkA, hCm]
  simp only [bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
  let pc := PerCoreGlueState.ofQ qget(sIn.pcGlueSt)
  let cTup := fCore qget(sIn.coreSt)
    ((BitVec.ofBool (qget(sIn.a_restart) == 0#1) &&& qget(sIn.reset_n)) ||| 0#1,
     if qget(sIn.pcGlueSt.ext_addr) != 0#1 then
       qget(sIn.dma_ready) &&& BitVec.ofBool (qget(sIn.dma_owner) == qget(sIn.core_id))
     else qget(sIn.pcGlueSt.mem_valid_d) &&&
       (BitVec.ofBool (qget(sIn.pcGlueSt.dead_cycle) == 0#1) &&&
         qget(sIn.coreSt.core.mem.mem_valid)),
     if qget(sIn.pcGlueSt.ext_addr) != 0#1 then qget(sIn.dma_rdata) else qget(sIn.imem_rb_q),
     qget(sIn.regfifo_rdata_0), qget(sIn.regfifo_rdata_1),
     qget(sIn.regfifo_rdata_2), qget(sIn.regfifo_rdata_3),
     qget(sIn.gpio_in_maybe_snapped), qget(sIn.aggregated_events),
     qget(sIn.core_id), qget(sIn.pcGlueSt.core_clk_count), ())
  let cOut : PicoRv32Out.qtype.interp := cTup.2
  let pcInRaw : PerCoreGlueIn.qtype.interp :=
    (qget(sIn.core_id), qget(sIn.reset_n), 0#1, qget(sIn.ctl_action_sync),
     qget(sIn.en), qget(sIn.clkdiv_restart), qget(sIn.a_restart), qget(sIn.use_extclk_aclk),
     qget(sIn.extclk_gpio_aclk), qget(sIn.gpio_in_sync1), qget(sIn.penable),
     qget(cOut.quanta_halt), qget(cOut.regfifo_rd), qget(cOut.regfifo_wr),
     qget(sIn.regfifo_readable), qget(sIn.regfifo_writable), qget(cOut.stalling_for_event),
     qget(sIn.apbs_imem.psel), qget(sIn.apbs_imem.pwrite), qget(sIn.apbs_imem.penable),
     qget(sIn.apbs_imem.paddr), qget(sIn.apbs_imem.pwdata),
     qget(cOut.mem_valid), qget(cOut.mem_addr), qget(cOut.mem_wdata), qget(cOut.mem_wstrb),
     qget(cOut.mem_la_addr), qget(sIn.imem_rb_q),
     qget(sIn.dma_ready), qget(sIn.dma_owner), qget(sIn.dma_rdata), ())
  have hS := hw_perCoreGlue_sync_step pc (PerCoreGlueIn.ofQ pcInRaw)
  rw [PerCoreGlueState.toQ_ofQ, PerCoreGlueIn.toQ_ofQ] at hS
  have hClk0 : qget((qPerCoreGlue.stepFn qget(sIn.pcGlueSt) pcInRaw).2 .core_clk_en) = 0#1 :=
    hS.2.2.2 hDis rfl
  let _pcO := (qPerCoreGlue.stepFn qget(sIn.pcGlueSt) pcInRaw).2
  let _cN : PicoRv32State.qtype.interp :=
    if (1#1 &&& qget(_pcO.core_clk_en)) != 0#1 then cTup.1
    else if BitVec.ofBool
      (((BitVec.ofBool (qget(sIn.a_restart) == 0#1) &&& qget(sIn.reset_n)) ||| 0#1) == 0#1) != 0#1
      then evalQFns coreAsyncRstFn qget(sIn.coreSt)
    else qget(sIn.coreSt)
  change qget(_cN.core.mem.mem_valid) = qget(sIn.coreSt.core.mem.mem_valid)
  dsimp only [_cN, _pcO]
  rw [hClk0]
  simp only [show ((1#1 &&& 0#1 : BitVec 1) != 0#1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  split
  · exact hw_coreAsyncRst_memValid qget(sIn.coreSt)
  · rfl

private theorem hw_stepCoreSliceFn_memValid_preserved (sIn : CoreSliceIn.qtype.interp)
    (hTkA : qget(sIn.tick_aclk) = 1#1) (hCm : qget(sIn.cmatpg) = 0#1)
    (hDis : (PerCoreGlueState.ofQ qget(sIn.pcGlueSt)).en_sync = 0#1) :
    let _c' := (evalQFns stepCoreSliceFn sIn).1
    qget(_c'.core.mem.mem_valid) = qget(sIn.coreSt.core.mem.mem_valid) := by
  dsimp only
  rw [stepCoreSliceFn_eq_spec]
  exact hw_coreSliceSpecOf_memValid_preserved qPicoRv32.stepFn sIn hTkA hCm hDis

private theorem hw_coreSliceSpecOf_imemLoad_slice
    (fCore : PicoRv32State.qtype.interp → PicoRv32In.qtype.interp →
      (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (sIn : CoreSliceIn.qtype.interp)
    (hTkA : qget(sIn.tick_aclk) = 1#1) (hCm : qget(sIn.cmatpg) = 0#1) :
    let res := coreSliceSpecOf fCore sIn
    let pc := PerCoreGlueState.ofQ qget(sIn.pcGlueSt)
    let pc' := PerCoreGlueState.ofQ res.2.1
    let apb := ApbSlaveIn.ofQ qget(sIn.apbs_imem)
    HwPcSyncStep pc pc' apb qget(sIn.imem_rb_q) qget(sIn.reset_n) qget(sIn.en) ∧
    qget(res.pcGlueOut.host_mem_rd) = hwPcHostRdBit pc ∧
    qget(res.pcGlueOut.host_mem_rdata_capture) = pc.host_mem_rdata_capture := by
  dsimp only [coreSliceSpecOf, coreSliceOfSteps]
  rw [hTkA, hCm]
  simp only [bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte]
  let pc := PerCoreGlueState.ofQ qget(sIn.pcGlueSt)
  let cOut : PicoRv32Out.qtype.interp :=
    (fCore qget(sIn.coreSt)
      ((BitVec.ofBool (qget(sIn.a_restart) == 0#1) &&& qget(sIn.reset_n)) ||| 0#1,
       if qget(sIn.pcGlueSt.ext_addr) != 0#1 then
         qget(sIn.dma_ready) &&& BitVec.ofBool (qget(sIn.dma_owner) == qget(sIn.core_id))
       else qget(sIn.pcGlueSt.mem_valid_d) &&&
         (BitVec.ofBool (qget(sIn.pcGlueSt.dead_cycle) == 0#1) &&&
           qget(sIn.coreSt.core.mem.mem_valid)),
       if qget(sIn.pcGlueSt.ext_addr) != 0#1 then qget(sIn.dma_rdata) else qget(sIn.imem_rb_q),
       qget(sIn.regfifo_rdata_0), qget(sIn.regfifo_rdata_1),
       qget(sIn.regfifo_rdata_2), qget(sIn.regfifo_rdata_3),
       qget(sIn.gpio_in_maybe_snapped), qget(sIn.aggregated_events),
       qget(sIn.core_id), qget(sIn.pcGlueSt.core_clk_count), ())).2
  let pcInRaw : PerCoreGlueIn.qtype.interp :=
    (qget(sIn.core_id), qget(sIn.reset_n), 0#1, qget(sIn.ctl_action_sync),
     qget(sIn.en), qget(sIn.clkdiv_restart), qget(sIn.a_restart), qget(sIn.use_extclk_aclk),
     qget(sIn.extclk_gpio_aclk), qget(sIn.gpio_in_sync1), qget(sIn.penable),
     qget(cOut.quanta_halt), qget(cOut.regfifo_rd), qget(cOut.regfifo_wr),
     qget(sIn.regfifo_readable), qget(sIn.regfifo_writable), qget(cOut.stalling_for_event),
     qget(sIn.apbs_imem.psel), qget(sIn.apbs_imem.pwrite), qget(sIn.apbs_imem.penable),
     qget(sIn.apbs_imem.paddr), qget(sIn.apbs_imem.pwdata),
     qget(cOut.mem_valid), qget(cOut.mem_addr), qget(cOut.mem_wdata), qget(cOut.mem_wstrb),
     qget(cOut.mem_la_addr), qget(sIn.imem_rb_q),
     qget(sIn.dma_ready), qget(sIn.dma_owner), qget(sIn.dma_rdata), ())
  have hS := hw_perCoreGlue_sync_step pc (PerCoreGlueIn.ofQ pcInRaw)
  rw [PerCoreGlueState.toQ_ofQ, PerCoreGlueIn.toQ_ofQ] at hS
  exact ⟨hS.1, hS.2.1, hS.2.2.1⟩

private theorem hw_stepCoreSliceFn_imemLoad_slice (sIn : CoreSliceIn.qtype.interp)
    (hTkA : qget(sIn.tick_aclk) = 1#1) (hCm : qget(sIn.cmatpg) = 0#1) :
    let res := evalQFns stepCoreSliceFn sIn
    let pc := PerCoreGlueState.ofQ qget(sIn.pcGlueSt)
    let pc' := PerCoreGlueState.ofQ res.2.1
    let apb := ApbSlaveIn.ofQ qget(sIn.apbs_imem)
    HwPcSyncStep pc pc' apb qget(sIn.imem_rb_q) qget(sIn.reset_n) qget(sIn.en) ∧
    qget(res.pcGlueOut.host_mem_rd) = hwPcHostRdBit pc ∧
    qget(res.pcGlueOut.host_mem_rdata_capture) = pc.host_mem_rdata_capture := by
  dsimp only
  rw [stepCoreSliceFn_eq_spec]
  exact hw_coreSliceSpecOf_imemLoad_slice qPicoRv32.stepFn sIn hTkA hCm

private theorem hw_sharedAclkGlue_hostRdata_next (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp) :
    qget((qSharedAclkGlue.stepFn st inp).1 .hostRdata) =
      (qHostMemRdataMux.stepFn qget(st.hostRdata)
        (qget(inp.host_mem_rd), qget(inp.host_mem_rdata_capture), ())).1 := by
  dsimp only [QSeqModule.stepFn, qSharedAclkGlue, mkSeq, sharedAclkGlueStepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).interp =>
    qget(res.1 .hostRdata) =
      (qHostMemRdataMux.stepFn qget(st.hostRdata)
        (qget(inp.host_mem_rd), qget(inp.host_mem_rdata_capture), ())).1)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun rdI hRdI => qLet fun rdT hRdT => qFst fun rdN hRdN => qSL fun _ =>
    qSB fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qBind fun stN hStN => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eRdI : rdI = (qget(inp.host_mem_rd), qget(inp.host_mem_rdata_capture), ()) := by
    rw [hRdI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize HostMemRdataIn.qtype.default = d; rcases d with ⟨_, _, ⟨⟩⟩; rfl
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStN]
  generalize SharedAclkGlueState.qtype.default = dS; rcases dS with ⟨_, _, _, _, _, _, ⟨⟩⟩
  change rdN = _
  rw [hRdN, hRdT, eRdI]; rfl

private theorem hw_hostMemRdataMux_select (st : HostMemRdataState.qtype.interp)
    (rd : BitVec 4) (c0 c1 c2 c3 : BitVec 32) :
    let nxt := (qHostMemRdataMux.stepFn st
      (rd, QVec.cons c0 (QVec.cons c1 (QVec.cons c2 (QVec.cons c3 .nil))), ())).1
    nxt.1 =
      if rd.extractLsb' 0 1 != 0#1 then c0
      else if rd.extractLsb' 1 1 != 0#1 then c1
      else if rd.extractLsb' 2 1 != 0#1 then c2
      else if rd.extractLsb' 3 1 != 0#1 then c3
      else st.1 := by
  rcases st with ⟨cur, ⟨⟩⟩; rfl

private theorem hw_fin4_vec {α : Type} (d : α) (P : Fin 4 → α → Prop)
    (a0 a1 a2 a3 : α) (h0 : P 0 a0) (h1 : P 1 a1) (h2 : P 2 a2) (h3 : P 3 a3) (j : Fin 4) :
    P j ((QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3 .nil)))).getD d j.val) := by
  rcases j with ⟨nj, hnj⟩
  match nj, hnj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private theorem hw_stepCoresAndGlue4Fn_memValid_preserved
    (cIn : CoresAndGlue4In.qtype.interp) (j : Fin 4)
    (hTkA : qget(cIn.tick_aclk) = 1#1) (hCm : qget(cIn.cmatpg) = 0#1)
    (hDis : (PerCoreGlueState.ofQ
      (qget(cIn.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val)).en_sync = 0#1) :
    let _c' := (evalQFns stepCoresAndGlue4Fn cIn).1.getD (QType.default PicoRv32State.qtype) j.val
    let _c0 := qget(cIn.cores).getD (QType.default PicoRv32State.qtype) j.val
    qget(_c'.core.mem.mem_valid) = qget(_c0.core.mem.mem_valid) := by
  dsimp only
  rw [stepCoresAndGlue4Fn_eq_slices]
  have hSlice : ∀ (k : Nat) (hk : k < 4),
      (PerCoreGlueState.ofQ
        (qget(cIn.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k)).en_sync = 0#1 →
      let _c' := (evalQFns stepCoreSliceFn (mkCoreSliceIn k (.var cIn)).interp).1
      let _c0 := qget(cIn.cores).getD (QType.default PicoRv32State.qtype) k
      qget(_c'.core.mem.mem_valid) = qget(_c0.core.mem.mem_valid) := by
    intro k hk hDk
    have hMod : (BitVec.ofNat 2 k).toNat = k := by simp [Nat.mod_eq_of_lt hk]
    have hInEq := mkCoreSliceIn_eq_ni k cIn
    let slIn : CoreSliceIn.qtype.interp := (mkCoreSliceIn k (.var cIn)).interp
    have hTk' : qget(slIn.tick_aclk) = 1#1 := by dsimp only [slIn]; rw [hInEq]; exact hTkA
    have hCm' : qget(slIn.cmatpg) = 0#1 := by dsimp only [slIn]; rw [hInEq]; exact hCm
    have hPc' : (PerCoreGlueState.ofQ qget(slIn.pcGlueSt)).en_sync = 0#1 := by
      dsimp only [slIn]; rw [hInEq]
      change (PerCoreGlueState.ofQ (qget(cIn.perCoreGlue).getD
        (QType.default PerCoreGlueState.qtype) (BitVec.ofNat 2 k).toNat)).en_sync = 0#1
      rw [hMod]; exact hDk
    have hCore' :
        qget(slIn.coreSt) = qget(cIn.cores).getD (QType.default PicoRv32State.qtype) k := by
      dsimp only [slIn]; rw [hInEq]
      change qget(cIn.cores).getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 k).toNat = _
      rw [hMod]
    have hRes := hw_stepCoreSliceFn_memValid_preserved slIn hTk' hCm' hPc'
    dsimp only [slIn] at hRes hCore'
    have hMv : qget(slIn.coreSt.core.mem.mem_valid) =
        let _c0 := qget(cIn.cores).getD (QType.default PicoRv32State.qtype) k
        qget(_c0.core.mem.mem_valid) :=
      congrArg (fun c : PicoRv32State.qtype.interp => qget(c.core.mem.mem_valid)) hCore'
    exact hRes.trans hMv
  rcases j with ⟨nj, hnj⟩
  match nj, hnj with
  | 0, _ => exact hSlice 0 (by decide) hDis
  | 1, _ => exact hSlice 1 (by decide) hDis
  | 2, _ => exact hSlice 2 (by decide) hDis
  | 3, _ => exact hSlice 3 (by decide) hDis

private theorem hw_qBioBdma_disabled_memValid_preserved
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) (j : Fin 4)
    (hTkA : qget(inp.ticks.tick_aclk) = 1#1) (hCm : qget(inp.func.cmatpg) = 0#1)
    (hDis : (bioStatePerCoreGlue st j).en_sync = 0#1) :
    bioStateCoreMemValid (qBioBdma.stepFn st inp).1 j = bioStateCoreMemValid st j := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    bioStateCoreMemValid res.1 j = bioStateCoreMemValid st j)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA' => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun coresOut hCoresOut =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eTks : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have eF : f = qget(inp.func) := hF; clear hF; subst f
  have eTkA : tkA = 1#1 := hTkA'.trans hTkA; clear hTkA'; subst tkA
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  let _cJ := coresOut.1.getD (QType.default PicoRv32State.qtype) j.val
  change qget(_cJ.core.mem.mem_valid) = bioStateCoreMemValid st j
  dsimp only [_cJ]
  rw [hCoresOut]
  apply qPeel (fun r : CoresAndGlue4Out.qtype.interp =>
    let _cJ := r.1.getD (QType.default PicoRv32State.qtype) j.val
    qget(_cJ.core.mem.mem_valid) = bioStateCoreMemValid st j)
  intro Q' hQ'
  refine qBind fun cIn hCIn => ?_
  apply hQ'
  have hCInF : qget(cIn.tick_aclk) = 1#1 ∧ qget(cIn.cmatpg) = 0#1 ∧
      qget(cIn.cores) = qget(st.cores) ∧ qget(cIn.perCoreGlue) = qget(st.perCoreGlue) := by
    rw [hCIn]
    generalize CoresAndGlue4In.qtype.default = dC
    rcases dC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, hCm, rfl, rfl⟩
  have hRes := hw_stepCoresAndGlue4Fn_memValid_preserved cIn j hCInF.1 hCInF.2.1
    (by rw [hCInF.2.2.2]; exact hDis)
  dsimp only at hRes
  rw [hCInF.2.2.1] at hRes
  exact hRes

private theorem hw_qBioBdma_imemLoad_step_proj
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp)
    (hTkA : qget(inp.ticks.tick_aclk) = 1#1) (hCm : qget(inp.func.cmatpg) = 0#1) :
    let st' := (qBioBdma.stepFn st inp).1
    (∀ j : Fin 4,
      HwPcSyncStep (bioStatePerCoreGlue st j) (bioStatePerCoreGlue st' j)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) j.val))
        (qget(inp.func.imem_rb_q).getD 0#32 j.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' j.val 1)) ∧
    bioStateHostMemRdata st' =
      (if hwPcHostRdBit (bioStatePerCoreGlue st 0) != 0#1 then
         (bioStatePerCoreGlue st 0).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st 1) != 0#1 then
         (bioStatePerCoreGlue st 1).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st 2) != 0#1 then
         (bioStatePerCoreGlue st 2).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st 3) != 0#1 then
         (bioStatePerCoreGlue st 3).host_mem_rdata_capture
       else bioStateHostMemRdata st) := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let st' := res.1
    (∀ j : Fin 4,
      HwPcSyncStep (bioStatePerCoreGlue st j) (bioStatePerCoreGlue st' j)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) j.val))
        (qget(inp.func.imem_rb_q).getD 0#32 j.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' j.val 1)) ∧
    bioStateHostMemRdata st' =
      (if hwPcHostRdBit (bioStatePerCoreGlue st 0) != 0#1 then
         (bioStatePerCoreGlue st 0).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st 1) != 0#1 then
         (bioStatePerCoreGlue st 1).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st 2) != 0#1 then
         (bioStatePerCoreGlue st 2).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st 3) != 0#1 then
         (bioStatePerCoreGlue st 3).host_mem_rdata_capture
       else bioStateHostMemRdata st))
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA' => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn _ => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun coresOut hCoresOut =>
    qSB fun _ => qBind fun shIn hShIn => qLet fun shTup hShTup =>
    qFst fun shRun hShRun => qSL fun _ => qLet fun shN hShN => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eTks : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have eF : f = qget(inp.func) := hF; clear hF; subst f
  have eTkA : tkA = 1#1 := hTkA'.trans hTkA; clear hTkA'; subst tkA
  have eRstN : rstN = qget(inp.func.reset_n) := hRstN; clear hRstN; subst rstN
  have hSmEn : qget(sm.en) = (bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' 0 4 := by
    have hM := (bioSfrBank_moore_fields qget(st.sfrBank) sfrIn).2.2.2.2.2.2.2
    have hEq : MainSfrOut.ofQ sm = MainSfrOut.ofQ (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2.1 :=
      by rw [hSm, hSfrOut, hSfrTup]; rfl
    have h1 : qget(sm.en) = (MainSfrOut.ofQ sm).en := rfl
    rw [h1, hEq]; exact hM
  have hShN : shN = shRun := by rw [hShN]; rfl
  have hShInRd : qget(shIn.host_mem_rd) = qget(coresOut.host_mem_rd) ∧
      qget(shIn.host_mem_rdata_capture) = qget(coresOut.host_mem_rdata_capture) := by
    rw [hShIn]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize SharedAclkGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨⟩⟩
    exact ⟨rfl, rfl⟩
  have hCoresDecomp : ∃ cIn : CoresAndGlue4In.qtype.interp,
      coresOut = evalQFns stepCoresAndGlue4Fn cIn ∧
      qget(cIn.tick_aclk) = 1#1 ∧ qget(cIn.reset_n) = qget(inp.func.reset_n) ∧
      qget(cIn.cmatpg) = 0#1 ∧ qget(cIn.en) = qget(sm.en) ∧
      qget(cIn.apbs_imem) = qget(inp.func.apbs_imem) ∧
      qget(cIn.imem_rb_q) = qget(inp.func.imem_rb_q) ∧
      qget(cIn.perCoreGlue) = qget(st.perCoreGlue) := by
    rw [hCoresOut]
    apply qPeel (fun r : CoresAndGlue4Out.qtype.interp =>
      ∃ cIn : CoresAndGlue4In.qtype.interp,
        r = evalQFns stepCoresAndGlue4Fn cIn ∧
        qget(cIn.tick_aclk) = 1#1 ∧ qget(cIn.reset_n) = qget(inp.func.reset_n) ∧
        qget(cIn.cmatpg) = 0#1 ∧ qget(cIn.en) = qget(sm.en) ∧
        qget(cIn.apbs_imem) = qget(inp.func.apbs_imem) ∧
        qget(cIn.imem_rb_q) = qget(inp.func.imem_rb_q) ∧
        qget(cIn.perCoreGlue) = qget(st.perCoreGlue))
    intro Q' hQ'
    refine qBind fun cIn hCIn => ?_
    apply hQ'
    refine ⟨cIn, rfl, ?_⟩
    rw [hCIn]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize CoresAndGlue4In.qtype.default = dC
    rcases dC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl, hCm, rfl, rfl, rfl, rfl⟩
  obtain ⟨cIn, hCoEq, hcTkA, hcRst, hcCm, hcEn, hcApb, hcRbq, hcPc⟩ := hCoresDecomp
  have hEx1 : ∀ (x : BitVec 12) (k : Fin 4),
      (x.extractLsb' 0 4).extractLsb' k.val 1 = x.extractLsb' k.val 1 := by
    intro x k; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [k.isLt]
  have hSliceProp : ∀ k : Fin 4,
      let sl := evalQFns stepCoreSliceFn (mkCoreSliceIn k.val (.var cIn)).interp
      HwPcSyncStep (bioStatePerCoreGlue st k) (PerCoreGlueState.ofQ sl.2.1)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val))
        (qget(inp.func.imem_rb_q).getD 0#32 k.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' k.val 1) ∧
      qget(sl.pcGlueOut.host_mem_rd) = hwPcHostRdBit (bioStatePerCoreGlue st k) ∧
      qget(sl.pcGlueOut.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st k).host_mem_rdata_capture := by
    intro k
    have hMod : (BitVec.ofNat 2 k.val).toNat = k.val := by simp
    have hInEq := mkCoreSliceIn_eq_ni k.val cIn
    let slIn : CoreSliceIn.qtype.interp := (mkCoreSliceIn k.val (.var cIn)).interp
    have hRes := hw_stepCoreSliceFn_imemLoad_slice slIn
      (by dsimp only [slIn]; rw [hInEq]; exact hcTkA)
      (by dsimp only [slIn]; rw [hInEq]; exact hcCm)
    dsimp only at hRes ⊢
    have hPcEq : PerCoreGlueState.ofQ qget(slIn.pcGlueSt) = bioStatePerCoreGlue st k := by
      dsimp only [slIn]; rw [hInEq]; dsimp only [bioStatePerCoreGlue]
      change PerCoreGlueState.ofQ (qget(cIn.perCoreGlue).getD (QType.default PerCoreGlueState.qtype)
        (BitVec.ofNat 2 k.val).toNat) = _
      rw [hMod, hcPc]
    have hApbEq : ApbSlaveIn.ofQ qget(slIn.apbs_imem) =
        ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val) := by
      dsimp only [slIn]; rw [hInEq]
      change ApbSlaveIn.ofQ (qget(cIn.apbs_imem).getD (QType.default ApbSlaveIn.qtype)
        (BitVec.ofNat 2 k.val).toNat) = _
      rw [hMod, hcApb]
    have hRbqEq : qget(slIn.imem_rb_q) = qget(inp.func.imem_rb_q).getD 0#32 k.val := by
      dsimp only [slIn]; rw [hInEq]
      change qget(cIn.imem_rb_q).getD 0#32 (BitVec.ofNat 2 k.val).toNat = _
      rw [hMod, hcRbq]
    have hRstEq : qget(slIn.reset_n) = qget(inp.func.reset_n) := by
      dsimp only [slIn]; rw [hInEq]; exact hcRst
    have hEnEq : qget(slIn.en) =
        (bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' k.val 1 := by
      dsimp only [slIn]; rw [hInEq]
      change qget(cIn.en).extractLsb' k.val 1 = _
      rw [hcEn, hSmEn, hEx1]
    rw [hPcEq, hApbEq, hRbqEq, hRstEq, hEnEq] at hRes
    exact hRes
  have hS0 := hSliceProp 0; have hS1 := hSliceProp 1
  have hS2 := hSliceProp 2; have hS3 := hSliceProp 3
  have hCoSlices : coresOut = cores4OfSlices
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp) := by
    rw [hCoEq, stepCoresAndGlue4Fn_eq_slices]
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  refine ⟨?_, ?_⟩
  · intro j
    change HwPcSyncStep (bioStatePerCoreGlue st j)
      (PerCoreGlueState.ofQ
        (qget(coresOut.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val)) _ _ _ _
    rw [hCoSlices]
    clear hCoEq hCoSlices hCoresOut hShN hShRun hShTup hShIn hShInRd hStNext hSfrTup hSfrOut hSm
      hSmEn hcTkA hcRst hcCm hcEn hcApb hcRbq hcPc hSliceProp
    have hF0 := hS0.1; have hF1 := hS1.1; have hF2 := hS2.1; have hF3 := hS3.1
    clear hS0 hS1 hS2 hS3
    have hV0 : (0 : Fin 4).val = 0 := rfl; have hV1 : (1 : Fin 4).val = 1 := rfl
    have hV2 : (2 : Fin 4).val = 2 := rfl; have hV3 : (3 : Fin 4).val = 3 := rfl
    rw [hV0] at hF0; rw [hV1] at hF1; rw [hV2] at hF2; rw [hV3] at hF3
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp = sl0 at hF0 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp = sl1 at hF1 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp = sl2 at hF2 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp = sl3 at hF3 ⊢
    rcases sl0 with ⟨_, p0, _⟩; rcases sl1 with ⟨_, p1, _⟩
    rcases sl2 with ⟨_, p2, _⟩; rcases sl3 with ⟨_, p3, _⟩
    dsimp only [cores4OfSlices, QPath.get, QType.structGetAt]
    exact hw_fin4_vec (QType.default PerCoreGlueState.qtype)
      (fun k pk => HwPcSyncStep (bioStatePerCoreGlue st k) (PerCoreGlueState.ofQ pk)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val))
        (qget(inp.func.imem_rb_q).getD 0#32 k.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' k.val 1))
      p0 p1 p2 p3 hF0 hF1 hF2 hF3 j
  · change qget(shN.hostRdata.host_mem_rdata) = _
    have hShRd : qget(shN.hostRdata) =
        (qHostMemRdataMux.stepFn qget(st.sharedAclkGlue.hostRdata)
          (qget(coresOut.host_mem_rd), qget(coresOut.host_mem_rdata_capture), ())).1 := by
      rw [hShN, hShRun, hShTup]
      have h := hw_sharedAclkGlue_hostRdata_next qget(st.sharedAclkGlue) shIn
      rw [hShInRd.1, hShInRd.2] at h; exact h
    change (qget(shN.hostRdata)).1 = _
    rw [hShRd, hCoSlices]
    clear hCoEq hCoSlices hCoresOut hShN hShRun hShTup hShIn hShInRd hStNext hSfrTup hSfrOut hSm
      hSmEn hcTkA hcRst hcCm hcEn hcApb hcRbq hcPc hSliceProp hShRd
    have hRd0 := hS0.2.1; have hCap0 := hS0.2.2
    have hRd1 := hS1.2.1; have hCap1 := hS1.2.2
    have hRd2 := hS2.2.1; have hCap2 := hS2.2.2
    have hRd3 := hS3.2.1; have hCap3 := hS3.2.2
    clear hS0 hS1 hS2 hS3
    have hV0 : (0 : Fin 4).val = 0 := rfl; have hV1 : (1 : Fin 4).val = 1 := rfl
    have hV2 : (2 : Fin 4).val = 2 := rfl; have hV3 : (3 : Fin 4).val = 3 := rfl
    rw [hV0] at hRd0 hCap0; rw [hV1] at hRd1 hCap1; rw [hV2] at hRd2 hCap2; rw [hV3] at hRd3 hCap3
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp = sl0 at hRd0 hCap0 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp = sl1 at hRd1 hCap1 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp = sl2 at hRd2 hCap2 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp = sl3 at hRd3 hCap3 ⊢
    rcases sl0 with ⟨_, _, _, _, p0o, _, _, ⟨⟩⟩
    rcases sl1 with ⟨_, _, _, _, p1o, _, _, ⟨⟩⟩
    rcases sl2 with ⟨_, _, _, _, p2o, _, _, ⟨⟩⟩
    rcases sl3 with ⟨_, _, _, _, p3o, _, _, ⟨⟩⟩
    have eRd0 : qget(p0o.host_mem_rd) = hwPcHostRdBit (bioStatePerCoreGlue st 0) := hRd0
    have eRd1 : qget(p1o.host_mem_rd) = hwPcHostRdBit (bioStatePerCoreGlue st 1) := hRd1
    have eRd2 : qget(p2o.host_mem_rd) = hwPcHostRdBit (bioStatePerCoreGlue st 2) := hRd2
    have eRd3 : qget(p3o.host_mem_rd) = hwPcHostRdBit (bioStatePerCoreGlue st 3) := hRd3
    have eCap0 : qget(p0o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 0).host_mem_rdata_capture := hCap0
    have eCap1 : qget(p1o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 1).host_mem_rdata_capture := hCap1
    have eCap2 : qget(p2o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 2).host_mem_rdata_capture := hCap2
    have eCap3 : qget(p3o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 3).host_mem_rdata_capture := hCap3
    change (qHostMemRdataMux.stepFn qget(st.sharedAclkGlue.hostRdata)
      (qCat qget(p3o.host_mem_rd)
        (qCat qget(p2o.host_mem_rd)
          (qCat qget(p1o.host_mem_rd) qget(p0o.host_mem_rd))),
       QVec.cons qget(p0o.host_mem_rdata_capture)
        (QVec.cons qget(p1o.host_mem_rdata_capture)
          (QVec.cons qget(p2o.host_mem_rdata_capture)
            (QVec.cons qget(p3o.host_mem_rdata_capture) .nil))), ())).1.1 = _
    have hSel := hw_hostMemRdataMux_select qget(st.sharedAclkGlue.hostRdata)
      (qCat qget(p3o.host_mem_rd)
        (qCat qget(p2o.host_mem_rd)
          (qCat qget(p1o.host_mem_rd) qget(p0o.host_mem_rd))))
      qget(p0o.host_mem_rdata_capture) qget(p1o.host_mem_rdata_capture)
      qget(p2o.host_mem_rdata_capture) qget(p3o.host_mem_rdata_capture)
    dsimp only at hSel
    rw [hSel, eRd0, eRd1, eRd2, eRd3, eCap0, eCap1, eCap2, eCap3]
    have hCatEx : ∀ (b3 b2 b1 b0 : BitVec 1),
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 0 1 = b0 ∧
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 1 1 = b1 ∧
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 2 1 = b2 ∧
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 3 1 = b3 := by decide
    have ⟨e0, e1, e2, e3⟩ := hCatEx (hwPcHostRdBit (bioStatePerCoreGlue st 3))
      (hwPcHostRdBit (bioStatePerCoreGlue st 2)) (hwPcHostRdBit (bioStatePerCoreGlue st 1))
      (hwPcHostRdBit (bioStatePerCoreGlue st 0))
    rw [e0, e1, e2, e3]; rfl

private theorem hw_feedBioRams4_imem_rb_q (rams : BioRams4) (inp : BioBdmaClosedLoopIn)
    (j : Fin 4) :
    let _f := feedBioRams4 rams inp
    qget(_f.func.imem_rb_q).getD 0#32 j.val = (rams j).q := by
  rcases j with ⟨nj, hnj⟩; match nj, hnj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem hw_closedLoop_imemLoad_step_proj
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn)
    (hTkA : bioClosedInTickAclk inp = 1#1) (hCm : inp.cmatpg = 0#1) :
    let st' := (stepBioBdmaClosedLoop st inp).1
    (∀ j : Fin 4,
      HwPcSyncStep (bioStatePerCoreGlue st.chip j) (bioStatePerCoreGlue st'.chip j)
        (bioClosedInApbImem inp j) (st.rams j).q inp.reset_n
        ((bioStateMainSfr st.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1)) ∧
    (∀ j : Fin 4, (bioStatePerCoreGlue st.chip j).en_sync = 0#1 →
      bioStateCoreMemValid st'.chip j = bioStateCoreMemValid st.chip j) ∧
    bioStateHostMemRdata st'.chip =
      (if hwPcHostRdBit (bioStatePerCoreGlue st.chip 0) != 0#1 then
         (bioStatePerCoreGlue st.chip 0).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st.chip 1) != 0#1 then
         (bioStatePerCoreGlue st.chip 1).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st.chip 2) != 0#1 then
         (bioStatePerCoreGlue st.chip 2).host_mem_rdata_capture
       else if hwPcHostRdBit (bioStatePerCoreGlue st.chip 3) != 0#1 then
         (bioStatePerCoreGlue st.chip 3).host_mem_rdata_capture
       else bioStateHostMemRdata st.chip) := by
  have h := hw_qBioBdma_imemLoad_step_proj st.chip (feedBioRams4 st.rams inp) hTkA hCm
  dsimp only [stepBioBdmaClosedLoop, stepBioBdmaClosedLoopOf]
  refine ⟨fun j => ?_, fun j hDis =>
    hw_qBioBdma_disabled_memValid_preserved st.chip (feedBioRams4 st.rams inp) j hTkA hCm hDis, h.2⟩
  have hj := h.1 j; rw [hw_feedBioRams4_imem_rb_q] at hj; exact hj

private theorem hw_bioram1kx32Step_of_disabled_cmd (ram : Bioram1kx32State)
    (cmdQ : Bioram1kx32Cmd.qtype.interp) (addr : BitVec 10) (wdata : BitVec 32)
    (wrStb psel mv : BitVec 1)
    (hA : cmdA cmdQ = addr) (hD : cmdD cmdQ = wdata)
    (hGwen : cmdGwen cmdQ = ~~~wrStb) (hWen : cmdWen cmdQ = 0x00000000#32)
    (hCen : cmdCen cmdQ = ~~~(mv ||| psel)) :
    let ram' := (bioram1kx32Step ram (bioramCmdFromInterp cmdQ)).1
    (wrStb = 0#1 → ram'.mem = ram.mem) ∧
    (mv = 0#1 → psel = 0#1 → ram' = ram) ∧
    (psel = 1#1 → wrStb = 0#1 → ram'.q = ram.mem addr) ∧
    (psel = 1#1 → wrStb = 1#1 →
      ram'.mem addr = wdata ∧ (∀ a', a' ≠ addr → ram'.mem a' = ram.mem a')) := by
  rcases cmdQ with ⟨cen, gwen, wen, a, d, ⟨⟩⟩
  have h1 : a = addr := hA; have h2 : d = wdata := hD
  have h3 : gwen = ~~~wrStb := hGwen; have h4 : wen = 0x00000000#32 := hWen
  have h5 : cen = ~~~(mv ||| psel) := hCen
  subst h1 h2 h3 h4 h5
  have hOr1 : ∀ x : BitVec 1, ~~~(x ||| 1#1) = 0#1 := by decide
  dsimp only [bioram1kx32Step, bioramCmdFromInterp]
  refine ⟨fun hStb0 => ?_, fun hMv0 hPs0 => ?_, fun hPs1 _ => ?_, fun hPs1 hStb1 => ?_⟩
  · subst hStb0
    by_cases hc : ~~~(mv ||| psel) = 0#1
    · simp only [hc, show ~~~(0#1 : BitVec 1) = 1#1 from rfl, BitVec.reduceEq, ↓reduceIte]
      funext idx; split
      · rw [BitVec.and_zero, BitVec.zero_or,
          show ~~~(0#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
      · rfl
    · simp only [hc, ↓reduceIte]
  · subst hMv0 hPs0
    simp only [show ~~~(0#1 ||| 0#1 : BitVec 1) = 1#1 from rfl, BitVec.reduceEq, ↓reduceIte]
  · subst hPs1; rw [hOr1 mv]; simp only [↓reduceIte]
  · subst hPs1 hStb1; rw [hOr1 mv]
    have hNot0 : ~~~(0x00000000#32 : BitVec 32) = BitVec.allOnes 32 := rfl
    have hNotF : ~~~(BitVec.allOnes 32) = 0#32 := rfl
    simp only [show ~~~(1#1 : BitVec 1) = 0#1 from rfl, ↓reduceIte, hNot0, hNotF,
      BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, true_and]
    intro a' hne; simp only [hne, ↓reduceIte]

private theorem hw_closedLoop_disabled_ram_step
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn) (j : Fin 4)
    (hTkA : bioClosedInTickAclk inp = 1#1) (hCm : inp.cmatpg = 0#1) (hCb : inp.cmbist = 0#1)
    (hEn : (bioStatePerCoreGlue st.chip j).en_sync = 0#1) :
    let pc := bioStatePerCoreGlue st.chip j
    let ram' := (stepBioBdmaClosedLoop st inp).1.rams j
    (pc.host_mem_wr_stb = 0#1 → ram'.mem = (st.rams j).mem) ∧
    (bioStateCoreMemValid st.chip j = 0#1 → pc.psel_sync1 = 0#1 → ram' = st.rams j) ∧
    (pc.psel_sync1 = 1#1 → pc.host_mem_wr_stb = 0#1 →
      ram'.q = (st.rams j).mem pc.host_mem_addr_sync1) ∧
    (pc.psel_sync1 = 1#1 → pc.host_mem_wr_stb = 1#1 →
      ram'.mem pc.host_mem_addr_sync1 = pc.host_mem_wdata ∧
      (∀ a', a' ≠ pc.host_mem_addr_sync1 → ram'.mem a' = (st.rams j).mem a')) := by
  have hEnRaw :
      pcEnSync (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) =
        0#1 := hEn
  have hHost := stepBioBdma_host_imem_access st.chip (feedBioRams4 st.rams inp) j hEnRaw
  rcases hHost with ⟨hA, hD, hGwen, hWen, hCen, _⟩
  dsimp only [stepBioBdmaClosedLoop, stepBioBdmaClosedLoopOf, stepBioRams4]
  have hTk : qget(inp.ticks.tick_aclk) = 1#1 := hTkA
  simp only [hTk, hCm, hCb, and_self, ↓reduceIte]
  exact hw_bioram1kx32Step_of_disabled_cmd (st.rams j) _ _ _ _ _ _ hA hD hGwen hWen hCen

private theorem ctrlBit_zero_of_lo4_zero {rb : BitVec 12}
    (h : rb.extractLsb' 0 4 = 0#4) (c : Fin 4) :
    rb.extractLsb' c.val 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hb := congrArg (fun v : BitVec 4 => v.getLsbD c.val) h
  simpa [c.isLt] using hb

private theorem closedLoop_idle_port_step (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn)
    (k : Fin 4)
    (hF : bioClosedInTickAclk inp = 1#1 ∧ inp.cmatpg = 0#1 ∧ inp.cmbist = 0#1 ∧
          inp.reset_n = 1#1 ∧ bioClosedInApbsPsel inp = 0#1)
    (hDis : (bioStatePerCoreGlue st.chip k).en_sync = 0#1)
    (hCtrl : (bioStateMainSfr st.chip).coreFifo.ctrl.regularBits.extractLsb' 0 4 = 0#4)
    (hRdy : HostImemApbSyncReady (bioStatePerCoreGlue st.chip k))
    (hMv : bioStateCoreMemValid st.chip k = 0#1)
    (hIdl : (bioClosedInApbImem inp k).psel = 0#1) :
    let st' := (stepBioBdmaClosedLoop st inp).1
    (bioStatePerCoreGlue st'.chip k).en_sync = 0#1 ∧
    HostImemApbSyncReady (bioStatePerCoreGlue st'.chip k) ∧
    bioStateCoreMemValid st'.chip k = 0#1 ∧
    st'.rams k = st.rams k := by
  have hp := hw_closedLoop_imemLoad_step_proj st inp hF.1 hF.2.1
  have hr := hw_closedLoop_disabled_ram_step st inp k hF.1 hF.2.1 hF.2.2.1 hDis
  refine ⟨(hp.1 k).enDis hDis (Or.inr (ctrlBit_zero_of_lo4_zero hCtrl k)),
    ⟨(hp.1 k).ps0.trans hIdl, (hp.1 k).ps1.trans hRdy.1, by rw [(hp.1 k).stb, hRdy.2.1]; simp⟩,
    (hp.2.1 k hDis).trans hMv,
    hr.2.1 hMv hRdy.2.1⟩

private theorem hw_runClosedLoop_eq_step {n m : Nat} (h : m = n + 1)
    (f0 : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn) :
    runBioBdmaClosedLoop f0 tr m =
      (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr n) (tr n)).1 := by
  subst h; rfl

private theorem closedLoop_load_one_word_aux
    (j : CoreId) (f0 f1 f2 f3 f4 : BioBdmaFullState)
    (i0 i1 i2 i3 : BioBdmaClosedLoopIn) (paddr : BitVec 12) (w : BitVec 32)
    (hf1 : f1 = (stepBioBdmaClosedLoop f0 i0).1)
    (hf2 : f2 = (stepBioBdmaClosedLoop f1 i1).1)
    (hf3 : f3 = (stepBioBdmaClosedLoop f2 i2).1)
    (hf4 : f4 = (stepBioBdmaClosedLoop f3 i3).1)
    (hInv : BioBdmaImemLoadInv f0)
    (hF0 : bioClosedInTickAclk i0 = 1#1 ∧ i0.cmatpg = 0#1 ∧ i0.cmbist = 0#1 ∧
           i0.reset_n = 1#1 ∧ bioClosedInApbsPsel i0 = 0#1)
    (hF1 : bioClosedInTickAclk i1 = 1#1 ∧ i1.cmatpg = 0#1 ∧ i1.cmbist = 0#1 ∧
           i1.reset_n = 1#1 ∧ bioClosedInApbsPsel i1 = 0#1)
    (hF2 : bioClosedInTickAclk i2 = 1#1 ∧ i2.cmatpg = 0#1 ∧ i2.cmbist = 0#1 ∧
           i2.reset_n = 1#1 ∧ bioClosedInApbsPsel i2 = 0#1)
    (hF3 : bioClosedInTickAclk i3 = 1#1 ∧ i3.cmatpg = 0#1 ∧ i3.cmbist = 0#1 ∧
           i3.reset_n = 1#1 ∧ bioClosedInApbsPsel i3 = 0#1)
    (hWr0 : bioClosedInApbImem i0 j = apbWriteAccessRec paddr w)
    (hWr1 : bioClosedInApbImem i1 j = apbWriteAccessRec paddr w)
    (hIdl2 : (bioClosedInApbImem i2 j).psel = 0#1)
    (hIdl3 : (bioClosedInApbImem i3 j).psel = 0#1)
    (hO0 : ∀ k : CoreId, k ≠ j → (bioClosedInApbImem i0 k).psel = 0#1)
    (hO1 : ∀ k : CoreId, k ≠ j → (bioClosedInApbImem i1 k).psel = 0#1)
    (hO2 : ∀ k : CoreId, k ≠ j → (bioClosedInApbImem i2 k).psel = 0#1)
    (hO3 : ∀ k : CoreId, k ≠ j → (bioClosedInApbImem i3 k).psel = 0#1) :
    let a : BitVec 10 := paddr.extractLsb' 2 10
    BioBdmaImemLoadInv f4 ∧
    (f4.rams j).mem a = w ∧
    (∀ a', a' ≠ a → (f4.rams j).mem a' = (f0.rams j).mem a') ∧
    (∀ k : CoreId, k ≠ j → f4.rams k = f0.rams k) := by
  have hCtrl0 := hInv.2.1
  have hCtrl1 : (bioStateMainSfr f1.chip).coreFifo.ctrl.regularBits.extractLsb' 0 4 = 0#4 := by
    rw [hf1, stepBioBdmaClosedLoop_sfrCtrl_preserved f0 i0 hF0.2.2.2.1 (Or.inr hF0.2.2.2.2)]
    exact hCtrl0
  have hCtrl2 : (bioStateMainSfr f2.chip).coreFifo.ctrl.regularBits.extractLsb' 0 4 = 0#4 := by
    rw [hf2, stepBioBdmaClosedLoop_sfrCtrl_preserved f1 i1 hF1.2.2.2.1 (Or.inr hF1.2.2.2.2)]
    exact hCtrl1
  have hCtrl3 : (bioStateMainSfr f3.chip).coreFifo.ctrl.regularBits.extractLsb' 0 4 = 0#4 := by
    rw [hf3, stepBioBdmaClosedLoop_sfrCtrl_preserved f2 i2 hF2.2.2.2.1 (Or.inr hF2.2.2.2.2)]
    exact hCtrl2
  have hCtrl4 : (bioStateMainSfr f4.chip).coreFifo.ctrl.regularBits.extractLsb' 0 4 = 0#4 := by
    rw [hf4, stepBioBdmaClosedLoop_sfrCtrl_preserved f3 i3 hF3.2.2.2.1 (Or.inr hF3.2.2.2.2)]
    exact hCtrl3
  let a : BitVec 10 := paddr.extractLsb' 2 10
  have hDis0j := hInv.1 j; have hRdy0j := hInv.2.2.1 j; have hMv0j := hInv.2.2.2 j
  have hp0 := hw_closedLoop_imemLoad_step_proj f0 i0 hF0.1 hF0.2.1
  have hr0 := hw_closedLoop_disabled_ram_step f0 i0 j hF0.1 hF0.2.1 hF0.2.2.1 hDis0j
  have hd1j : (bioStatePerCoreGlue f1.chip j).en_sync = 0#1 := by
    rw [hf1]; exact (hp0.1 j).enDis hDis0j (Or.inr (ctrlBit_zero_of_lo4_zero hCtrl0 j))
  have hmv1j : bioStateCoreMemValid f1.chip j = 0#1 := by
    rw [hf1]; exact (hp0.2.1 j hDis0j).trans hMv0j
  have f1_ps0 : (bioStatePerCoreGlue f1.chip j).psel_sync0 = 1#1 := by
    rw [hf1]; exact (hp0.1 j).ps0.trans (congrArg ApbSlaveIn.psel hWr0)
  have f1_ps1 : (bioStatePerCoreGlue f1.chip j).psel_sync1 = 0#1 := by
    rw [hf1]; exact (hp0.1 j).ps1.trans hRdy0j.1
  have f1_pw0 : (bioStatePerCoreGlue f1.chip j).pwrite_sync0 = 1#1 := by
    rw [hf1]; exact (hp0.1 j).pw0.trans (congrArg ApbSlaveIn.pwrite hWr0)
  have f1_pe0 : (bioStatePerCoreGlue f1.chip j).penable_sync0 = 1#1 := by
    rw [hf1]; exact (hp0.1 j).pe0.trans (congrArg ApbSlaveIn.penable hWr0)
  have f1_wd0 : (bioStatePerCoreGlue f1.chip j).host_mem_wdata_sync0 = w := by
    rw [hf1]; exact (hp0.1 j).wd0.trans (congrArg ApbSlaveIn.pwdata hWr0)
  have f1_stb : (bioStatePerCoreGlue f1.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf1, (hp0.1 j).stb, hRdy0j.2.1]; simp
  have hm1j : (f1.rams j).mem = (f0.rams j).mem := by rw [hf1]; exact hr0.1 hRdy0j.2.2
  have hp1 := hw_closedLoop_imemLoad_step_proj f1 i1 hF1.1 hF1.2.1
  have hr1 := hw_closedLoop_disabled_ram_step f1 i1 j hF1.1 hF1.2.1 hF1.2.2.1 hd1j
  have hd2j : (bioStatePerCoreGlue f2.chip j).en_sync = 0#1 := by
    rw [hf2]; exact (hp1.1 j).enDis hd1j (Or.inr (ctrlBit_zero_of_lo4_zero hCtrl1 j))
  have hmv2j : bioStateCoreMemValid f2.chip j = 0#1 := by
    rw [hf2]; exact (hp1.2.1 j hd1j).trans hmv1j
  have f2_ps0 : (bioStatePerCoreGlue f2.chip j).psel_sync0 = 1#1 := by
    rw [hf2]; exact (hp1.1 j).ps0.trans (congrArg ApbSlaveIn.psel hWr1)
  have f2_ps1 : (bioStatePerCoreGlue f2.chip j).psel_sync1 = 1#1 := by
    rw [hf2]; exact (hp1.1 j).ps1.trans f1_ps0
  have f2_pw1 : (bioStatePerCoreGlue f2.chip j).pwrite_sync1 = 1#1 := by
    rw [hf2]; exact (hp1.1 j).pw1.trans f1_pw0
  have f2_pe1 : (bioStatePerCoreGlue f2.chip j).penable_sync1 = 1#1 := by
    rw [hf2]; exact (hp1.1 j).pe1.trans f1_pe0
  have f2_ad0 : (bioStatePerCoreGlue f2.chip j).host_mem_addr_sync0 = a := by
    rw [hf2]; exact (hp1.1 j).ad0.trans
      (congrArg (fun x : ApbSlaveIn => x.paddr.extractLsb' 2 10) hWr1)
  have f2_wd1 : (bioStatePerCoreGlue f2.chip j).host_mem_wdata_sync1 = w := by
    rw [hf2]; exact (hp1.1 j).wd1.trans f1_wd0
  have f2_hwr : (bioStatePerCoreGlue f2.chip j).host_mem_wr = 0#1 := by
    rw [hf2, (hp1.1 j).hwr, f1_ps1]; simp
  have f2_stb : (bioStatePerCoreGlue f2.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf2, (hp1.1 j).stb, f1_ps1]; simp
  have hm2j : (f2.rams j).mem = (f0.rams j).mem := by
    rw [hf2]; exact (hr1.1 f1_stb).trans hm1j
  have hp2 := hw_closedLoop_imemLoad_step_proj f2 i2 hF2.1 hF2.2.1
  have hr2 := hw_closedLoop_disabled_ram_step f2 i2 j hF2.1 hF2.2.1 hF2.2.2.1 hd2j
  have hd3j : (bioStatePerCoreGlue f3.chip j).en_sync = 0#1 := by
    rw [hf3]; exact (hp2.1 j).enDis hd2j (Or.inr (ctrlBit_zero_of_lo4_zero hCtrl2 j))
  have hmv3j : bioStateCoreMemValid f3.chip j = 0#1 := by
    rw [hf3]; exact (hp2.2.1 j hd2j).trans hmv2j
  have f3_ps0 : (bioStatePerCoreGlue f3.chip j).psel_sync0 = 0#1 := by
    rw [hf3]; exact (hp2.1 j).ps0.trans hIdl2
  have f3_ps1 : (bioStatePerCoreGlue f3.chip j).psel_sync1 = 1#1 := by
    rw [hf3]; exact (hp2.1 j).ps1.trans f2_ps0
  have f3_ad1 : (bioStatePerCoreGlue f3.chip j).host_mem_addr_sync1 = a := by
    rw [hf3]; exact (hp2.1 j).ad1.trans f2_ad0
  have f3_hwr : (bioStatePerCoreGlue f3.chip j).host_mem_wr = 1#1 := by
    rw [hf3, (hp2.1 j).hwr, f2_ps1, f2_pw1, f2_pe1]; decide
  have f3_stb : (bioStatePerCoreGlue f3.chip j).host_mem_wr_stb = 1#1 := by
    rw [hf3, (hp2.1 j).stb, f2_ps1, f2_pw1, f2_pe1, f2_hwr]; decide
  have f3_wdat : (bioStatePerCoreGlue f3.chip j).host_mem_wdata = w := by
    rw [hf3, (hp2.1 j).wdat, f2_ps1, f2_pw1, f2_pe1, f2_hwr, f2_wd1]; simp
  have hm3j : (f3.rams j).mem = (f0.rams j).mem := by
    rw [hf3]; exact (hr2.1 f2_stb).trans hm2j
  have hp3 := hw_closedLoop_imemLoad_step_proj f3 i3 hF3.1 hF3.2.1
  have hr3 := hw_closedLoop_disabled_ram_step f3 i3 j hF3.1 hF3.2.1 hF3.2.2.1 hd3j
  have hd4j : (bioStatePerCoreGlue f4.chip j).en_sync = 0#1 := by
    rw [hf4]; exact (hp3.1 j).enDis hd3j (Or.inr (ctrlBit_zero_of_lo4_zero hCtrl3 j))
  have hmv4j : bioStateCoreMemValid f4.chip j = 0#1 := by
    rw [hf4]; exact (hp3.2.1 j hd3j).trans hmv3j
  have f4_rdyj : HostImemApbSyncReady (bioStatePerCoreGlue f4.chip j) :=
    ⟨by rw [hf4]; exact (hp3.1 j).ps0.trans hIdl3,
     by rw [hf4]; exact (hp3.1 j).ps1.trans f3_ps0,
     by rw [hf4, (hp3.1 j).stb, f3_hwr]; simp⟩
  have hCommit := hr3.2.2.2 f3_ps1 f3_stb
  rw [f3_ad1, f3_wdat, hm3j, ← hf4] at hCommit
  have hOther : ∀ k : CoreId, k ≠ j →
      (bioStatePerCoreGlue f4.chip k).en_sync = 0#1 ∧
      HostImemApbSyncReady (bioStatePerCoreGlue f4.chip k) ∧
      bioStateCoreMemValid f4.chip k = 0#1 ∧
      f4.rams k = f0.rams k := by
    intro k hne
    have s1 := closedLoop_idle_port_step f0 i0 k hF0 (hInv.1 k) hCtrl0 (hInv.2.2.1 k)
      (hInv.2.2.2 k) (hO0 k hne)
    rw [← hf1] at s1
    have s2 := closedLoop_idle_port_step f1 i1 k hF1 s1.1 hCtrl1 s1.2.1 s1.2.2.1 (hO1 k hne)
    rw [← hf2] at s2
    have s3 := closedLoop_idle_port_step f2 i2 k hF2 s2.1 hCtrl2 s2.2.1 s2.2.2.1 (hO2 k hne)
    rw [← hf3] at s3
    have s4 := closedLoop_idle_port_step f3 i3 k hF3 s3.1 hCtrl3 s3.2.1 s3.2.2.1 (hO3 k hne)
    rw [← hf4] at s4
    exact ⟨s4.1, s4.2.1, s4.2.2.1,
      s4.2.2.2.trans (s3.2.2.2.trans (s2.2.2.2.trans s1.2.2.2))⟩
  refine ⟨⟨fun c => ?_, hCtrl4, fun c => ?_, fun c => ?_⟩,
    hCommit.1, hCommit.2, fun k hne => (hOther k hne).2.2.2⟩
  · by_cases hcj : c = j
    · subst hcj; exact hd4j
    · exact (hOther c hcj).1
  · by_cases hcj : c = j
    · subst hcj; exact f4_rdyj
    · exact (hOther c hcj).2.1
  · by_cases hcj : c = j
    · subst hcj; exact hmv4j
    · exact (hOther c hcj).2.2.1

/-- **4-Cycle Single-Word Closed-Loop IMEM Write (`stepBioBdmaClosedLoop_load_one_word`,
`<= std3`):** Starting from any `BioBdmaFullState` satisfying `BioBdmaImemLoadInv`, holding host
APB write `(paddr, w)` on `apbs_imem[j]` across cycles `0, 1` and idle across cycles `2, 3` (with
all other ports `k ≠ j` idle across cycles `0..3`) over 4 active-`aclk` cycles:
1. Commits `w` into `(rams' j).mem (paddr[11:2])` and preserves all other `1,023` words of `rams j`.
2. Preserves ALL 3 other cores' RAMs identically (`∀ k ≠ j, rams' k = st.rams k`, both `.mem`/`.q`).
3. Restores `BioBdmaImemLoadInv` at cycle `4` so multi-word writes chain inductively! -/
theorem stepBioBdmaClosedLoop_load_one_word
    (j : CoreId) (st : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn)
    (paddr : BitVec 12) (w : BitVec 32)
    (hInv : BioBdmaImemLoadInv st)
    (hFunc : ∀ t < 4,
      bioClosedInTickAclk (tr t) = 1#1 ∧ (tr t).cmatpg = 0#1 ∧ (tr t).cmbist = 0#1 ∧
      (tr t).reset_n = 1#1 ∧ bioClosedInApbsPsel (tr t) = 0#1)
    (hWr0 : bioClosedInApbImem (tr 0) j = apbWriteAccessRec paddr w)
    (hWr1 : bioClosedInApbImem (tr 1) j = apbWriteAccessRec paddr w)
    (hIdl2 : (bioClosedInApbImem (tr 2) j).psel = 0#1)
    (hIdl3 : (bioClosedInApbImem (tr 3) j).psel = 0#1)
    (hOtherIdle : ∀ t < 4, ∀ k : CoreId, k ≠ j → (bioClosedInApbImem (tr t) k).psel = 0#1) :
    let st4 := runBioBdmaClosedLoop st tr 4
    let a : BitVec 10 := paddr.extractLsb' 2 10
    BioBdmaImemLoadInv st4 ∧
    (st4.rams j).mem a = w ∧
    (∀ a', a' ≠ a → (st4.rams j).mem a' = (st.rams j).mem a') ∧
    (∀ k : CoreId, k ≠ j → st4.rams k = st.rams k) :=
  closedLoop_load_one_word_aux j st
    (runBioBdmaClosedLoop st tr 1) (runBioBdmaClosedLoop st tr 2)
    (runBioBdmaClosedLoop st tr 3) (runBioBdmaClosedLoop st tr 4)
    (tr 0) (tr 1) (tr 2) (tr 3) paddr w
    (hw_runClosedLoop_eq_step (n := 0) (m := 1) rfl st tr)
    (hw_runClosedLoop_eq_step (n := 1) (m := 2) rfl st tr)
    (hw_runClosedLoop_eq_step (n := 2) (m := 3) rfl st tr)
    (hw_runClosedLoop_eq_step (n := 3) (m := 4) rfl st tr)
    hInv (hFunc 0 (by decide)) (hFunc 1 (by decide)) (hFunc 2 (by decide)) (hFunc 3 (by decide))
    hWr0 hWr1 hIdl2 hIdl3
    (hOtherIdle 0 (by decide)) (hOtherIdle 1 (by decide))
    (hOtherIdle 2 (by decide)) (hOtherIdle 3 (by decide))

private theorem hw_hostRdata_select_j (j : Fin 4)
    (r : Fin 4 → BitVec 1) (c : Fin 4 → BitVec 32) (d w : BitVec 32)
    (hHi : ∀ k : Fin 4, k.val < j.val → r k = 0#1)
    (hSelf : r j = 1#1) (hCap : c j = w) :
    (if r 0 != 0#1 then c 0
     else if r 1 != 0#1 then c 1
     else if r 2 != 0#1 then c 2
     else if r 3 != 0#1 then c 3
     else d) = w := by
  rcases j with ⟨nj, hnj⟩
  match nj, hnj with
  | 0, _ =>
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    rw [h0] at hSelf hCap; rw [hSelf, hCap]; rfl
  | 1, _ =>
    have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have hi0 : r 0 = 0#1 := hHi 0 (by omega)
    rw [h1] at hSelf hCap; rw [hi0, hSelf, hCap]; rfl
  | 2, _ =>
    have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have hi0 : r 0 = 0#1 := hHi 0 (by omega)
    have hi1 : r 1 = 0#1 := hHi 1 (by omega)
    rw [h2] at hSelf hCap; rw [hi0, hi1, hSelf, hCap]; rfl
  | 3, _ =>
    have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    have hi0 : r 0 = 0#1 := hHi 0 (by omega)
    have hi1 : r 1 = 0#1 := hHi 1 (by omega)
    have hi2 : r 2 = 0#1 := hHi 2 (by omega)
    rw [h3] at hSelf hCap; rw [hi0, hi1, hi2, hSelf, hCap]; rfl

private theorem closedLoop_readback_one_word_aux
    (j : CoreId) (f0 f1 f2 f3 f4 f5 : BioBdmaFullState)
    (i0 i1 i2 i3 i4 i5 : BioBdmaClosedLoopIn) (paddr : BitVec 12) (w : BitVec 32)
    (hf1 : f1 = (stepBioBdmaClosedLoop f0 i0).1)
    (hf2 : f2 = (stepBioBdmaClosedLoop f1 i1).1)
    (hf3 : f3 = (stepBioBdmaClosedLoop f2 i2).1)
    (hf4 : f4 = (stepBioBdmaClosedLoop f3 i3).1)
    (hf5 : f5 = (stepBioBdmaClosedLoop f4 i4).1)
    (hInv : BioBdmaImemLoadInv f0)
    (hMemW : (f0.rams j).mem (paddr.extractLsb' 2 10) = w)
    (hF0 : bioClosedInTickAclk i0 = 1#1 ∧ i0.cmatpg = 0#1 ∧ i0.cmbist = 0#1 ∧
           i0.reset_n = 1#1 ∧ bioClosedInApbsPsel i0 = 0#1)
    (hF1 : bioClosedInTickAclk i1 = 1#1 ∧ i1.cmatpg = 0#1 ∧ i1.cmbist = 0#1 ∧
           i1.reset_n = 1#1 ∧ bioClosedInApbsPsel i1 = 0#1)
    (hF2 : bioClosedInTickAclk i2 = 1#1 ∧ i2.cmatpg = 0#1 ∧ i2.cmbist = 0#1 ∧
           i2.reset_n = 1#1 ∧ bioClosedInApbsPsel i2 = 0#1)
    (hF3 : bioClosedInTickAclk i3 = 1#1 ∧ i3.cmatpg = 0#1 ∧ i3.cmbist = 0#1 ∧
           i3.reset_n = 1#1 ∧ bioClosedInApbsPsel i3 = 0#1)
    (hF4 : bioClosedInTickAclk i4 = 1#1 ∧ i4.cmatpg = 0#1 ∧ i4.cmbist = 0#1 ∧
           i4.reset_n = 1#1 ∧ bioClosedInApbsPsel i4 = 0#1)
    (hRd0 : bioClosedInApbImem i0 j = apbReadAccessRec paddr)
    (hRd1 : bioClosedInApbImem i1 j = apbReadAccessRec paddr)
    (hRd2 : bioClosedInApbImem i2 j = apbReadAccessRec paddr)
    (hNoHiRd : ∀ k : CoreId, k.val < j.val → (bioClosedInApbImem i2 k).psel = 0#1) :
    (f3.rams j).q = w ∧
    (bioStatePerCoreGlue f4.chip j).host_mem_rdata_capture = w ∧
    bioOutApbxImem (stepBioBdmaClosedLoop f5 i5).2 j =
      { prdata := w, pready := 1#1, pslverr := 0#1 } := by
  let a : BitVec 10 := paddr.extractLsb' 2 10
  have hDis0 := hInv.1 j; have hRdy0 := hInv.2.2.1 j
  have hCtrl0 := ctrlBit_zero_of_lo4_zero hInv.2.1 j
  have hp0 := (hw_closedLoop_imemLoad_step_proj f0 i0 hF0.1 hF0.2.1).1 j
  have hr0 := hw_closedLoop_disabled_ram_step f0 i0 j hF0.1 hF0.2.1 hF0.2.2.1 hDis0
  have hc0 := stepBioBdmaClosedLoop_sfrCtrl_preserved f0 i0 hF0.2.2.2.1 (Or.inr hF0.2.2.2.2)
  have hd1 : (bioStatePerCoreGlue f1.chip j).en_sync = 0#1 := by
    rw [hf1]; exact hp0.enDis hDis0 (Or.inr hCtrl0)
  have hCtrl1 : (bioStateMainSfr f1.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 := by
    rw [hf1, hc0]; exact hCtrl0
  have f1_ps0 : (bioStatePerCoreGlue f1.chip j).psel_sync0 = 1#1 := by
    rw [hf1]; exact hp0.ps0.trans (congrArg ApbSlaveIn.psel hRd0)
  have f1_ps1 : (bioStatePerCoreGlue f1.chip j).psel_sync1 = 0#1 := by
    rw [hf1]; exact hp0.ps1.trans hRdy0.1
  have f1_pw0 : (bioStatePerCoreGlue f1.chip j).pwrite_sync0 = 0#1 := by
    rw [hf1]; exact hp0.pw0.trans (congrArg ApbSlaveIn.pwrite hRd0)
  have f1_pe0 : (bioStatePerCoreGlue f1.chip j).penable_sync0 = 1#1 := by
    rw [hf1]; exact hp0.pe0.trans (congrArg ApbSlaveIn.penable hRd0)
  have f1_ad0 : (bioStatePerCoreGlue f1.chip j).host_mem_addr_sync0 = a := by
    rw [hf1]; exact hp0.ad0.trans (congrArg (fun x : ApbSlaveIn => x.paddr.extractLsb' 2 10) hRd0)
  have f1_stb : (bioStatePerCoreGlue f1.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf1, hp0.stb, hRdy0.2.1]; simp
  have hm1 : (f1.rams j).mem = (f0.rams j).mem := by rw [hf1]; exact hr0.1 hRdy0.2.2
  have hp1 := (hw_closedLoop_imemLoad_step_proj f1 i1 hF1.1 hF1.2.1).1 j
  have hr1 := hw_closedLoop_disabled_ram_step f1 i1 j hF1.1 hF1.2.1 hF1.2.2.1 hd1
  have hd2 : (bioStatePerCoreGlue f2.chip j).en_sync = 0#1 := by
    rw [hf2]; exact hp1.enDis hd1 (Or.inr hCtrl1)
  have f2_ps0 : (bioStatePerCoreGlue f2.chip j).psel_sync0 = 1#1 := by
    rw [hf2]; exact hp1.ps0.trans (congrArg ApbSlaveIn.psel hRd1)
  have f2_ps1 : (bioStatePerCoreGlue f2.chip j).psel_sync1 = 1#1 := by
    rw [hf2]; exact hp1.ps1.trans f1_ps0
  have f2_pw0 : (bioStatePerCoreGlue f2.chip j).pwrite_sync0 = 0#1 := by
    rw [hf2]; exact hp1.pw0.trans (congrArg ApbSlaveIn.pwrite hRd1)
  have f2_pw1 : (bioStatePerCoreGlue f2.chip j).pwrite_sync1 = 0#1 := by
    rw [hf2]; exact hp1.pw1.trans f1_pw0
  have f2_pe0 : (bioStatePerCoreGlue f2.chip j).penable_sync0 = 1#1 := by
    rw [hf2]; exact hp1.pe0.trans (congrArg ApbSlaveIn.penable hRd1)
  have f2_pe1 : (bioStatePerCoreGlue f2.chip j).penable_sync1 = 1#1 := by
    rw [hf2]; exact hp1.pe1.trans f1_pe0
  have f2_ad1 : (bioStatePerCoreGlue f2.chip j).host_mem_addr_sync1 = a := by
    rw [hf2]; exact hp1.ad1.trans f1_ad0
  have f2_stb : (bioStatePerCoreGlue f2.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf2, hp1.stb, f1_ps1]; simp
  have hm2 : (f2.rams j).mem = (f0.rams j).mem := by rw [hf2]; exact (hr1.1 f1_stb).trans hm1
  have hp2All := (hw_closedLoop_imemLoad_step_proj f2 i2 hF2.1 hF2.2.1).1
  have hp2 := hp2All j
  have hr2 := hw_closedLoop_disabled_ram_step f2 i2 j hF2.1 hF2.2.1 hF2.2.2.1 hd2
  have f3_ps0 : (bioStatePerCoreGlue f3.chip j).psel_sync0 = 1#1 := by
    rw [hf3]; exact hp2.ps0.trans (congrArg ApbSlaveIn.psel hRd2)
  have f3_pw0 : (bioStatePerCoreGlue f3.chip j).pwrite_sync0 = 0#1 := by
    rw [hf3]; exact hp2.pw0.trans (congrArg ApbSlaveIn.pwrite hRd2)
  have f3_pe0 : (bioStatePerCoreGlue f3.chip j).penable_sync0 = 1#1 := by
    rw [hf3]; exact hp2.pe0.trans (congrArg ApbSlaveIn.penable hRd2)
  have hq3 : (f3.rams j).q = w := by
    rw [hf3]
    have hq := hr2.2.2.1 f2_ps1 f2_stb
    rw [f2_ad1, hm2, hMemW] at hq; exact hq
  have hHiPs0_3 : ∀ k : CoreId, k.val < j.val →
      (bioStatePerCoreGlue f3.chip k).psel_sync0 = 0#1 := fun k hk => by
    rw [hf3]; exact (hp2All k).ps0.trans (hNoHiRd k hk)
  have hp3All := (hw_closedLoop_imemLoad_step_proj f3 i3 hF3.1 hF3.2.1).1
  have hp3 := hp3All j
  have f4_ps1 : (bioStatePerCoreGlue f4.chip j).psel_sync1 = 1#1 := by
    rw [hf4]; exact hp3.ps1.trans f3_ps0
  have f4_pw1 : (bioStatePerCoreGlue f4.chip j).pwrite_sync1 = 0#1 := by
    rw [hf4]; exact hp3.pw1.trans f3_pw0
  have f4_pe1 : (bioStatePerCoreGlue f4.chip j).penable_sync1 = 1#1 := by
    rw [hf4]; exact hp3.pe1.trans f3_pe0
  have hCap4 : (bioStatePerCoreGlue f4.chip j).host_mem_rdata_capture = w := by
    rw [hf4]; exact hp3.cap.trans hq3
  have hHiRd4 : ∀ k : CoreId, k.val < j.val →
      hwPcHostRdBit (bioStatePerCoreGlue f4.chip k) = 0#1 := fun k hk => by
    have hps1 : (bioStatePerCoreGlue f4.chip k).psel_sync1 = 0#1 := by
      rw [hf4]; exact (hp3All k).ps1.trans (hHiPs0_3 k hk)
    dsimp only [hwPcHostRdBit]; rw [hps1]; simp
  have hSelfRd4 : hwPcHostRdBit (bioStatePerCoreGlue f4.chip j) = 1#1 := by
    dsimp only [hwPcHostRdBit]; rw [f4_ps1, f4_pw1, f4_pe1]; decide
  have hMux4 := (hw_closedLoop_imemLoad_step_proj f4 i4 hF4.1 hF4.2.1).2.2
  have hRdata5 : bioStateHostMemRdata f5.chip = w := by
    rw [hf5, hMux4]
    exact hw_hostRdata_select_j j (fun k => hwPcHostRdBit (bioStatePerCoreGlue f4.chip k))
      (fun k => (bioStatePerCoreGlue f4.chip k).host_mem_rdata_capture)
      (bioStateHostMemRdata f4.chip) w hHiRd4 hSelfRd4 hCap4
  refine ⟨hq3, hCap4, ?_⟩
  have hOut5 := stepBioBdma_apbx_imem_out f5.chip (feedBioRams4 f5.rams i5) j
  dsimp only [qBioBdma] at hOut5
  dsimp only [stepBioBdmaClosedLoop, stepBioBdmaClosedLoopOf]
  rw [hOut5, hRdata5]

/-- **5-Cycle Closed-Loop APB IMEM Readback (`stepBioBdmaClosedLoop_readback_one_word`,
`<= std3`):**
From any state satisfying `BioBdmaImemLoadInv` with `(st.rams j).mem (paddr[11:2]) = w`, holding a
host APB read at `paddr` on `apbs_imem[j]` across cycles `0, 1, 2` (with higher-priority ports
`k < j` idle at cycle `2`) returns `w` on `(rams j).q` at cycle `3`, `host_mem_rdata_capture` at
cycle `4`, and top-level `apbx_imem[j]` (`prdata = w, pready = 1, pslverr = 0`) at cycle `5`. -/
theorem stepBioBdmaClosedLoop_readback_one_word
    (j : CoreId) (st : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn)
    (paddr : BitVec 12) (w : BitVec 32)
    (hInv : BioBdmaImemLoadInv st)
    (hMemW : (st.rams j).mem (paddr.extractLsb' 2 10) = w)
    (hFunc : ∀ t < 5,
      bioClosedInTickAclk (tr t) = 1#1 ∧ (tr t).cmatpg = 0#1 ∧ (tr t).cmbist = 0#1 ∧
      (tr t).reset_n = 1#1 ∧ bioClosedInApbsPsel (tr t) = 0#1)
    (hRd0 : bioClosedInApbImem (tr 0) j = apbReadAccessRec paddr)
    (hRd1 : bioClosedInApbImem (tr 1) j = apbReadAccessRec paddr)
    (hRd2 : bioClosedInApbImem (tr 2) j = apbReadAccessRec paddr)
    (hNoHiRd : ∀ k : CoreId, k.val < j.val → (bioClosedInApbImem (tr 2) k).psel = 0#1) :
    ((runBioBdmaClosedLoop st tr 3).rams j).q = w ∧
    (bioStatePerCoreGlue (runBioBdmaClosedLoop st tr 4).chip j).host_mem_rdata_capture = w ∧
    bioOutApbxImem (stepBioBdmaClosedLoop (runBioBdmaClosedLoop st tr 5) (tr 5)).2 j =
      { prdata := w, pready := 1#1, pslverr := 0#1 } :=
  closedLoop_readback_one_word_aux j st
    (runBioBdmaClosedLoop st tr 1) (runBioBdmaClosedLoop st tr 2)
    (runBioBdmaClosedLoop st tr 3) (runBioBdmaClosedLoop st tr 4) (runBioBdmaClosedLoop st tr 5)
    (tr 0) (tr 1) (tr 2) (tr 3) (tr 4) (tr 5) paddr w
    (hw_runClosedLoop_eq_step (n := 0) (m := 1) rfl st tr)
    (hw_runClosedLoop_eq_step (n := 1) (m := 2) rfl st tr)
    (hw_runClosedLoop_eq_step (n := 2) (m := 3) rfl st tr)
    (hw_runClosedLoop_eq_step (n := 3) (m := 4) rfl st tr)
    (hw_runClosedLoop_eq_step (n := 4) (m := 5) rfl st tr)
    hInv hMemW
    (hFunc 0 (by decide)) (hFunc 1 (by decide)) (hFunc 2 (by decide))
    (hFunc 3 (by decide)) (hFunc 4 (by decide))
    hRd0 hRd1 hRd2 hNoHiRd

/-- Last-write-wins lookup over a list of `(coreId, wordAddr, wordData)` IMEM writes. -/
@[expose] def applyWordWritesOpt (writes : List (CoreId × BitVec 10 × BitVec 32))
    (c : CoreId) (a : BitVec 10) : Option (BitVec 32) :=
  writes.foldl (fun acc e => if e.1 == c && e.2.1 == a then some e.2.2 else acc) none

private theorem applyWordWritesOpt_foldl_some (writes : List (CoreId × BitVec 10 × BitVec 32))
    (c : CoreId) (a : BitVec 10) (init : Option (BitVec 32)) (fallback : BitVec 32) :
    (writes.foldl (fun acc e => if e.1 == c && e.2.1 == a then some e.2.2 else acc) init).getD
        fallback =
      (applyWordWritesOpt writes c a).getD (init.getD fallback) := by
  induction writes generalizing init fallback with
  | nil => rfl
  | cons hd tl ih =>
    simp only [applyWordWritesOpt, List.foldl_cons]
    by_cases h : (hd.1 == c && hd.2.1 == a) = true
    · simp only [h, ↓reduceIte]
      exact (ih (some hd.2.2) fallback).trans (ih (some hd.2.2) (init.getD fallback)).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih init fallback

private theorem applyWordWritesOpt_cons (hd : CoreId × BitVec 10 × BitVec 32)
    (tl : List (CoreId × BitVec 10 × BitVec 32)) (c : CoreId) (a : BitVec 10)
    (fallback : BitVec 32) :
    (applyWordWritesOpt (hd :: tl) c a).getD fallback =
      (applyWordWritesOpt tl c a).getD (if hd.1 = c ∧ hd.2.1 = a then hd.2.2 else fallback) := by
  have hL : applyWordWritesOpt (hd :: tl) c a =
      tl.foldl (fun acc e => if e.1 == c && e.2.1 == a then some e.2.2 else acc)
        (if hd.1 == c && hd.2.1 == a then some hd.2.2 else none) := rfl
  rw [hL]
  by_cases h : hd.1 = c ∧ hd.2.1 = a
  · rcases h with ⟨h1, h2⟩
    have hb : (hd.1 == c && hd.2.1 == a) = true := by simp [h1, h2]
    rw [hb]; simp only [h1, h2, and_self, ↓reduceIte]
    exact applyWordWritesOpt_foldl_some tl c a (some hd.2.2) fallback
  · have hb : (hd.1 == c && hd.2.1 == a) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      by_cases h1 : hd.1 = c
      · exact Or.inr fun h2 => h ⟨h1, h2⟩
      · exact Or.inl h1
    simp only [hb, h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem wordShl2_extract_hi10 (word : BitVec 10) :
    (word.zeroExtend 12 <<< 2).extractLsb' 2 10 = word := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have := word.isLt
  have hm : word.toNat % 2 ^ 12 = word.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hm]; omega

/-- Predicate asserting that `tr` drives each `(cid, word, data)` in `writes` over its 4-cycle
window `[4 * idx, 4 * idx + 4)` on active functional `aclk` with idle main APB and idle peer ports.
-/
@[expose] def DrivesImemWordList (writes : List (CoreId × BitVec 10 × BitVec 32))
    (tr : Nat → BioBdmaClosedLoopIn) : Prop :=
  ∀ (idx : Nat) (hIdx : idx < writes.length),
    let (j, word, w) := writes[idx]
    let paddr : BitVec 12 := word.zeroExtend 12 <<< 2
    (∀ d < 4,
      bioClosedInTickAclk (tr (4 * idx + d)) = 1#1 ∧ (tr (4 * idx + d)).cmatpg = 0#1 ∧
      (tr (4 * idx + d)).cmbist = 0#1 ∧ (tr (4 * idx + d)).reset_n = 1#1 ∧
      bioClosedInApbsPsel (tr (4 * idx + d)) = 0#1) ∧
    bioClosedInApbImem (tr (4 * idx + 0)) j = apbWriteAccessRec paddr w ∧
    bioClosedInApbImem (tr (4 * idx + 1)) j = apbWriteAccessRec paddr w ∧
    (bioClosedInApbImem (tr (4 * idx + 2)) j).psel = 0#1 ∧
    (bioClosedInApbImem (tr (4 * idx + 3)) j).psel = 0#1 ∧
    (∀ d < 4, ∀ k : CoreId, k ≠ j → (bioClosedInApbImem (tr (4 * idx + d)) k).psel = 0#1)

/-- **Inductive Multi-Word 4-Core Closed-Loop IMEM Loader (`runBioBdmaClosedLoop_load_wordList`,
`<= std3`):** Running `4 * writes.length` active-`aclk` cycles of `11,849`-FF
`runBioBdmaClosedLoop` from any `BioBdmaImemLoadInv` state commits every `(cid, word, data)` entry
in `writes` (last-write-wins), preserves all untouched addresses and untouched cores' RAMs, and
restores `BioBdmaImemLoadInv`. -/
theorem runBioBdmaClosedLoop_load_wordList
    (writes : List (CoreId × BitVec 10 × BitVec 32))
    (st0 : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn)
    (hInv0 : BioBdmaImemLoadInv st0)
    (hDrives : DrivesImemWordList writes tr) :
    let stEnd := runBioBdmaClosedLoop st0 tr (4 * writes.length)
    BioBdmaImemLoadInv stEnd ∧
    (∀ (c : CoreId) (a : BitVec 10),
      (stEnd.rams c).mem a = (applyWordWritesOpt writes c a).getD ((st0.rams c).mem a)) ∧
    (∀ (c : CoreId), (∀ e ∈ writes, e.1 ≠ c) → stEnd.rams c = st0.rams c) := by
  induction writes generalizing st0 tr with
  | nil =>
    exact ⟨hInv0, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨j, word, w⟩
    have h0 := hDrives 0 (by simp)
    dsimp only at h0
    have hOne := stepBioBdmaClosedLoop_load_one_word j st0 tr (word.zeroExtend 12 <<< 2) w hInv0
      (fun d hd => by simpa [Nat.zero_add] using h0.1 d hd)
      (by simpa [Nat.zero_add] using h0.2.1)
      (by simpa [Nat.zero_add] using h0.2.2.1)
      (by simpa [Nat.zero_add] using h0.2.2.2.1)
      (by simpa [Nat.zero_add] using h0.2.2.2.2.1)
      (fun d hd k hne => by simpa [Nat.zero_add] using h0.2.2.2.2.2 d hd k hne)
    dsimp only at hOne
    rw [wordShl2_extract_hi10] at hOne
    let st4 := runBioBdmaClosedLoop st0 tr 4
    let tr' : Nat → BioBdmaClosedLoopIn := fun t => tr (4 + t)
    have hDrives' : DrivesImemWordList tl tr' := by
      intro idx hIdx
      have hNext := hDrives (idx + 1) (by simp; omega)
      have hShift : ∀ d, 4 * (idx + 1) + d = 4 + (4 * idx + d) := fun d => by omega
      simpa only [List.getElem_cons_succ, tr', hShift] using hNext
    have hRest := ih st4 tr' hOne.1 hDrives'
    have hLen : 4 * (tl.length + 1) = 4 + 4 * tl.length := by omega
    have hEqEnd : runBioBdmaClosedLoop st0 tr (4 * ((j, word, w) :: tl).length) =
        runBioBdmaClosedLoop st4 tr' (4 * tl.length) := by
      simp only [List.length_cons, hLen]
      exact runBioBdmaClosedLoop_add st0 tr 4 (4 * tl.length)
    dsimp only at hRest ⊢
    rw [hEqEnd]
    refine ⟨hRest.1, fun c a => ?_, fun c hNo => ?_⟩
    · rw [hRest.2.1 c a, applyWordWritesOpt_cons]
      congr 1
      by_cases hcj : j = c
      · subst hcj
        by_cases ha : word = a
        · subst ha; simp only [and_self, ↓reduceIte]; exact hOne.2.1
        · simp only [ha, and_false, ↓reduceIte]
          exact hOne.2.2.1 a (Ne.symm ha)
      · simp only [show ¬(j = c ∧ word = a) from fun h => hcj h.1, ↓reduceIte]
        exact congrArg (fun r : Bioram1kx32State => r.mem a) (hOne.2.2.2 c (Ne.symm hcj))
    · have hne : c ≠ j := (hNo (j, word, w) (List.mem_cons_self ..)).symm
      have hNoTl : ∀ e ∈ tl, e.1 ≠ c := fun e he => hNo e (List.mem_cons_of_mem _ he)
      exact (hRest.2.2 c hNoTl).trans (hOne.2.2.2 c hne)

/-- Complete `25`-word `(coreId, wordIdx, instrWord)` load list for all 4 FiveCore BIO programs
(`bioProg0Words`..`bioProg3Words`: `7 + 4 + 6 + 8 = 25` words). -/
@[expose] def fiveCoreImemLoadList : List (CoreId × BitVec 10 × BitVec 32) :=
  (bioProg0Words.mapIdx fun i w => (⟨0, by decide⟩, BitVec.ofNat 10 i, w)) ++
  (bioProg1Words.mapIdx fun i w => (⟨1, by decide⟩, BitVec.ofNat 10 i, w)) ++
  (bioProg2Words.mapIdx fun i w => (⟨2, by decide⟩, BitVec.ofNat 10 i, w)) ++
  (bioProg3Words.mapIdx fun i w => (⟨3, by decide⟩, BitVec.ofNat 10 i, w))

theorem fiveCoreImemLoadList_length : fiveCoreImemLoadList.length = 25 := rfl

private theorem applyWordWritesOpt_fiveCore (c : CoreId) (i : Nat)
    (hi : i < (bioProgWords c).length) :
    applyWordWritesOpt fiveCoreImemLoadList c (BitVec.ofNat 10 i) = some ((bioProgWords c)[i]) := by
  rcases c with ⟨nc, hnc⟩
  match nc, hnc with
  | 0, _ =>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | 1, _ =>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | 2, _ =>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  | 3, _ =>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Closed-loop input driving `BioClockTicks.allActive`, functional non-DFT pins (`reset_n = 1`,
`cmatpg = cmbist = 0`), idle main APB (`apbs = apbIdleRec`), and `apb` on `apbs_imem[target]`
(idle on all other IMEM ports). -/
@[expose] def mkBioClosedLoopApbImemIn (target : CoreId) (apb : ApbSlaveIn) : BioBdmaClosedLoopIn
    where
  ticks       := BioClockTicks.allActive
  reset_n     := 1#1
  cmatpg      := 0#1
  cmbist      := 0#1
  sramtrm     := 0#3
  rbif_ramtrm := QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 .nil)))
  bio_gpio_pi := 0#32
  dmareq      := 0#192
  apbs        := apbIdleRec.toQ
  apbs_imem   :=
    QVec.cons (if target.val == 0 then apb.toQ else apbIdleRec.toQ)
      (QVec.cons (if target.val == 1 then apb.toQ else apbIdleRec.toQ)
        (QVec.cons (if target.val == 2 then apb.toQ else apbIdleRec.toQ)
          (QVec.cons (if target.val == 3 then apb.toQ else apbIdleRec.toQ) .nil)))
  apbs_fifo   := QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ
    (QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ .nil)))
  axim_rsp    := QType.default AxilRsp.qtype
  ahbm        := QType.default AhbmSlaveIn.qtype
  bridge_cut  := QType.default BridgeCutIn.qtype

private theorem bioClosedInApbImem_mk_self (target : CoreId) (apb : ApbSlaveIn) :
    bioClosedInApbImem (mkBioClosedLoopApbImemIn target apb) target = apb := by
  rcases target with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp only [bioClosedInApbImem, mkBioClosedLoopApbImemIn, QVec.getD]
    exact ApbSlaveIn.ofQ_toQ apb

private theorem bioClosedInApbImem_mk_ne (target k : CoreId) (apb : ApbSlaveIn) (hne : k ≠ target) :
    bioClosedInApbImem (mkBioClosedLoopApbImemIn target apb) k = apbIdleRec := by
  rcases target with ⟨nt, hnt⟩; rcases k with ⟨nk, hnk⟩
  have hnv : nk ≠ nt := fun h => hne (Fin.ext h)
  match nt, hnt, nk, hnk with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hnv
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
    dsimp only [bioClosedInApbImem, mkBioClosedLoopApbImemIn, QVec.getD]
    exact ApbSlaveIn.ofQ_toQ apbIdleRec

/-- Active-clock (`BioClockTicks.allActive`) `105`-cycle closed-loop schedule on `11,849`-FF
`qBioBdma ⊗ BioRams4`:
- Cycles `0..99` (`100` cycles): writes all `25` words of `fiveCoreImemLoadList` (`4` cycles/word).
- Cycles `100..102`: issues APB readback of the final loaded word (`Core 3`, word `7`,
  `paddr = 0x01C#12`) on `apbs_imem[3]` (with ports `0..2` idle).
- Cycles `≥ 103`: all ports idle (readback captured at cycle `104`, returned on `apbx_imem[3]` at
  cycle `105`). -/
@[expose] def fiveCoreImemLoadTrace (t : Nat) : BioBdmaClosedLoopIn :=
  if t < 100 then
    let idx := t / 4
    let phase := t % 4
    let entry := fiveCoreImemLoadList.getD idx (⟨0, by decide⟩, 0#10, 0#32)
    let paddr : BitVec 12 := entry.2.1.zeroExtend 12 <<< 2
    if phase < 2 then mkBioClosedLoopApbImemIn entry.1 (apbWriteAccessRec paddr entry.2.2)
    else mkBioClosedLoopApbImemIn entry.1 apbIdleRec
  else if t < 103 then
    mkBioClosedLoopApbImemIn ⟨3, by decide⟩
      (apbReadAccessRec ((7#10 : BitVec 10).zeroExtend 12 <<< 2))
  else
    mkBioClosedLoopApbImemIn ⟨0, by decide⟩ apbIdleRec

/-- Every cycle of `fiveCoreImemLoadTrace` drives active functional non-DFT pins (`allActive`,
`reset_n = 1`, `cmatpg = cmbist = 0`, `apbs.psel = 0`) for clean `TopSiliconTransfer` lifting. -/
theorem fiveCoreImemLoadTrace_pins (t : Nat) :
    (fiveCoreImemLoadTrace t).ticks = BioClockTicks.allActive ∧
    bioClosedInTickAclk (fiveCoreImemLoadTrace t) = 1#1 ∧
    (fiveCoreImemLoadTrace t).cmatpg = 0#1 ∧
    (fiveCoreImemLoadTrace t).cmbist = 0#1 ∧
    (fiveCoreImemLoadTrace t).reset_n = 1#1 ∧
    bioClosedInApbsPsel (fiveCoreImemLoadTrace t) = 0#1 := by
  unfold fiveCoreImemLoadTrace
  by_cases h1 : t < 100
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t % 4 < 2
    · simp only [h2, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h2, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t < 103
    · simp only [h2, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h2, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fiveCoreImemLoadTrace_drives :
    DrivesImemWordList fiveCoreImemLoadList fiveCoreImemLoadTrace := by
  intro idx hIdx
  have hLen : fiveCoreImemLoadList.length = 25 := rfl
  have hIdxLt : idx < 25 := by omega
  have hGetD : fiveCoreImemLoadList.getD idx (⟨0, by decide⟩, 0#10, 0#32) =
      fiveCoreImemLoadList[idx] := by
    rw [List.getD_eq_getElem?_getD, getElem?_pos fiveCoreImemLoadList idx hIdx]; rfl
  rcases hE : fiveCoreImemLoadList[idx] with ⟨j, word, w⟩
  rw [hE] at hGetD
  dsimp only
  refine ⟨fun d _ => ?_, ?_, ?_, ?_, ?_, fun d hd k hne => ?_⟩
  · have hp := fiveCoreImemLoadTrace_pins (4 * idx + d)
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · unfold fiveCoreImemLoadTrace
    have hlt : 4 * idx + 0 < 100 := by omega
    have hdiv : (4 * idx + 0) / 4 = idx := by omega
    have hmod : (4 * idx + 0) % 4 = 0 := by omega
    simp only [hlt, ↓reduceIte, hdiv, hmod, hGetD, show (0 : Nat) < 2 by decide]
    exact bioClosedInApbImem_mk_self j _
  · unfold fiveCoreImemLoadTrace
    have hlt : 4 * idx + 1 < 100 := by omega
    have hdiv : (4 * idx + 1) / 4 = idx := by omega
    have hmod : (4 * idx + 1) % 4 = 1 := by omega
    simp only [hlt, ↓reduceIte, hdiv, hmod, hGetD, show (1 : Nat) < 2 by decide]
    exact bioClosedInApbImem_mk_self j _
  · unfold fiveCoreImemLoadTrace
    have hlt : 4 * idx + 2 < 100 := by omega
    have hdiv : (4 * idx + 2) / 4 = idx := by omega
    have hmod : (4 * idx + 2) % 4 = 2 := by omega
    simp only [hlt, ↓reduceIte, hdiv, hmod, hGetD, show ¬((2 : Nat) < 2) by decide,
      bioClosedInApbImem_mk_self j apbIdleRec]
    rfl
  · unfold fiveCoreImemLoadTrace
    have hlt : 4 * idx + 3 < 100 := by omega
    have hdiv : (4 * idx + 3) / 4 = idx := by omega
    have hmod : (4 * idx + 3) % 4 = 3 := by omega
    simp only [hlt, ↓reduceIte, hdiv, hmod, hGetD, show ¬((3 : Nat) < 2) by decide,
      bioClosedInApbImem_mk_self j apbIdleRec]
    rfl
  · unfold fiveCoreImemLoadTrace
    have hlt : 4 * idx + d < 100 := by omega
    have hdiv : (4 * idx + d) / 4 = idx := by omega
    simp only [hlt, ↓reduceIte, hdiv, hGetD]
    by_cases hp : (4 * idx + d) % 4 < 2
    · simp only [hp, ↓reduceIte, bioClosedInApbImem_mk_ne j k _ hne]; rfl
    · simp only [hp, ↓reduceIte, bioClosedInApbImem_mk_ne j k _ hne]; rfl

private theorem hw_runClosedLoop_congr_steps {n m : Nat} (h : n = m)
    (f0 : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn) :
    runBioBdmaClosedLoop f0 tr n = runBioBdmaClosedLoop f0 tr m := by
  subst h; rfl

private theorem hw_runClosedLoop_add_eq {a b m : Nat} (hm : m = a + b)
    (f0 : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn) :
    runBioBdmaClosedLoop f0 tr m =
      runBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr a) (fun t => tr (a + t)) b := by
  subst hm; exact runBioBdmaClosedLoop_add f0 tr a b

/-- Post-reset default `BioBdmaState` coupled with arbitrary power-on SRAM `initRams : BioRams4`. -/
@[expose] def fiveCoreInitBioFullState (initRams : BioRams4) : BioBdmaFullState :=
  { chip := QType.default BioBdmaState.qtype, rams := initRams }

private theorem hw_load_wordList_at_100 (f0 : BioBdmaFullState) (hInv : BioBdmaImemLoadInv f0) :
    let st100 := runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 100
    BioBdmaImemLoadInv st100 ∧
    ∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
      (st100.rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i] := by
  have hLoad := runBioBdmaClosedLoop_load_wordList fiveCoreImemLoadList f0 fiveCoreImemLoadTrace
    hInv fiveCoreImemLoadTrace_drives
  have hEq := hw_runClosedLoop_congr_steps (n := 4 * fiveCoreImemLoadList.length) (m := 100) rfl
    f0 fiveCoreImemLoadTrace
  rw [hEq] at hLoad
  refine ⟨hLoad.1, fun c i hi => ?_⟩
  rw [hLoad.2.1 c (BitVec.ofNat 10 i), applyWordWritesOpt_fiveCore c i hi]
  rfl

/-- **100-Cycle Closed-Loop 4-Core IMEM Program Load
(`qBioBdma_closedLoop_loads_all_4_fiveCore_programs`, `<= std3`):** Starting from ANY arbitrary
power-on SRAM contents `initRams : BioRams4` and
post-reset disabled `BioBdmaState`, running `100` active-`aclk` cycles (`BioClockTicks.allActive`)
of `11,849`-FF `runBioBdmaClosedLoop` loads all `25` instruction words across all 4 BIO cores'
`bioram1kx32` macros (`st100.rams[0..3]`) and maintains `BioBdmaImemLoadInv`. -/
theorem qBioBdma_closedLoop_loads_all_4_fiveCore_programs (initRams : BioRams4) :
    let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
    BioBdmaImemLoadInv st100 ∧
    ∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
      (st100.rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i] :=
  hw_load_wordList_at_100 (fiveCoreInitBioFullState initRams) (bioBdmaImemLoadInv_default initRams)

private theorem hw_readback_from_st100 (st100 : BioBdmaFullState)
    (h100 : BioBdmaImemLoadInv st100 ∧
      ∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
        (st100.rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) :
    let wLast := bioProg3Words[7]'(by decide)
    ((runBioBdmaClosedLoop st100 (fun t => fiveCoreImemLoadTrace (100 + t)) 3).rams 3).q = wLast ∧
    (bioStatePerCoreGlue
      (runBioBdmaClosedLoop st100 (fun t => fiveCoreImemLoadTrace (100 + t)) 4).chip
        3).host_mem_rdata_capture = wLast ∧
    bioOutApbxImem
      (stepBioBdmaClosedLoop
        (runBioBdmaClosedLoop st100 (fun t => fiveCoreImemLoadTrace (100 + t)) 5)
        (fiveCoreImemLoadTrace (100 + 5))).2 3 =
      { prdata := wLast, pready := 1#1, pslverr := 0#1 } := by
  let paddr : BitVec 12 := (7#10 : BitVec 10).zeroExtend 12 <<< 2
  have hMemW : (st100.rams 3).mem (paddr.extractLsb' 2 10) = bioProg3Words[7]'(by decide) := by
    rw [wordShl2_extract_hi10]
    exact h100.2 3 7 (by decide)
  exact stepBioBdmaClosedLoop_readback_one_word 3 st100 (fun t => fiveCoreImemLoadTrace (100 + t))
    paddr (bioProg3Words[7]'(by decide)) h100.1 hMemW
    (fun t _ => by
      have hp := fiveCoreImemLoadTrace_pins (100 + t)
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩)
    (by
      have h0 : fiveCoreImemLoadTrace (100 + 0) =
          mkBioClosedLoopApbImemIn 3 (apbReadAccessRec paddr) := rfl
      rw [h0]; exact bioClosedInApbImem_mk_self 3 _)
    (by
      have h1 : fiveCoreImemLoadTrace (100 + 1) =
          mkBioClosedLoopApbImemIn 3 (apbReadAccessRec paddr) := rfl
      rw [h1]; exact bioClosedInApbImem_mk_self 3 _)
    (by
      have h2 : fiveCoreImemLoadTrace (100 + 2) =
          mkBioClosedLoopApbImemIn 3 (apbReadAccessRec paddr) := rfl
      rw [h2]; exact bioClosedInApbImem_mk_self 3 _)
    (fun k hk => by
      have h2 : fiveCoreImemLoadTrace (100 + 2) =
          mkBioClosedLoopApbImemIn 3 (apbReadAccessRec paddr) := rfl
      rw [h2]
      have hne : k ≠ 3 := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ hk
      rw [bioClosedInApbImem_mk_ne 3 k _ hne]; rfl)

/-- **5-Cycle Closed-Loop APB Readback Check (`qBioBdma_closedLoop_readback_last_word`,
`<= std3`):**
Immediately following the `100`-cycle load from arbitrary `initRams : BioRams4`, 5 additional
active-`aclk` cycles of `runBioBdmaClosedLoop` read back the final loaded word (`bioProg3Words[7]`)
on top-level `apbx_imem[3]` (`prdata = bioProg3Words[7], pready = 1, pslverr = 0`). -/
theorem qBioBdma_closedLoop_readback_last_word (initRams : BioRams4) :
    let f0 := fiveCoreInitBioFullState initRams
    let wLast := bioProg3Words[7]'(by decide)
    ((runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 103).rams 3).q = wLast ∧
    (bioStatePerCoreGlue
      (runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 104).chip 3).host_mem_rdata_capture = wLast ∧
    bioOutApbxImem
      (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 105)
        (fiveCoreImemLoadTrace 105)).2 3 =
      { prdata := wLast, pready := 1#1, pslverr := 0#1 } := by
  dsimp only
  rw [hw_runClosedLoop_add_eq (a := 100) (b := 3) (m := 103) rfl
        (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace,
      hw_runClosedLoop_add_eq (a := 100) (b := 4) (m := 104) rfl
        (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace,
      hw_runClosedLoop_add_eq (a := 100) (b := 5) (m := 105) rfl
        (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace,
      show fiveCoreImemLoadTrace 105 = fiveCoreImemLoadTrace (100 + 5) from rfl]
  exact hw_readback_from_st100
    (runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100)
    (qBioBdma_closedLoop_loads_all_4_fiveCore_programs initRams)

/-! ## 2. Lossless `Bioram1kx32State → Imem` Bridge (`<= std3`) -/

private def imemOfBioramRange (r : Bioram1kx32State) (start : Nat) :
    Nat → List (BitVec 10 × BitVec 32)
  | 0 => []
  | n + 1 => (BitVec.ofNat 10 start, r.mem (BitVec.ofNat 10 start)) ::
      imemOfBioramRange r (start + 1) n

private theorem lookup_imemOfBioramRange (r : Bioram1kx32State) (start n : Nat) (a : BitVec 10)
    (hLo : start ≤ a.toNat) (hHi : a.toNat < start + n) (hBnd : start + n ≤ 1024) :
    List.lookup a (imemOfBioramRange r start n) = some (r.mem a) := by
  induction n generalizing start with
  | zero => omega
  | succ m ih =>
    dsimp only [imemOfBioramRange, List.lookup]
    by_cases hEq : a.toNat = start
    · have hbv : a = BitVec.ofNat 10 start := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat, hEq, Nat.mod_eq_of_lt (by omega : start < 2 ^ 10)]
      rw [hbv]; simp
    · have hne : (a == BitVec.ofNat 10 start) = false := by
        apply beq_false_of_ne; intro h
        have hnat := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2 ^ 10)] at hnat
        exact hEq hnat
      rw [hne]
      exact ih (start + 1) (by omega) (by omega) (by omega)

/-- Materialize any `1024 × 32` hardware `Bioram1kx32State` into an architectural `Imem`
(`WordMem 10`), agreeing bit-for-bit on all `1,024` words. -/
def imemOfBioram (r : Bioram1kx32State) : Imem :=
  ⟨imemOfBioramRange r 0 1024⟩

/-- Exact all-`1,024`-word agreement between `imemOfBioram r` and `r.mem`. -/
theorem imemOfBioram_readWord (r : Bioram1kx32State) (a : BitVec 10) :
    (imemOfBioram r).readWord a = r.mem a := by
  unfold imemOfBioram WordMem.readWord
  rw [lookup_imemOfBioramRange r 0 1024 a (Nat.zero_le _) a.isLt (Nat.le_refl _)]

/-- Lift all 4 hardware `bioram1kx32` macros (`BioRams4`) into `Vec4 Imem`. -/
@[expose] def imemsOfBioRams4 (rams : BioRams4) : Vec4 Imem :=
  { e0 := imemOfBioram (rams 0)
  , e1 := imemOfBioram (rams 1)
  , e2 := imemOfBioram (rams 2)
  , e3 := imemOfBioram (rams 3) }

/-- Exact per-core word agreement between `imemsOfBioRams4 rams` and `(rams c).mem`. -/
theorem imemsOfBioRams4_readWord (rams : BioRams4) (c : CoreId) (a : BitVec 10) :
    ((imemsOfBioRams4 rams).get c).readWord a = (rams c).mem a := by
  rcases c with ⟨nc, hnc⟩
  match nc, hnc with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact imemOfBioram_readWord _ a

/-- Predicate asserting that `im` matches all instruction words of `bioProgWords c`. -/
@[expose] def FiveCoreProgLoaded (c : CoreId) (im : Imem) : Prop :=
  ∀ (i : Nat) (hi : i < (bioProgWords c).length),
    im.readWord (BitVec.ofNat 10 i) = (bioProgWords c)[i]

/-- Any `rams : BioRams4` holding `bioProgWords c` lifts via `imemsOfBioRams4` to
`FiveCoreProgLoaded c`. -/
theorem fiveCoreProgLoaded_of_rams (rams : BioRams4) (c : CoreId)
    (h : ∀ (i : Nat) (hi : i < (bioProgWords c).length),
      (rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) :
    FiveCoreProgLoaded c ((imemsOfBioRams4 rams).get c) := fun i hi => by
  rw [imemsOfBioRams4_readWord]; exact h i hi

/-- After the `100`-cycle closed-loop IMEM load from arbitrary `initRams : BioRams4`,
`imemsOfBioRams4 st100.rams` satisfies `FiveCoreProgLoaded c` for all 4 cores `c : CoreId`. -/
theorem fiveCoreProgLoaded_of_st100 (initRams : BioRams4) (c : CoreId) :
    let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
    FiveCoreProgLoaded c ((imemsOfBioRams4 st100.rams).get c) :=
  fiveCoreProgLoaded_of_rams
    (runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100).rams c
    ((qBioBdma_closedLoop_loads_all_4_fiveCore_programs initRams).2 c)

/-! ## 3. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.stepBioBdmaClosedLoop_load_one_word'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBioBdmaClosedLoop_load_one_word

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.runBioBdmaClosedLoop_load_wordList'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runBioBdmaClosedLoop_load_wordList

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.qBioBdma_closedLoop_loads_all_4_fiveCore_programs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_closedLoop_loads_all_4_fiveCore_programs

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.qBioBdma_closedLoop_readback_last_word'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_closedLoop_readback_last_word

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
