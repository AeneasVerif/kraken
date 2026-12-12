/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipLockstep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefines
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Whole-Chip 2-Horizon CT Step & Pipeline Leakage Helpers
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipStep2k`)

Compositional whole-chip 2-horizon CT step driver (`0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` `maxRecDepth`, `0` `maxHeartbeats`, `0` warnings)
delegating pipeline lookahead to `Bao1xCtCoreRefinesBase.exLeakNS_of_stages_ct_pipeline` and
whole-chip SoC/crossbar/SRAM lockstep to
`Bao1xCtChipLockstep.quartzChipStep_pubStateEq_lockstep_2k_of_vexLock`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AddrMap AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete Baochip1xRefinesRv32 Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

/-! ## 1. Whole-Chip Timing-Trace, M2-Write, `Ex`-Leakage & Symmetry-Transitivity Helpers -/

theorem quartzChipTimingTrace_eq_of_pointwise
    {q0₁ q0₂ : Baochip1xState.interp}
    {inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace₁ ramTrace₂ : Nat → ChipRams18}
    {envTrace₁ envTrace₂ : Nat → Bao1xBusEnvState} {t : Nat}
    (h : ∀ j < t,
      let eff₁ := fun i => feedChipRams18 (ramTrace₁ i) (feedChipBusEnv (envTrace₁ i) (inputs₁ i))
      let eff₂ := fun i => feedChipRams18 (ramTrace₂ i) (feedChipBusEnv (envTrace₂ i) (inputs₂ i))
      chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₁ eff₁ j) =
      chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₂ eff₂ j)) :
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t := by
  unfold quartzChipTimingTrace
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

theorem awInM2_of_fullCoreInv
    {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hF : FullCoreInv img baseAddr s env g) :
    let _ao := combEval DbusAxi.dbusAxiFullOut (cpuDbusAxi s.1)
    qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr) := by
  dsimp only
  have hRefl : DbusAxiPubEq (cpuDbusAxi s.1) (cpuDbusAxi s.1) :=
    ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro hAwV
  obtain ⟨hSv, hWr, _, _⟩ := (dbusAxiFullOut_chan_props hRefl).2.1 hAwV
  exact (hF.pipe.dcacheCoherent.s2mWriteInM2 hSv hWr).1

theorem exLeakNS_of_ct_pipeline
    {img : ByteArray} {baseAddr ra : BitVec 32}
    {P₁ P₂ : MachineState 32 → Prop} {kPref L : LeakTrace 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    {g₁ g₂ : PipeGhost} {ks₁ ks₂ : MachineState 32}
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂)
    (hPipe₁ : PipeGhostInv img baseAddr s₁ env₁ g₁)
    (hPipe₂ : PipeGhostInv img baseAddr s₂ env₂ g₂)
    (hRel₁ : Bao1xKrakenRel s₁ env₁ g₁ ks₁)
    (hRel₂ : Bao1xKrakenRel s₂ env₂ g₂ ks₂)
    (hev₁ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₁ st.ms ∧ st.leak = L)
      ⟨ks₁, kPref⟩)
    (hev₂ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₂ st.ms ∧ st.leak = L)
      ⟨ks₂, kPref⟩)
    (hNotRa : absPc s₁.1 ≠ ra)
    (hSpecEx : SpecExLeakAgree img baseAddr ra s₁ s₂) :
    let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
    let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
    let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex
    let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
      ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
      ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
    let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
      ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
      ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
    let br₁ := evalQFns AluBranchShift.branchUnitFn (ex₁.ctrl.branchCtrl,
      ex₁.ctrl.predBranched, ex₁.isRvc, ex₁.rs1, ex₁.pc.extractLsb' 1 31,
      ex₁.inst.extractLsb' 7 25, src₁, ())
    let br₂ := evalQFns AluBranchShift.branchUnitFn (ex₂.ctrl.branchCtrl,
      ex₂.ctrl.predBranched, ex₂.isRvc, ex₂.rs1, ex₂.pc.extractLsb' 1 31,
      ex₂.inst.extractLsb' 7 25, src₂, ())
    ¬(mem₁.valid = 1#1 ∧ mem₁.branchDo = 1#1) →
    (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
    (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
      br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)) :=
  exLeakNS_of_stages_ct_pipeline hM2 hRaOut hPub.stagesEq hPub.absPc_eq
    hPipe₁ hPipe₂ hRel₁ hRel₂ hev₁ hev₂ hNotRa hSpecEx

private theorem corePubStateEq_symm_trans_chip
    {s₁ s₂ s₃ : CoreBridge.CoreWithRams} {e₁ e₂ e₃ : Bao1xBusEnvState}
    (h1 : CorePubStateEq s₁ e₁ s₃ e₃) (h2 : CorePubStateEq s₂ e₂ s₃ e₃) :
    CorePubStateEq s₁ e₁ s₂ e₂ := by
  have hS1 := h1.stagesEq; have hS2 := h2.stagesEq
  have hR1 := h1.regFileEq; have hR2 := h2.regFileEq
  have hM1 := h1.mulDivEq; have hM2 := h2.mulDivEq
  have hMm1 := h1.mmuEq; have hMm2 := h2.mmuEq
  have hDc1 := h1.dcacheEq; have hDc2 := h2.dcacheEq
  have hAx1 := h1.dbusAxiEq; have hAx2 := h2.dbusAxiEq
  have hB1 := h1.busEnvEq; have hB2 := h2.busEnvEq
  refine ⟨h1.fetchEq.trans h2.fetchEq.symm, h1.decompEq.trans h2.decompEq.symm,
    ⟨⟨hS1.1.1.trans hS2.1.1.symm, hS1.1.2.1.trans hS2.1.2.1.symm,
      hS1.1.2.2.1.trans hS2.1.2.2.1.symm, hS1.1.2.2.2.1.trans hS2.1.2.2.2.1.symm,
      hS1.1.2.2.2.2.trans hS2.1.2.2.2.2.symm⟩,
     ⟨hS1.2.1.1.trans hS2.2.1.1.symm, hS1.2.1.2.1.trans hS2.2.1.2.1.symm,
      hS1.2.1.2.2.1.trans hS2.2.1.2.2.1.symm, hS1.2.1.2.2.2.1.trans hS2.2.1.2.2.2.1.symm,
      fun hv =>
        let p1 := hS1.2.1.2.2.2.2.1 hv
        let p2 := hS2.2.1.2.2.2.2.1 (hS2.2.1.1.trans (hS1.2.1.1.symm.trans hv))
        ⟨p1.1.trans p2.1.symm, fun hb =>
          (p1.2 hb).trans (p2.2 (p2.1.trans (p1.1.symm.trans hb))).symm⟩,
      fun hv hm =>
        (hS1.2.1.2.2.2.2.2 hv hm).trans
          (hS2.2.1.2.2.2.2.2 (hS2.2.1.1.trans (hS1.2.1.1.symm.trans hv))
            (by rw [hS2.2.1.2.2.2.1, ← hS1.2.1.2.2.2.1]; exact hm)).symm⟩,
     ⟨hS1.2.2.1.1.trans hS2.2.2.1.1.symm, hS1.2.2.1.2.1.trans hS2.2.2.1.2.1.symm,
      hS1.2.2.1.2.2.1.trans hS2.2.2.1.2.2.1.symm, hS1.2.2.1.2.2.2.1.trans hS2.2.2.1.2.2.2.1.symm,
      fun hv hm =>
        (hS1.2.2.1.2.2.2.2 hv hm).trans
          (hS2.2.2.1.2.2.2.2 (hS2.2.2.1.1.trans (hS1.2.2.1.1.symm.trans hv))
            (by rw [hS2.2.2.1.2.2.2.1, ← hS1.2.2.1.2.2.2.1]; exact hm)).symm⟩,
     hS1.2.2.2.trans hS2.2.2.2.symm⟩,
    ⟨hR1.1.trans hR2.1.symm, hR1.2.1.trans hR2.2.1.symm, hR1.2.2.trans hR2.2.2.symm⟩,
    ⟨hM1.1.trans hM2.1.symm, hM1.2.trans hM2.2.symm⟩,
    h1.csrTrapEq.trans h2.csrTrapEq.symm,
    ⟨hMm1.1.trans hMm2.1.symm, hMm1.2.1.trans hMm2.2.1.symm, hMm1.2.2.1.trans hMm2.2.2.1.symm,
     hMm1.2.2.2.1.trans hMm2.2.2.2.1.symm, hMm1.2.2.2.2.1.trans hMm2.2.2.2.2.1.symm,
     hMm1.2.2.2.2.2.1.trans hMm2.2.2.2.2.2.1.symm,
     hMm1.2.2.2.2.2.2.1.trans hMm2.2.2.2.2.2.2.1.symm,
     hMm1.2.2.2.2.2.2.2.1.trans hMm2.2.2.2.2.2.2.2.1.symm,
     hMm1.2.2.2.2.2.2.2.2.trans hMm2.2.2.2.2.2.2.2.2.symm⟩,
    h1.icacheEq.trans h2.icacheEq.symm,
    ⟨⟨hDc1.1.1.trans hDc2.1.1.symm, hDc1.1.2.1.trans hDc2.1.2.1.symm,
      hDc1.1.2.2.1.trans hDc2.1.2.2.1.symm, hDc1.1.2.2.2.1.trans hDc2.1.2.2.2.1.symm,
      hDc1.1.2.2.2.2.1.trans hDc2.1.2.2.2.2.1.symm,
      hDc1.1.2.2.2.2.2.1.trans hDc2.1.2.2.2.2.2.1.symm,
      hDc1.1.2.2.2.2.2.2.1.trans hDc2.1.2.2.2.2.2.2.1.symm,
      hDc1.1.2.2.2.2.2.2.2.1.trans hDc2.1.2.2.2.2.2.2.2.1.symm,
      hDc1.1.2.2.2.2.2.2.2.2.1.trans hDc2.1.2.2.2.2.2.2.2.2.1.symm,
      hDc1.1.2.2.2.2.2.2.2.2.2.1.trans hDc2.1.2.2.2.2.2.2.2.2.2.1.symm,
      hDc1.1.2.2.2.2.2.2.2.2.2.2.trans hDc2.1.2.2.2.2.2.2.2.2.2.2.symm⟩,
     fun hv hm => (hDc1.2.1 hv hm).trans (hDc2.2.1 (hS2.2.1.1.trans (hS1.2.1.1.symm.trans hv))
       (by rw [hS2.2.1.2.2.2.1, ← hS1.2.1.2.2.2.1]; exact hm)).symm,
     fun h => (hDc1.2.2.1 h).trans (hDc2.2.2.1 (h.elim
       (fun ⟨hv, hm⟩ => Or.inl ⟨hS2.2.2.1.1.trans (hS1.2.2.1.1.symm.trans hv),
         by rw [hS2.2.2.1.2.2.2.1, ← hS1.2.2.1.2.2.2.1]; exact hm⟩)
       (fun hl => Or.inr (hDc2.1.2.2.2.2.2.2.1.trans (hDc1.1.2.2.2.2.2.2.1.symm.trans hl))))).symm,
     fun hv hm =>
       let b1 := hDc1.2.2.2 hv hm
       let b2 := hDc2.2.2.2 (hS2.2.2.1.1.trans (hS1.2.2.1.1.symm.trans hv))
         (by rw [hS2.2.2.1.2.2.2.1, ← hS1.2.2.1.2.2.2.1]; exact hm)
       ⟨b1.1.trans b2.1.symm, b1.2.1.trans b2.2.1.symm, b1.2.2.1.trans b2.2.2.1.symm,
        b1.2.2.2.1.trans b2.2.2.2.1.symm, b1.2.2.2.2.1.trans b2.2.2.2.2.1.symm,
        b1.2.2.2.2.2.trans b2.2.2.2.2.2.symm⟩⟩,
    ⟨hAx1.1.trans hAx2.1.symm,
     fun hv =>
       let p1 := hAx1.2.1 hv; let p2 := hAx2.2.1 (hAx2.1.trans (hAx1.1.symm.trans hv))
       ⟨p1.1.trans p2.1.symm, p1.2.1.trans p2.2.1.symm, p1.2.2.1.trans p2.2.2.1.symm,
        p1.2.2.2.1.trans p2.2.2.2.1.symm, p1.2.2.2.2.trans p2.2.2.2.2.symm⟩,
     hAx1.2.2.1.trans hAx2.2.2.1.symm,
     fun hv =>
       let p1 := hAx1.2.2.2.1 hv
       let p2 := hAx2.2.2.2.1 (hAx2.2.2.1.trans (hAx1.2.2.1.symm.trans hv))
       ⟨p1.1.trans p2.1.symm, p1.2.1.trans p2.2.1.symm, p1.2.2.1.trans p2.2.2.1.symm,
        p1.2.2.2.1.trans p2.2.2.2.1.symm, p1.2.2.2.2.trans p2.2.2.2.2.symm⟩,
     hAx1.2.2.2.2.1.trans hAx2.2.2.2.2.1.symm, hAx1.2.2.2.2.2.1.trans hAx2.2.2.2.2.2.1.symm,
     hAx1.2.2.2.2.2.2.1.trans hAx2.2.2.2.2.2.2.1.symm,
     hAx1.2.2.2.2.2.2.2.1.trans hAx2.2.2.2.2.2.2.2.1.symm,
     hAx1.2.2.2.2.2.2.2.2.1.trans hAx2.2.2.2.2.2.2.2.2.1.symm,
     hAx1.2.2.2.2.2.2.2.2.2.trans hAx2.2.2.2.2.2.2.2.2.2.symm⟩,
    h1.icacheBanksEq.trans h2.icacheBanksEq.symm, h1.icacheTagsEq.trans h2.icacheTagsEq.symm,
    h1.dcacheTagsEq.trans h2.dcacheTagsEq.symm,
    ⟨hB1.1.trans hB2.1.symm, hB1.2.1.trans hB2.2.1.symm,
     fun h => let p1 := hB1.2.2.1 h; let p2 := hB2.2.2.1 (hB2.2.1.trans (hB1.2.1.symm.trans h))
       ⟨p1.1.trans p2.1.symm, p1.2.trans p2.2.symm⟩,
     hB1.2.2.2.1.trans hB2.2.2.2.1.symm,
     fun h => let p1 := hB1.2.2.2.2.1 h
       let p2 := hB2.2.2.2.2.1 (hB2.2.2.2.1.trans (hB1.2.2.2.1.symm.trans h))
       ⟨p1.1.trans p2.1.symm, p1.2.trans p2.2.symm⟩,
     hB1.2.2.2.2.2.1.trans hB2.2.2.2.2.2.1.symm,
     fun h => let p1 := hB1.2.2.2.2.2.2.1 h
       let p2 := hB2.2.2.2.2.2.2.1 (hB2.2.2.2.2.2.1.trans (hB1.2.2.2.2.2.1.symm.trans h))
       ⟨p1.1.trans p2.1.symm, p1.2.1.trans p2.2.1.symm, p1.2.2.trans p2.2.2.symm⟩,
     hB1.2.2.2.2.2.2.2.1.trans hB2.2.2.2.2.2.2.2.1.symm,
     fun h => (hB1.2.2.2.2.2.2.2.2 h).trans
       (hB2.2.2.2.2.2.2.2.2 (hB2.2.2.2.2.2.2.2.1.trans (hB1.2.2.2.2.2.2.2.1.symm.trans h))).symm⟩⟩

theorem bao1xCtChipPubInit_symm_trans
    {s₁ s₂ s₃ : Baochip1xState.interp × ChipRams18} {e₁ e₂ e₃ : Bao1xBusEnvState}
    (h1 : Bao1xCtChipPubInit s₁ s₃ e₁ e₃) (h2 : Bao1xCtChipPubInit s₂ s₃ e₂ e₃) :
    Bao1xCtChipPubInit s₁ s₂ e₁ e₂ where
  chipPub :=
    { vexPub :=
        { corePub      := corePubStateEq_symm_trans_chip h1.chipPub.vexPub.corePub
                            h2.chipPub.vexPub.corePub
          debugAclkEq  := h1.chipPub.vexPub.debugAclkEq.trans h2.chipPub.vexPub.debugAclkEq.symm
          jtagTckPosEq := h1.chipPub.vexPub.jtagTckPosEq.trans h2.chipPub.vexPub.jtagTckPosEq.symm
          jtagTckNegEq := h1.chipPub.vexPub.jtagTckNegEq.trans h2.chipPub.vexPub.jtagTckNegEq.symm }
      socEq := h1.chipPub.socEq.trans h2.chipPub.socEq.symm }
  mboxRamsEq := h1.mboxRamsEq.trans h2.mboxRamsEq.symm
  rRemEq     := h1.rRemEq.trans h2.rRemEq.symm
  rIdEq      := h1.rIdEq.trans h2.rIdEq.symm
  bIdEq      := h1.bIdEq.trans h2.bIdEq.symm
  ptwRsp0    := h1.ptwRsp0
  cbInv₁     := h1.cbInv₁

/-! ## 2. Two-Horizon & `noEbOn` Whole-Chip 1-Cycle CT Lockstep -/

private theorem vexCoreBusStep_pubStateEqNS_noEbOn
    {s₁ s₁' s₂ s₂' : CoreInv.CoreWithRams Core.VexCoreState.interp}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState} {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hPub : VexPubStateEqNS s₁ env₁ s₂ env₂) (hIdle₁ : DebugAclkIdle qget(s₁.1 .debugAclk))
    (hBare₁ : CoreBareMModeInv (qget(s₁.1 .cpuAclk), s₁.2))
    (hBare₂ : CoreBareMModeInv (qget(s₂.1 .cpuAclk), s₂.2))
    (hPtwRsp0 : qget((cpuMmu qget(s₁.1 .cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hTicks : qget(inp₁.ticks) = qget(inp₂.ticks)) (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hFcc₁ :
      qget(s₁.1 .jtagTckPos.flowCcSrc.target) = qget(s₁.1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hDbgInv₁ : (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex.ctrl.doEbreak = 0#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hDbgRst : qget(inp₁.debugReset) = qget(inp₂.debugReset))
    (hRv : qget(inp₁.externalResetVector) = qget(inp₂.externalResetVector))
    (hIrq : qget(inp₁.extIrq) = qget(inp₂.extIrq)) (hJtag : qget(inp₁.jtag) = qget(inp₂.jtag))
    (hRdw :
      let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
        (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex
      ex.valid = 1#1 → ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧ mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS :
      let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).mem
      let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex
      let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₂.1 .cpuAclk))).ex
      let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
        ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
        ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
      let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
        ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
        ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
      let br₁ := evalQFns AluBranchShift.branchUnitFn (ex₁.ctrl.branchCtrl,
        ex₁.ctrl.predBranched, ex₁.isRvc, ex₁.rs1, ex₁.pc.extractLsb' 1 31,
        ex₁.inst.extractLsb' 7 25, src₁, ())
      let br₂ := evalQFns AluBranchShift.branchUnitFn (ex₂.ctrl.branchCtrl,
        ex₂.ctrl.predBranched, ex₂.isRvc, ex₂.rs1, ex₂.pc.extractLsb' 1 31,
        ex₂.inst.extractLsb' 7 25, src₂, ())
      ¬(mem₁.valid = 1#1 ∧ mem₁.branchDo = 1#1) →
      (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
      (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : VexCoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : VexCoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
      (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
    let out₂ := (Core.qVexRiscvCore.stepFn s₂.1
      (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂))).2
    VexPubStateEqNS s₁' env₁' s₂' env₂' ∧
    DebugAclkIdle qget(s₁'.1 .debugAclk) ∧ DebugAclkIdle qget(s₂'.1 .debugAclk) ∧
    qget((cpuMmu qget(s₁'.1 .cpuAclk)) .ptw.rsp.valid) = 0#1 ∧
    coreTimingObsOfCoreOut qget(s₁.1 .cpuAclk) out₁ =
    coreTimingObsOfCoreOut qget(s₂.1 .cpuAclk) out₂ := by
  have hIdle₂ : DebugAclkIdle qget(s₂.1 .debugAclk) := hPub.debugAclkPub.idle_of_left hIdle₁
  have hTick₂ : qget(inp₂.ticks.tickAclkPos) = 1#1 :=
    (congrArg (fun x => x.2.2.1) hTicks).symm.trans hTick₁
  have hFcc₂ :
      qget(s₂.1 .jtagTckPos.flowCcSrc.target) = qget(s₂.1 .debugAclk.jtagAclk.flowCcDst.buf0) :=
    (congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) hPub.jtagTckPosEq).symm.trans
      (hFcc₁.trans (congrArg (fun x => x.2.1.1.1) hPub.debugAclkPub.2.2.2))
  have hDbgInv₂ :
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₂.1 .cpuAclk))).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₂.1 .cpuAclk))).ex.ctrl.doEbreak =
        0#1 := fun hv2 =>
    (congrArg StageRegs.ExCtrlRec.doEbreak hPub.corePub.stagesEq.1.2.2.2.2).symm.trans
      (hDbgInv₁ (hPub.corePub.stagesEq.1.1.trans hv2))
  have hDec₁ := vexCoreBusStep_to_coreBusStep_noEbOn s₁ s₁' env₁ env₁' inp₁
    hIdle₁ hTick₁ hFcc₁ hDbgInv₁ hStep₁
  have hDec₂ := vexCoreBusStep_to_coreBusStep_noEbOn s₂ s₂' env₂ env₂' inp₂
    hIdle₂ hTick₂ hFcc₂ hDbgInv₂ hStep₂
  have hNonCpu := vexCore_step_nonCpu_pubEq hPub hIdle₁
    (e₁ := feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))
    (e₂ := feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂))
    hTicks hTick₁ (hRst₁.trans hRst₂.symm) hDbgRst hJtag
  have hOutEq : ∀ (s : CoreInv.CoreWithRams Core.VexCoreState.interp)
      (env : Bao1xBusEnvState) (inp : Core.VexCoreIn.interp),
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inp
      (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 (feedVexCoreBusEnv env inp))).2 =
      (cpuAclkStepFn qget(s.1 .cpuAclk) (feedRamsToCpuAclk s.2 (feedCoreBusEnv env
        (rst, rv, irq, ib, db, sr, Core.combEval Debug.debugAclkMooreOut qget(s.1 .debugAclk),
         qget(s.1 .jtagTckNeg.tdoReg), ())))).2 := by
    intro s env inp; rw [qVexRiscvCore_stepFn_eq]; rfl
  have hOutEq₁ := hOutEq s₁ env₁ inp₁
  have hOutEq₂ := hOutEq s₂ env₂ inp₂
  have hDbgEq : Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk) =
                Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk) :=
    hPub.debugAclkPub.moore_eq
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1.2.2.1 = 0#1 := by
    have hZ := hDec₁.2.1.1
    change (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1 =
      (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ; rw [hZ]
  have hCore := coreBusStep_pubStateEqNS_lockstep hPub.corePub hBare₁ hBare₂ hPtwRsp0
    hRst₁ hRst₂ hRv hIrq hDbgEq hGod0 (by rw [← hOutEq₁]; exact hRdw)
    hExBare hMemBare hExLeakNS hDec₁.2.2 hDec₂.2.2
  refine ⟨⟨hCore.1, by rw [hStep₁.1.1, hStep₂.1.1]; exact hNonCpu.1,
    by rw [hStep₁.1.1, hStep₂.1.1]; exact hNonCpu.2.1,
    by rw [hStep₁.1.1, hStep₂.1.1]; exact hNonCpu.2.2⟩,
    hDec₁.1, hDec₂.1, hCore.2.1, ?_⟩
  rw [hOutEq₁, hOutEq₂]; exact hCore.2.2

theorem quartzChipStep_pubStateEq_lockstep_2k
    {q0₁ q0₂ : Baochip1xState.interp}
    {inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace₁ ramTrace₂ : Nat → ChipRams18}
    {envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState}
    {k₁ k₂ t : Nat} (ht₁ : t < k₁) (ht₂ : t < k₂)
    (hRun₁ : QuartzChipClosedRun q0₁ inputs₁ ramTrace₁ envTrace₁ k₁)
    (hRun₂ : QuartzChipClosedRun q0₂ inputs₂ ramTrace₂ envTrace₂ k₂)
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ k₁)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ k₂)
    (hCoup₁ : ChipM2FabricCoupled q0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ k₁)
    (hCoup₂ : ChipM2FabricCoupled q0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ k₂)
    (hPub :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      ChipPubStateEqNS (qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t, ramTrace₁ t)
                       (envTrace₁ t) (coreEnv₁ t)
                       (qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t, ramTrace₂ t)
                       (envTrace₂ t) (coreEnv₂ t))
    (hCbInv₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      CrossbarChipInv qget(_st₁.vexCore.cpuAclk.dbusAxi) qget(_st₁.soc.crossbar))
    (hDbgIdle₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      DebugAclkIdle qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.debugAclk))
    (hSync₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .soc.csrSubsys.debugResetSync) =
        (0#1, 0#1, ()))
    (hSync₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .soc.csrSubsys.debugResetSync) =
        (0#1, 0#1, ()))
    (hBare₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      CoreBareMModeInv (qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk),
                        (ramTrace₁ t).cache))
    (hBare₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      CoreBareMModeInv (qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .vexCore.cpuAclk),
                        (ramTrace₂ t).cache))
    (hPtwRsp0 :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1)
    (hPinsEq : ChipPubPinsEq (inputs₁ t) (inputs₂ t))
    (hRdw :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ t
      PublicChipSramRdwAgree (ramTrace₁ (t + 1)) (ramTrace₂ (t + 1)) (projChipRams18Cmd out₁))
    (hFcc₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      qget(_st₁.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st₁.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hDbgInv₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let ex := (StageRegs.PipeStagesStateRec.ofQ
        (cpuStages qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk))).ex
      ex.valid = 1#1 → ex.ctrl.doEbreak = 0#1)
    (hAwM2₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      let _ao := combEval DbusAxi.dbusAxiFullOut qget(_st₁.vexCore.cpuAclk.dbusAxi)
      qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr))
    (hExBare :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let ex := (StageRegs.PipeStagesStateRec.ofQ
        (cpuStages qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk))).ex
      ex.valid = 1#1 → ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let mem := (StageRegs.PipeStagesStateRec.ofQ
        (cpuStages qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk))).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧ mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _c₁ := qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk)
      let _c₂ := qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .vexCore.cpuAclk)
      let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₁)).mem
      let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₁)).ex
      let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₂)).ex
      let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
        ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
        ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
      let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
        ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
        ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
      let br₁ := evalQFns AluBranchShift.branchUnitFn (ex₁.ctrl.branchCtrl,
        ex₁.ctrl.predBranched, ex₁.isRvc, ex₁.rs1, ex₁.pc.extractLsb' 1 31,
        ex₁.inst.extractLsb' 7 25, src₁, ())
      let br₂ := evalQFns AluBranchShift.branchUnitFn (ex₂.ctrl.branchCtrl,
        ex₂.ctrl.predBranched, ex₂.isRvc, ex₂.rs1, ex₂.pc.extractLsb' 1 31,
        ex₂.inst.extractLsb' 7 25, src₂, ())
      ¬(mem₁.valid = 1#1 ∧ mem₁.branchDo = 1#1) →
      (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
      (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1))) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let st₁' := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ (t + 1)
    let st₂' := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ (t + 1)
    let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ t
    let out₂ := qBaochip1xSiliconWrap.outAt q0₂ eff₂ t
    ChipPubStateEqNS (st₁', ramTrace₁ (t + 1)) (envTrace₁ (t + 1)) (coreEnv₁ (t + 1))
                     (st₂', ramTrace₂ (t + 1)) (envTrace₂ (t + 1)) (coreEnv₂ (t + 1)) ∧
    CrossbarChipInv qget(st₁'.vexCore.cpuAclk.dbusAxi) qget(st₁'.soc.crossbar) ∧
    DebugAclkIdle qget(st₁'.vexCore.debugAclk) ∧ DebugAclkIdle qget(st₂'.vexCore.debugAclk) ∧
    qget(st₁'.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(st₂'.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(st₁'.vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1 ∧
    chipTimingObsOfChipOut out₁ = chipTimingObsOfChipOut out₂ ∧
    qget((coreWbCommit qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk)) .fire) =
      qget((coreWbCommit qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .vexCore.cpuAclk))
        .fire) :=
  quartzChipStep_pubStateEq_lockstep_2k_of_vexLock ht₁ ht₂
    hRun₁ hRun₂ hPins₁ hPins₂ hCoup₁ hCoup₂ hPub hCbInv₁ hDbgIdle₁ hSync₁ hSync₂
    hPinsEq hRdw hAwM2₁
    (fun hTks hTk1 hR1 hR2 hDr hRv hIrq hJ hRdwC hS1 hS2 =>
      vexCoreBusStep_pubStateEqNS_noEbOn hPub.vexPub hDbgIdle₁ hBare₁ hBare₂ hPtwRsp0
        hTks hTk1 hFcc₁ hDbgInv₁ hR1 hR2 hDr hRv hIrq hJ hRdwC hExBare hMemBare hExLeakNS hS1 hS2)

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
