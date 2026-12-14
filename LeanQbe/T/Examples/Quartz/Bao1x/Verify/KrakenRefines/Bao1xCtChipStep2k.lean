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
  have tr : ∀ {α : Type} {a b c : α}, a = c → b = c → a = b := fun x y => x.trans y.symm
  have tr1 : ∀ {α : Type} {a b c d : α}, a = c → b = c → a = d → b = d :=
    fun x y z => y.trans (x.symm.trans z)
  refine ⟨tr h1.fetchEq h2.fetchEq, tr h1.decompEq h2.decompEq,
    ⟨⟨tr hS1.1.1 hS2.1.1, tr hS1.1.2.1 hS2.1.2.1, tr hS1.1.2.2.1 hS2.1.2.2.1,
      tr hS1.1.2.2.2.1 hS2.1.2.2.2.1, tr hS1.1.2.2.2.2 hS2.1.2.2.2.2⟩,
     ⟨tr hS1.2.1.1 hS2.2.1.1, tr hS1.2.1.2.1 hS2.2.1.2.1, tr hS1.2.1.2.2.1 hS2.2.1.2.2.1,
      tr hS1.2.1.2.2.2.1 hS2.2.1.2.2.2.1,
      fun hv =>
        let p1 := hS1.2.1.2.2.2.2.1 hv
        let p2 := hS2.2.1.2.2.2.2.1 (tr1 hS1.2.1.1 hS2.2.1.1 hv)
        ⟨tr p1.1 p2.1, fun hb => tr (p1.2 hb) (p2.2 (tr1 p1.1 p2.1 hb))⟩,
      fun hv hm => tr (hS1.2.1.2.2.2.2.2 hv hm)
        (hS2.2.1.2.2.2.2.2 (tr1 hS1.2.1.1 hS2.2.1.1 hv)
          (tr1 (congrArg (fun c => c.wb.memEn) hS1.2.1.2.2.2.1)
               (congrArg (fun c => c.wb.memEn) hS2.2.1.2.2.2.1) hm))⟩,
     ⟨tr hS1.2.2.1.1 hS2.2.2.1.1, tr hS1.2.2.1.2.1 hS2.2.2.1.2.1,
      tr hS1.2.2.1.2.2.1 hS2.2.2.1.2.2.1, tr hS1.2.2.1.2.2.2.1 hS2.2.2.1.2.2.2.1,
      fun hv hm => tr (hS1.2.2.1.2.2.2.2 hv hm)
        (hS2.2.2.1.2.2.2.2 (tr1 hS1.2.2.1.1 hS2.2.2.1.1 hv)
          (tr1 (congrArg StageRegs.WbCtrlRec.memEn hS1.2.2.1.2.2.2.1)
               (congrArg StageRegs.WbCtrlRec.memEn hS2.2.2.1.2.2.2.1) hm))⟩,
     tr hS1.2.2.2 hS2.2.2.2⟩,
    ⟨tr hR1.1 hR2.1, tr hR1.2.1 hR2.2.1, tr hR1.2.2 hR2.2.2⟩,
    ⟨tr hM1.1 hM2.1, tr hM1.2 hM2.2⟩, tr h1.csrTrapEq h2.csrTrapEq,
    ⟨tr hMm1.1 hMm2.1, tr hMm1.2.1 hMm2.2.1, tr hMm1.2.2.1 hMm2.2.2.1,
     tr hMm1.2.2.2.1 hMm2.2.2.2.1, tr hMm1.2.2.2.2.1 hMm2.2.2.2.2.1,
     tr hMm1.2.2.2.2.2.1 hMm2.2.2.2.2.2.1, tr hMm1.2.2.2.2.2.2.1 hMm2.2.2.2.2.2.2.1,
     tr hMm1.2.2.2.2.2.2.2.1 hMm2.2.2.2.2.2.2.2.1, tr hMm1.2.2.2.2.2.2.2.2 hMm2.2.2.2.2.2.2.2.2⟩,
    tr h1.icacheEq h2.icacheEq,
    ⟨⟨tr hDc1.1.1 hDc2.1.1, tr hDc1.1.2.1 hDc2.1.2.1, tr hDc1.1.2.2.1 hDc2.1.2.2.1,
      tr hDc1.1.2.2.2.1 hDc2.1.2.2.2.1, tr hDc1.1.2.2.2.2.1 hDc2.1.2.2.2.2.1,
      tr hDc1.1.2.2.2.2.2.1 hDc2.1.2.2.2.2.2.1, tr hDc1.1.2.2.2.2.2.2.1 hDc2.1.2.2.2.2.2.2.1,
      tr hDc1.1.2.2.2.2.2.2.2.1 hDc2.1.2.2.2.2.2.2.2.1,
      tr hDc1.1.2.2.2.2.2.2.2.2.1 hDc2.1.2.2.2.2.2.2.2.2.1,
      tr hDc1.1.2.2.2.2.2.2.2.2.2.1 hDc2.1.2.2.2.2.2.2.2.2.2.1,
      tr hDc1.1.2.2.2.2.2.2.2.2.2.2 hDc2.1.2.2.2.2.2.2.2.2.2.2⟩,
     fun hv hm => tr (hDc1.2.1 hv hm) (hDc2.2.1 (tr1 hS1.2.1.1 hS2.2.1.1 hv)
       (tr1 (congrArg (fun c => c.wb.memEn) hS1.2.1.2.2.2.1)
            (congrArg (fun c => c.wb.memEn) hS2.2.1.2.2.2.1) hm)),
     fun h => tr (hDc1.2.2.1 h) (hDc2.2.2.1 (h.elim
       (fun ⟨hv, hm⟩ => Or.inl ⟨tr1 hS1.2.2.1.1 hS2.2.2.1.1 hv,
         tr1 (congrArg StageRegs.WbCtrlRec.memEn hS1.2.2.1.2.2.2.1)
             (congrArg StageRegs.WbCtrlRec.memEn hS2.2.2.1.2.2.2.1) hm⟩)
       (fun hl => Or.inr (tr1 hDc1.1.2.2.2.2.2.2.1 hDc2.1.2.2.2.2.2.2.1 hl)))),
     fun hv hm =>
       let b1 := hDc1.2.2.2 hv hm
       let b2 := hDc2.2.2.2 (tr1 hS1.2.2.1.1 hS2.2.2.1.1 hv)
         (tr1 (congrArg StageRegs.WbCtrlRec.memEn hS1.2.2.1.2.2.2.1)
              (congrArg StageRegs.WbCtrlRec.memEn hS2.2.2.1.2.2.2.1) hm)
       ⟨tr b1.1 b2.1, tr b1.2.1 b2.2.1, tr b1.2.2.1 b2.2.2.1, tr b1.2.2.2.1 b2.2.2.2.1,
        tr b1.2.2.2.2.1 b2.2.2.2.2.1, tr b1.2.2.2.2.2 b2.2.2.2.2.2⟩⟩,
    ⟨tr hAx1.1 hAx2.1,
     fun hv => let p1 := hAx1.2.1 hv; let p2 := hAx2.2.1 (tr1 hAx1.1 hAx2.1 hv)
       ⟨tr p1.1 p2.1, tr p1.2.1 p2.2.1, tr p1.2.2.1 p2.2.2.1, tr p1.2.2.2.1 p2.2.2.2.1,
        tr p1.2.2.2.2 p2.2.2.2.2⟩,
     tr hAx1.2.2.1 hAx2.2.2.1,
     fun hv => let p1 := hAx1.2.2.2.1 hv; let p2 := hAx2.2.2.2.1 (tr1 hAx1.2.2.1 hAx2.2.2.1 hv)
       ⟨tr p1.1 p2.1, tr p1.2.1 p2.2.1, tr p1.2.2.1 p2.2.2.1, tr p1.2.2.2.1 p2.2.2.2.1,
        tr p1.2.2.2.2 p2.2.2.2.2⟩,
     tr hAx1.2.2.2.2.1 hAx2.2.2.2.2.1, tr hAx1.2.2.2.2.2.1 hAx2.2.2.2.2.2.1,
     tr hAx1.2.2.2.2.2.2.1 hAx2.2.2.2.2.2.2.1, tr hAx1.2.2.2.2.2.2.2.1 hAx2.2.2.2.2.2.2.2.1,
     tr hAx1.2.2.2.2.2.2.2.2.1 hAx2.2.2.2.2.2.2.2.2.1,
     tr hAx1.2.2.2.2.2.2.2.2.2 hAx2.2.2.2.2.2.2.2.2.2⟩,
    tr h1.icacheBanksEq h2.icacheBanksEq, tr h1.icacheTagsEq h2.icacheTagsEq,
    tr h1.dcacheTagsEq h2.dcacheTagsEq,
    ⟨tr hB1.1 hB2.1, tr hB1.2.1 hB2.2.1,
     fun h => let p1 := hB1.2.2.1 h; let p2 := hB2.2.2.1 (tr1 hB1.2.1 hB2.2.1 h)
       ⟨tr p1.1 p2.1, tr p1.2 p2.2⟩,
     tr hB1.2.2.2.1 hB2.2.2.2.1,
     fun h => let p1 := hB1.2.2.2.2.1 h; let p2 := hB2.2.2.2.2.1 (tr1 hB1.2.2.2.1 hB2.2.2.2.1 h)
       ⟨tr p1.1 p2.1, tr p1.2 p2.2⟩,
     tr hB1.2.2.2.2.2.1 hB2.2.2.2.2.2.1,
     fun h => let p1 := hB1.2.2.2.2.2.2.1 h
       let p2 := hB2.2.2.2.2.2.2.1 (tr1 hB1.2.2.2.2.2.1 hB2.2.2.2.2.2.1 h)
       ⟨tr p1.1 p2.1, tr p1.2.1 p2.2.1, tr p1.2.2 p2.2.2⟩,
     tr hB1.2.2.2.2.2.2.2.1 hB2.2.2.2.2.2.2.2.1,
     fun h => tr (hB1.2.2.2.2.2.2.2.2 h)
       (hB2.2.2.2.2.2.2.2.2 (tr1 hB1.2.2.2.2.2.2.2.1 hB2.2.2.2.2.2.2.2.1 h))⟩⟩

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

private abbrev ExLeakProp (c₁ c₂ : CpuAclkState.interp) : Prop :=
  let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages c₁)).mem
  let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages c₁)).ex
  let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages c₂)).ex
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
    br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1))

private theorem qget_vexCore_projs (st : Baochip1xState.interp) :
    qget(st.vexCore.cpuAclk) = qget((qget(st.vexCore)) .cpuAclk) ∧
    qget(st.vexCore.debugAclk) = qget((qget(st.vexCore)) .debugAclk) ∧
    qget(st.vexCore.jtagTckPos.flowCcSrc.target) =
      qget((qget(st.vexCore)) .jtagTckPos.flowCcSrc.target) ∧
    qget(st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0) =
      qget((qget(st.vexCore)) .debugAclk.jtagAclk.flowCcDst.buf0) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem vexCoreBusStep_pubStateEqNS_noEbOn
    {st₁ st₁' st₂ st₂' : Baochip1xState.interp} {r₁ r₁' r₂ r₂' : CacheRams16}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState} {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hPub : VexPubStateEqNS (qget(st₁.vexCore), r₁) env₁ (qget(st₂.vexCore), r₂) env₂)
    (hIdle₁ : DebugAclkIdle qget(st₁.vexCore.debugAclk))
    (hBare₁ : CoreBareMModeInv (qget(st₁.vexCore.cpuAclk), r₁))
    (hBare₂ : CoreBareMModeInv (qget(st₂.vexCore.cpuAclk), r₂))
    (hPtwRsp0 : qget((cpuMmu qget(st₁.vexCore.cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hTicks : qget(inp₁.ticks) = qget(inp₂.ticks)) (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hFcc₁ : qget(st₁.vexCore.jtagTckPos.flowCcSrc.target) =
      qget(st₁.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hDbgInv₁ :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(st₁.vexCore.cpuAclk))).ex
      ex.valid = 1#1 → ex.ctrl.doEbreak = 0#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hDbgRst : qget(inp₁.debugReset) = qget(inp₂.debugReset))
    (hRv : qget(inp₁.externalResetVector) = qget(inp₂.externalResetVector))
    (hIrq : qget(inp₁.extIrq) = qget(inp₂.extIrq)) (hJtag : qget(inp₁.jtag) = qget(inp₂.jtag))
    (hRdw : PublicSramRdwAgree r₁' r₂' (CoreBridge.projCmdsFromCoreOut
      (Core.qVexRiscvCore.stepFn qget(st₁.vexCore)
        (feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))).2))
    (hExBare : let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(st₁.vexCore.cpuAclk))).ex
      ex.valid = 1#1 → ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(st₁.vexCore.cpuAclk))).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧ mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS : ExLeakProp qget(st₁.vexCore.cpuAclk) qget(st₂.vexCore.cpuAclk))
    (hStep₁ : VexCoreBusStep (qget(st₁.vexCore), r₁) env₁ inp₁ (qget(st₁'.vexCore), r₁') env₁')
    (hStep₂ : VexCoreBusStep (qget(st₂.vexCore), r₂) env₂ inp₂ (qget(st₂'.vexCore), r₂') env₂') :
    let out₁ := (Core.qVexRiscvCore.stepFn qget(st₁.vexCore)
      (feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))).2
    let out₂ := (Core.qVexRiscvCore.stepFn qget(st₂.vexCore)
      (feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂))).2
    VexPubStateEqNS (qget(st₁'.vexCore), r₁') env₁' (qget(st₂'.vexCore), r₂') env₂' ∧
    DebugAclkIdle qget(st₁'.vexCore.debugAclk) ∧ DebugAclkIdle qget(st₂'.vexCore.debugAclk) ∧
    qget((cpuMmu qget(st₁'.vexCore.cpuAclk)) .ptw.rsp.valid) = 0#1 ∧
    coreTimingObsOfCoreOut qget(st₁.vexCore.cpuAclk) out₁ =
    coreTimingObsOfCoreOut qget(st₂.vexCore.cpuAclk) out₂ := by
  have hp1 := qget_vexCore_projs st₁; have hp2 := qget_vexCore_projs st₂
  have hp1' := qget_vexCore_projs st₁'; have hp2' := qget_vexCore_projs st₂'
  rw [hp1.1] at hBare₁ hPtwRsp0 hDbgInv₁ hExBare hMemBare hExLeakNS ⊢
  rw [hp1.2.1] at hIdle₁; rw [hp1.2.2.1, hp1.2.2.2] at hFcc₁
  rw [hp2.1] at hBare₂ hExLeakNS ⊢; rw [hp1'.1, hp1'.2.1, hp2'.2.1]
  clear hp1 hp2 hp1' hp2'
  generalize qget(st₁.vexCore) = v₁ at *; generalize qget(st₂.vexCore) = v₂ at *
  generalize qget(st₁'.vexCore) = v₁' at *; generalize qget(st₂'.vexCore) = v₂' at *
  rcases inp₁ with ⟨t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ⟨⟩⟩
  rcases inp₂ with ⟨t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTicks hTick₁ hRst₁ hRst₂ hDbgRst hRv hIrq hJtag
  let inp₁ : Core.VexCoreIn.interp := (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())
  let inp₂ : Core.VexCoreIn.interp := (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ())
  have hIdle₂ : DebugAclkIdle qget(v₂.debugAclk) := hPub.debugAclkPub.idle_of_left hIdle₁
  have hTick₂ : t2.2.2.1 = 1#1 := (congrArg (fun x => x.2.2.1) hTicks).symm.trans hTick₁
  have hFcc₂ : qget(v₂.jtagTckPos.flowCcSrc.target) = qget(v₂.debugAclk.jtagAclk.flowCcDst.buf0) :=
    (congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) hPub.jtagTckPosEq).symm.trans
      (hFcc₁.trans (congrArg (fun x => x.2.1.1.1) hPub.debugAclkPub.2.2.2))
  have hDbgInv₂ : (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v₂.cpuAclk))).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v₂.cpuAclk))).ex.ctrl.doEbreak = 0#1 :=
    fun hv2 => (congrArg StageRegs.ExCtrlRec.doEbreak hPub.corePub.stagesEq.1.2.2.2.2).symm.trans
      (hDbgInv₁ (hPub.corePub.stagesEq.1.1.trans hv2))
  have hDec₁ := vexCoreBusStep_to_coreBusStep_noEbOn (v₁, r₁) (v₁', r₁') env₁ env₁' inp₁
    hIdle₁ hTick₁ hFcc₁ hDbgInv₁ hStep₁
  have hDec₂ := vexCoreBusStep_to_coreBusStep_noEbOn (v₂, r₂) (v₂', r₂') env₂ env₂' inp₂
    hIdle₂ hTick₂ hFcc₂ hDbgInv₂ hStep₂
  have hFP : ∀ (r : CacheRams16) (e : Bao1xBusEnvState) (i : Core.VexCoreIn.interp),
      let x := feedRamsToVexCore r (feedVexCoreBusEnv e i)
      qget(x.ticks) = qget(i.ticks) ∧ qget(x.rst) = qget(i.rst) ∧
      qget(x.debugReset) = qget(i.debugReset) ∧ qget(x.jtag) = qget(i.jtag) := fun _ _ i => by
    rcases i with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  have hF1 := hFP r₁ env₁ inp₁; have hF2 := hFP r₂ env₂ inp₂
  have hNonCpu : DebugAclkPubEq qget(v₁'.debugAclk) qget(v₂'.debugAclk) ∧
      qget(v₁'.jtagTckPos) = qget(v₂'.jtagTckPos) ∧
      qget(v₁'.jtagTckNeg) = qget(v₂'.jtagTckNeg) := by
    have hSt1 : v₁' = (Core.qVexRiscvCore.stepFn v₁
      (feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))).1 := hStep₁.1.1
    have hSt2 : v₂' = (Core.qVexRiscvCore.stepFn v₂
      (feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂))).1 := hStep₂.1.1
    rw [hSt1, hSt2]
    exact vexCore_step_nonCpu_pubEq hPub hIdle₁
      (e₁ := feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))
      (e₂ := feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂))
      (hF1.1.trans (hTicks.trans hF2.1.symm))
      ((congrArg (fun x => x.2.2.1) hF1.1).trans hTick₁)
      (hF1.2.1.trans ((hRst₁.trans hRst₂.symm).trans hF2.2.1.symm))
      (hF1.2.2.1.trans (hDbgRst.trans hF2.2.2.1.symm))
      (hF1.2.2.2.trans (hJtag.trans hF2.2.2.2.symm))
  let cpuIn₁ : Core.CpuAclkIn.interp := (r1, rv1, irq1, ib1, db1, sr1,
    Core.combEval Debug.debugAclkMooreOut qget(v₁.debugAclk), qget(v₁.jtagTckNeg.tdoReg), ())
  let cpuIn₂ : Core.CpuAclkIn.interp := (r2, rv2, irq2, ib2, db2, sr2,
    Core.combEval Debug.debugAclkMooreOut qget(v₂.debugAclk), qget(v₂.jtagTckNeg.tdoReg), ())
  have hOutEq : ∀ (v : Core.VexCoreState.interp) (r : CacheRams16) (env : Bao1xBusEnvState)
      (inp : Core.VexCoreIn.interp), let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inp
      (Core.qVexRiscvCore.stepFn v (feedRamsToVexCore r (feedVexCoreBusEnv env inp))).2 =
      (cpuAclkStepFn qget(v.cpuAclk) (feedRamsToCpuAclk r (feedCoreBusEnv env
        (rst, rv, irq, ib, db, sr, Core.combEval Debug.debugAclkMooreOut qget(v.debugAclk),
         qget(v.jtagTckNeg.tdoReg), ())))).2 := by
    intro v r env inp; rw [qVexRiscvCore_stepFn_eq]; rfl
  have hOutEq₁ : (Core.qVexRiscvCore.stepFn v₁
      (feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))).2 =
      (cpuAclkStepFn qget(v₁.cpuAclk) (feedRamsToCpuAclk r₁ (feedCoreBusEnv env₁ cpuIn₁))).2 :=
    hOutEq v₁ r₁ env₁ inp₁
  have hOutEq₂ : (Core.qVexRiscvCore.stepFn v₂
      (feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂))).2 =
      (cpuAclkStepFn qget(v₂.cpuAclk) (feedRamsToCpuAclk r₂ (feedCoreBusEnv env₂ cpuIn₂))).2 :=
    hOutEq v₂ r₂ env₂ inp₂
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(v₁.debugAclk)).1.2.2.1 = 0#1 := by
    have hZ := hDec₁.2.1.1
    change (Core.combEval Debug.debugAclkMooreOut qget(v₁.debugAclk)).1 =
      (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ; rw [hZ]
  have hCore := coreBusStep_pubStateEqNS_lockstep (inp₁ := cpuIn₁) (inp₂ := cpuIn₂)
    hPub.corePub hBare₁ hBare₂ hPtwRsp0 hRst₁ hRst₂ hRv hIrq hPub.debugAclkPub.moore_eq hGod0
    (congrArg (fun o => PublicSramRdwAgree r₁' r₂' (CoreBridge.projCmdsFromCoreOut o)) hOutEq₁
      |>.mp hRdw) hExBare hMemBare hExLeakNS hDec₁.2.2 hDec₂.2.2
  refine ⟨⟨hCore.1, hNonCpu.1, hNonCpu.2.1, hNonCpu.2.2⟩, hDec₁.1, hDec₂.1, hCore.2.1, ?_⟩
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
