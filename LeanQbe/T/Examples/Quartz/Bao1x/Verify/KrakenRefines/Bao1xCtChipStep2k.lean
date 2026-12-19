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

private theorem eq_st {α : Type} {a b c : α} (h1 : a = c) (h2 : b = c) : a = b := h1.trans h2.symm

private theorem eq_st1 {α : Type} {a b c d : α} (h1 : a = c) (h2 : b = c) (h3 : a = d) : b = d :=
  h2.trans (h1.symm.trans h3)

private theorem and_st {P₁ Q₁ P₂ Q₂ P Q : Prop} (hp : P₁ → P₂ → P) (hq : Q₁ → Q₂ → Q)
    (h1 : P₁ ∧ Q₁) (h2 : P₂ ∧ Q₂) : P ∧ Q := ⟨hp h1.1 h2.1, hq h1.2 h2.2⟩

private theorem and_eq_st {α : Type} {a b c : α} {Q₁ Q₂ Q : Prop}
    (hq : Q₁ → Q₂ → Q) (h1 : a = c ∧ Q₁) (h2 : b = c ∧ Q₂) : a = b ∧ Q :=
  ⟨h1.1.trans h2.1.symm, hq h1.2 h2.2⟩

private theorem and_eq_imp_st {α : Type} {a b c d : α} {Q₁ Q₂ Q : Prop}
    (hq : Q₁ → Q₂ → Q) (h1 : a = c ∧ (a = d → Q₁)) (h2 : b = c ∧ (b = d → Q₂)) :
    a = b ∧ (a = d → Q) :=
  ⟨h1.1.trans h2.1.symm, fun hv => hq (h1.2 hv) (h2.2 (eq_st1 h1.1 h2.1 hv))⟩

private theorem and_eq_imp_tail_st {α : Type} {a b c d : α} {Q₁ Q₂ Q R₁ R₂ R : Prop}
    (hq : Q₁ → Q₂ → Q) (hr : R₁ → R₂ → R)
    (h1 : a = c ∧ (a = d → Q₁) ∧ R₁) (h2 : b = c ∧ (b = d → Q₂) ∧ R₂) :
    a = b ∧ (a = d → Q) ∧ R :=
  ⟨h1.1.trans h2.1.symm, fun hv => hq (h1.2.1 hv) (h2.2.1 (eq_st1 h1.1 h2.1 hv)), hr h1.2.2 h2.2.2⟩

private theorem eq2_st {α₁ α₂ : Type} {a₁ b₁ c₁ : α₁} {a₂ b₂ c₂ : α₂}
    (h1 : a₁ = c₁ ∧ a₂ = c₂) (h2 : b₁ = c₁ ∧ b₂ = c₂) : a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

private theorem eq3_st {α₁ α₂ α₃ : Type} {a₁ b₁ c₁ : α₁} {a₂ b₂ c₂ : α₂} {a₃ b₃ c₃ : α₃}
    (h1 : a₁ = c₁ ∧ a₂ = c₂ ∧ a₃ = c₃) (h2 : b₁ = c₁ ∧ b₂ = c₂ ∧ b₃ = c₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ :=
  and_eq_st eq2_st h1 h2

private theorem eq5_st {α₁ α₂ α₃ α₄ α₅ : Type}
    {a₁ b₁ c₁ : α₁} {a₂ b₂ c₂ : α₂} {a₃ b₃ c₃ : α₃} {a₄ b₄ c₄ : α₄} {a₅ b₅ c₅ : α₅}
    (h1 : a₁ = c₁ ∧ a₂ = c₂ ∧ a₃ = c₃ ∧ a₄ = c₄ ∧ a₅ = c₅)
    (h2 : b₁ = c₁ ∧ b₂ = c₂ ∧ b₃ = c₃ ∧ b₄ = c₄ ∧ b₅ = c₅) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ :=
  and_eq_st (and_eq_st eq3_st) h1 h2

private theorem corePubStateEq_symm_trans_chip
    {s₁ s₂ s₃ : CoreBridge.CoreWithRams} {e₁ e₂ e₃ : Bao1xBusEnvState}
    (h1 : CorePubStateEq s₁ e₁ s₃ e₃) (h2 : CorePubStateEq s₂ e₂ s₃ e₃) :
    CorePubStateEq s₁ e₁ s₂ e₂ where
  fetchEq := eq_st h1.fetchEq h2.fetchEq
  decompEq := eq_st h1.decompEq h2.decompEq
  stagesEq :=
    have hS1 := h1.stagesEq; have hS2 := h2.stagesEq
    have hM1 := hS1.2.1; have hM2 := hS2.2.1
    have hW1 := hS1.2.2.1; have hW2 := hS2.2.2.1
    ⟨eq5_st hS1.1 hS2.1,
     and_eq_st (and_eq_st (and_eq_st (and_eq_st (and_st
       (fun f1 f2 hv => and_eq_imp_st eq_st (f1 hv) (f2 (eq_st1 hM1.1 hM2.1 hv)))
       (fun f1 f2 hv hm => eq_st (f1 hv hm) (f2 (eq_st1 hM1.1 hM2.1 hv)
         (eq_st1 (congrArg (fun c => c.wb.memEn) hM1.2.2.2.1)
                 (congrArg (fun c => c.wb.memEn) hM2.2.2.2.1) hm))))))) hM1 hM2,
     and_eq_st (and_eq_st (and_eq_st (and_eq_st
       (fun f1 f2 hv hm => eq_st (f1 hv hm) (f2 (eq_st1 hW1.1 hW2.1 hv)
         (eq_st1 (congrArg StageRegs.WbCtrlRec.memEn hW1.2.2.2.1)
                 (congrArg StageRegs.WbCtrlRec.memEn hW2.2.2.2.1) hm)))))) hW1 hW2,
     eq_st hS1.2.2.2 hS2.2.2.2⟩
  regFileEq := eq3_st h1.regFileEq h2.regFileEq
  mulDivEq := eq2_st h1.mulDivEq h2.mulDivEq
  csrTrapEq := eq_st h1.csrTrapEq h2.csrTrapEq
  mmuEq := and_eq_st (and_eq_st (and_eq_st (and_eq_st eq5_st))) h1.mmuEq h2.mmuEq
  icacheEq := eq_st h1.icacheEq h2.icacheEq
  dcacheEq :=
    have hM1 := h1.stagesEq.2.1; have hM2 := h2.stagesEq.2.1
    have hW1 := h1.stagesEq.2.2.1; have hW2 := h2.stagesEq.2.2.1
    have hD1 := h1.dcacheEq; have hD2 := h2.dcacheEq
    ⟨and_eq_st (and_eq_st (and_eq_st (and_eq_st (and_eq_st (and_eq_st eq5_st))))) hD1.1 hD2.1,
     fun hv hm => eq_st (hD1.2.1 hv hm) (hD2.2.1 (eq_st1 hM1.1 hM2.1 hv)
       (eq_st1 (congrArg (fun c => c.wb.memEn) hM1.2.2.2.1)
               (congrArg (fun c => c.wb.memEn) hM2.2.2.2.1) hm)),
     fun h => eq_st (hD1.2.2.1 h) (hD2.2.2.1 (h.elim
       (fun ⟨hv, hm⟩ => Or.inl ⟨eq_st1 hW1.1 hW2.1 hv,
         eq_st1 (congrArg StageRegs.WbCtrlRec.memEn hW1.2.2.2.1)
                (congrArg StageRegs.WbCtrlRec.memEn hW2.2.2.2.1) hm⟩)
       (fun hl => Or.inr (eq_st1 hD1.1.2.2.2.2.2.2.1 hD2.1.2.2.2.2.2.2.1 hl)))),
     fun hv hm => and_eq_st eq5_st (hD1.2.2.2 hv hm) (hD2.2.2.2 (eq_st1 hW1.1 hW2.1 hv)
       (eq_st1 (congrArg StageRegs.WbCtrlRec.memEn hW1.2.2.2.1)
               (congrArg StageRegs.WbCtrlRec.memEn hW2.2.2.2.1) hm))⟩
  dbusAxiEq :=
    have hA1 := h1.dbusAxiEq; have hA2 := h2.dbusAxiEq
    ⟨eq_st hA1.1 hA2.1, fun hv => eq5_st (hA1.2.1 hv) (hA2.2.1 (eq_st1 hA1.1 hA2.1 hv)),
     eq_st hA1.2.2.1 hA2.2.2.1,
     fun hv => eq5_st (hA1.2.2.2.1 hv) (hA2.2.2.2.1 (eq_st1 hA1.2.2.1 hA2.2.2.1 hv)),
     and_eq_st eq5_st hA1.2.2.2.2 hA2.2.2.2.2⟩
  icacheBanksEq := eq_st h1.icacheBanksEq h2.icacheBanksEq
  icacheTagsEq := eq_st h1.icacheTagsEq h2.icacheTagsEq
  dcacheTagsEq := eq_st h1.dcacheTagsEq h2.dcacheTagsEq
  busEnvEq :=
    and_eq_st (and_eq_imp_tail_st eq2_st (and_eq_imp_tail_st eq2_st
      (and_eq_imp_tail_st eq3_st (and_eq_imp_st eq_st)))) h1.busEnvEq h2.busEnvEq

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

private def ExLeakProp (c₁ c₂ : CpuAclkState.interp) : Prop :=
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

private theorem qVexRiscvCore_stepFn_snd_of_tuple (v : Core.VexCoreState.interp)
    (tkP tkN tkA r dr : BitVec 1) (rv irq : BitVec 32)
    (j : Debug.JtagDataPinsIn.interp) (ib : Core.IBusMemRspIn.interp)
    (db : Core.DBusAxiRspIn.interp) (sr : Core.CacheSramRdIn.interp) :
    (Core.qVexRiscvCore.stepFn v ((tkP, tkN, tkA, ()), r, dr, rv, irq, j, ib, db, sr, ())).2 =
    (cpuAclkStepFn qget(v.cpuAclk)
      (r, rv, irq, ib, db, sr, Core.combEval Debug.debugAclkMooreOut qget(v.debugAclk),
       qget(v.jtagTckNeg.tdoReg), ())).2 := by
  rcases v with ⟨_, _, _, _, ⟨⟩⟩
  exact congrArg Prod.snd (qVexRiscvCore_stepFn_eq _ _)

private theorem vexCoreBusStep_decomp_noEbOn
    (v v' : Core.VexCoreState.interp) (r r' : CacheRams16)
    (env env' : Bao1xBusEnvState) (inp : Core.VexCoreIn.interp)
    (hIdle : DebugAclkIdle qget(v.debugAclk))
    (hTickAclk : qget(inp.ticks.tickAclkPos) = 1#1)
    (hFcc : qget(v.jtagTckPos.flowCcSrc.target) = qget(v.debugAclk.jtagAclk.flowCcDst.buf0))
    (hDbgInv :
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v.cpuAclk))).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v.cpuAclk))).ex.ctrl.doEbreak = 0#1)
    (hStep : VexCoreBusStep (v, r) env inp (v', r') env') :
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(v.debugAclk)
    let cpuIn : Core.CpuAclkIn.interp :=
      (inp.2.1, inp.2.2.2.1, inp.2.2.2.2.1, inp.2.2.2.2.2.2.1, inp.2.2.2.2.2.2.2.1,
       inp.2.2.2.2.2.2.2.2.1, dbgMoore, qget(v.jtagTckNeg.tdoReg), ())
    let _x := feedRamsToVexCore r (feedVexCoreBusEnv env inp)
    DebugAclkIdle qget(v'.debugAclk) ∧ DebugMooreQuiescent dbgMoore ∧
    CoreBusStep (qget(v.cpuAclk), r) env cpuIn (qget(v'.cpuAclk), r') env' ∧
    (Core.qVexRiscvCore.stepFn v _x).2 =
      (cpuAclkStepFn qget(v.cpuAclk) (feedRamsToCpuAclk r (feedCoreBusEnv env cpuIn))).2 ∧
    qget(_x.ticks) = qget(inp.ticks) ∧ qget(_x.rst) = qget(inp.rst) ∧
    qget(_x.debugReset) = qget(inp.debugReset) ∧ qget(_x.jtag) = qget(inp.jtag) := by
  rcases inp with ⟨⟨_, _, _, ⟨⟩⟩, _, _, _, _, _, _, _, _, ⟨⟩⟩
  have hDec := vexCoreBusStep_to_coreBusStep_noEbOn (v, r) (v', r') env env' _
    hIdle hTickAclk hFcc hDbgInv hStep
  exact ⟨hDec.1, hDec.2.1, hDec.2.2,
    qVexRiscvCore_stepFn_snd_of_tuple v _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl⟩

private theorem vexCore_step_nonCpu_of_eq
    {v₁ v₁' v₂ v₂' : Core.VexCoreState.interp} {r₁ r₂ : CacheRams16}
    {env₁ env₂ : Bao1xBusEnvState} {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hPub : VexPubStateEqNS (v₁, r₁) env₁ (v₂, r₂) env₂)
    (hIdle₁ : DebugAclkIdle qget(v₁.debugAclk))
    (hTicks : qget(inp₁.ticks) = qget(inp₂.ticks)) (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hDbgRst : qget(inp₁.debugReset) = qget(inp₂.debugReset))
    (hJtag : qget(inp₁.jtag) = qget(inp₂.jtag))
    (hF1 : let _x := feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁)
      qget(_x.ticks) = qget(inp₁.ticks) ∧ qget(_x.rst) = qget(inp₁.rst) ∧
      qget(_x.debugReset) = qget(inp₁.debugReset) ∧ qget(_x.jtag) = qget(inp₁.jtag))
    (hF2 : let _x := feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂)
      qget(_x.ticks) = qget(inp₂.ticks) ∧ qget(_x.rst) = qget(inp₂.rst) ∧
      qget(_x.debugReset) = qget(inp₂.debugReset) ∧ qget(_x.jtag) = qget(inp₂.jtag))
    (hSt1 : v₁' = (Core.qVexRiscvCore.stepFn v₁
      (feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))).1)
    (hSt2 : v₂' = (Core.qVexRiscvCore.stepFn v₂
      (feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂))).1) :
    DebugAclkPubEq qget(v₁'.debugAclk) qget(v₂'.debugAclk) ∧
    qget(v₁'.jtagTckPos) = qget(v₂'.jtagTckPos) ∧
    qget(v₁'.jtagTckNeg) = qget(v₂'.jtagTckNeg) := by
  subst hSt1; subst hSt2
  exact vexCore_step_nonCpu_pubEq hPub hIdle₁
    (e₁ := feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))
    (e₂ := feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂))
    (hF1.1.trans (hTicks.trans hF2.1.symm))
    ((congrArg (fun x => x.2.2.1) hF1.1).trans hTick₁)
    (hF1.2.1.trans ((hRst₁.trans hRst₂.symm).trans hF2.2.1.symm))
    (hF1.2.2.1.trans (hDbgRst.trans hF2.2.2.1.symm))
    (hF1.2.2.2.trans (hJtag.trans hF2.2.2.2.symm))

private theorem vexCoreBusStep_pubStateEqNS_noEbOn
    {v₁ v₁' v₂ v₂' : Core.VexCoreState.interp} {r₁ r₁' r₂ r₂' : CacheRams16}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState} {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hPub : VexPubStateEqNS (v₁, r₁) env₁ (v₂, r₂) env₂)
    (hIdle₁ : DebugAclkIdle qget(v₁.debugAclk))
    (hBare₁ : CoreBareMModeInv (qget(v₁.cpuAclk), r₁))
    (hBare₂ : CoreBareMModeInv (qget(v₂.cpuAclk), r₂))
    (hPtwRsp0 : qget((cpuMmu qget(v₁.cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hTicks : qget(inp₁.ticks) = qget(inp₂.ticks)) (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hFcc₁ : qget(v₁.jtagTckPos.flowCcSrc.target) = qget(v₁.debugAclk.jtagAclk.flowCcDst.buf0))
    (hDbgInv₁ :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v₁.cpuAclk))).ex
      ex.valid = 1#1 → ex.ctrl.doEbreak = 0#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hDbgRst : qget(inp₁.debugReset) = qget(inp₂.debugReset))
    (hRv : qget(inp₁.externalResetVector) = qget(inp₂.externalResetVector))
    (hIrq : qget(inp₁.extIrq) = qget(inp₂.extIrq)) (hJtag : qget(inp₁.jtag) = qget(inp₂.jtag))
    (hRdw : PublicSramRdwAgree r₁' r₂' (CoreBridge.projCmdsFromCoreOut
      (Core.qVexRiscvCore.stepFn v₁
        (feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))).2))
    (hExBare : let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v₁.cpuAclk))).ex
      ex.valid = 1#1 → ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v₁.cpuAclk))).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧ mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS : ExLeakProp qget(v₁.cpuAclk) qget(v₂.cpuAclk))
    (hStep₁ : VexCoreBusStep (v₁, r₁) env₁ inp₁ (v₁', r₁') env₁')
    (hStep₂ : VexCoreBusStep (v₂, r₂) env₂ inp₂ (v₂', r₂') env₂') :
    let out₁ := (Core.qVexRiscvCore.stepFn v₁
      (feedRamsToVexCore r₁ (feedVexCoreBusEnv env₁ inp₁))).2
    let out₂ := (Core.qVexRiscvCore.stepFn v₂
      (feedRamsToVexCore r₂ (feedVexCoreBusEnv env₂ inp₂))).2
    VexPubStateEqNS (v₁', r₁') env₁' (v₂', r₂') env₂' ∧
    DebugAclkIdle qget(v₁'.debugAclk) ∧ DebugAclkIdle qget(v₂'.debugAclk) ∧
    qget((cpuMmu qget(v₁'.cpuAclk)) .ptw.rsp.valid) = 0#1 ∧
    coreTimingObsOfCoreOut qget(v₁.cpuAclk) out₁ =
    coreTimingObsOfCoreOut qget(v₂.cpuAclk) out₂ := by
  have hIdle₂ : DebugAclkIdle qget(v₂.debugAclk) := hPub.debugAclkPub.idle_of_left hIdle₁
  have hTick₂ : qget(inp₂.ticks.tickAclkPos) = 1#1 :=
    (congrArg (fun x => x.2.2.1) hTicks).symm.trans hTick₁
  have hFcc₂ : qget(v₂.jtagTckPos.flowCcSrc.target) = qget(v₂.debugAclk.jtagAclk.flowCcDst.buf0) :=
    (congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) hPub.jtagTckPosEq).symm.trans
      (hFcc₁.trans (congrArg (fun x => x.2.1.1.1) hPub.debugAclkPub.2.2.2))
  have hDbgInv₂ : (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v₂.cpuAclk))).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(v₂.cpuAclk))).ex.ctrl.doEbreak = 0#1 :=
    fun hv2 => (congrArg StageRegs.ExCtrlRec.doEbreak hPub.corePub.stagesEq.1.2.2.2.2).symm.trans
      (hDbgInv₁ (hPub.corePub.stagesEq.1.1.trans hv2))
  have hDec₁ := vexCoreBusStep_decomp_noEbOn v₁ v₁' r₁ r₁' env₁ env₁' inp₁
    hIdle₁ hTick₁ hFcc₁ hDbgInv₁ hStep₁
  have hDec₂ := vexCoreBusStep_decomp_noEbOn v₂ v₂' r₂ r₂' env₂ env₂' inp₂
    hIdle₂ hTick₂ hFcc₂ hDbgInv₂ hStep₂
  have hNonCpu := vexCore_step_nonCpu_of_eq hPub hIdle₁ hTicks hTick₁ hRst₁ hRst₂ hDbgRst hJtag
    hDec₁.2.2.2.2 hDec₂.2.2.2.2 hStep₁.1.1 hStep₂.1.1
  let cpuIn₁ : Core.CpuAclkIn.interp := (inp₁.2.1, inp₁.2.2.2.1, inp₁.2.2.2.2.1,
    inp₁.2.2.2.2.2.2.1, inp₁.2.2.2.2.2.2.2.1, inp₁.2.2.2.2.2.2.2.2.1,
    Core.combEval Debug.debugAclkMooreOut qget(v₁.debugAclk), qget(v₁.jtagTckNeg.tdoReg), ())
  let cpuIn₂ : Core.CpuAclkIn.interp := (inp₂.2.1, inp₂.2.2.2.1, inp₂.2.2.2.2.1,
    inp₂.2.2.2.2.2.2.1, inp₂.2.2.2.2.2.2.2.1, inp₂.2.2.2.2.2.2.2.2.1,
    Core.combEval Debug.debugAclkMooreOut qget(v₂.debugAclk), qget(v₂.jtagTckNeg.tdoReg), ())
  have hOutEq₁ := hDec₁.2.2.2.1
  have hOutEq₂ := hDec₂.2.2.2.1
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(v₁.debugAclk)).1.2.2.1 = 0#1 :=
    congrArg (fun x => x.2.2.1) hDec₁.2.1.1
  have hCore := coreBusStep_pubStateEqNS_lockstep (inp₁ := cpuIn₁) (inp₂ := cpuIn₂)
    hPub.corePub hBare₁ hBare₂ hPtwRsp0 hRst₁ hRst₂ hRv hIrq hPub.debugAclkPub.moore_eq hGod0
    (congrArg (fun o => PublicSramRdwAgree r₁' r₂' (CoreBridge.projCmdsFromCoreOut o)) hOutEq₁
      |>.mp hRdw) hExBare hMemBare hExLeakNS hDec₁.2.2.1 hDec₂.2.2.1
  exact ⟨⟨hCore.1, hNonCpu.1, hNonCpu.2.1, hNonCpu.2.2⟩, hDec₁.1, hDec₂.1, hCore.2.1,
    (congrArg (coreTimingObsOfCoreOut qget(v₁.cpuAclk)) hOutEq₁).trans
      (hCore.2.2.trans (congrArg (coreTimingObsOfCoreOut qget(v₂.cpuAclk)) hOutEq₂).symm)⟩

private theorem vexCoreBusStep_pubStateEqNS_noEbOn_chip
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
    coreTimingObsOfCoreOut qget(st₂.vexCore.cpuAclk) out₂ :=
  vexCoreBusStep_pubStateEqNS_noEbOn hPub hIdle₁ hBare₁ hBare₂ hPtwRsp0
    hTicks hTick₁ hFcc₁ hDbgInv₁ hRst₁ hRst₂ hDbgRst hRv hIrq hJtag hRdw
    hExBare hMemBare hExLeakNS hStep₁ hStep₂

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
      vexCoreBusStep_pubStateEqNS_noEbOn_chip hPub.vexPub hDbgIdle₁ hBare₁ hBare₂ hPtwRsp0
        hTks hTk1 hFcc₁ hDbgInv₁ hR1 hR2 hDr hRv hIrq hJ hRdwC hExBare hMemBare hExLeakNS hS1 hS2)

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
