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
# Baochip-1x Whole-Chip & Gate-Level Silicon Constant-Time Refinement of `Kraken.RISCV.CT`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken`)

**CT-2 Capstone Module** (`0` `import all`, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) connecting `Kraken.RISCV.CT` (`ByteIsConstantTimeAt`,
`CtProfile.zkt`, `CtProfile.bao1x`) end-to-end to the full `11,548`-FF taped-out Baochip-1x
Quartz RTL (`qBaochip1xSiliconWrap`) and any CEC-verified `11,548`-FF gate-level silicon netlist
(`SiliconStepEquiv` / `Baochip1xSiliconCorrectness`):

1. **`baochip1xQuartz_ct_lockstep_of_kraken`**:
   Whole-chip `11,548`-FF `QuartzChipClosedRun` lockstep from `ByteIsConstantTimeAt .rv32im prof`
   (for any `prof.Refines .bao1x`, including `.zkt` and `.bao1x`), proving `t₁ = t₂`,
   bit-for-bit identical `quartzChipTimingTrace`, preserved `ChipPubStateEqNS`, `DebugAclkIdle`,
   `debugResetSync`, and `funcPost` on both final chip states.
2. **`baochip1xQuartz_ct_refines_kraken_zkt`**:
   Single-copy `ct.pdf` public hardware timing predictors `(hwCycles, hwObs)` + two-run hardware
   timing noninterference on `11,548`-FF `QuartzChipClosedRun` from
   `ByteIsConstantTimeAt .rv32im .zkt`.
3. **`baochip1xSilicon_ct_refines_kraken_zkt`** & **`baochip1xSilicon_ct_of_cert`**:
   Lifts `baochip1xQuartz_ct_refines_kraken_zkt` via `siliconChipClosedRun_iff_quartz` and
   `siliconChipTimingTrace_eq_quartz` / `siliconChipTimingTrace_of_cert` to ANY CEC-verified
   `11,548`-FF gate-level silicon netlist `(hBij, hStep)` and 1-line `Baochip1xSiliconCorrectness`
   certificate corollary.
4. **`baochip1xQuartz_ct_joint_lockstep`** & **`baochip1xSilicon_ct_joint_lockstep`**:
   Joint-induction whole-chip & silicon CT drivers parameterized by `Bao1xProgGuardPolicy` with
   **ZERO `CoreStepGuard`, ZERO `PipeGhost`, and ZERO `hNoEbreakAll`** hypotheses for CT-3!
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 400000

@[expose] public section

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

/-! ## 1. Whole-Chip Timing-Trace, M2-Write, `Ex`-Leakage & 2-Horizon Lockstep Helpers -/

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
  have hS2m := hF.pipe.dcacheCoherent.s2mWriteInM2
  have hRefl : DbusAxiPubEq (cpuDbusAxi s.1) (cpuDbusAxi s.1) :=
    ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hC := (dbusAxiFullOut_chan_props hRefl).2.1
  intro hAwV
  obtain ⟨hSv, hWr, _, _⟩ := hC hAwV
  have hAddr : qget((combEval DbusAxi.dbusAxiFullOut (cpuDbusAxi s.1)) .axiAw.addr) =
      (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).s2m.payload.address := by
    rcases cpuDbusAxi s.1 with ⟨m2s, ⟨sv, ⟨swr, saddr, sdata, smask, ssize, slast, ⟨⟩⟩, ⟨⟩⟩,
      pw, ib, fa, fd, rsp, ⟨⟩⟩
    rfl
  rw [hAddr]
  exact (hS2m hSv hWr).1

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
      br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)) := by
  extract_lets mem₁ ex₁ ex₂ src₁ src₂ br₁ br₂
  intro hNoSpec₁
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  have hMain : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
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
      (ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
      (ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)) := by
    intro hExV₁
    let stg₁ := StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)
    let stg₂ := StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)
    by_cases hSpecCase : (stg₁.mem.valid = 1#1 ∧ stg₁.mem.pc = ra) ∨
        ¬ AddrInRange baseAddr img.size stg₁.ex.pc
    · exact hSpecEx hExV₁ (hSpecCase.elim (fun h => Or.inl ⟨h.1, Or.inr h.2⟩) Or.inr)
    · have hMemNeRa : stg₁.mem.valid = 1#1 → stg₁.mem.pc ≠ ra := fun hv hpc =>
        hSpecCase (Or.inl ⟨hv, hpc⟩)
      have hExRange : AddrInRange baseAddr img.size stg₁.ex.pc :=
        Classical.byContradiction fun h => hSpecCase (Or.inr h)
      have hExV₂ : stg₂.ex.valid = 1#1 := hPub.stagesEq.1.1.symm.trans hExV₁
      obtain ⟨e₁, hEG₁⟩ := Option.isSome_iff_exists.mp (hPipe₁.exPresence.mpr hExV₁)
      obtain ⟨e₂, hEG₂⟩ := Option.isSome_iff_exists.mp (hPipe₂.exPresence.mpr hExV₂)
      have hMemV_eq : stg₁.mem.valid = stg₂.mem.valid := hPub.stagesEq.2.1.1
      have hWbV_eq : stg₁.wb.valid = stg₂.wb.valid := hPub.stagesEq.2.2.1.1
      have hNoMB₁ : stg₁.mem.valid = 1#1 → stg₁.mem.branchDo = 0#1 := fun hMV => by
        rcases bv1_cases stg₁.mem.branchDo with h0 | h1
        · exact h0
        · exact absurd ⟨hMV, h1⟩ hNoSpec₁
      have hNoMB₂ : stg₂.mem.valid = 1#1 → stg₂.mem.branchDo = 0#1 := fun hMV₂ => by
        have hMV₁ : stg₁.mem.valid = 1#1 := hMemV_eq.trans hMV₂
        exact (hPub.stagesEq.2.1.2.2.2.2.1 hMV₁).1.symm.trans (hNoMB₁ hMV₁)
      have hStepWb : ∃ ks₁_1 ks₂_1 kP1,
          regsAgree32 g₁.archReg1 ks₁_1.data.regs ∧ memAgrees32 g₁.archMem1 ks₁_1.data.dmem ∧
          regsAgree32 g₂.archReg1 ks₂_1.data.regs ∧ memAgrees32 g₂.archMem1 ks₂_1.data.dmem ∧
          ks₁_1.pc = Int64.ofBitVec
            ((match g₁.memG with | some m => m.pc | none => e₁.pc).zeroExtend 64) ∧
          ks₂_1.pc = Int64.ofBitVec
            ((match g₂.memG with | some m => m.pc | none => e₂.pc).zeroExtend 64) ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₁ st.ms ∧ st.leak = L) ⟨ks₁_1, kP1⟩ ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₂ st.ms ∧ st.leak = L) ⟨ks₂_1, kP1⟩ := by
        cases hWG₁ : g₁.wbG with
        | none =>
          have hWb0₁ : stg₁.wb.valid = 0#1 := by
            rcases bv1_cases stg₁.wb.valid with h0 | h1
            · exact h0
            · have := hPipe₁.wbPresence.mpr h1; simp [hWG₁] at this
          have hWG₂ : g₂.wbG = none := by
            cases h2 : g₂.wbG with
            | none => rfl
            | some _ =>
              have := hPipe₂.wbPresence.mp (by simp [h2])
              exact absurd (hWb0₁.symm.trans (hWbV_eq.trans this)) (by decide)
          refine ⟨ks₁, ks₂, kPref, by simp [PipeGhost.archReg1, hWG₁, hRel₁.regsEq],
            by simp [PipeGhost.archMem1, hWG₁, hRel₁.memEq],
            by simp [PipeGhost.archReg1, hWG₂, hRel₂.regsEq],
            by simp [PipeGhost.archMem1, hWG₂, hRel₂.memEq], ?_, ?_, hev₁, hev₂⟩
          · rw [hRel₁.pcEq, hPipe₁.absPcEq]; unfold ghostOldestPc; rw [hWG₁, hEG₁]
            cases g₁.memG <;> rfl
          · rw [hRel₂.pcEq, hPipe₂.absPcEq]; unfold ghostOldestPc; rw [hWG₂, hEG₂]
            cases g₂.memG <;> rfl
        | some w₁ =>
          have hWb1₁ : stg₁.wb.valid = 1#1 := hPipe₁.wbPresence.mp (by simp [hWG₁])
          obtain ⟨w₂, hWG₂⟩ :=
            Option.isSome_iff_exists.mp (hPipe₂.wbPresence.mpr (hWbV_eq.symm.trans hWb1₁))
          have hWs₁ := hPipe₁.stageSpec.wbSpec w₁ hWG₁
          have hWs₂ := hPipe₂.stageSpec.wbSpec w₂ hWG₂
          have hPc1 : ks₁.pc = Int64.ofBitVec (w₁.pc.zeroExtend 64) := by
            rw [hRel₁.pcEq, hPipe₁.absPcEq]; unfold ghostOldestPc; rw [hWG₁]
          have hPc2 : ks₂.pc = Int64.ofBitVec (w₂.pc.zeroExtend 64) := by
            rw [hRel₂.pcEq, hPipe₂.absPcEq]; unfold ghostOldestPc; rw [hWG₂]
          have hW1Ne : w₁.pc ≠ ra := by
            have hEq : absPc s₁.1 = w₁.pc := by rw [hPipe₁.absPcEq]; unfold ghostOldestPc; rw [hWG₁]
            exact hEq ▸ hNotRa
          have hKs1Ne : ks₁.pc ≠ ra64 := hPc1 ▸ int64_zeroExtend_ne_ct hW1Ne
          have hW2Ne : w₂.pc ≠ ra := by
            have hEq : absPc s₂.1 = w₂.pc := by rw [hPipe₂.absPcEq]; unfold ghostOldestPc; rw [hWG₂]
            exact hEq ▸ hPub.absPc_eq.symm ▸ hNotRa
          have hKs2Ne : ks₂.pc ≠ ra64 := hPc2 ▸ int64_zeroExtend_ne_ct hW2Ne
          have hW1Rng : AddrInRange baseAddr img.size w₁.pc :=
            addrInRange_of_pcInImage_ct (hPc1 ▸ pcInImage_of_eventually_ct_ne hev₁ hKs1Ne)
          have hW2Rng : AddrInRange baseAddr img.size w₂.pc :=
            addrInRange_of_pcInImage_ct (hPc2 ▸ pcInImage_of_eventually_ct_ne hev₂ hKs2Ne)
          have hΔ := byteStepDelta_eq_of_eventually_ct hev₁ hev₂ hKs1Ne
          obtain ⟨ks₁_1, hR1, hM1, hP1, hev1_1⟩ := kraken_step_one_ghost_ct hPipe₁.codeMemHasImg hM2
            hRaOut hWs₁.fetchedCode hW1Rng hWs₁.pcAligned hWs₁.execMatch hRel₁.regsEq hRel₁.memEq
            hPc1 hev₁
          obtain ⟨ks₂_1, hR2, hM2', hP2, hev2_1⟩ := kraken_step_one_ghost_ct hPipe₂.codeMemHasImg
            hM2 hRaOut hWs₂.fetchedCode hW2Rng hWs₂.pcAligned hWs₂.execMatch hRel₂.regsEq
            hRel₂.memEq hPc2 hev₂
          rw [← hΔ] at hev2_1
          have hCh₁ := hPipe₁.stageSpec.pcChain.wbToNext w₁ hWG₁
          have hCh₂ := hPipe₂.stageSpec.pcChain.wbToNext w₂ hWG₂
          refine ⟨ks₁_1, ks₂_1, kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁,
            by simp [PipeGhost.archReg1, hWG₁, hR1], by simp [PipeGhost.archMem1, hWG₁, hM1],
            by simp [PipeGhost.archReg1, hWG₂, hR2], by simp [PipeGhost.archMem1, hWG₂, hM2'],
            ?_, ?_, hev1_1, hev2_1⟩
          · rw [hP1]; cases hMG₁ : g₁.memG <;> simp only [hMG₁, hEG₁] at hCh₁ ⊢ <;> rw [hCh₁]
          · rw [hP2]; cases hMG₂ : g₂.memG <;> simp only [hMG₂, hEG₂] at hCh₂ ⊢ <;> rw [hCh₂]
      obtain ⟨ks₁_1, ks₂_1, kP1, hR1₁, hM1₁, hR1₂, hM1₂, hP1₁, hP1₂, hev1₁, hev1₂⟩ := hStepWb
      have hStepMem : ∃ ks₁_2 ks₂_2 kP2,
          regsAgree32 g₁.archReg2 ks₁_2.data.regs ∧ regsAgree32 g₂.archReg2 ks₂_2.data.regs ∧
          ks₁_2.pc = Int64.ofBitVec (e₁.pc.zeroExtend 64) ∧
          ks₂_2.pc = Int64.ofBitVec (e₂.pc.zeroExtend 64) ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₁ st.ms ∧ st.leak = L) ⟨ks₁_2, kP2⟩ ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₂ st.ms ∧ st.leak = L) ⟨ks₂_2, kP2⟩ := by
        cases hMG₁ : g₁.memG with
        | none =>
          have hMem0₁ : stg₁.mem.valid = 0#1 := by
            rcases bv1_cases stg₁.mem.valid with h0 | h1
            · exact h0
            · have := hPipe₁.memPresence.mpr h1; simp [hMG₁] at this
          have hMG₂ : g₂.memG = none := by
            cases h2 : g₂.memG with
            | none => rfl
            | some _ =>
              have := hPipe₂.memPresence.mp (by simp [h2])
              exact absurd (hMem0₁.symm.trans (hMemV_eq.trans this)) (by decide)
          simp only [hMG₁] at hP1₁; simp only [hMG₂] at hP1₂
          exact ⟨ks₁_1, ks₂_1, kP1, by simp [PipeGhost.archReg2, hMG₁, hR1₁],
            by simp [PipeGhost.archReg2, hMG₂, hR1₂], hP1₁, hP1₂, hev1₁, hev1₂⟩
        | some m₁ =>
          have hMem1₁ : stg₁.mem.valid = 1#1 := hPipe₁.memPresence.mp (by simp [hMG₁])
          have hMem1₂ : stg₂.mem.valid = 1#1 := hMemV_eq.symm.trans hMem1₁
          obtain ⟨m₂, hMG₂⟩ := Option.isSome_iff_exists.mp (hPipe₂.memPresence.mpr hMem1₂)
          simp only [hMG₁] at hP1₁; simp only [hMG₂] at hP1₂
          have hMs₁ := hPipe₁.stageSpec.memSpec m₁ hMG₁
          have hMs₂ := hPipe₂.stageSpec.memSpec m₂ hMG₂
          have hM1Ne : m₁.pc ≠ ra := hMs₁.stageMatch.1 ▸ hMemNeRa hMem1₁
          have hM2Ne : m₂.pc ≠ ra :=
            hMs₂.stageMatch.1 ▸ hPub.stagesEq.2.1.2.1.symm ▸ hMemNeRa hMem1₁
          have hKs1Ne : ks₁_1.pc ≠ ra64 := hP1₁ ▸ int64_zeroExtend_ne_ct hM1Ne
          have hKs2Ne : ks₂_1.pc ≠ ra64 := hP1₂ ▸ int64_zeroExtend_ne_ct hM2Ne
          have hM1Rng : AddrInRange baseAddr img.size m₁.pc :=
            addrInRange_of_pcInImage_ct (hP1₁ ▸ pcInImage_of_eventually_ct_ne hev1₁ hKs1Ne)
          have hM2Rng : AddrInRange baseAddr img.size m₂.pc :=
            addrInRange_of_pcInImage_ct (hP1₂ ▸ pcInImage_of_eventually_ct_ne hev1₂ hKs2Ne)
          have hΔ := byteStepDelta_eq_of_eventually_ct hev1₁ hev1₂ hKs1Ne
          obtain ⟨ks₁_2, hR2₁, _, hP2₁, hev2₁⟩ := kraken_step_one_ghost_ct hPipe₁.codeMemHasImg hM2
            hRaOut hMs₁.fetchedCode hM1Rng hMs₁.pcAligned hMs₁.execMatch hR1₁ hM1₁ hP1₁ hev1₁
          obtain ⟨ks₂_2, hR2₂, _, hP2₂, hev2₂⟩ := kraken_step_one_ghost_ct hPipe₂.codeMemHasImg hM2
            hRaOut hMs₂.fetchedCode hM2Rng hMs₂.pcAligned hMs₂.execMatch hR1₂ hM1₂ hP1₂ hev1₂
          rw [← hΔ] at hev2₂
          have hCh₁ := hPipe₁.stageSpec.pcChain.memToNext m₁ hMG₁ (hNoMB₁ hMem1₁)
          have hCh₂ := hPipe₂.stageSpec.pcChain.memToNext m₂ hMG₂ (hNoMB₂ hMem1₂)
          simp only [hEG₁] at hCh₁; simp only [hEG₂] at hCh₂
          exact ⟨ks₁_2, ks₂_2, kP1 ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁_1,
            by simp [PipeGhost.archReg2, hMG₁, hR2₁], by simp [PipeGhost.archReg2, hMG₂, hR2₂],
            hCh₁ ▸ hP2₁, hCh₂ ▸ hP2₂, hev2₁, hev2₂⟩
      obtain ⟨ks₁_2, ks₂_2, kP2, hR2₁, hR2₂, hP2₁, hP2₂, hev2₁, hev2₂⟩ := hStepMem
      have hEs₁ := hPipe₁.stageSpec.exSpec e₁ hEG₁
      have hEs₂ := hPipe₂.stageSpec.exSpec e₂ hEG₂
      have hNSFlag₁ : ((stg₁.mem.valid == 1#1) && (stg₁.mem.branchDo == 1#1)) = false := by
        rcases bv1_cases stg₁.mem.valid with h0 | h1
        · simp [h0]
        · simp [h1, hNoMB₁ h1]
      have hNSFlag₂ : ((stg₂.mem.valid == 1#1) && (stg₂.mem.branchDo == 1#1)) = false := by
        rcases bv1_cases stg₂.mem.valid with h0 | h1
        · simp [h0]
        · simp [h1, hNoMB₂ h1]
      have hNS₁ := hEs₁.nonSpecMatch hNSFlag₁
      have hNS₂ := hEs₂.nonSpecMatch hNSFlag₂
      have hExPcEq : e₁.pc = e₂.pc :=
        hEs₁.stageMatch.1.symm.trans (hPub.stagesEq.1.2.1.trans hEs₂.stageMatch.1)
      have hExInstEq : e₁.inst = e₂.inst :=
        hEs₁.stageMatch.2.1.symm.trans (hPub.stagesEq.1.2.2.1.trans hEs₂.stageMatch.2.1)
      have hE1Rng : AddrInRange baseAddr img.size e₁.pc := hEs₁.stageMatch.1 ▸ hExRange
      have hE1Ne : e₁.pc ≠ ra := fun heq => hRaOut.not_in_range (heq ▸ hE1Rng)
      have hKs1Ne : ks₁_2.pc ≠ ra64 := hP2₁ ▸ int64_zeroExtend_ne_ct hE1Ne
      have hΔEx := byteStepDelta_eq_of_eventually_ct hev2₁ hev2₂ hKs1Ne
      obtain ⟨mid_p₁, hKrStepCT₁, _⟩ := step_of_eventually_ct_ne hev2₁ hKs1Ne
      have hKrStep₁ : byteStep1 .rv32im img baseAddr ks₁_2
          (fun ms' => mid_p₁ ⟨ms', kP2 ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁_2⟩) :=
        (byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₁_2, kP2⟩ mid_p₁).mp
          hKrStepCT₁
      have hF3Lo2 : (e₁.inst.extractLsb' 12 3).extractLsb' 0 2 = e₁.inst.extractLsb' 12 2 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
      have hMis₁ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          c.memEn = 1#1 →
            Lsu.lsuIsMisalignedMod.eval
              (src.2.2.1.extractLsb' 0 2, e₁.inst.extractLsb' 12 2, ()) = 0#1 := by
        dsimp only; intro hM1
        have hEx := hNS₁.2.2.2.2.2; dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn = 1#1 from hM1, ↓reduceIte] at hEx
        rw [← hF3Lo2]; exact hEx.1
      have hMis₂ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          c.memEn = 1#1 →
            Lsu.lsuIsMisalignedMod.eval
              (src.2.2.1.extractLsb' 0 2, e₁.inst.extractLsb' 12 2, ()) = 0#1 := by
        dsimp only; intro hM1
        have hEx := hNS₂.2.2.2.2.2; rw [← hExPcEq, ← hExInstEq] at hEx
        dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn = 1#1 from hM1, ↓reduceIte] at hEx
        rw [← hF3Lo2]; exact hEx.1
      have hTgtAl₁ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          let br0 := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
            (c.branchCtrl.toQ, 0#1, 0#1, rs1, e₁.pc.extractLsb' 1 31,
             e₁.inst.extractLsb' 7 25, src, ()))
          c.memEn = 0#1 → br0.branchDo = 1#1 →
            (BitVec.cast (by decide : 31 + 1 = 32)
              (br0.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2 := by
        dsimp only; intro hM0 hB1
        have hEx := hNS₁.2.2.2.2.2; dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show ¬((Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn = 1#1) from by rw [hM0]; decide,
          ↓reduceIte] at hEx
        have hNpc := hEx.2.2.1; rw [hB1] at hNpc; simp only [↓reduceIte] at hNpc
        rw [← hNpc]; exact hNS₁.1
      have hTgtAl₂ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          let br0 := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
            (c.branchCtrl.toQ, 0#1, 0#1, rs1, e₁.pc.extractLsb' 1 31,
             e₁.inst.extractLsb' 7 25, src, ()))
          c.memEn = 0#1 → br0.branchDo = 1#1 →
            (BitVec.cast (by decide : 31 + 1 = 32)
              (br0.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2 := by
        dsimp only; intro hM0 hB1
        have hEx := hNS₂.2.2.2.2.2; rw [← hExPcEq, ← hExInstEq] at hEx
        dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show ¬((Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn = 1#1) from by rw [hM0]; decide,
          ↓reduceIte] at hEx
        have hNpc := hEx.2.2.1; rw [hB1] at hNpc; simp only [↓reduceIte] at hNpc
        rw [← hNpc]; exact hNS₂.1
      have hBridge := exLeak_of_byteStepDelta_eq hPipe₁.codeMemHasImg hM2 hEs₁.fetchedCode hE1Rng
        hEs₁.pcAligned hNS₁.2.2.2.2.1 hR2₁ hR2₂ hP2₁ (hExPcEq ▸ hP2₂) hKrStep₁ hΔEx
        hMis₁ hMis₂ hTgtAl₁ hTgtAl₂
      have hSm₁ := hEs₁.stageMatch; have hSm₂ := hEs₂.stageMatch
      rw [← hExPcEq, ← hExInstEq] at hSm₂
      have hRs1₁ : stg₁.ex.rs1 = g₁.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat,
          (e₁.inst.extractLsb' 15 5).isLt⟩ := hSm₁.2.2.2.2.1.trans hNS₁.2.1
      have hRs2₁ : stg₁.ex.rs2 = g₁.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat,
          (e₁.inst.extractLsb' 20 5).isLt⟩ := hSm₁.2.2.2.2.2.trans hNS₁.2.2.1
      have hRs1₂ : stg₂.ex.rs1 = g₂.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat,
          (e₁.inst.extractLsb' 15 5).isLt⟩ := by rw [hSm₂.2.2.2.2.1, hNS₂.2.1, ← hExInstEq]
      have hRs2₂ : stg₂.ex.rs2 = g₂.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat,
          (e₁.inst.extractLsb' 20 5).isLt⟩ := by rw [hSm₂.2.2.2.2.2, hNS₂.2.2.1, ← hExInstEq]
      have hCtrlF : ∀ d : Decode.Rv32Decoded.interp,
          let ec := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
            (fn := QType.interpFn) (.const d.2.2.2.1) (.const 0#1)).interp
          let c := (Decode.Rv32DecodedRec.ofQ d).ctrl
          ec.src1Ctrl = c.src1Ctrl.toQ ∧ ec.src2Ctrl = c.src2Ctrl.toQ ∧
          ec.src2ForceZero = c.src2ForceZero ∧ ec.srcLessUns = c.srcLessUns ∧
          ec.srcUseSubLess = c.srcUseSubLess ∧ ec.branchCtrl = c.branchCtrl.toQ ∧
          ec.predBranched = c.predBranched ∧ ec.mem.wb.memEn = c.memEn := by
        rintro ⟨_, _, _, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
          a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, ⟨⟩⟩, ⟨⟩⟩
        have h4 : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
        have h2 : ∀ x : BitVec 2, x = (Src1Ctrl.ofQ x).toQ := fun x => by
          rcases h4 x with rfl | rfl | rfl | rfl <;> rfl
        have h2' : ∀ x : BitVec 2, x = (Src2Ctrl.ofQ x).toQ := fun x => by
          rcases h4 x with rfl | rfl | rfl | rfl <;> rfl
        have h2b : ∀ x : BitVec 2, x = (BranchCtrl.ofQ x).toQ := fun x => by
          rcases h4 x with rfl | rfl | rfl | rfl <;> rfl
        dsimp only [StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
          Decode.Rv32DecodedRec.ofQ, Decode.DecodedCtrlRec.ofQ, Core.mkDecExCtrl,
          QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt,
          QType.structUpdAt, QType.default, QType.defaultStruct]
        exact ⟨h2 _, h2' _, rfl, rfl, rfl, h2b _, rfl, rfl⟩
      obtain ⟨hS1c, hS2c, hFz, hLu, hUs, hBrC, hPrB, hMeC⟩ :=
        hCtrlF (DecodeSpecs.rv32DecodeEval e₁.inst)
      dsimp only
      have hExC₁ := hSm₁.2.2.2.1; have hExC₂ := hSm₂.2.2.2.1
      dsimp only [stg₁, stg₂] at hRs1₁ hRs2₁ hRs1₂ hRs2₂ hExC₁ hExC₂
      rw [hSm₁.1, hSm₁.2.1, hSm₁.2.2.1, hExC₁, hRs1₁, hRs2₁,
          hSm₂.1, hSm₂.2.1, hSm₂.2.2.1, hExC₂, hRs1₂, hRs2₂,
          hS1c, hS2c, hFz, hLu, hUs, hBrC, hPrB, hMeC]
      exact hBridge
  exact ⟨fun hV hM => (hMain hV).1 hM, fun hV hB => (hMain hV).2 hB⟩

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

/-! ### 1B. Two-Horizon & `noEbOn` Whole-Chip 1-Cycle CT Lockstep -/

private theorem qVexRiscvCore_stepFn_nonCpu_projs_rk
    (cpuSt : Core.CpuAclkState.interp) (dbgSt : Debug.DebugAclkState.interp)
    (tpSt : Debug.JtagTckPosState.interp) (tnSt : Debug.JtagTckNegState.interp)
    (tkP tkN r dr : BitVec 1) (rv irq : BitVec 32)
    (jt : Debug.JtagDataPinsIn.interp) (ib : Core.IBusMemRspIn.interp)
    (db : Core.DBusAxiRspIn.interp) (sr : Core.CacheSramRdIn.interp) :
    let st : Core.VexCoreState.interp := (cpuSt, dbgSt, tpSt, tnSt, ())
    let inp : Core.VexCoreIn.interp :=
      ((tkP, tkN, 1#1, ()), r, dr, rv, irq, jt, ib, db, sr, ())
    let _st' := (Core.qVexRiscvCore.stepFn st inp).1
    let dbgM := Core.combEval Debug.debugAclkMooreOut dbgSt
    let cpuOut := Core.combEval Core.stepCpuAclk
      (cpuSt, (r, rv, irq, ib, db, sr, dbgM, tnSt.1, ()))
    qget(_st'.debugAclk) =
      (Core.combEval Debug.stepDebugAclk
        (dbgSt, (r, dr, tpSt.2.1, cpuOut.2.2.1, cpuOut.2.2.2.1, cpuOut.2.2.2.2.1, ()))).1 ∧
    qget(_st'.jtagTckPos) =
      (if (tkP != 0#1) = true then
         Core.combEval Debug.stepJtagTckPos (tpSt, (jt, dbgM.2.2.2.2.2.1, ()))
       else tpSt) ∧
    qget(_st'.jtagTckNeg) =
      (if (tkN != 0#1) = true then Core.combEval Debug.stepJtagTckNeg (tnSt, (tpSt.1, ()))
       else tnSt) := by
  dsimp only [QSeqModule.stepFn, Core.qVexRiscvCore, mkSeq, Core.combEval]
  repeat rw [FastWf.bindQFns_interp]
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbgM
  generalize (Core.stepCpuAclk.body QType.interp QType.interpFn).interp = fCpu
  generalize (Debug.stepDebugAclk.body QType.interp QType.interpFn).interp = fDbgA
  generalize (Debug.stepJtagTckPos.body QType.interp QType.interpFn).interp = fTckP
  generalize (Debug.stepJtagTckNeg.body QType.interp QType.interpFn).interp = fTckN
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
  exact ⟨rfl, rfl, rfl⟩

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
        0#1 := by
    intro hv2
    have hEq := congrArg StageRegs.ExCtrlRec.doEbreak hPub.corePub.stagesEq.1.2.2.2.2
    exact hEq.symm.trans (hDbgInv₁ (hPub.corePub.stagesEq.1.1.trans hv2))
  have hDec₁ := vexCoreBusStep_to_coreBusStep_noEbOn s₁ s₁' env₁ env₁' inp₁
    hIdle₁ hTick₁ hFcc₁ hDbgInv₁ hStep₁
  have hDec₂ := vexCoreBusStep_to_coreBusStep_noEbOn s₂ s₂' env₂ env₂' inp₂
    hIdle₂ hTick₂ hFcc₂ hDbgInv₂ hStep₂
  rcases inp₁ with ⟨⟨tkP1, tkN1, tkA1, ⟨⟩⟩, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ⟨⟩⟩
  rcases inp₂ with ⟨⟨tkP2, tkN2, tkA2, ⟨⟩⟩, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTicks hTick₁ hRst₁ hRst₂ hDbgRst hRv hIrq hJtag
  injection hTicks with hTkP hTicks; injection hTicks with hTkN hTicks; injection hTicks with hTkA _
  subst hTkP hTkN hTkA hTick₁ hRst₁ hRst₂ hDbgRst hJtag
  have hOutEq₁ :
      (Core.qVexRiscvCore.stepFn s₁.1 (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁
        ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())))).2 =
      (cpuAclkStepFn qget(s₁.1 .cpuAclk) (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁
        (0#1, rv1, irq1, ib1, db1, sr1, Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk),
         qget(s₁.1 .jtagTckNeg.tdoReg), ())))).2 := by
    rw [qVexRiscvCore_stepFn_eq]; rfl
  have hOutEq₂ :
      (Core.qVexRiscvCore.stepFn s₂.1 (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂
        ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv2, irq2, j1, ib2, db2, sr2, ())))).2 =
      (cpuAclkStepFn qget(s₂.1 .cpuAclk) (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂
        (0#1, rv2, irq2, ib2, db2, sr2, Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk),
         qget(s₂.1 .jtagTckNeg.tdoReg), ())))).2 := by
    rw [qVexRiscvCore_stepFn_eq]; rfl
  have hDbgEq : Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk) =
                Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk) :=
    hPub.debugAclkPub.moore_eq
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1.2.2.1 = 0#1 := by
    have hZ := hDec₁.2.1.1
    change (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1 =
      (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ; rw [hZ]
  have hCore := coreBusStep_pubStateEqNS_lockstep hPub.corePub hBare₁ hBare₂ hPtwRsp0
    rfl rfl hRv hIrq hDbgEq hGod0 (by rw [← hOutEq₁]; exact hRdw)
    hExBare hMemBare hExLeakNS hDec₁.2.2 hDec₂.2.2
  have hNonCpu :
      DebugAclkPubEq qget(s₁'.1 .debugAclk) qget(s₂'.1 .debugAclk) ∧
      qget(s₁'.1 .jtagTckPos) = qget(s₂'.1 .jtagTckPos) ∧
      qget(s₁'.1 .jtagTckNeg) = qget(s₂'.1 .jtagTckNeg) := by
    have hP : qget(s₁.1 .jtagTckPos) = qget(s₂.1 .jtagTckPos) := hPub.jtagTckPosEq
    have hN : qget(s₁.1 .jtagTckNeg) = qget(s₂.1 .jtagTckNeg) := hPub.jtagTckNegEq
    have hR : (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).2.2.2.2.2.1 =
              (Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk)).2.2.2.2.2.1 :=
      congrArg (fun m : Debug.DebugAclkMooreOut.interp => m.2.2.2.2.2.1) hDbgEq
    have hSt1 := hStep₁.1.1; have hSt2 := hStep₂.1.1
    rw [hSt1, hSt2]
    rcases s₁ with ⟨⟨cpu1, dbg1, tp1, tn1, ⟨⟩⟩, ram1⟩
    rcases s₂ with ⟨⟨cpu2, dbg2, tp2, tn2, ⟨⟩⟩, ram2⟩
    dsimp only [QPath.get, QType.structGetAt] at hIdle₁ hP hN hR hPub
    subst hP hN
    let sr1' := qget((feedRamsToVexCore ram1 (feedVexCoreBusEnv env₁
      ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv1, irq1, j1, ib1, db1, sr1, ()))) .sramRd)
    let sr2' := qget((feedRamsToVexCore ram2 (feedVexCoreBusEnv env₂
      ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv2, irq2, j1, ib2, db2, sr2, ()))) .sramRd)
    have hP1 := qVexRiscvCore_stepFn_nonCpu_projs_rk cpu1 dbg1 tp1 tn1 tkP1 tkN1 0#1 dr1 rv1 irq1
      j1 (env₁.ibusRsp) (env₁.dbusAxiRsp) sr1'
    have hP2 := qVexRiscvCore_stepFn_nonCpu_projs_rk cpu2 dbg2 tp1 tn1 tkP1 tkN1 0#1 dr1 rv2 irq2
      j1 (env₂.ibusRsp) (env₂.dbusAxiRsp) sr2'
    have hTap := stepCpuAclk_dbgTap_pub_eq hPub.corePub
      (0#1, rv1, irq1, env₁.ibusRsp, env₁.dbusAxiRsp, sr1',
        Core.combEval Debug.debugAclkMooreOut dbg1, tn1.1, ())
      (0#1, rv2, irq2, env₂.ibusRsp, env₂.dbusAxiRsp, sr2',
        Core.combEval Debug.debugAclkMooreOut dbg2, tn1.1, ())
    have hE1 : feedRamsToVexCore ram1 (feedVexCoreBusEnv env₁
        ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())) =
        ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv1, irq1, j1,
          env₁.ibusRsp, env₁.dbusAxiRsp, sr1', ()) := rfl
    have hE2 : feedRamsToVexCore ram2 (feedVexCoreBusEnv env₂
        ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv2, irq2, j1, ib2, db2, sr2, ())) =
        ((tkP1, tkN1, 1#1, ()), 0#1, dr1, rv2, irq2, j1,
          env₂.ibusRsp, env₂.dbusAxiRsp, sr2', ()) := rfl
    rw [hE1, hE2]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hP1.1; have h2 := hP2.1
      have hSub : ∀ (a b : Debug.DebugAclkState.interp)
          (o1 o2 : Core.CpuAclkStepOut.interp),
          a = (Core.combEval Debug.stepDebugAclk
            (dbg1, (0#1, dr1, tp1.2.1, o1.2.2.1, o1.2.2.2.1, o1.2.2.2.2.1, ()))).1 →
          b = (Core.combEval Debug.stepDebugAclk
            (dbg2, (0#1, dr1, tp1.2.1, o2.2.2.1, o2.2.2.2.1, o2.2.2.2.2.1, ()))).1 →
          o1.2.2.1.1 = o2.2.2.1.1 → o1.2.2.1.2.1 = o2.2.2.1.2.1 →
          DebugAclkPubEq a b := by
        intro a b o1 o2 ha hb hT1 hT2; subst ha hb
        rcases o1 with ⟨_, _, ⟨f1, p1, wb1, ⟨⟩⟩, ds1, df1, ⟨⟩⟩
        rcases o2 with ⟨_, _, ⟨f2, p2, wb2, ⟨⟩⟩, ds2, df2, ⟨⟩⟩
        dsimp only at hT1 hT2; subst hT1 hT2
        exact stepDebugAclk_pubEq hPub.debugAclkPub hIdle₁ 0#1 dr1 _ f1 p1 wb1 wb2 ds1 ds2 df1 df2
      exact hSub _ _ _ _ h1 h2 hTap.1 hTap.2
    · exact hP1.2.1.trans (by rw [hR]; exact hP2.2.1.symm)
    · exact hP1.2.2.trans hP2.2.2.symm
  refine ⟨⟨hCore.1, hNonCpu.1, hNonCpu.2.1, hNonCpu.2.2⟩, hDec₁.1, hDec₂.1, hCore.2.1, ?_⟩
  rw [hOutEq₁, hOutEq₂]; exact hCore.2.2

private theorem baochip1x_step_full_decomp_rk
    (s : Baochip1xState.interp) (e : Baochip1xSiliconWrapIn.interp)
    (hTk : qget(e.ticks) = ClockTicks5.allActive) (hS : qget(e.testSe) = 0#1)
    (hCa : qget(e.func.cacheSramExt.cmAtpg) = 0#1) :
    let res := qBaochip1xSiliconWrap.stepFn s e
    let socRes := qCramAxiSoc.stepFn qget(s.soc)
      (socInOfBaochip1x s ClockTicks5.allActive qget(e.func))
    let vexRes := Core.qVexRiscvCore.stepFn qget(s.vexCore) (vexInOfBaochip1x s e)
    qget(res.1 .soc) = socRes.1 ∧
    qget(res.2 .ibusCmd) = qget(vexRes.2 .ibusCmd) ∧
    qget(res.2 .m2Aw) = qget(socRes.2 .m2Aw) ∧
    qget(res.2 .m2W) = qget(socRes.2 .m2W) ∧
    qget(res.2 .m2Bready) = qget(socRes.2 .m2Bready) ∧
    qget(res.2 .m2Ar) = qget(socRes.2 .m2Ar) ∧
    qget(res.2 .m2Rready) = qget(socRes.2 .m2Rready) ∧
    qget(res.2 .mboxRam0) = qget(socRes.2 .mboxRam0) ∧
    qget(res.2 .mboxRam1) = qget(socRes.2 .mboxRam1) := by
  rcases s with ⟨vexSt, sramSt, socSt, ⟨⟩⟩
  rcases e with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
    ⟨aclk, trm, cB, cA, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩, mExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTk hS hCa; subst hTk hS hCa
  match qB, qIT, qDT, qDD with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))),
    .cons i0 (.cons i1 (.cons i2 (.cons i3 .nil))),
    .cons t0 (.cons t1 (.cons t2 (.cons t3 .nil))),
    .cons d0 (.cons d1 (.cons d2 (.cons d3 .nil))) =>
  let st0 : Baochip1xState.interp := (vexSt, sramSt, socSt, ())
  let inp0 : Baochip1xIn.interp :=
    (rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
      (aclk, trm, cB, 0#1, rB, rIT, rDT, rDD,
        .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))),
        .cons i0 (.cons i1 (.cons i2 (.cons i3 .nil))),
        .cons t0 (.cons t1 (.cons t2 (.cons t3 .nil))),
        .cons d0 (.cons d1 (.cons d2 (.cons d3 .nil))), ()), mExt, ())
  change
    let res := qBaochip1xSiliconWrap.stepFn st0 (ClockTicks5.allActive, 0#1, inp0, ())
    let socRes := qCramAxiSoc.stepFn qget(st0.soc)
      (socInOfBaochip1x st0 ClockTicks5.allActive inp0)
    let vexRes := Core.qVexRiscvCore.stepFn qget(st0.vexCore)
      (vexInOfBaochip1x st0 (ClockTicks5.allActive, 0#1, inp0, ()))
    qget(res.1 .soc) = socRes.1 ∧ qget(res.2 .ibusCmd) = qget(vexRes.2 .ibusCmd) ∧
    qget(res.2 .m2Aw) = qget(socRes.2 .m2Aw) ∧ qget(res.2 .m2W) = qget(socRes.2 .m2W) ∧
    qget(res.2 .m2Bready) = qget(socRes.2 .m2Bready) ∧ qget(res.2 .m2Ar) = qget(socRes.2 .m2Ar) ∧
    qget(res.2 .m2Rready) = qget(socRes.2 .m2Rready) ∧
    qget(res.2 .mboxRam0) = qget(socRes.2 .mboxRam0) ∧
    qget(res.2 .mboxRam1) = qget(socRes.2 .mboxRam1)
  rw [qBaochip1xSiliconWrap_functional_transparent, qBaochip1x_stepFn_eq]
  dsimp only [baochip1xCoreStepFn]
  erw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
       FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [socInOfBaochip1x, vexInOfBaochip1x, st0, inp0, QSeqModule.stepFn, combEval]
  generalize (DbusAxi.dbusAxiFullOut.body QType.interp QType.interpFn).interp = fAxi
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbg
  generalize (qCramAxiSoc.step QType.interp QType.interpFn).interp = fSoc
  generalize (Core.qVexRiscvCore.step QType.interp QType.interpFn).interp = fVex
  generalize (stepVexCacheSramsFn QType.interp QType.interpFn).interp = fSram
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, mkSocInFromMoore, mkVexInFromSocOut, ClockTicks5.allActive,
    QVec.getD, QVec.replicate, QVec.modify]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vexCoreMooreOut_pub_eq_rk
    {c₁ c₂ : CpuAclkState.interp} {r₁ r₂ : CacheRams16} {e₁ e₂ : Bao1xBusEnvState}
    (hPub : CorePubStateEqNS (c₁, r₁) e₁ (c₂, r₂) e₂) {g₁ g₂ : BitVec 1} (hG : g₁ = g₂) :
    (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn) (.var c₁) (.var g₁)).interp =
    (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn)
      (.var c₂) (.var g₂)).interp := by
  subst hG
  have hCsr := hPub.csrTrapEq; have hIc := hPub.icacheEq; have hExV := hPub.stagesEq.1.1
  have hEnvCtrl := congrArg (fun c : StageRegs.ExCtrlRec => c.mem.wb.envCtrl)
    hPub.stagesEq.1.2.2.2.2
  rcases c₁ with ⟨f1, d1, ⟨⟨ev1, ep1, ei1, er1, ⟨⟨⟨env1, _⟩, _⟩, _⟩, _, _, ⟨⟩⟩, m1, w1, p1, ⟨⟩⟩,
    rf1, md1, ae1, cs1, mm1, ic1, dc1, ax1, ⟨⟩⟩
  rcases c₂ with ⟨f2, d2, ⟨⟨ev2, ep2, ei2, er2, ⟨⟨⟨env2, _⟩, _⟩, _⟩, _, _, ⟨⟩⟩, m2, w2, p2, ⟨⟩⟩,
    rf2, md2, ae2, cs2, mm2, ic2, dc2, ax2, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hCsr hIc hExV hEnvCtrl
  subst hCsr hIc hExV hEnvCtrl; rfl

private theorem qVexRiscvCore_stepFn_dbusAxi_holds_s2m_rk
    (st : Core.VexCoreState.interp) (inp : Core.VexCoreIn.interp)
    (hTick : qget(inp.ticks.tickAclkPos) = 1#1) (hRst : qget(inp.rst) = 0#1)
    (hS2mV : qget(st.cpuAclk.dbusAxi.s2m.valid) = 1#1)
    (hForkA : qget(st.cpuAclk.dbusAxi.forkAddrEn) = 1#1)
    (hInB : qget(st.cpuAclk.dbusAxi.inBurst) = 0#1)
    (hNotRdy :
      (qget(st.cpuAclk.dbusAxi.s2m.payload.wr) = 0#1 ∧ qget(inp.dbusAxi.arReady) = 0#1) ∨
      (qget(st.cpuAclk.dbusAxi.s2m.payload.wr) = 1#1 ∧ qget(inp.dbusAxi.awReady) = 0#1)) :
    let _a' := qget((Core.qVexRiscvCore.stepFn st inp).1 .cpuAclk.dbusAxi)
    qget(_a'.s2m.valid) = 1#1 ∧
    qget(_a'.s2m.payload.wr) = qget(st.cpuAclk.dbusAxi.s2m.payload.wr) ∧
    qget(_a'.forkAddrEn) = 1#1 ∧ qget(_a'.inBurst) = 0#1 := by
  have hStepV := qVexRiscvCore_stepFn_eq st inp
  let dbgM := Core.combEval Debug.debugAclkMooreOut qget(st.debugAclk)
  let cpuIn : Core.CpuAclkIn.interp :=
    (qget(inp.rst), qget(inp.externalResetVector), qget(inp.extIrq), qget(inp.ibusRsp),
     qget(inp.dbusAxi), qget(inp.sramRd), dbgM, qget(st.jtagTckNeg.tdoReg), ())
  have hCpuEq : qget((Core.qVexRiscvCore.stepFn st inp).1 .cpuAclk) =
      (cpuAclkStepFn qget(st.cpuAclk) cpuIn).1 := by
    rw [hStepV]; dsimp only [QPath.get, QType.structGetAt]
    rcases inp with ⟨⟨_, _, tkA, ⟨⟩⟩, _, _, _, _, _, _, _, _, ⟨⟩⟩
    dsimp only [QPath.get, QType.structGetAt] at hTick; subst hTick; rfl
  obtain ⟨v⟩ := stepCpuAclk_ctView qget(st.cpuAclk) cpuIn
  rcases v.hW4PrivMem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hDbusN, hAxiInEq⟩
  have hDbus := dbusAxiNext_holds_s2m_of_not_ready qget(st.cpuAclk.dbusAxi) v.axiNextIn
    hS2mV hForkA hInB (by
      rw [hAxiInEq]
      exact hNotRdy)
  have hAxiEq : qget((Core.qVexRiscvCore.stepFn st inp).1 .cpuAclk.dbusAxi) =
      DbusAxi.dbusAxiNext.eval (0#1, (qget(st.cpuAclk.dbusAxi), v.axiNextIn)) := by
    have h1 : qget((Core.qVexRiscvCore.stepFn st inp).1 .cpuAclk.dbusAxi) =
        cpuDbusAxi (cpuAclkStepFn qget(st.cpuAclk) cpuIn).1 :=
      congrArg (fun c : CpuAclkState.interp => cpuDbusAxi c) hCpuEq
    rw [h1, hDbusN]
    change DbusAxi.dbusAxiNext.eval (qget(inp.rst), _) = _; rw [hRst]; rfl
  rw [hAxiEq]; exact hDbus

private theorem chipTimingObsOfChipOut_congr_rk
    {o₁ o₂ : Baochip1xOut.interp}
    (hIv : qget(o₁.ibusCmd.cmdValid) = qget(o₂.ibusCmd.cmdValid))
    (hIa : qget(o₁.ibusCmd.cmdAddr) = qget(o₂.ibusCmd.cmdAddr))
    (hAwV : qget(o₁.m2Aw.valid) = qget(o₂.m2Aw.valid))
    (hAwP : qget(o₁.m2Aw.valid) = 1#1 → qget(o₁.m2Aw) = qget(o₂.m2Aw))
    (hWV : qget(o₁.m2W.valid) = qget(o₂.m2W.valid))
    (hWP : qget(o₁.m2W.valid) = 1#1 → AxiWPayPubEq qget(o₁.m2W.payload) qget(o₂.m2W.payload))
    (hArV : qget(o₁.m2Ar.valid) = qget(o₂.m2Ar.valid))
    (hArP : qget(o₁.m2Ar.valid) = 1#1 → qget(o₁.m2Ar) = qget(o₂.m2Ar))
    (hRr : qget(o₁.m2Rready) = qget(o₂.m2Rready))
    (hBr : qget(o₁.m2Bready) = qget(o₂.m2Bready)) :
    chipTimingObsOfChipOut o₁ = chipTimingObsOfChipOut o₂ := by
  unfold chipTimingObsOfChipOut; dsimp only
  rw [hIv, hIa, hAwV, hWV, hArV, hRr, hBr]
  have hAwA : (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₁.m2Aw.payload.addr) else 0#32) =
      (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₂.m2Aw.payload.addr) else 0#32) := by
    by_cases h : (qget(o₂.m2Aw.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.addr))
        (hAwP (hAwV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hAwL : (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₁.m2Aw.payload.len) else 0#8) =
      (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₂.m2Aw.payload.len) else 0#8) := by
    by_cases h : (qget(o₂.m2Aw.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.len))
        (hAwP (hAwV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hAwS : (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₁.m2Aw.payload.size) else 0#3) =
      (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₂.m2Aw.payload.size) else 0#3) := by
    by_cases h : (qget(o₂.m2Aw.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.size))
        (hAwP (hAwV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hWS : (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₁.m2W.payload.strb) else 0#4) =
      (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₂.m2W.payload.strb) else 0#4) := by
    by_cases h : (qget(o₂.m2W.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]; exact (hWP (hWV.trans (beq_iff_eq.mp h))).1
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hWL : (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₁.m2W.payload.last) else 0#1) =
      (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₂.m2W.payload.last) else 0#1) := by
    by_cases h : (qget(o₂.m2W.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]; exact (hWP (hWV.trans (beq_iff_eq.mp h))).2
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hArA : (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₁.m2Ar.payload.addr) else 0#32) =
      (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₂.m2Ar.payload.addr) else 0#32) := by
    by_cases h : (qget(o₂.m2Ar.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.addr))
        (hArP (hArV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hArL : (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₁.m2Ar.payload.len) else 0#8) =
      (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₂.m2Ar.payload.len) else 0#8) := by
    by_cases h : (qget(o₂.m2Ar.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.len))
        (hArP (hArV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hArS : (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₁.m2Ar.payload.size) else 0#3) =
      (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₂.m2Ar.payload.size) else 0#3) := by
    by_cases h : (qget(o₂.m2Ar.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.size))
        (hArP (hArV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  rw [hAwA, hAwL, hAwS, hWS, hWL, hArA, hArL, hArS]

private theorem baochip1x_soc_pubEq_step_rk
    {st₁ st₂ : Baochip1xState.interp} {rams₁ rams₂ : ChipRams18}
    {env₁ coreEnv₁ env₂ coreEnv₂ : Bao1xBusEnvState}
    {w₁ w₂ : Baochip1xSiliconWrapIn.interp}
    (hPub : ChipPubStateEqNS (st₁, rams₁) env₁ coreEnv₁ (st₂, rams₂) env₂ coreEnv₂)
    (hCbInv₁ : CrossbarChipInv qget(st₁.vexCore.cpuAclk.dbusAxi) qget(st₁.soc.crossbar))
    (hClean₁ : Bao1xCleanPins w₁) (hClean₂ : Bao1xCleanPins w₂)
    (hPinsEq : ChipPubPinsEq w₁ w₂)
    (hAwM2₁ :
      let _ao := combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)
      qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr)) :
    let _eff₁ := feedChipRams18 rams₁ (feedChipBusEnv env₁ w₁)
    let _eff₂ := feedChipRams18 rams₂ (feedChipBusEnv env₂ w₂)
    let socIn₁ := socInOfBaochip1x st₁ ClockTicks5.allActive qget(_eff₁.func)
    let socIn₂ := socInOfBaochip1x st₂ ClockTicks5.allActive qget(_eff₂.func)
    let r₁ := qCramAxiSoc.stepFn qget(st₁.soc) socIn₁
    let r₂ := qCramAxiSoc.stepFn qget(st₂.soc) socIn₂
    SocPubEq r₁.1 r₂.1 ∧
    qget(r₁.2 .vexReset) = qget(r₂.2 .vexReset) ∧
    qget(r₁.2 .vexDebugReset) = qget(r₂.2 .vexDebugReset) ∧
    qget(r₁.2 .externalResetVector) = qget(r₂.2 .externalResetVector) ∧
    qget(r₁.2 .cpuIrq) = qget(r₂.2 .cpuIrq) ∧
    qget(r₁.2 .mboxRam0) = qget(r₂.2 .mboxRam0) ∧
    qget(r₁.2 .mboxRam1) = qget(r₂.2 .mboxRam1) ∧
    qget(r₁.2 .m2Bready) = qget(r₂.2 .m2Bready) ∧
    qget(r₁.2 .m2Rready) = qget(r₂.2 .m2Rready) ∧
    qget(r₁.2 .m2Aw.valid) = qget(r₂.2 .m2Aw.valid) ∧
    (qget(r₁.2 .m2Aw.valid) = 1#1 → qget(r₁.2 .m2Aw) = qget(r₂.2 .m2Aw)) ∧
    qget(r₁.2 .m2W.valid) = qget(r₂.2 .m2W.valid) ∧
    (qget(r₁.2 .m2W.valid) = 1#1 → AxiWPayPubEq qget(r₁.2 .m2W.payload) qget(r₂.2 .m2W.payload)) ∧
    qget(r₁.2 .m2Ar.valid) = qget(r₂.2 .m2Ar.valid) ∧
    (qget(r₁.2 .m2Ar.valid) = 1#1 → qget(r₁.2 .m2Ar) = qget(r₂.2 .m2Ar)) ∧
    ((qget(r₁.1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 →
        qget(r₁.1 .crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
     (qget(r₁.1 .crossbar.wr.mWcValid) = 1#1 →
        qget(r₁.1 .crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
        qget(r₁.1 .crossbar.wr.addr.ctrl.mDecerr) = 0#1) ∧
     (qget(r₁.1 .crossbar.wr.s0.wSelectValid) = 1#1 →
        qget(r₁.1 .crossbar.wr.s0.wSelect) = AxiAperture.m2.toQ) ∧
     (∀ i : Fin 3, i.val < 2 →
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .aw.mValid) = 0#1 ∧
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .w.main.valid) = 0#1 ∧
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .w.temp.valid) = 0#1)) ∧
    (∀ P : Prop,
      ((qget(st₁.soc.crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
        qget(st₁.soc.crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
          qget(st₁.soc.crossbar.rd.addr.ctrl.state) = 1#1 ∧
          qget(st₁.soc.crossbar.rd.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(socIn₁.dbusAr.valid) = 1#1 → P) →
      (qget(r₁.1 .crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
       qget(r₁.1 .crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .crossbar.rd.addr.ctrl.state) = 1#1 ∧
        qget(r₁.1 .crossbar.rd.addr.ctrl.sAready) = 0#1 ∧
        qget(r₁.2 .dbusArready) = 0#1 ∧ P) ∧
    (∀ P : Prop,
      ((qget(st₁.soc.crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
        qget(st₁.soc.crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
          qget(st₁.soc.crossbar.wr.addr.ctrl.state) = 1#1 ∧
          qget(st₁.soc.crossbar.wr.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(socIn₁.dbusAw.valid) = 1#1 → P) →
      (qget(r₁.1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
       qget(r₁.1 .crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .crossbar.wr.addr.ctrl.state) = 1#1 ∧
        qget(r₁.1 .crossbar.wr.addr.ctrl.sAready) = 0#1 ∧
        qget(r₁.2 .dbusAwready) = 0#1 ∧ P) := by
  extract_lets _eff₁ _eff₂ socIn₁ socIn₂ r₁ r₂
  have hDbgM : combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk) =
               combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk) :=
    hPub.vexPub.debugAclkPub.moore_eq
  have hCpuM := vexCoreMooreOut_pub_eq_rk hPub.vexPub.corePub
    (congrArg (fun d : Debug.DebugAclkMooreOutRec.qtype.interp => qget(d.cpuCtrl.godmode)) hDbgM)
  have hAxiP := dbusAxiFullOut_pubEq hPub.vexPub.corePub.dbusAxiEq
  have hAxiC := dbusAxiFullOut_chan_props hPub.vexPub.corePub.dbusAxiEq
  have hEnvChip := hPub.chipEnvPub
  rcases hEnvChip with ⟨⟨_, hBa, hBaP, _, _, hRvE, _, hBvE, _⟩, hRRem, hRId, hBId⟩
  have hM2WrEq : env₁.m2WrIn = env₂.m2WrIn := by
    unfold Bao1xBusEnvState.m2WrIn; rw [hBId, hBvE]
  have hIbMonEq : env₁.ibusMon = env₂.ibusMon := by
    unfold Bao1xBusEnvState.ibusMon
    cases hB1 : env₁.burstActive
    · simp [hBa.symm.trans hB1]
    · simp [hBa.symm.trans hB1, (hBaP hB1).2]
  have hEffProjs :
      qget(_eff₁ .func.rst) = 0#1 ∧ qget(_eff₂ .func.rst) = 0#1 ∧
      qget(_eff₁ .func.jtagTrstN) = qget(_eff₂ .func.jtagTrstN) ∧
      qget(_eff₁ .func.pAxiRsp) = qget(_eff₂ .func.pAxiRsp) ∧
      qget(_eff₁ .func.m2WrIn) = env₁.m2WrIn ∧
      qget(_eff₂ .func.m2WrIn) = env₂.m2WrIn ∧
      qget(_eff₁ .func.m2RdIn) = env₁.m2RdIn ∧
      qget(_eff₂ .func.m2RdIn) = env₂.m2RdIn ∧
      qget(_eff₁ .func.irqBanks) = qget(_eff₂ .func.irqBanks) ∧
      qget(_eff₁ .func.extMbox) = qget(_eff₂ .func.extMbox) ∧
      qget(_eff₁ .func.defaultUser) = qget(_eff₂ .func.defaultUser) ∧
      qget(_eff₁ .func.defaultMm) = qget(_eff₂ .func.defaultMm) ∧
      qget(_eff₁ .func.trimmingReset) = qget(_eff₂ .func.trimmingReset) ∧
      qget(_eff₁ .func.ibusRsp) = env₁.ibusRsp ∧
      qget(_eff₂ .func.ibusRsp) = env₂.ibusRsp ∧
      qget(_eff₁ .func.ibusMon) = env₁.ibusMon ∧
      qget(_eff₂ .func.ibusMon) = env₂.ibusMon ∧
      qget(_eff₁ .func.mboxSramExt) = qget(_eff₂ .func.mboxSramExt) := by
    have hAux : ∀ (w₁ w₂ : Baochip1xSiliconWrapIn.interp),
        Bao1xCleanPins w₁ → Bao1xCleanPins w₂ → ChipPubPinsEq w₁ w₂ →
        let _e₁ := feedChipRams18 rams₁ (feedChipBusEnv env₁ w₁)
        let _e₂ := feedChipRams18 rams₂ (feedChipBusEnv env₂ w₂)
        qget(_e₁.func.rst) = 0#1 ∧ qget(_e₂.func.rst) = 0#1 ∧
        qget(_e₁.func.jtagTrstN) = qget(_e₂.func.jtagTrstN) ∧
        qget(_e₁.func.pAxiRsp) = qget(_e₂.func.pAxiRsp) ∧
        qget(_e₁.func.m2WrIn) = env₁.m2WrIn ∧
        qget(_e₂.func.m2WrIn) = env₂.m2WrIn ∧
        qget(_e₁.func.m2RdIn) = env₁.m2RdIn ∧
        qget(_e₂.func.m2RdIn) = env₂.m2RdIn ∧
        qget(_e₁.func.irqBanks) = qget(_e₂.func.irqBanks) ∧
        qget(_e₁.func.extMbox) = qget(_e₂.func.extMbox) ∧
        qget(_e₁.func.defaultUser) = qget(_e₂.func.defaultUser) ∧
        qget(_e₁.func.defaultMm) = qget(_e₂.func.defaultMm) ∧
        qget(_e₁.func.trimmingReset) = qget(_e₂.func.trimmingReset) ∧
        qget(_e₁.func.ibusRsp) = env₁.ibusRsp ∧
        qget(_e₂.func.ibusRsp) = env₂.ibusRsp ∧
        qget(_e₁.func.ibusMon) = env₁.ibusMon ∧
        qget(_e₂.func.ibusMon) = env₂.ibusMon ∧
        qget(_e₁.func.mboxSramExt) = qget(_e₂.func.mboxSramExt) := by
      intro w₁ w₂ hC1 hC2 hP
      rcases hC1 with ⟨_, _, hRst₁P, hTrst₁P, _, _, _⟩
      rcases hC2 with ⟨_, _, hRst₂P, hTrst₂P, _, _, _⟩
      rcases hP with ⟨_, hPRsp, hIrq, hEMb, hDU, hDMm, hTrim, hMAc, hMTrm, hMBist, hMAtpg,
        hMRc, hMRcb, hMR0, hMR1⟩
      rcases w₁ with ⟨_, _, ⟨r1, jt1, j1, ib1, im1, p1, mw1, mr1, iq1, em1, du1, dm1, tr1,
        cs1, ⟨ma1, mt1, mb1, mp1, mc1, mcb1, rb0_1, rb1_1, qa0_1, qa1_1, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
      rcases w₂ with ⟨_, _, ⟨r2, jt2, j2, ib2, im2, p2, mw2, mr2, iq2, em2, du2, dm2, tr2,
        cs2, ⟨ma2, mt2, mb2, mp2, mc2, mcb2, rb0_2, rb1_2, qa0_2, qa1_2, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
      dsimp only [QPath.get, QType.structGetAt] at hRst₁P hTrst₁P hRst₂P hTrst₂P hPRsp hIrq hEMb hDU
      dsimp only [QPath.get, QType.structGetAt] at hDMm hTrim hMAc hMTrm hMBist hMAtpg hMRc
      dsimp only [QPath.get, QType.structGetAt] at hMRcb hMR0 hMR1
      subst hRst₁P hTrst₁P hRst₂P hTrst₂P hPRsp hIrq hEMb hDU hDMm hTrim hMAc hMTrm hMBist hMAtpg
        hMRc hMRcb hMR0 hMR1
      have hM0 : ((rams₁.mbox 0).rdReg) = ((rams₂.mbox 0).rdReg) := by rw [hPub.mboxRamsEq]
      have hM1 : ((rams₁.mbox 1).rdReg) = ((rams₂.mbox 1).rdReg) := by rw [hPub.mboxRamsEq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, ?_⟩
      dsimp only [feedChipRams18, feedChipRams18In, feedMboxRamsToExt, feedChipBusEnv,
        feedChipBusEnvIn, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
      rw [hM0, hM1]
    exact hAux w₁ w₂ hClean₁ hClean₂ hPinsEq
  obtain ⟨hER1, hER2, hEJ, hEP, hEMw1, hEMw2, hEMr1, hEMr2, hEIq, hEMb', hEDU, hEDM, hETr,
    hEIb1, hEIb2, hEIm1, hEIm2, hEMs⟩ := hEffProjs
  have hMkSoc : ∀ (c : CpuAclkState.interp) (ao : DbusAxi.DbusAxiOut.interp)
      (dm : Debug.DebugAclkMooreOut.interp) (f : Baochip1xIn.interp),
      let _si := mkSocInFromMoore c ao dm ClockTicks5.allActive f
      let _cm := (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn)
        (.var c) (.var qget(dm.cpuCtrl.godmode))).interp
      qget(_si.ticks) = (1#1, 1#1, 1#1, ()) ∧ qget(_si.ticks.tickAclkPos) = 1#1 ∧
      qget(_si.rst) = qget(f.rst) ∧ qget(_si.jtagTrstN) = qget(f.jtagTrstN) ∧
      qget(_si.dbusAw) = qget(ao.axiAw) ∧ qget(_si.dbusW) = qget(ao.axiW) ∧
      qget(_si.dbusBready) = qget(ao.axiBReady) ∧ qget(_si.dbusAr) = qget(ao.axiAr) ∧
      qget(_si.dbusRready) = qget(ao.axiRReady) ∧ qget(_si.pAxiRsp) = qget(f.pAxiRsp) ∧
      qget(_si.m2WrIn) = qget(f.m2WrIn) ∧ qget(_si.m2RdIn) = qget(f.m2RdIn) ∧
      qget(_si.irqBanks) = qget(f.irqBanks) ∧ qget(_si.extMbox) = qget(f.extMbox) ∧
      qget(_si.coreUserExt) =
        (qget(_cm.satpAsid), qget(_cm.effPriv), qget(f.defaultUser), qget(f.defaultMm), ()) ∧
      qget(_si.trimmingReset) = qget(f.trimmingReset) ∧
      qget(_si.debugResetOut) = qget(dm.debugResetOut) ∧
      qget(_si.idleExt) =
        (qget(_cm.inWfi), qget(_cm.ibusArValid), qget(f.ibusRsp.rspValid), 1#1,
         qget(f.ibusMon.rlast), ()) ∧
      qget(_si.mboxSram) = qget(f.mboxSramExt) := fun _ _ _ _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hS1 := hMkSoc qget(st₁.vexCore.cpuAclk)
    (combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi))
    (combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk)) qget(_eff₁ .func)
  have hS2 := hMkSoc qget(st₂.vexCore.cpuAclk)
    (combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi))
    (combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk)) qget(_eff₂ .func)
  exact qCramAxiSoc_pubEq_step (inp₁ := socIn₁) (inp₂ := socIn₂) hPub.socPub
    hS1.2.1 (hS1.2.2.1.trans hER1) (hS1.1.trans hS2.1.symm) (hS2.2.2.1.trans hER2)
    (hS1.2.2.2.1.trans (hEJ.trans hS2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.1.trans (hAxiP.2.2.2.2.2.2.2.1.trans hS2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.1.trans (hAxiP.2.2.2.2.2.2.2.2.2.2.trans hS2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.1.trans (hEP.trans hS2.2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.2.1.trans
      (hEMw1.trans (hM2WrEq.trans (hEMw2.symm.trans hS2.2.2.2.2.2.2.2.2.2.2.1.symm))))
    (by
      have hRd : ∀ (a b : AxiMasterRdIn.qtype.interp),
          a = env₁.m2RdIn → b = env₂.m2RdIn →
          qget(a.arready) = qget(b.arready) ∧ qget(a.rid) = qget(b.rid) ∧
          qget(a.rresp) = qget(b.rresp) ∧ qget(a.rlast) = qget(b.rlast) ∧
          qget(a.ruser) = qget(b.ruser) ∧ qget(a.rvalid) = qget(b.rvalid) := by
        intro a b ha hb; subst ha hb
        refine ⟨rfl, hRId, rfl, ?_, rfl, hRvE⟩
        change (if env₁.rRem == 0#8 then 1#1 else 0#1) =
               (if env₂.rRem == 0#8 then 1#1 else 0#1)
        rw [hRRem]
      exact hRd _ _ (hS1.2.2.2.2.2.2.2.2.2.2.2.1.trans hEMr1)
        (hS2.2.2.2.2.2.2.2.2.2.2.2.1.trans hEMr2))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hEIq.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hEMb'.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (by
      refine hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (Eq.trans ?_ hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
      exact congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.satpAsid)) hCpuM))
        (congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.effPriv)) hCpuM))
          (congr (congrArg Prod.mk hEDU) (congr (congrArg Prod.mk hEDM) rfl))))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (hETr.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      ((congrArg (fun d : Debug.DebugAclkMooreOutRec.qtype.interp =>
          qget(d.debugResetOut)) hDbgM).trans
        hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (by
      have hRvEq : qget(_eff₁ .func.ibusRsp.rspValid) = qget(_eff₂ .func.ibusRsp.rspValid) := by
        have h1 : qget(_eff₁ .func.ibusRsp.rspValid) = qget((env₁.ibusRsp) .rspValid) :=
          congrArg (fun x : IBusMemRspIn.interp => qget(x.rspValid)) hEIb1
        have h2 : qget(_eff₂ .func.ibusRsp.rspValid) = qget((env₂.ibusRsp) .rspValid) :=
          congrArg (fun x : IBusMemRspIn.interp => qget(x.rspValid)) hEIb2
        rw [h1, h2]
        change (if env₁.burstActive then 1#1 else 0#1) =
               (if env₂.burstActive then 1#1 else 0#1)
        rw [hBa]
      have hRlEq : qget(_eff₁ .func.ibusMon.rlast) = qget(_eff₂ .func.ibusMon.rlast) := by
        have h1 : qget(_eff₁ .func.ibusMon.rlast) = qget((env₁.ibusMon) .rlast) :=
          congrArg (fun x : IBusExtMonIn.qtype.interp => qget(x.rlast)) hEIm1
        have h2 : qget(_eff₂ .func.ibusMon.rlast) = qget((env₂.ibusMon) .rlast) :=
          congrArg (fun x : IBusExtMonIn.qtype.interp => qget(x.rlast)) hEIm2
        rw [h1, h2, hIbMonEq]
      refine hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (Eq.trans ?_ hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
      exact congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.inWfi)) hCpuM))
        (congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.ibusArValid)) hCpuM))
          (congr (congrArg Prod.mk hRvEq) (congr (congrArg Prod.mk rfl)
            (congr (congrArg Prod.mk hRlEq) rfl)))))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
      (hEMs.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm))
    (by
      have h1 : qget(socIn₁.dbusAw.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiAw.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS1.2.2.2.2.1
      have h2 : qget(socIn₂.dbusAw.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiAw.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS2.2.2.2.2.1
      rw [h1, h2]; exact hAxiP.2.2.2.1)
    (fun hOr =>
      hS1.2.2.2.2.1.trans ((hAxiC.2.2 (hOr.elim
        (fun hAw => (hAxiC.2.1 ((congrArg (fun x : AxiSlaveAddrChan.qtype.interp =>
          qget(x.valid)) hS1.2.2.2.2.1).symm.trans hAw)).1)
        (fun hCtrl => (hCbInv₁.wrCtrlInv hCtrl).2.2.1))).2.trans hS2.2.2.2.2.1.symm))
    (fun hAw => by
      have hAddr : qget(socIn₁.dbusAw.addr) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiAw.addr) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.addr)) hS1.2.2.2.2.1
      rw [hAddr]
      exact hAwM2₁ ((congrArg (fun x : AxiSlaveAddrChan.qtype.interp =>
        qget(x.valid)) hS1.2.2.2.2.1).symm.trans hAw))
    (by
      have h1 : qget(socIn₁.dbusW.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiW.valid) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hS1.2.2.2.2.2.1
      have h2 : qget(socIn₂.dbusW.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiW.valid) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hS2.2.2.2.2.2.1
      rw [h1, h2]; exact hAxiP.2.2.2.2.2.1)
    (fun hW => by
      have hp1 : qget(socIn₁.dbusW.payload) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiW.payload) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) hS1.2.2.2.2.2.1
      have hp2 : qget(socIn₂.dbusW.payload) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiW.payload) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) hS2.2.2.2.2.2.1
      rw [hp1, hp2]
      exact hAxiP.2.2.2.2.2.2.1 ((congrArg (fun x : AxiWChan.qtype.interp =>
        qget(x.valid)) hS1.2.2.2.2.2.1).symm.trans hW))
    (by
      have h1 : qget(socIn₁.dbusAr.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiAr.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS1.2.2.2.2.2.2.2.1
      have h2 : qget(socIn₂.dbusAr.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiAr.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS2.2.2.2.2.2.2.2.1
      rw [h1, h2]; exact hAxiP.2.2.2.2.2.2.2.2.1)
    (fun hOr =>
      hS1.2.2.2.2.2.2.2.1.trans ((hAxiC.2.2 (hOr.elim
        (fun hAr => (hAxiC.1 ((congrArg (fun x : AxiSlaveAddrChan.qtype.interp =>
          qget(x.valid)) hS1.2.2.2.2.2.2.2.1).symm.trans hAr)).1)
        (fun hCtrl => (hCbInv₁.rdCtrlInv hCtrl).2.2.1))).1.trans hS2.2.2.2.2.2.2.2.1.symm))
    hCbInv₁.wrM01Unused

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
        .fire) := by
  extract_lets eff₁ eff₂ st₁' st₂' out₁ out₂
  let st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
  let st₂ := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t
  let vexIn₁ := vexInOfBaochip1x st₁ (eff₁ t)
  let vexIn₂ := vexInOfBaochip1x st₂ (eff₂ t)
  let socIn₁ := socInOfBaochip1x st₁ ClockTicks5.allActive qget((eff₁ t) .func)
  let socIn₂ := socInOfBaochip1x st₂ ClockTicks5.allActive qget((eff₂ t) .func)
  let socRes₁ := qCramAxiSoc.stepFn qget(st₁.soc) socIn₁
  let socRes₂ := qCramAxiSoc.stepFn qget(st₂.soc) socIn₂
  let vexRes₁ := Core.qVexRiscvCore.stepFn qget(st₁.vexCore) vexIn₁
  let vexRes₂ := Core.qVexRiscvCore.stepFn qget(st₂.vexCore) vexIn₂
  have hDbgIdle₂ : DebugAclkIdle qget(st₂.vexCore.debugAclk) :=
    hPub.vexPub.debugAclkPub.idle_of_left hDbgIdle₁
  have hExt₁ := quartzChipClosedRun_extract_vexStep q0₁ inputs₁ ramTrace₁ envTrace₁ k₁
    hRun₁ hPins₁ t ht₁
  have hExt₂ := quartzChipClosedRun_extract_vexStep q0₂ inputs₂ ramTrace₂ envTrace₂ k₂
    hRun₂ hPins₂ t ht₂
  have hSyncStep₁ := hExt₁.2.2.2.2.2.2.2.2 hSync₁ hDbgIdle₁
  have hSyncStep₂ := hExt₂.2.2.2.2.2.2.2.2 hSync₂ hDbgIdle₂
  have hEffPins : ∀ (r : ChipRams18) (e : Bao1xBusEnvState) (w : Baochip1xSiliconWrapIn.interp),
      Bao1xCleanPins w →
      let ef := feedChipRams18 r (feedChipBusEnv e w)
      qget(ef.ticks) = ClockTicks5.allActive ∧ qget(ef.testSe) = 0#1 ∧
      qget(ef.func.cacheSramExt.cmAtpg) = 0#1 := by
    intro r e w ⟨⟨hSe, _, _, _, hCa, _, _, _⟩, hTks, _, _, _, _, _⟩
    rcases w with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩, _, ⟨⟩⟩, ⟨⟩⟩
    exact ⟨hTks, hSe, hCa⟩
  obtain ⟨hEffTks₁, hEffSe₁, hEffCa₁⟩ :=
    hEffPins (ramTrace₁ t) (envTrace₁ t) (inputs₁ t) (hPins₁ t ht₁)
  obtain ⟨hEffTks₂, hEffSe₂, hEffCa₂⟩ :=
    hEffPins (ramTrace₂ t) (envTrace₂ t) (inputs₂ t) (hPins₂ t ht₂)
  have hDec₁ := baochip1x_step_full_decomp_rk st₁ (eff₁ t) hEffTks₁ hEffSe₁ hEffCa₁
  have hDec₂ := baochip1x_step_full_decomp_rk st₂ (eff₂ t) hEffTks₂ hEffSe₂ hEffCa₂
  -- SoC lockstep via `qCramAxiSoc_pubEq_step`:
  have hSoc := baochip1x_soc_pubEq_step_rk hPub hCbInv₁ (hPins₁ t ht₁) (hPins₂ t ht₂) hPinsEq hAwM2₁
  -- VexCore lockstep via `vexCoreBusStep_pubStateEqNS_noEbOn`:
  have hVexStep₁ : VexCoreBusStep
      (qget(st₁.vexCore), (ramTrace₁ t).cache) (coreEnv₁ t) vexIn₁
      (qget(st₁'.vexCore), (ramTrace₁ (t + 1)).cache) (coreEnv₁ (t + 1)) :=
    ⟨⟨by rw [hCoup₁.coreStepEquiv t ht₁]; exact hExt₁.2.1,
      by rw [hCoup₁.coreStepEquiv t ht₁]; exact hExt₁.2.2.1⟩,
     by rw [hCoup₁.coreStepEquiv t ht₁]; exact hCoup₁.coreEnvStep t ht₁⟩
  have hVexStep₂ : VexCoreBusStep
      (qget(st₂.vexCore), (ramTrace₂ t).cache) (coreEnv₂ t) vexIn₂
      (qget(st₂'.vexCore), (ramTrace₂ (t + 1)).cache) (coreEnv₂ (t + 1)) :=
    ⟨⟨by rw [hCoup₂.coreStepEquiv t ht₂]; exact hExt₂.2.1,
      by rw [hCoup₂.coreStepEquiv t ht₂]; exact hExt₂.2.2.1⟩,
     by rw [hCoup₂.coreStepEquiv t ht₂]; exact hCoup₂.coreEnvStep t ht₂⟩
  have hVexInProjs :
      qget(vexIn₁.ticks) = qget(vexIn₂.ticks) ∧
      qget(vexIn₁.externalResetVector) = qget(vexIn₂.externalResetVector) ∧
      qget(vexIn₁.extIrq) = qget(vexIn₂.extIrq) ∧
      qget(vexIn₁.jtag) = qget(vexIn₂.jtag) := by
    have hV1 : vexIn₁ = mkVexInFromSocOut ClockTicks5.allActive qget((eff₁ t) .func)
        qget((eff₁ t) .func.cacheSramExt) socRes₁.2 := by
      change mkVexInFromSocOut qget((eff₁ t) .ticks) _ _
        (qCramAxiSoc.stepFn _ (socInOfBaochip1x _ qget((eff₁ t) .ticks) _)).2 = _; rw [hEffTks₁]
    have hV2 : vexIn₂ = mkVexInFromSocOut ClockTicks5.allActive qget((eff₂ t) .func)
        qget((eff₂ t) .func.cacheSramExt) socRes₂.2 := by
      change mkVexInFromSocOut qget((eff₂ t) .ticks) _ _
        (qCramAxiSoc.stepFn _ (socInOfBaochip1x _ qget((eff₂ t) .ticks) _)).2 = _; rw [hEffTks₂]
    have hJ : qget((eff₁ t) .func.jtag) = qget((eff₂ t) .func.jtag) := by
      rcases inputs₁ t with ⟨_, _, ⟨_, _, j1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩, ⟨⟩⟩
      rcases inputs₂ t with ⟨_, _, ⟨_, _, j2, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩, ⟨⟩⟩
      exact hPinsEq.1
    have hMkVex : ∀ (tks : ClockTicks5.qtype.interp) (f : Baochip1xIn.interp)
        (ce : VexCacheSramExtIn.qtype.interp) (so : CramAxiSocOut.interp),
        let _v := mkVexInFromSocOut tks f ce so
        qget(_v.ticks) = (qget(tks.tckPos), qget(tks.tckNeg), qget(tks.aclkPos), ()) ∧
        qget(_v.externalResetVector) = qget(so.externalResetVector) ∧
        qget(_v.extIrq) = qget(so.cpuIrq) ∧
        qget(_v.jtag) = qget(f.jtag) := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    have hp1 := hMkVex ClockTicks5.allActive qget((eff₁ t) .func)
      qget((eff₁ t) .func.cacheSramExt) socRes₁.2
    have hp2 := hMkVex ClockTicks5.allActive qget((eff₂ t) .func)
      qget((eff₂ t) .func.cacheSramExt) socRes₂.2
    rw [hV1, hV2]
    exact ⟨hp1.1.trans hp2.1.symm,
      hp1.2.1.trans (hSoc.2.2.2.1.trans hp2.2.1.symm),
      hp1.2.2.1.trans (hSoc.2.2.2.2.1.trans hp2.2.2.1.symm),
      hp1.2.2.2.trans (hJ.trans hp2.2.2.2.symm)⟩
  have hCacheCmdEq :
      projCmdsFromCoreOut (Core.qVexRiscvCore.stepFn qget(st₁.vexCore)
        (feedRamsToVexCore (ramTrace₁ t).cache (feedVexCoreBusEnv (coreEnv₁ t) vexIn₁))).2 =
      (projChipRams18Cmd out₁).cache := by
    rw [hCoup₁.coreStepEquiv t ht₁]
    exact (baochip1x_step_core_and_m2 st₁ (ramTrace₁ t) (envTrace₁ t) (inputs₁ t)
      (hPins₁ t ht₁)).2.2.1.symm
  have hVexLock := vexCoreBusStep_pubStateEqNS_noEbOn hPub.vexPub hDbgIdle₁
    hBare₁ hBare₂ hPtwRsp0 hVexInProjs.1 hExt₁.2.2.2.2.1 hFcc₁ hDbgInv₁
    hSyncStep₁.1 hSyncStep₂.1 (hExt₁.2.2.2.2.2.1.trans hExt₂.2.2.2.2.2.1.symm)
    hVexInProjs.2.1 hVexInProjs.2.2.1 hVexInProjs.2.2.2
    (by dsimp only; rw [hCacheCmdEq]; exact hRdw.1)
    hExBare hMemBare hExLeakNS hVexStep₁ hVexStep₂
  -- Output & SoC/mailbox/busEnv assembly:
  have hIbusEq : qget(out₁.ibusCmd.cmdValid) = qget(out₂.ibusCmd.cmdValid) ∧
      qget(out₁.ibusCmd.cmdAddr) = qget(out₂.ibusCmd.cmdAddr) := by
    have hCoreObs := hVexLock.2.2.2.2
    rw [hCoup₁.coreStepEquiv t ht₁, hCoup₂.coreStepEquiv t ht₂] at hCoreObs
    have hV : qget(vexRes₁.2 .ibusCmd.cmdValid) = qget(vexRes₂.2 .ibusCmd.cmdValid) := by
      have h := congrArg CoreTimingObs.ibusCmdValid hCoreObs
      dsimp only [coreTimingObsOfCoreOut] at h
      exact h
    have hA : qget(vexRes₁.2 .ibusCmd.cmdAddr) = qget(vexRes₂.2 .ibusCmd.cmdAddr) := by
      have h := congrArg CoreTimingObs.ibusCmdAddr hCoreObs
      dsimp only [coreTimingObsOfCoreOut] at h
      exact h
    have hO1 : qget(out₁.ibusCmd) = qget(vexRes₁.2 .ibusCmd) := hDec₁.2.1
    have hO2 : qget(out₂.ibusCmd) = qget(vexRes₂.2 .ibusCmd) := hDec₂.2.1
    exact ⟨(congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdValid)) hO1).trans
        (hV.trans
          (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdValid)) hO2).symm),
      (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdAddr)) hO1).trans
        (hA.trans
          (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdAddr)) hO2).symm)⟩
  have hSocPub' : SocPubEq qget(st₁'.soc) qget(st₂'.soc) := by
    change SocPubEq qget((qBaochip1xSiliconWrap.stepFn st₁ (eff₁ t)).1 .soc)
                    qget((qBaochip1xSiliconWrap.stepFn st₂ (eff₂ t)).1 .soc)
    rw [hDec₁.1, hDec₂.1]; exact hSoc.1
  have hRunOut₁ :=
    (quartzChipClosedRun_iff_chipOut q0₁ inputs₁ ramTrace₁ envTrace₁ k₁).mp hRun₁ t ht₁
  have hRunOut₂ :=
    (quartzChipClosedRun_iff_chipOut q0₂ inputs₂ ramTrace₂ envTrace₂ k₂).mp hRun₂ t ht₂
  have hMboxRams' : (ramTrace₁ (t + 1)).mbox = (ramTrace₂ (t + 1)).mbox := by
    funext c
    have hCmdEq : (projChipRams18Cmd out₁).mbox c = (projChipRams18Cmd out₂).mbox c := by
      rcases c with ⟨i, hi⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact congrArg projRamCmdUnmasked
          (hDec₁.2.2.2.2.2.2.2.1.trans (hSoc.2.2.2.2.2.1.trans hDec₂.2.2.2.2.2.2.2.1.symm))
      · exact congrArg projRamCmdUnmasked
          (hDec₁.2.2.2.2.2.2.2.2.trans (hSoc.2.2.2.2.2.2.1.trans hDec₂.2.2.2.2.2.2.2.2.symm))
    have hS2 := hRunOut₂.1.2 c; rw [← hPub.mboxRamsEq, ← hCmdEq] at hS2
    exact syncRamStep_eq_of_cmdPubEq (ramCmdPubEq_refl _) (hRunOut₁.1.2 c) hS2 (hRdw.2 c)
  have hM2AwV : qget(out₁.m2Aw.valid) = qget(out₂.m2Aw.valid) :=
    (congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) hDec₁.2.2.1).trans
      (hSoc.2.2.2.2.2.2.2.2.2.1.trans
        (congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) hDec₂.2.2.1).symm)
  have hM2AwP : qget(out₁.m2Aw.valid) = 1#1 → qget(out₁.m2Aw) = qget(out₂.m2Aw) := fun hv =>
    hDec₁.2.2.1.trans ((hSoc.2.2.2.2.2.2.2.2.2.2.1
      ((congrArg (fun x : AxiAddrChan.qtype.interp =>
        qget(x.valid)) hDec₁.2.2.1).symm.trans hv)).trans
      hDec₂.2.2.1.symm)
  have hM2WV : qget(out₁.m2W.valid) = qget(out₂.m2W.valid) :=
    (congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hDec₁.2.2.2.1).trans
      (hSoc.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hDec₂.2.2.2.1).symm)
  have hM2WP : qget(out₁.m2W.valid) = 1#1 →
      AxiWPayPubEq qget(out₁.m2W.payload) qget(out₂.m2W.payload) := fun hv => by
    have hp1 : qget(out₁.m2W.payload) = qget(socRes₁.2 .m2W.payload) :=
      congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) hDec₁.2.2.2.1
    have hp2 : qget(out₂.m2W.payload) = qget(socRes₂.2 .m2W.payload) :=
      congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) hDec₂.2.2.2.1
    rw [hp1, hp2]
    exact hSoc.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hDec₁.2.2.2.1).symm.trans hv)
  have hM2Br : qget(out₁.m2Bready) = qget(out₂.m2Bready) :=
    hDec₁.2.2.2.2.1.trans (hSoc.2.2.2.2.2.2.2.1.trans hDec₂.2.2.2.2.1.symm)
  have hM2ArV : qget(out₁.m2Ar.valid) = qget(out₂.m2Ar.valid) :=
    (congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) hDec₁.2.2.2.2.2.1).trans
      (hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) hDec₂.2.2.2.2.2.1).symm)
  have hM2ArP : qget(out₁.m2Ar.valid) = 1#1 → qget(out₁.m2Ar) = qget(out₂.m2Ar) := fun hv =>
    hDec₁.2.2.2.2.2.1.trans ((hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((congrArg (fun x : AxiAddrChan.qtype.interp =>
        qget(x.valid)) hDec₁.2.2.2.2.2.1).symm.trans hv)).trans
      hDec₂.2.2.2.2.2.1.symm)
  have hM2Rr : qget(out₁.m2Rready) = qget(out₂.m2Rready) :=
    hDec₁.2.2.2.2.2.2.1.trans (hSoc.2.2.2.2.2.2.2.2.1.trans hDec₂.2.2.2.2.2.2.1.symm)
  have hChipEnv' : BusEnvChipPubEq (envTrace₁ (t + 1)) (envTrace₂ (t + 1)) := by
    have hLift : ∀ (o₁ o₂ : Baochip1xOut.interp),
        qget(o₁.ibusCmd.cmdValid) = qget(o₂.ibusCmd.cmdValid) →
        qget(o₁.ibusCmd.cmdAddr) = qget(o₂.ibusCmd.cmdAddr) →
        qget(o₁.m2Aw.valid) = qget(o₂.m2Aw.valid) →
        (qget(o₁.m2Aw.valid) = 1#1 → qget(o₁.m2Aw) = qget(o₂.m2Aw)) →
        qget(o₁.m2W.valid) = qget(o₂.m2W.valid) →
        qget(o₁.m2Bready) = qget(o₂.m2Bready) →
        qget(o₁.m2Ar.valid) = qget(o₂.m2Ar.valid) →
        (qget(o₁.m2Ar.valid) = 1#1 → qget(o₁.m2Ar) = qget(o₂.m2Ar)) →
        qget(o₁.m2Rready) = qget(o₂.m2Rready) →
        BusEnvChipPubEq ((envTrace₁ t).step (busCmdOfChipOut o₁))
                        ((envTrace₂ t).step (busCmdOfChipOut o₂)) :=
      fun o₁ o₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        busEnvChipPubEq_step hPub.chipEnvPub h1 h2 h3
          (fun hv => ⟨congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.addr)) (h4 hv),
                      congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.id)) (h4 hv)⟩)
          h5 h6 h7
          (fun hv => ⟨congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.addr)) (h8 hv),
                      congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.len)) (h8 hv),
                      congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.id)) (h8 hv)⟩)
          h9
    have hE1 : envTrace₁ (t + 1) = (envTrace₁ t).step (busCmdOfChipOut out₁) := hRunOut₁.2
    have hE2 : envTrace₂ (t + 1) = (envTrace₂ t).step (busCmdOfChipOut out₂) := hRunOut₂.2
    rw [hE1, hE2]
    exact hLift out₁ out₂ hIbusEq.1 hIbusEq.2 hM2AwV hM2AwP hM2WV hM2Br hM2ArV hM2ArP hM2Rr
  have hCbInv' : CrossbarChipInv qget(st₁'.vexCore.cpuAclk.dbusAxi) qget(st₁'.soc.crossbar) := by
    have hV1Dbus : vexIn₁ = mkVexInFromSocOut ClockTicks5.allActive qget((eff₁ t) .func)
        qget((eff₁ t) .func.cacheSramExt) socRes₁.2 := by
      change mkVexInFromSocOut qget((eff₁ t) .ticks) _ _
        (qCramAxiSoc.stepFn _ (socInOfBaochip1x _ qget((eff₁ t) .ticks) _)).2 = _; rw [hEffTks₁]
    have hMkRdy : ∀ (tks : ClockTicks5.qtype.interp) (f : Baochip1xIn.interp)
        (ce : VexCacheSramExtIn.qtype.interp) (so : CramAxiSocOut.interp),
        let _v := mkVexInFromSocOut tks f ce so
        qget(_v.dbusAxi.arReady) = qget(so.dbusArready) ∧
        qget(_v.dbusAxi.awReady) = qget(so.dbusAwready) := fun _ _ _ _ => ⟨rfl, rfl⟩
    have hArRdyEq : qget(vexIn₁.dbusAxi.arReady) = qget(socRes₁.2 .dbusArready) := by
      rw [hV1Dbus]; exact (hMkRdy _ _ _ _).1
    have hAwRdyEq : qget(vexIn₁.dbusAxi.awReady) = qget(socRes₁.2 .dbusAwready) := by
      rw [hV1Dbus]; exact (hMkRdy _ _ _ _).2
    have hAxiC1 := dbusAxiFullOut_chan_props hPub.vexPub.corePub.dbusAxiEq
    have hLiftInv : ∀ (s : CramAxiSocState.interp) (v : Core.VexCoreState.interp),
        qget(st₁'.soc) = s → qget(st₁'.vexCore) = v →
        CrossbarChipInv qget(v.cpuAclk.dbusAxi) qget(s.crossbar) →
        CrossbarChipInv qget(st₁'.vexCore.cpuAclk.dbusAxi) qget(st₁'.soc.crossbar) := by
      intro s v hs hv h
      have h1 : qget(st₁'.soc.crossbar) = qget(s.crossbar) :=
        congrArg (fun x : CramAxiSocState.interp => qget(x.crossbar)) hs
      have h2 : qget(st₁'.vexCore.cpuAclk.dbusAxi) = qget(v.cpuAclk.dbusAxi) :=
        congrArg (fun x : Core.VexCoreState.interp => qget(x.cpuAclk.dbusAxi)) hv
      rw [h1, h2]; exact h
    apply hLiftInv socRes₁.1 vexRes₁.1 hDec₁.1 hExt₁.2.1
    refine ⟨?_, ?_, hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · intro hAct
      let P : Prop :=
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.payload.wr) = 0#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.forkAddrEn) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.inBurst) = 0#1
      obtain ⟨hSt1, hAr0, hDAr0, hSv, hWr0, hFa, hIb⟩ :=
        hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P
          (fun h => let ⟨h1, h2, h3, h4, h5, h6⟩ := hCbInv₁.rdCtrlInv h; ⟨h1, h2, h3, h4, h5, h6⟩)
          (fun hAr => hAxiC1.1 hAr) hAct
      have hHold := qVexRiscvCore_stepFn_dbusAxi_holds_s2m_rk qget(st₁.vexCore) vexIn₁
        hExt₁.2.2.2.2.1 hSyncStep₁.1 hSv hFa hIb (Or.inl ⟨hWr0, hArRdyEq.trans hDAr0⟩)
      exact ⟨hSt1, hAr0, hHold.1, hHold.2.1.trans hWr0, hHold.2.2.1, hHold.2.2.2⟩
    · intro hAct
      let P : Prop :=
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.payload.wr) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.forkAddrEn) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.inBurst) = 0#1
      obtain ⟨hSt1, hAw0, hDAw0, hSv, hWr1, hFa, hIb⟩ :=
        hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 P
          (fun h => let ⟨h1, h2, h3, h4, h5, h6⟩ := hCbInv₁.wrCtrlInv h; ⟨h1, h2, h3, h4, h5, h6⟩)
          (fun hAw => hAxiC1.2.1 hAw) hAct
      have hHold := qVexRiscvCore_stepFn_dbusAxi_holds_s2m_rk qget(st₁.vexCore) vexIn₁
        hExt₁.2.2.2.2.1 hSyncStep₁.1 hSv hFa hIb (Or.inr ⟨hWr1, hAwRdyEq.trans hDAw0⟩)
      exact ⟨hSt1, hAw0, hHold.1, hHold.2.1.trans hWr1, hHold.2.2.1, hHold.2.2.2⟩
  have hObsEq : chipTimingObsOfChipOut out₁ = chipTimingObsOfChipOut out₂ :=
    chipTimingObsOfChipOut_congr_rk hIbusEq.1 hIbusEq.2 hM2AwV hM2AwP hM2WV hM2WP
      hM2ArV hM2ArP hM2Rr hM2Br
  exact ⟨⟨hVexLock.1, hSocPub', hMboxRams', hChipEnv'⟩, hCbInv',
    hVexLock.2.1, hVexLock.2.2.1, hSyncStep₁.2, hSyncStep₂.2, hVexLock.2.2.2.1, hObsEq,
    congrArg CoreTimingObs.wbFire hVexLock.2.2.2.2⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
