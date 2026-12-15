/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeStepStages
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Live 1-Step `PipeGhostInv` Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeStepPreserve`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) 1-step preservation of `ExStageSpec`, `PipePcChainInv`, `absPcEq`,
`PipeAuxInv`, and the combined main theorem `pipeStage_step_preserve` across live `CoreBusStep`.
Re-exports `PipeStepStages`, `PipeStepHelpers`, `PipeInv`, and `PipeInvBase`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation CoreRefinesStep

public section

/-! ## 0. Memory Stage Preservation (`memStageSpec_preserve`) -/

private theorem exRem0_nonSpec_and_rd0 {s s' : CoreBridge.CoreWithRams}
    {env : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp}
    {v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO}
    (hW : PipeFullWave123 v) (hER0 : v.arbOut.2.1.2.1 = 0#1) :
    v.wbCommit.2.1 = 0#1 ∧
    (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
  have hRd0 : v.wbCommit.2.1 = 0#1 := by
    rw [hW.exRemEq] at hER0
    rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
    rw [h1, bv1_one_or] at hER0; exact absurd hER0 (by decide)
  have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
    rw [hW.exRemEq, hRd0, bv1_zero_or] at hER0; exact hER0
  refine ⟨hRd0, ?_⟩
  rcases bv1_cases (cpuStages s.1).2.1.1 with h0 | h1
  · simp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, h0,
      show ((0#1 : BitVec 1) == 1#1) = false by decide, Bool.false_and]
  · rw [h1, bv1_one_and] at hMB0
    simp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hMB0,
      show ((0#1 : BitVec 1) == 1#1) = false by decide, Bool.and_false]

private theorem memStuck0_implies_wbStuck0 {s s' : CoreBridge.CoreWithRams}
    {env : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp}
    {v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO}
    (hW : PipeFullWave123 v) (hMS0 : v.arbOut.2.2.1.2.2.2.1 = 0#1) :
    v.arbOut.2.2.2.1.2.2.2.1 = 0#1 := by
  rw [hW.memStuckEq] at hMS0; rw [hW.wbStuckEq]
  rcases bv1_cases v.wbCommit.2.2.2.1 with h0 | h1; exact h0
  rw [h1, bv1_or_one] at hMS0; exact absurd hMS0 (by decide)

private theorem mkDecExCtrl_mem_projs (d : Decode.DecodedCtrlRec.qtype.interp) :
    let m := (StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
      (fn := QType.interpFn) (.const d) (.const 0#1)).interp).mem
    let c := Decode.DecodedCtrlRec.ofQ d
    m.wb.isAes = c.isAes ∧ m.wb.isMul = c.isMul ∧ m.wb.memEn = c.memEn ∧
    m.wb.memLrsc = c.memLrsc ∧ m.wb.memWr = c.memWr ∧ m.wb.rfWe = c.rfWe ∧
    m.bypMem = c.bypMem ∧ m.isCsr = c.isCsr ∧ m.isDiv = c.isDiv :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Memory stage specification preservation across 1 live `CoreBusStep`. -/
theorem memStageSpec_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hStep : CoreBusStep s env inp s' env') (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g) (hBare' : CoreBareMModeInv s')
    (hCodeEq : env'.codeMem = env.codeMem)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) :
    let g' := nextPipeGhost v g
    ∀ m', g'.memG = some m' → MemStageSpec s' env' m' g'.archReg1 g'.archMem1 := by
  have hPres := pipeGhost_presence_and_arch_preserve hInv hStep hNoRst hDbgIdle hSide hBare' v hW
  have hStg := hW.stageRegsNext hInv.bareMMode.excValidsZero
  let divIn : MulDiv.DivRegsIn.qtype.interp :=
    ((feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1, v.arbOut.2.2.2.1.2.2.2.1,
     (cpuStages s.1).2.1.1, (cpuStages s.1).2.1.2.2.2.1.2.2.2.1,
     (cpuStages s.1).2.1.2.2.1.2.2.2.1.extractLsb' 1 1, (cpuStages s.1).1.2.2.2.2.1.1.2.2.2.1,
     (cpuStages s.1).1.2.2.1.extractLsb' 13 1,
     (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.1,
     (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1,
     (cpuStages s.1).1.2.2.2.2.2.1, (cpuStages s.1).1.2.2.2.2.2.2.1, ())
  have hMdP := qMulDiv_step_projs (cpuMulDiv s.1) divIn v.arbOut.2.2.1.2.2.2.1
    ((cpuStages s.1).1.2.2.1.extractLsb' 12 2) ((cpuStages s.1).2.2.1.2.2.1.2.1.extractLsb' 0 2)
  have hDivC := stepDivRegs_cases (cpuMulDiv s.1).1 divIn hW.effRst0
  dsimp only; intro m' hMG'
  dsimp only [nextPipeGhost] at hMG'
  rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
  · simp only [hMS0, ↓reduceIte] at hMG'
    have hEM1 : v.arbOut.2.1.2.2.2.2.1 = 1#1 := by
      rcases bv1_cases v.arbOut.2.1.2.2.2.2.1 with h0 | h1
      · simp only [h0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, reduceCtorEq] at hMG'
      · exact h1
    simp only [hEM1, ↓reduceIte] at hMG'
    have hER0 : v.arbOut.2.1.2.1 = 0#1 := by
      rw [hW.exMovEq] at hEM1
      exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).2)
    have ⟨hRd0, hNonSpec⟩ := exRem0_nonSpec_and_rd0 hW hER0
    have hWS0 := memStuck0_implies_wbStuck0 hW hMS0
    have hArch := hPres.2.2.2.2.2.2.2.1 hMS0 hRd0
    have hEs := hInv.stageSpec.exSpec m' hMG'
    have hNS := hEs.nonSpecMatch hNonSpec
    have hMemNext := hStg.2.2.2.2.1 hMS0
    have hBare := hNS.2.2.2.2.1
    have hSM := hEs.stageMatch
    dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
    have hExCtrl := hSM.2.2.2.1
    have hZP := mkDecExCtrl_zero_projs (DecodeSpecs.rv32DecodeEval m'.inst).2.2.2.1
    have hMP := mkDecExCtrl_mem_projs (DecodeSpecs.rv32DecodeEval m'.inst).2.2.2.1
    have hSrcEq : v.srcOut = evalQFns AluBranchShift.srcPluginFn
        (0#1, m'.rs1Val, m'.rs2Val, m'.pc, m'.inst.extractLsb' 7 25, m'.ctrl.src1Ctrl.toQ,
         m'.ctrl.src2Ctrl.toQ, m'.ctrl.src2ForceZero, m'.ctrl.srcLessUns,
         m'.ctrl.srcUseSubLess, ()) := by
      rw [v.hDp2.1, hSM.1, hSM.2.1, hSM.2.2.1, hExCtrl, hZP.2.2.1, hZP.2.2.2.1,
        hZP.2.2.2.2.1, hZP.2.2.2.2.2.1, hZP.2.2.2.2.2.2.1]
      exact srcPluginFn_eq_of_rsUse m'.inst m'.pc _ m'.rs1Val _ m'.rs2Val hBare
        hSM.2.2.2.2.1 hSM.2.2.2.2.2
    have hAluEq : v.exAluOut = evalQFns AluBranchShift.intAluFn
        (m'.ctrl.aluCtrl.toQ, m'.ctrl.aluBwCtrl.toQ, v.srcOut, ()) := by
      rw [v.hDp2.2.1, hExCtrl, hZP.2.2.2.2.2.2.2.1, hZP.2.2.2.2.2.2.2.2.1]; rfl
    have hBrEq : v.exBrOut = evalQFns AluBranchShift.branchUnitFn
        (m'.ctrl.branchCtrl.toQ, m'.ctrl.predBranched, 0#1, m'.rs1Val, m'.pc.extractLsb' 1 31,
         m'.inst.extractLsb' 7 25, v.srcOut, ()) := by
      rw [v.hDp2.2.2.1, hSM.1, hSM.2.1, hSM.2.2.1, hExCtrl,
        hZP.2.2.2.2.2.2.2.2.2.1, hZP.2.2.2.2.2.2.2.2.2.2.1]
      exact branchUnitFn_eq_of_rs1Use m'.inst (m'.pc.extractLsb' 1 31) _ m'.rs1Val v.srcOut hBare
        hSM.2.2.2.2.1
    have hShEq : v.exShift1 = evalQFns AluBranchShift.shiftStage1Fn
        (({ shCtrl := m'.ctrl.shiftCtrl, src1 := v.srcOut.1,
            shamt := v.srcOut.2.1.extractLsb' 0 5 } : AluBranchShift.ShiftStage1In)).toQ := by
      rw [v.hDp2.2.2.2.1, hExCtrl, hZP.2.2.2.2.2.2.2.2.2.2.2]; rfl
    have hStDEq : (DecodeSpecs.rv32DecodeEval m'.inst).2.2.1 = 1#1 → v.exStoreData =
        Lsu.lsuStoreAlignMod.eval (m'.inst.extractLsb' 12 2, m'.rs2Val, ()) := fun hU2 => by
      rw [v.hDp2.2.2.2.2.1, hSM.2.1, hSM.2.2.2.2.2 hU2]
    refine ⟨hCodeEq.symm ▸ hEs.fetchedCode, hEs.pcAligned, hNS.1,
      hArch.1.symm ▸ hNS.2.1, hArch.1.symm ▸ hNS.2.2.1, hNS.2.2.2.1,
      hArch.1.symm ▸ hArch.2.symm ▸ hNS.2.2.2.2, ?_, ?_, ?_⟩
    · dsimp only; rw [hMemNext.1, hMemNext.2.1, hMemNext.2.2.1, hMemNext.2.2.2.1,
        hMemNext.2.2.2.2.1, hMemNext.2.2.2.2.2.1, hMemNext.2.2.2.2.2.2.1,
        hMemNext.2.2.2.2.2.2.2.1, hMemNext.2.2.2.2.2.2.2.2.1, hMemNext.2.2.2.2.2.2.2.2.2,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).exAluOut = v.exAluOut from
          v.hStages.2.2.2.2.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).exBranchDo = v.exBrOut.1 from
          v.hStages.2.2.2.2.2.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).exBranchCalcHi31 = v.exBrOut.2.1 from
          v.hStages.2.2.2.2.2.2.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).exShiftRight = v.exShift1 from
          v.hStages.2.2.2.2.2.2.2.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).exStoreData = v.exStoreData from
          v.hStages.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [StageRegs.PipeStagesStateRec.ofQ]
      rw [hSM.1, hSM.2.1, hExCtrl]
      refine ⟨rfl, rfl, rfl, hZP.2.1 hBare.2.2.2.2.2.2.2.2.1,
        hMP.1.trans hBare.2.2.2.1, hMP.2.1, hMP.2.2.1,
        fun hME => hMP.2.2.2.1.trans (hBare.2.2.2.2.1 hME).1, hMP.2.2.2.2.1,
        hMP.2.2.2.2.2.1, hMP.2.2.2.2.2.2.1, hMP.2.2.2.2.2.2.2.1.trans hBare.2.2.1,
        hMP.2.2.2.2.2.2.2.2, hZP.2.2.2.2.2.2.2.2.2.2.2, hSM.2.2.2.2.1, by rw [hAluEq, hSrcEq],
        hStDEq, by rw [hShEq, hSrcEq], by rw [hBrEq, hSrcEq]; rfl, by rw [hBrEq, hSrcEq]; rfl,
        fun hBDo => ?_⟩
      rw [hBrEq, hSrcEq] at hBDo ⊢
      have hDecP := rv32Decode_bareMMode_props m'.inst hBare
      have hBrP := branchUnit_pred_spec m'.pc m'.inst m'.rs1Val
        (evalQFns AluBranchShift.srcPluginFn (0#1, m'.rs1Val, m'.rs2Val, m'.pc,
          m'.inst.extractLsb' 7 25, m'.ctrl.src1Ctrl.toQ, m'.ctrl.src2Ctrl.toQ,
          m'.ctrl.src2ForceZero, m'.ctrl.srcLessUns, m'.ctrl.srcUseSubLess, ()))
        hBare hEs.pcAligned
      have hEx := hNS.2.2.2.2.2; dsimp only [InstExecMatchesDatapath] at hEx
      rcases bv1_cases m'.ctrl.memEn with hM0 | hM1
      · have hM0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m'.inst)).ctrl.memEn =
            0#1 := hM0
        simp only [hM0', show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hEx hBrP
        rw [hEx.2.2.1, ← hNS.2.1, ← hNS.2.2.1]; exact hBrP.1 hBDo
      · exfalso
        have hBC : m'.ctrl.branchCtrl = .inc := (hDecP.2.2.2.1 hM1).2.2.1
        have hPr0 : m'.ctrl.predBranched = 0#1 := by
          rcases bv1_cases m'.ctrl.predBranched with h0 | h1; exact h0
          rcases (hDecP.2.2.2.2.2.2 h1).2 with hJ | hB
          · exact absurd (hBC.symm.trans hJ) (by decide)
          · exact absurd (hBC.symm.trans hB) (by decide)
        have hInc0 : ∀ (rs1 : BitVec 32) (pcHi : BitVec 31) (instHi : BitVec 25)
            (sO : AluBranchShift.SrcOut.qtype.interp),
            (evalQFns AluBranchShift.branchUnitFn
              (BranchCtrl.inc.toQ, 0#1, 0#1, rs1, pcHi, instHi, sO, ())).1 = 0#1 :=
          fun _ _ _ _ => by change (0#1 ^^^ 0#1) = 0#1; decide
        rw [hBC, hPr0, hInc0] at hBDo; exact absurd hBDo (by decide)
    · intro hMul1
      refine ⟨(cpuMulDiv s.1).2.1, ?_⟩
      change (cpuMulDiv s'.1).2.1 = _
      have hMulUse := (rv32Decode_bareMMode_rsUse m'.inst hBare).2.2.2.1 hMul1
      have hExInst : (cpuStages s.1).1.2.2.1 = m'.inst := hSM.2.1
      have hExRs1 : (cpuStages s.1).1.2.2.2.2.2.1 = m'.rs1Val := hSM.2.2.2.2.1 hMulUse.1
      have hExRs2 : (cpuStages s.1).1.2.2.2.2.2.2.1 = m'.rs2Val := hSM.2.2.2.2.2 hMulUse.2
      rw [v.hRfMd.2, hMdP.2.1, hMS0]; dsimp only [divIn]
      rw [hExInst, hExRs1, hExRs2]; rfl
    · intro _ hDD1'
      exfalso
      have hNotIter : ((cpuStages s.1).2.1.1 &&& ((cpuStages s.1).2.1.2.2.2.1.2.2.2.1 &&&
          BitVec.ofBool ((cpuMulDiv s.1).1.2.2.2.2.1 == 0#1))) = 0#1 := by
        rw [hW.memStuckEq, v.hArb.2.2.2.2.1] at hMS0
        rcases bv1_cases ((cpuStages s.1).2.1.1 &&& ((cpuStages s.1).2.1.2.2.2.1.2.2.2.1 &&&
            BitVec.ofBool ((cpuMulDiv s.1).1.2.2.2.2.1 == 0#1))) with h0 | h1; exact h0
        rw [h1, bv1_one_or] at hMS0; exact absurd hMS0 (by decide)
      have hDD0' : (MulDiv.DivRegsState.ofQ (cpuMulDiv s'.1).1).divDone = 0#1 := by
        rw [v.hRfMd.2, hMdP.1]; exact (hDivC.1 hWS0 hNotIter).1
      exact absurd (hDD0'.symm.trans hDD1') (by decide)
  · simp only [hMS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hMG'
    have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := by
      rcases bv1_cases v.arbOut.2.2.1.2.1 with h0 | h1; exact h0
      simp only [h1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte, reduceCtorEq] at hMG'
    simp only [hMR0, ↓reduceIte] at hMG'
    have hHold := hPres.2.2.2.2.2.2.2.2.1 hMS1 hMR0
    have hMs := hInv.stageSpec.memSpec m' hMG'
    have hMemNext := hStg.2.2.2.2.2.1 hMS1
    refine ⟨hCodeEq.symm ▸ hMs.fetchedCode, hMs.pcAligned, hMs.nextPcAligned,
      hHold.1.symm ▸ hMs.rs1Match, hHold.1.symm ▸ hMs.rs2Match, hMs.isStoreDef,
      hHold.1.symm ▸ hHold.2.1.symm ▸ hMs.execMatch,
      by dsimp only; rw [hMemNext.1, hMemNext.2.1, hMemNext.2.2.1, hMemNext.2.2.2.1,
           hMemNext.2.2.2.2.1, hMemNext.2.2.2.2.2.1, hMemNext.2.2.2.2.2.2.1,
           hMemNext.2.2.2.2.2.2.2.1, hMemNext.2.2.2.2.2.2.2.2]
         exact hMs.stageMatch,
      fun hMul1 => by
        obtain ⟨s1Init, hS1⟩ := hMs.mulStage1Match hMul1
        exact ⟨s1Init, by
          change (cpuMulDiv s'.1).2.1 = _
          rw [v.hRfMd.2, hMdP.2.1, hMS1]
          have hH : (MulDiv.mulStage1Next (QExpr.var 1#1)
              (QExpr.var ((cpuStages s.1).1.2.2.1.extractLsb' 12 2))
              (QExpr.var (cpuStages s.1).1.2.2.2.2.2.1)
              (QExpr.var (cpuStages s.1).1.2.2.2.2.2.2.1)
              (QExpr.var (cpuMulDiv s.1).2.1)).interp = (cpuMulDiv s.1).2.1 := rfl
          exact hH.trans hS1⟩,
      fun hDiv1 hDD1' => ?_⟩
    have hDI := hAux.divCounterInv m' hMG' hDiv1
    have hM1 : (cpuStages s.1).2.1.1 = 1#1 :=
      hInv.memPresence.mp (by simp only [hMG', Option.isSome_some])
    have hMDiv1 : (cpuStages s.1).2.1.2.2.2.1.2.2.2.1 = 1#1 :=
      hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hDiv1
    rcases bv1_cases (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).divDone with hDD0 | hDD1
    · obtain ⟨hLe, _, hRev, hAcc, hRs1⟩ := hDI.1 hDD0
      rcases Nat.lt_or_eq_of_le hLe with hLt | hEq32
      · exfalso
        have h0' : (MulDiv.DivRegsState.ofQ (cpuMulDiv s'.1).1).divDone = 0#1 := by
          rw [v.hRfMd.2, hMdP.1]; exact (hDivC.2.1 hM1 hMDiv1 hDD0 hLt).1
        exact absurd (h0'.symm.trans hDD1') (by decide)
      · have hC32 : (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).counter = 32#6 :=
          BitVec.eq_of_toNat_eq hEq32
        have hComp := hDivC.2.2.1 hM1 hMDiv1 hDD0 hC32
        rw [v.hRfMd.2, hMdP.1, hComp.2.2, hRev, hAcc, hRs1, hEq32]
        have hF3_1 : (cpuStages s.1).2.1.2.2.1.2.2.2.1.extractLsb' 1 1 =
            m'.inst.extractLsb' 13 1 := by
          rw [show (cpuStages s.1).2.1.2.2.1.2.2.2.1 = m'.inst.extractLsb' 12 3 from
            hMs.stageMatch.2.1]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
            show 1 + i < 3 by omega, show 12 + (1 + i) = 13 + i by omega]
        dsimp only [divIn]; rw [hF3_1]
        have hEx := hMs.execMatch.2; dsimp only [InstExecMatchesDatapath] at hEx
        have hDecP := rv32Decode_bareMMode_props m'.inst hMs.execMatch.1
        have hM0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m'.inst)).ctrl.memEn =
            0#1 := (hDecP.2.2.2.2.2.1 hDiv1).1
        have hMul0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m'.inst)).ctrl.isMul =
            0#1 := (hDecP.2.2.2.2.2.1 hDiv1).2.1
        simp only [hM0, hMul0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hEx
        rw [hEx.2.1, ← hMs.rs1Match, ← hMs.rs2Match]
        have hDiv1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m'.inst)).ctrl.isDiv =
            1#1 := hDiv1
        have hMuxDiv : ∀ (shC : BitVec 2) (shR exD dR cR : BitVec 32),
            evalQFns AluBranchShift.memResultMuxFn
              (1#1, shC, 1#1, 0#1, shR, exD, dR, cR, ()) = dR := fun _ _ _ _ _ => rfl
        rw [hDiv1']; dsimp only [AluBranchShift.MemResultMuxIn.toQ]
        exact (hMuxDiv _ _ _ _ _).symm
    · have hDD1_raw : (cpuMulDiv s.1).1.2.2.2.2.1 = 1#1 := hDD1
      have hWS1 : v.arbOut.2.2.2.1.2.2.2.1 = 1#1 := by
        rw [hW.memStuckEq, v.hArb.2.2.2.2.1, hDD1_raw] at hMS1
        rw [hW.wbStuckEq]
        simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_false,
          bv1_and_zero, bv1_zero_or] at hMS1
        exact hMS1
      have hD4 := hDivC.2.2.2 hWS1 hDD1 (hDI.2 hDD1).1
      rw [v.hRfMd.2, hMdP.1, hD4.2.2]; exact (hDI.2 hDD1).2

/-! ## 1. 4-Tier Bypass Value Resolution & Execute Stage Preservation (`exStageSpec_preserve`) -/

end

private theorem regFileWrite_eq_of_ne (regs : Fin 32 → BitVec 32) (rd r : Fin 32) (v : BitVec 32)
    (hNe : r ≠ rd ∨ rd.val = 0) : regFileWrite regs rd v r = regs r := by
  unfold regFileWrite
  rcases hNe with h | h <;> simp [h]

private theorem resolveOperand_wb_wbData {s s' : CoreBridge.CoreWithRams}
    {env : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp}
    {g : PipeGhost} {w : StageGhostEntry}
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) (hRd0 : v.wbCommit.2.1 = 0#1) (hWS0 : v.arbOut.2.2.2.1.2.2.2.1 = 0#1)
    (hWs : WbStageSpec s env w g.archReg0 g.archMem0)
    (hWV1 : (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).valid = 1#1)
    (hWe1 : w.ctrl.rfWe = 1#1) :
    v.wbOut.1 = w.wbData := by
  let wbIn : RegFile.WbStageIn.interp :=
    ((cpuStages s.1).2.2.1.1, (cpuStages s.1).2.2.1.2.2.1.2.1,
     (cpuStages s.1).2.2.1.2.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.2.1,
     (cpuAesZkn s.1).2.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.1,
     (cpuMulDiv s.1).2.2.1.1, (cpuMulDiv s.1).2.2.1.2.1,
     (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.1,
     (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.1,
     v.dcComb.1.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1,
     v.dcComb.1.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.1,
     v.dcComb.1.2.2.2.2.2.2.2.1, (cpuStages s.1).2.2.2.1.2.1,
     v.dcComb.1.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1, ())
  rcases bv1_cases w.ctrl.memEn with hM0 | hM1
  · rcases bv1_cases w.ctrl.isMul with hMul0 | hMul1
    · have hAlu := wbStageComb_alu_spec wbIn hWV1 hWs.ctrlMatch.2.1
        (hWs.ctrlMatch.2.2.1.trans hMul0) (hWs.ctrlMatch.2.2.2.1.trans hM0) hW.ptwWb0
      rw [v.hW2.2.2.2.2.2.2.2, hAlu.1]; exact hWs.aluDataMatch hM0 hMul0
    · have hMul := wbStageComb_mul_spec wbIn hWV1 hWs.ctrlMatch.2.1
        (hWs.ctrlMatch.2.2.1.trans hMul1) (hWs.ctrlMatch.2.2.2.1.trans hM0) hW.ptwWb0
      have hF3Lo : (cpuStages s.1).2.2.1.2.2.1.2.1.extractLsb' 0 2 =
          w.inst.extractLsb' 12 2 := by
        rw [show (cpuStages s.1).2.2.1.2.2.1.2.1 = w.inst.extractLsb' 12 3 from hWs.funct3Match]
        exact bv32_f3_lo2 w.inst
      rw [v.hW2.2.2.2.2.2.2.2, hMul.1]; dsimp only [wbIn]; rw [hF3Lo]
      exact (hWs.mulDataMatch hMul1).2
  · have hDecP := rv32Decode_bareMMode_props w.inst hWs.execMatch.1
    have hMs := hWs.memStageBMatch hM1
    have hWr0 : w.ctrl.memWr = 0#1 := by
      rcases bv1_cases w.ctrl.memWr with h0 | h1; exact h0
      exact absurd (((hDecP.2.2.2.1 hM1).2.2.2.2.2 h1).symm.trans hWe1) (by decide)
    have hW1Raw : (cpuStages s.1).2.2.1.1 = 1#1 := hWV1
    have hWbEnRaw : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 :=
      hWs.ctrlMatch.2.2.2.1.trans hM1
    have hDcV1 : v.dcWbValid = 1#1 := by
      rw [v.hW1.2.2.1, hW1Raw, hWbEnRaw, hW.ptwWb0]; decide
    let dcWbIn : DataCache.DCacheWbCombIn.interp :=
      (cpuDCache s.1, v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1, v.axiOut.1,
       v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ())
    have hDc := dcacheWbComb_m2_spec dcWbIn hDcV1 hMs.2.2.2.2.1 hMs.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let wbCIn : PipeArb.WbCommitIn.interp :=
      ((cpuStages s.1).2.2.1.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1,
       (cpuStages s.1).2.2.2.1.2.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1,
       (cpuStages s.1).2.2.1.2.2.2.1.1, v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1,
       v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.1,
       v.dcComb.1.2.2.2.2.2.2.2.1, ())
    have hCP := (wbCommit_eval_props wbCIn).2.2.2.1 hWV1 hWbEnRaw
      (by dsimp only [wbCIn]; rw [v.hW1.2.2.2]; exact hDc.2.2.1)
      (by dsimp only [wbCIn]; rw [v.hW1.2.2.2]; exact hDc.1)
      (by dsimp only [wbCIn]; rw [v.hW1.2.2.2]; exact hDc.2.1)
    have hDcRedo0 := hCP.2.2.1 (v.hWbCommit.2 ▸ hRd0)
    have hDcHalt0 := hCP.2.2.2 (v.hWbCommit.2 ▸ hW.wbStuckEq.symm.trans hWS0)
    have hLdAll := hDc.2.2.2.2.2 (hMs.2.2.2.2.2.2.2.2.2.2.1.trans hWr0)
    have hLd := hLdAll.2.2
      (by rw [← v.hW1.2.2.2]; exact hDcHalt0) (by rw [← v.hW1.2.2.2]; exact hDcRedo0)
    have hLdWb := wbStageComb_load_spec wbIn hWV1 hWs.ctrlMatch.2.1
      (hWs.ctrlMatch.2.2.1.trans hMs.1) (hWs.ctrlMatch.2.2.2.1.trans hM1)
      (hWs.ctrlMatch.2.2.2.2.1 hM1)
    have hExDat := hWs.execMatch.2; dsimp only [InstExecMatchesDatapath] at hExDat
    have hM1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn =
        1#1 := hM1
    have hW0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memWr =
        0#1 := hWr0
    simp only [hM1', hW0', show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hExDat
    rw [v.hW2.2.2.2.2.2.2.2, hLdWb.1]; dsimp only [wbIn]
    rw [v.hW1.2.2.2, hLdAll.2.1]; dsimp only [dcWbIn]
    have hLoadEq := hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hWr0 hLd.1 hLd.2
    have hRfRaw : (cpuStages s.1).2.2.1.2.2.2.2.1 = w.storeAddr := hMs.2.2.1
    have hF3Raw : (cpuStages s.1).2.2.1.2.2.1.2.1 = w.inst.extractLsb' 12 3 := hWs.funct3Match
    have hSelEq : (CacheCommon.oneHotSelect4
        (QExpr.const (cpuDCache s.1).2.2.1.2.2.2.2.2.1)
        (QExpr.const (cpuDCache s.1).2.2.1.1)).interp =
        g.archMem0.readWord32 (wordAlign32 w.storeAddr) := hLoadEq
    have hStAddr' : w.storeAddr = (evalQFns AluBranchShift.srcPluginFn
        (0#1, w.rs1Val, w.rs2Val, w.pc, w.inst.extractLsb' 7 25,
         (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.src1Ctrl.toQ,
         (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.src2Ctrl.toQ,
         (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.src2ForceZero,
         (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.srcLessUns,
         (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.srcUseSubLess,
         ())).2.2.1 := hMs.2.1
    rw [hSelEq, hRfRaw, hF3Raw, hExDat.2.2.2.2.1, ← hWs.rs1Match, ← hWs.rs2Match, ← hStAddr']

private theorem resolveOperand_eq_archReg3 {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v)
    (hExSt0 : v.arbOut.2.1.2.2.2.1 = 0#1) (hExRem0 : v.arbOut.2.1.2.1 = 0#1)
    (rsUse : BitVec 1) (addr : BitVec 5)
    (hNoExUnbyp :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
      ¬(ex.valid = 1#1 ∧ ex.ctrl.mem.wb.rfWe = 1#1 ∧ ex.ctrl.bypEx = 0#1 ∧
        ex.inst.extractLsb' 7 5 = addr))
    (hNoMemUnbyp :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
      ¬(mem.valid = 1#1 ∧ mem.ctrl.wb.rfWe = 1#1 ∧ mem.ctrl.bypMem = 0#1 ∧ mem.inst.rd = addr)) :
    let ex := StageRegs.ExStageRec.ofQ (cpuStages s.1).1
    let mem := StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1
    let wb := StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1
    let exT : RegFile.BypassTap.interp :=
      (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, v.exAluOut, ())
    let memT : RegFile.BypassTap.interp :=
      (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, v.memRfComb, ())
    let wbT : RegFile.WbTap.interp := (wb.valid, wb.ctrl.rfWe, wb.inst.rd, v.wbOut.1, ())
    (RegFile.resolveOperand.eval (cpuRegFile s.1, rsUse, addr, exT, memT, wbT, ())).2.1 =
      g.archReg3 ⟨addr.toNat, addr.isLt⟩ := by
  have ⟨hRd0, hNonSpec⟩ := exRem0_nonSpec_and_rd0 hW hExRem0
  have hMS0 : v.arbOut.2.2.1.2.2.2.1 = 0#1 := by
    rw [hW.exStuckEq] at hExSt0
    rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with h0 | h1; exact h0
    rw [h1, bv1_or_one] at hExSt0; exact absurd hExSt0 (by decide)
  have hWS0 := memStuck0_implies_wbStuck0 hW hMS0
  have hRes := resolveOperand_value_exact (cpuRegFile s.1) rsUse addr
    ((StageRegs.ExStageRec.ofQ (cpuStages s.1).1).valid,
     (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.wb.rfWe,
     (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.bypEx,
     (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).inst.extractLsb' 7 5, v.exAluOut, ())
    ((StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).valid,
     (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).ctrl.wb.rfWe,
     (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).ctrl.bypMem,
     (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).inst.rd, v.memRfComb, ())
    ((StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).valid,
     (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).ctrl.rfWe,
     (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).inst.rd, v.wbOut.1, ())
    hAux.wbBufCoherent hNoExUnbyp hNoMemUnbyp
  dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hNoExUnbyp hNoMemUnbyp
  dsimp only; rw [hRes]; dsimp only
  let rIdx : Fin 32 := ⟨addr.toNat, addr.isLt⟩
  by_cases hEx : (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).valid = 1#1 ∧
      (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.wb.rfWe = 1#1 ∧
      (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).inst.extractLsb' 7 5 = addr
  · simp only [hEx]
    cases hEG : g.exG with
    | none => have := hInv.exPresence.mpr hEx.1; simp [hEG] at this
    | some e =>
      have hEs := hInv.stageSpec.exSpec e hEG
      have hSM := hEs.stageMatch; dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
      have hWe1 : e.ctrl.rfWe = 1#1 := by rw [hSM.2.2.2.1] at hEx; exact hEx.2.1
      have hRdEq : e.inst.extractLsb' 7 5 = addr := by rw [hSM.2.1] at hEx; exact hEx.2.2
      have hByp1 : e.ctrl.bypEx = 1#1 := by
        rcases bv1_cases e.ctrl.bypEx with h0 | h1
        · exfalso; exact hNoExUnbyp ⟨hEx.1, hEx.2.1, by rw [hSM.2.2.2.1]; exact h0, hEx.2.2⟩
        · exact h1
      have hNS := hEs.nonSpecMatch hNonSpec
      have hDecP := rv32Decode_bareMMode_props e.inst hNS.2.2.2.2.1
      have hRdNe0 : (e.inst.extractLsb' 7 5).toNat ≠ 0 := fun h0 =>
        hDecP.1 hWe1 (BitVec.eq_of_toNat_eq h0)
      have hAluEq : v.exAluOut = e.wbData := by
        obtain ⟨hM0, hMul0, hDiv0, hShDis⟩ := hDecP.2.1 hWe1 hByp1
        have hExDat := hNS.2.2.2.2.2; dsimp only [InstExecMatchesDatapath] at hExDat
        have hM0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)).ctrl.memEn =
            0#1 := hM0
        have hMul0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)).ctrl.isMul =
            0#1 := hMul0
        simp only [hM0', hMul0', show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hExDat
        have hZP := mkDecExCtrl_zero_projs (DecodeSpecs.rv32DecodeEval e.inst).2.2.2.1
        have hSrcE : v.srcOut = evalQFns AluBranchShift.srcPluginFn
            (0#1, e.rs1Val, e.rs2Val, e.pc, e.inst.extractLsb' 7 25, e.ctrl.src1Ctrl.toQ,
             e.ctrl.src2Ctrl.toQ, e.ctrl.src2ForceZero, e.ctrl.srcLessUns,
             e.ctrl.srcUseSubLess, ()) := by
          rw [v.hDp2.1, hSM.1, hSM.2.1, hSM.2.2.1, hSM.2.2.2.1, hZP.2.2.1, hZP.2.2.2.1,
            hZP.2.2.2.2.1, hZP.2.2.2.2.2.1, hZP.2.2.2.2.2.2.1]
          exact srcPluginFn_eq_of_rsUse e.inst e.pc _ e.rs1Val _ e.rs2Val hNS.2.2.2.2.1
            hSM.2.2.2.2.1 hSM.2.2.2.2.2
        rw [v.hDp2.2.1, hSrcE, hSM.2.2.2.1, hZP.2.2.2.2.2.2.2.1, hZP.2.2.2.2.2.2.2.2.1,
          hExDat.2.1, ← hNS.2.1, ← hNS.2.2.1]
        have hMux : ∀ (shR exD dR : BitVec 32),
            evalQFns AluBranchShift.memResultMuxFn (1#1, ShiftCtrl.disable.toQ, 0#1, 0#1,
              shR, exD, dR, 0#32, ()) = exD := fun _ _ _ => rfl
        have hDiv0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)).ctrl.isDiv =
            0#1 := hDiv0
        have hSh' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)).ctrl.shiftCtrl =
            .disable := hShDis
        rw [hDiv0', hSh']; dsimp only [AluBranchShift.MemResultMuxIn.toQ]
        exact (hMux _ _ _).symm
      simp only [PipeGhost.archReg3, hEG, Option.elim, StageGhostEntry.applyRegs,
        StageGhostEntry.rd, hWe1, ↓reduceIte, regFileWrite, hRdEq]
      have hNe0' : addr.toNat ≠ 0 := hRdEq ▸ hRdNe0
      simp only [and_self, true_and, ↓reduceIte, hAluEq]; split <;> first | rfl | contradiction
  · simp only [hEx, ↓reduceIte]
    have hArch3Eq2 : g.archReg3 rIdx = g.archReg2 rIdx := by
      cases hEG : g.exG with
      | none => simp only [PipeGhost.archReg3, hEG, Option.elim]
      | some e =>
        simp only [PipeGhost.archReg3, hEG, Option.elim, StageGhostEntry.applyRegs]
        have hE1 : (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).valid = 1#1 :=
          hInv.exPresence.mp (by simp only [hEG, Option.isSome_some])
        have hSM := (hInv.stageSpec.exSpec e hEG).stageMatch
        dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
        rcases bv1_cases e.ctrl.rfWe with hW0 | hW1
        · apply regFileWrite_eq_of_ne; right; simp [StageGhostEntry.rd, hW0]
        · apply regFileWrite_eq_of_ne; left
          intro hEq; apply hEx
          refine ⟨hE1, by rw [hSM.2.2.2.1]; exact hW1, ?_⟩
          rw [hSM.2.1]
          have hNat : addr.toNat = (e.inst.extractLsb' 7 5).toNat := by
            have := congrArg Fin.val hEq
            simpa [rIdx, StageGhostEntry.rd, hW1] using this
          exact (BitVec.eq_of_toNat_eq hNat).symm
    rw [hArch3Eq2]
    by_cases hMem : (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).valid = 1#1 ∧
        (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).ctrl.wb.rfWe = 1#1 ∧
        (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).inst.rd = addr
    · simp only [hMem]
      cases hMG : g.memG with
      | none => have := hInv.memPresence.mpr hMem.1; simp [hMG] at this
      | some m =>
        have hMs := hInv.stageSpec.memSpec m hMG
        have hSM := hMs.stageMatch; dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
        have hWe1 : m.ctrl.rfWe = 1#1 := hSM.2.2.2.2.2.2.2.2.2.1.symm.trans hMem.2.1
        have hRdEq : m.inst.extractLsb' 7 5 = addr := hSM.2.2.1.symm.trans hMem.2.2
        have hByp1 : m.ctrl.bypMem = 1#1 := by
          rcases bv1_cases m.ctrl.bypMem with h0 | h1
          · exfalso
            exact hNoMemUnbyp ⟨hMem.1, hMem.2.1, hSM.2.2.2.2.2.2.2.2.2.2.1.trans h0, hMem.2.2⟩
          · exact h1
        have hDecP := rv32Decode_bareMMode_props m.inst hMs.execMatch.1
        have hRdNe0 : (m.inst.extractLsb' 7 5).toNat ≠ 0 := fun h0 =>
          hDecP.1 hWe1 (BitVec.eq_of_toNat_eq h0)
        have hMemEq : v.memRfComb = m.wbData := by
          obtain ⟨hM0, hMul0⟩ := hDecP.2.2.1 hWe1 hByp1
          have hExDat := hMs.execMatch.2; dsimp only [InstExecMatchesDatapath] at hExDat
          have hM0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.memEn =
              0#1 := hM0
          have hMul0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isMul =
              0#1 := hMul0
          simp only [hM0', hMul0', show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hExDat
          rw [v.hDp2.2.2.2.2.2, hMem.1, hSM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hSM.2.2.2.2.2.2.2.2.2.2.2.2.1, hSM.2.2.2.2.2.2.2.2.2.2.2.1,
            hSM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          rcases bv1_cases m.ctrl.isDiv with hDiv0 | hDiv1
          · rw [hDiv0]
            have hMuxEq : ∀ (shC : BitVec 2) (shR exD d1 d2 c1 c2 : BitVec 32),
                evalQFns AluBranchShift.memResultMuxFn (1#1, shC, 0#1, 0#1, shR, exD, d1, c1, ()) =
                evalQFns AluBranchShift.memResultMuxFn (1#1, shC, 0#1, 0#1, shR, exD, d2, c2, ()) :=
              fun _ _ _ _ _ _ _ => rfl
            have hDiv0' :
                (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isDiv =
                0#1 := hDiv0
            rw [hExDat.2.1, hDiv0', ← hMs.rs1Match, ← hMs.rs2Match]
            dsimp only [AluBranchShift.MemResultMuxIn.toQ]
            exact hMuxEq _ _ _ _ _ _ _
          · have hDD1 : (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).divDone = 1#1 := by
              have hH0 : v.arbIn.2.2.2.1.2.1 = 0#1 := by
                rw [hW.memStuckEq] at hMS0
                rcases bv1_cases v.arbIn.2.2.2.1.2.1 with h0 | h1; exact h0
                rw [h1, bv1_one_or] at hMS0; exact absurd hMS0 (by decide)
              have hM1Raw : (cpuStages s.1).2.1.1 = 1#1 := hMem.1
              have hMDivRaw : (cpuStages s.1).2.1.2.2.2.1.2.2.2.1 = 1#1 :=
                hSM.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hDiv1
              rw [v.hArb.2.2.2.2.1, hM1Raw, hMDivRaw] at hH0
              simp only [bv1_one_and] at hH0
              rcases bv1_cases (cpuMulDiv s.1).1.2.2.2.2.1 with h0 | h1
              · rw [h0] at hH0; exact absurd hH0 (by decide)
              · exact h1
            have hMuxDiv : ∀ (shC : BitVec 2) (shR exD dR cR : BitVec 32),
                evalQFns AluBranchShift.memResultMuxFn
                  (1#1, shC, 1#1, 0#1, shR, exD, dR, cR, ()) = dR :=
              fun _ _ _ _ _ => rfl
            rw [hDiv1]; exact (hMuxDiv _ _ _ _ _).trans (hMs.divDoneMatch hDiv1 hDD1)
        simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs,
          StageGhostEntry.rd, hWe1, ↓reduceIte, regFileWrite, hRdEq]
        have hNe0' : addr.toNat ≠ 0 := hRdEq ▸ hRdNe0
        simp only [rIdx, and_self, true_and, ↓reduceIte, hMemEq]
        split <;> first | rfl | contradiction
    · simp only [hMem, ↓reduceIte]
      have hArch2Eq1 : g.archReg2 rIdx = g.archReg1 rIdx := by
        cases hMG : g.memG with
        | none => simp only [PipeGhost.archReg2, hMG, Option.elim]
        | some m =>
          simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs]
          have hM1 : (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).valid = 1#1 :=
            hInv.memPresence.mp (by simp only [hMG, Option.isSome_some])
          have hSM := (hInv.stageSpec.memSpec m hMG).stageMatch
          dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
          rcases bv1_cases m.ctrl.rfWe with hW0 | hW1
          · apply regFileWrite_eq_of_ne; right; simp [StageGhostEntry.rd, hW0]
          · apply regFileWrite_eq_of_ne; left
            intro hEq; apply hMem
            refine ⟨hM1, hSM.2.2.2.2.2.2.2.2.2.1.trans hW1, ?_⟩
            rw [hSM.2.2.1]
            have hNat : addr.toNat = (m.inst.extractLsb' 7 5).toNat := by
              have := congrArg Fin.val hEq
              simpa [rIdx, StageGhostEntry.rd, hW1] using this
            exact (BitVec.eq_of_toNat_eq hNat).symm
      rw [hArch2Eq1]
      by_cases hWb : (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).valid = 1#1 ∧
          (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).ctrl.rfWe = 1#1 ∧
          (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).inst.rd = addr
      · simp only [hWb]
        cases hWG : g.wbG with
        | none => have := hInv.wbPresence.mpr hWb.1; simp [hWG] at this
        | some w =>
          have hWs := hInv.stageSpec.wbSpec w hWG
          have hWe1 : w.ctrl.rfWe = 1#1 := hWs.ctrlMatch.2.2.2.2.2.2.symm.trans hWb.2.1
          have hRdEq : w.inst.extractLsb' 7 5 = addr := hWs.rdMatch.symm.trans hWb.2.2
          have hRdNe0 : (w.inst.extractLsb' 7 5).toNat ≠ 0 := fun h0 =>
            (rv32Decode_bareMMode_props w.inst hWs.execMatch.1).1 hWe1 (BitVec.eq_of_toNat_eq h0)
          have hWbEq := resolveOperand_wb_wbData v hW hRd0 hWS0 hWs hWb.1 hWe1
          simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs,
            StageGhostEntry.rd, hWe1, ↓reduceIte, regFileWrite, hRdEq]
          have hNe0' : addr.toNat ≠ 0 := hRdEq ▸ hRdNe0
          simp only [rIdx, and_self, true_and, ↓reduceIte, hWbEq]
          split <;> first | rfl | contradiction
      · simp only [hWb, ↓reduceIte]
        rw [← hInv.archReg0Eq]
        cases hWG : g.wbG with
        | none => simp only [PipeGhost.archReg1, hWG, Option.elim]; rfl
        | some w =>
          simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
          have hW1 : (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).valid = 1#1 :=
            hInv.wbPresence.mp (by simp only [hWG, Option.isSome_some])
          have hWs := hInv.stageSpec.wbSpec w hWG
          rcases bv1_cases w.ctrl.rfWe with hW0 | hW1'
          · exact (regFileWrite_eq_of_ne _ _ _ _ (Or.inr (by simp [StageGhostEntry.rd, hW0]))).symm
          · symm; apply regFileWrite_eq_of_ne; left
            intro hEq; apply hWb
            refine ⟨hW1, hWs.ctrlMatch.2.2.2.2.2.2.trans hW1', ?_⟩
            have hRdW : (StageRegs.WbStageRec.ofQ (cpuStages s.1).2.2.1).inst.rd =
                w.inst.extractLsb' 7 5 := hWs.rdMatch
            rw [hRdW]
            have hNat : addr.toNat = (w.inst.extractLsb' 7 5).toNat := by
              have := congrArg Fin.val hEq
              simpa [rIdx, StageGhostEntry.rd, hW1'] using this
            exact (BitVec.eq_of_toNat_eq hNat).symm

public section

/-- Execute stage specification preservation across 1 live `CoreBusStep`. -/
theorem exStageSpec_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hStep : CoreBusStep s env inp s' env') (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g) (hBare' : CoreBareMModeInv s')
    (hCodeEq : env'.codeMem = env.codeMem)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) :
    let g' := nextPipeGhost v g
    let isSpec' : Bool :=
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid == 1#1) &&
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.branchDo == 1#1)
    ∀ e', g'.exG = some e' → ExStageSpec s' env' e' g'.archReg2 g'.archMem2 isSpec' := by
  have hPres := pipeGhost_presence_and_arch_preserve hInv hStep hNoRst hDbgIdle hSide hBare' v hW
  have hStg := hW.stageRegsNext hInv.bareMMode.excValidsZero
  dsimp only
  intro e' hEG'
  change (nextPipeGhost v g).exG = some e' at hEG'
  dsimp only [nextPipeGhost] at hEG'
  rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
  · -- Case 1: `exStuck = 0#1`, decode issues `mkDecodeGhostEntry` into `ex'`
    simp only [hES0, ↓reduceIte] at hEG'
    have hDM : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1 := by
      by_cases h : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1
      · exact h
      · simp [h] at hEG'
    simp only [hDM.1, hDM.2, and_self, ↓reduceIte, Option.some.injEq] at hEG'
    have hDecRem0 : v.arbOut.1.2.1 = 0#1 := (hW.decMovProps.1 hDM.2).2.2
    have hDecSelf0 : v.arbIn.2.1.2.1 = 0#1 := (hW.decMovProps.1 hDM.2).1
    have hExRem0 : v.arbOut.2.1.2.1 = 0#1 := hW.exRemEq.trans (hW.decRemEq.symm.trans hDecRem0)
    have hArch := hPres.2.2.2.2.2.2.2.2.2.1 hES0 hExRem0
    have hSH : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 :=
      (bv1_and_eq_one_iff _ _).mp (hW.stitchV ▸ hDM.1)
    have hImg := hSide.decInImg hSH.1 hSH.2
    have hAcc := hSide.decAccessOk hSH.1 hSH.2
    have hInstEq : v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData) :=
      hW.stitchInst hDM.1
    have hHz0 : v.rs1Res.1 = 0#1 ∧ v.rs2Res.1 = 0#1 := by
      constructor
      · rcases bv1_cases v.rs1Res.1 with h0 | h1; exact h0
        exact absurd ((v.hArb.2.1 hDM.1 (Or.inl h1)).symm.trans hDecSelf0) (by decide)
      · rcases bv1_cases v.rs2Res.1 with h0 | h1; exact h0
        exact absurd ((v.hArb.2.1 hDM.1 (Or.inr h1)).symm.trans hDecSelf0) (by decide)
    have hDecEq : v.dec = DecodeSpecs.rv32DecodeEval v.stitch.2.2.2.2.2.2.2.1 :=
      v.hW2.2.2.2.2.2.1
    have hRs1Eq : (DecodeSpecs.rv32DecodeEval v.stitch.2.2.2.2.2.2.2.1).2.1 = 1#1 →
        v.rs1Res.2.1 = g.archReg3 ⟨(v.stitch.2.2.2.2.2.2.2.1.extractLsb' 15 5).toNat,
          (v.stitch.2.2.2.2.2.2.2.1.extractLsb' 15 5).isLt⟩ := fun hU1 => by
      have hR1 := hHz0.1; rw [v.hResOp.1, hDecEq, hU1] at hR1
      have hNoUnbyp1 := resolveOperand_noUnbyp_of_noHazard _ _ _ _ _ hR1
      rw [v.hResOp.1]
      exact resolveOperand_eq_archReg3 hInv hAux v hW hES0 hExRem0 v.dec.2.1
        (v.stitch.2.2.2.2.2.2.2.1.extractLsb' 15 5) hNoUnbyp1.1 hNoUnbyp1.2
    have hRs2Eq : (DecodeSpecs.rv32DecodeEval v.stitch.2.2.2.2.2.2.2.1).2.2.1 = 1#1 →
        v.rs2Res.2.1 = g.archReg3 ⟨(v.stitch.2.2.2.2.2.2.2.1.extractLsb' 20 5).toNat,
          (v.stitch.2.2.2.2.2.2.2.1.extractLsb' 20 5).isLt⟩ := fun hU2 => by
      have hR2 := hHz0.2; rw [v.hResOp.2, hDecEq, hU2] at hR2
      have hNoUnbyp2 := resolveOperand_noUnbyp_of_noHazard _ _ _ _ _ hR2
      rw [v.hResOp.2]
      exact resolveOperand_eq_archReg3 hInv hAux v hW hES0 hExRem0 v.dec.2.2.1
        (v.stitch.2.2.2.2.2.2.2.1.extractLsb' 20 5) hNoUnbyp2.1 hNoUnbyp2.2
    have hExNext := hStg.2.1 hES0
    have hMk := mkDecodeGhostEntry_execMatch (cpuDecomp s.1).1 v.stitch.2.2.2.2.2.2.2.1
      g.archReg3 g.archMem3 hImg.1 (hInstEq ▸ hImg.2.2) (hInstEq ▸ hAcc)
    subst hEG'
    refine ⟨by rw [hCodeEq, hInstEq]; exact hImg.2.1, hImg.1, ?_, fun _ => ?_⟩
    · dsimp only
      rw [hExNext.1, hExNext.2.1, hExNext.2.2.1, hExNext.2.2.2.1, hExNext.2.2.2.2.1,
        hExNext.2.2.2.2.2,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).decodePc = (cpuDecomp s.1).1 from
          v.hStages.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).decodeInst = v.stitch.2.2.2.2.2.2.2.1 from
          v.hStages.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).decodeIsRvc = v.stitch.2.2.2.2.2.2.1 from
          v.hStages.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).decodeCtrl =
            StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
              (fn := QType.interpFn) (.const v.dec.2.2.2.1) (.const 0#1)).interp from
          congrArg StageRegs.ExCtrlRec.ofQ (v.hStages.2.2.2.2.1 hW.dbgCtrl0),
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).decodeRs1 = v.rs1Res.2.1 from
          v.hStages.2.2.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).decodeRs2 = v.rs2Res.2.1 from
          v.hStages.2.2.2.2.2.2.1,
        hW.stitchRvc0 hDM.1, hDecEq]
      exact ⟨rfl, rfl, rfl, rfl, hRs1Eq, hRs2Eq⟩
    · rw [hArch.1, hArch.2]
      exact ⟨hMk.1, rfl, rfl, rfl, hMk.2⟩
  · -- Case 2: `exStuck = 1#1`, `ex` holds `g.exG`
    simp only [hES1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hEG'
    have hER0 : v.arbOut.2.1.2.1 = 0#1 := by
      rcases bv1_cases v.arbOut.2.1.2.1 with h0 | h1; exact h0; simp [h1] at hEG'
    simp only [hER0, ↓reduceIte] at hEG'
    have hHold := hPres.2.2.2.2.2.2.2.2.2.2 hES1 hER0
    have hEs := hInv.stageSpec.exSpec e' hEG'
    have hExNext := hStg.2.2.1 hES1
    have hRd0 : v.wbCommit.2.1 = 0#1 := by
      rw [hW.exRemEq] at hER0
      rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
      rw [h1, bv1_one_or] at hER0; exact absurd hER0 (by decide)
    have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
      rw [hW.exRemEq, hRd0, bv1_zero_or] at hER0; exact hER0
    have hNonSpec : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
      rcases bv1_cases (cpuStages s.1).2.1.1 with h0 | h1
      · simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, h0]
      · rw [h1, bv1_one_and] at hMB0
        simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hMB0]
    refine ⟨hCodeEq.symm ▸ hEs.fetchedCode, hEs.pcAligned,
      by dsimp only; rw [hExNext.1, hExNext.2.1, hExNext.2.2.1, hExNext.2.2.2.1,
           hExNext.2.2.2.2.1, hExNext.2.2.2.2.2]; exact hEs.stageMatch,
      fun _ => by rw [hHold.1, hHold.2.1]; exact hEs.nonSpecMatch hNonSpec⟩

/-! ## 2. PC-Chain & `absPcEq` Preservation (`pipePcChainInv_preserve`, `absPcEq_preserve`) -/

end

private theorem decompNext_pc_val (decSt : Fetch.DecompState.interp) (rv : BitVec 32)
    (dIn : Fetch.DecompStepIn.interp) :
    (Fetch.DecompStateRec.ofQ (Fetch.qDecompStep.stepFn decSt (0#1, rv, dIn, ())).1).decodePc =
      if ((dIn.2.2.2.2.2.1 &&& (BitVec.ofBool (dIn.2.1 == 0#1) ||| dIn.2.2.1)) != 0#1) = true
      then dIn.2.2.2.2.2.2.1
      else if ((dIn.2.2.2.2.1 &&&
        BitVec.ofBool (dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1)) != 0#1) = true
      then decSt.1 + (if (dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 != 0#1) = true then 2#32 else 4#32)
      else decSt.1 := rfl

private theorem jumpArb_full_spec {st : CpuAclkState.interp} {inp : CpuAclkIn.interp}
    {cpuN : CpuAclkState.interp} {coreO : VexCoreOut.interp}
    (v : PipeFullViewAt st inp cpuN coreO) :
    v.jumpOut.1 = (v.jumpIn.1.1 ||| (v.jumpIn.2.1.1 |||
      (v.jumpIn.2.2.1.1 ||| (v.jumpIn.2.2.2.1.1 ||| v.jumpIn.2.2.2.2.1.1)))) ∧
    v.jumpOut.2.1 =
      if (v.jumpIn.1.1 != 0#1) = true then v.jumpIn.1.2.1
      else if (v.jumpIn.2.1.1 != 0#1) = true then v.jumpIn.2.1.2.1
      else if (v.jumpIn.2.2.1.1 != 0#1) = true then v.jumpIn.2.2.1.2.1
      else if (v.jumpIn.2.2.2.1.1 != 0#1) = true then v.jumpIn.2.2.2.1.2.1
      else v.jumpIn.2.2.2.2.1.2.1 := by
  rw [v.hJmp.1]; rcases v.jumpIn with ⟨⟨a1, a2, ⟨⟩⟩, ⟨b1, b2, ⟨⟩⟩, ⟨c1, c2, ⟨⟩⟩,
    ⟨d1, d2, ⟨⟩⟩, ⟨e1, e2, ⟨⟩⟩, ⟨⟩⟩
  exact ⟨rfl, rfl⟩

public section

/-- `PipePcChainInv` preservation across 1 live `CoreBusStep`. -/
theorem pipePcChainInv_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (_hAux : PipeAuxInv s g)
    (_hNoRst : qget(inp.rst) = 0#1) (_hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (_hSide : PipeStepSideConds s env g)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) :
    PipePcChainInv s' (nextPipeGhost v g) := by
  have hJp := jumpArb_full_spec v
  have hStg := hW.stageRegsNext hInv.bareMMode.excValidsZero
  have hDecPc' : (Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)).decodePc =
      if ((v.jumpOut.1 &&& (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) ||| v.arbOut.1.2.1)) != 0#1)
        = true then v.jumpOut.2.1
      else if ((v.arbOut.1.2.2.2.2.2.1 &&& BitVec.ofBool (v.stitch.2.2.2.2.1 == 0#1)) != 0#1) = true
      then (cpuDecomp s.1).1 + (if (v.stitch.2.2.2.2.2.2.1 != 0#1) = true then 2#32 else 4#32)
      else (cpuDecomp s.1).1 := by
    rw [v.hDecomp.1, hW.effRst0, decompNext_pc_val, v.hDecomp.2.1, v.hDecomp.2.2.1,
      v.hDecomp.2.2.2.1, v.hDecomp.2.2.2.2.1, v.hDecomp.2.2.2.2.2.1, v.hDecomp.2.2.2.2.2.2.1,
      v.hDecomp.2.2.2.2.2.2.2]
  have hInj0 : v.stitch.2.2.2.2.1 = 0#1 := hW.stitchInj0
  -- Helper: when `wbRedo = 0`, `memBranch = 0`, and `decode` does NOT fire,
  -- `decodePc'` is unchanged!
  have hDecPcHold : v.wbCommit.2.1 = 0#1 →
      ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 →
      (v.stitch.2.2.2.2.2.1 &&& v.arbOut.1.2.2.2.2.1) = 0#1 →
      (Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)).decodePc = (cpuDecomp s.1).1 := by
    intro hRd0 hMB0 hNF
    have hA := fourStageArb_props v.arbIn; rw [← v.hArb.1] at hA
    have hDR0 : v.arbOut.1.2.1 = 0#1 := by rw [hW.decRemEq, hRd0, hMB0]; decide
    have hFire0 : v.arbOut.1.2.2.2.2.2.1 = 0#1 := by
      rw [hA.2.2.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.1]; exact hNF
    have hJmpCond0 : (v.jumpOut.1 &&&
        (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) ||| v.arbOut.1.2.1)) = 0#1 := by
      rw [hDR0, bv1_or_zero, hJp.1, v.hJmp.2.2.1, hRd0, hW.csrJmp0, v.hJmp.2.2.2.2.1, hMB0,
        hW.exJmp0, v.hJmp.2.2.2.2.2.2.1]
      simp only [bv1_zero_or]
      rcases bv1_cases v.stitch.2.2.2.2.2.1 with hDV0 | hDV1
      · rw [hDV0]; simp
      · rw [hDV1, bv1_one_and] at hNF
        have hDSt1 : v.arbOut.1.2.2.2.1 = 1#1 := by
          rw [hA.2.2.2.2.2.2.2.2.2.1, hDR0] at hNF
          rcases bv1_cases v.arbOut.1.2.2.2.1 with h0 | h1
          · rw [h0] at hNF; exact absurd hNF (by decide)
          · exact h1
        rw [hDSt1]; simp
    rw [hDecPc', hJmpCond0, hFire0]; simp
  -- Helper: when `wbRedo = 0`, `memBranch = 0`, and `decode` fires (`decValid = 1 ∧ decMov = 1`),
  -- `decodePc' = btfnPredNextPc decodePc inst`!
  have hDecPcFire : v.wbCommit.2.1 = 0#1 →
      ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 →
      v.stitch.2.2.2.2.2.1 = 1#1 → v.arbOut.1.2.2.2.2.1 = 1#1 →
      (Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)).decodePc =
        btfnPredNextPc (cpuDecomp s.1).1 v.stitch.2.2.2.2.2.2.2.1 := by
    intro hRd0 hMB0 hDV1 hDM1
    have hA := fourStageArb_props v.arbIn; rw [← v.hArb.1] at hA
    have hDR0 : v.arbOut.1.2.1 = 0#1 := by rw [hW.decRemEq, hRd0, hMB0]; decide
    have hDSt0 : v.arbOut.1.2.2.2.1 = 0#1 := by
      rw [hA.2.2.2.2.2.2.2.2.2.1] at hDM1
      exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hDM1).1)
    have hFire1 : v.arbOut.1.2.2.2.2.2.1 = 1#1 := by
      rw [hA.2.2.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.1, hDV1, hDM1]; decide
    rw [hDecPc', hDR0, hDSt0, hFire1, hInj0, hW.stitchRvc0 hDV1]
    rw [hJp.1, hJp.2, v.hJmp.2.2.1, hRd0, hW.csrJmp0, v.hJmp.2.2.2.2.1, hMB0, hW.exJmp0,
      v.hJmp.2.2.2.2.2.2.1, v.hJmp.2.2.2.2.2.2.2, hDV1]
    simp only [bv1_zero_or, bv1_one_and, bv1_or_zero, bv1_and_one,
      show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
      show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, show (1#1 != 0#1) = true by decide]
    unfold btfnPredNextPc
    have hDecEq : v.dec = DecodeSpecs.rv32DecodeEval v.stitch.2.2.2.2.2.2.2.1 :=
      v.hW2.2.2.2.2.2.1
    rw [← hDecEq]
    dsimp only
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ v.dec).ctrl.predBranched with hP0 | hP1
    · have hPR : v.dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 := hP0
      rw [hP0, hPR]; simp
    · have hPR : v.dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 := hP1
      rw [hP1, hPR]
      simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
      have hJmpSel : ∀ (bc : BitVec 2) (a b : BitVec 32),
          (if (BitVec.ofBool (asBv2 bc == BranchCtrl.jal.toQ) != 0#1) = true then a else b) =
          (if BranchCtrl.ofQ bc = BranchCtrl.jal then a else b) := fun bc _ _ => by
        rcases bv2_cases bc with rfl | rfl | rfl | rfl <;> rfl
      exact congrArg ((cpuDecomp s.1).1 + ·) (hJmpSel _ _ _)
  -- Helper: when `wbRedo = 0` and `memBranch = 1`, `decodePc' = m.nextPc`!
  have hDecPcBranch : ∀ m, g.memG = some m → v.wbCommit.2.1 = 0#1 →
      (cpuStages s.1).2.1.2.2.2.2.2.1 = 1#1 →
      (Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)).decodePc = m.nextPc := by
    intro m hMG hRd0 hBD1
    have hM1 : (cpuStages s.1).2.1.1 = 1#1 := hInv.memPresence.mp (by simp [hMG])
    have hMB1 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 1#1 := by
      rw [hM1, hBD1]; decide
    have hDR1 : v.arbOut.1.2.1 = 1#1 := by rw [hW.decRemEq, hRd0, hMB1]; decide
    rw [hDecPc', hDR1, hJp.1, hJp.2, v.hJmp.2.2.1, hRd0, hW.csrJmp0, v.hJmp.2.2.2.2.1, hMB1]
    simp only [bv1_one_or, bv1_or_one, bv1_one_and,
      show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact (hInv.stageSpec.memSpec m hMG).stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hBD1
  -- Now prove the 3 fields of `PipePcChainInv s' (nextPipeGhost v g)`!
  have hOld := hInv.stageSpec.pcChain
  constructor
  · -- (1) `wbToNext`
    intro w' hWG'
    change (nextPipeGhost v g).wbG = some w' at hWG'
    dsimp only [nextPipeGhost] at hWG'
    rcases bv1_cases v.arbOut.2.2.2.1.2.2.2.1 with hWS0 | hWS1
    · -- `wbStuck = 0`: `w'` came from `g.memG` (`memStuck = 0, wbRedo = 0`)
      simp only [hWS0, ↓reduceIte] at hWG'
      have hMM1 : v.arbOut.2.2.1.2.2.2.2.1 = 1#1 := by
        rcases bv1_cases v.arbOut.2.2.1.2.2.2.2.1 with h0 | h1; · simp [h0] at hWG'
        · exact h1
      simp only [hMM1, ↓reduceIte] at hWG'
      have hMS0 : v.arbOut.2.2.1.2.2.2.1 = 0#1 := by
        rw [hW.memMovEq] at hMM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hMM1).1)
      have hRd0 : v.wbCommit.2.1 = 0#1 := by
        rw [hW.memMovEq] at hMM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hMM1).2)
      rcases bv1_cases (cpuStages s.1).2.1.2.2.2.2.2.1 with hBD0 | hBD1
      · -- `mem.branchDo = 0`: `memToNext` applies!
        have hM2N := hOld.memToNext w' hWG' hBD0
        have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
          rw [hBD0, bv1_and_zero]
        have hER0 : v.arbOut.2.1.2.1 = 0#1 := by rw [hW.exRemEq, hRd0, hMB0]; decide
        dsimp only [nextPipeGhost]
        simp only [hMS0, ↓reduceIte]
        rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
        · have hEM1 : v.arbOut.2.1.2.2.2.2.1 = 1#1 := by rw [hW.exMovEq, hES0, hER0]; decide
          simp only [hEM1, hES0, ↓reduceIte]
          cases hEG : g.exG with
          | some e => rw [hEG] at hM2N; exact hM2N
          | none =>
            rw [hEG] at hM2N
            rcases bv1_cases (v.stitch.2.2.2.2.2.1 &&& v.arbOut.1.2.2.2.2.1) with hNF | hF
            · have hN : ¬(v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1) := fun ⟨a, b⟩ =>
                by rw [a, b] at hNF; exact absurd hNF (by decide)
              simp only [hN, ↓reduceIte]; rw [hDecPcHold hRd0 hMB0 hNF]; exact hM2N
            · obtain ⟨hDV1, hDM1⟩ := (bv1_and_eq_one_iff _ _).mp hF
              simp only [hDV1, hDM1, and_self, ↓reduceIte]; exact hM2N
        · have hEM0 : v.arbOut.2.1.2.2.2.2.1 = 0#1 := by rw [hW.exMovEq, hES1]; simp
          simp only [hEM0, hES1, hER0, show (0#1 : BitVec 1) ≠ 1#1 by decide,
            show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte]
          cases hEG : g.exG with
          | some e => rw [hEG] at hM2N; exact hM2N
          | none =>
            rw [hEG] at hM2N
            have hDM0 : v.arbOut.1.2.2.2.2.1 = 0#1 := hW.decMovProps.2.1 hES1
            rw [hDecPcHold hRd0 hMB0 (by rw [hDM0, bv1_and_zero])]; exact hM2N
      · -- `mem.branchDo = 1`: `ex` and `decode` are flushed, `decodePc' = w'.nextPc`!
        have hM1 : (cpuStages s.1).2.1.1 = 1#1 := hInv.memPresence.mp (by simp [hWG'])
        have hMB1 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 1#1 := by
          rw [hM1, hBD1]; decide
        have hER1 : v.arbOut.2.1.2.1 = 1#1 := by rw [hW.exRemEq, hRd0, hMB1]; decide
        have hDR1 : v.arbOut.1.2.1 = 1#1 := by rw [hW.decRemEq, hRd0, hMB1]; decide
        have hEM0 : v.arbOut.2.1.2.2.2.2.1 = 0#1 := by rw [hW.exMovEq, hER1]; simp
        have hDM0 : v.arbOut.1.2.2.2.2.1 = 0#1 := hW.decMovProps.2.2 hDR1
        dsimp only [nextPipeGhost]
        simp only [hMS0, hEM0, hER1, hDM0, show (0#1 : BitVec 1) ≠ 1#1 by decide,
          show (1#1 : BitVec 1) ≠ 0#1 by decide, and_false, ↓reduceIte]
        rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
        · simp only [hES0, ↓reduceIte]; exact hDecPcBranch w' hWG' hRd0 hBD1
        · simp only [hES1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte]
          exact hDecPcBranch w' hWG' hRd0 hBD1
    · -- `wbStuck = 1`: `wb` holds `w'` (`wbRem = 0`, `memStuck = 1`, `exStuck = 1`, `wbRedo = 0`)
      simp only [hWS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hWG'
      have hWR0 : v.arbOut.2.2.2.1.2.1 = 0#1 := by
        rcases bv1_cases v.arbOut.2.2.2.1.2.1 with h0 | h1; exact h0; simp [h1] at hWG'
      simp only [hWR0, ↓reduceIte] at hWG'
      have hRd0 : v.wbCommit.2.1 = 0#1 := hW.wbRemEq.symm.trans hWR0
      have hMS1 : v.arbOut.2.2.1.2.2.2.1 = 1#1 := by
        rw [hW.memStuckEq, ← hW.wbStuckEq, hWS1, bv1_or_one]
      have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := hW.memRemEq.trans hRd0
      have hES1 : v.arbOut.2.1.2.2.2.1 = 1#1 := by rw [hW.exStuckEq, hMS1, bv1_or_one]
      have hW2N := hOld.wbToNext w' hWG'
      dsimp only [nextPipeGhost]
      simp only [hMS1, hMR0, hES1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte]
      cases hMG : g.memG with
      | some m => rw [hMG] at hW2N; exact hW2N
      | none =>
        rw [hMG] at hW2N
        have hM0 : (cpuStages s.1).2.1.1 = 0#1 := by
          rcases bv1_cases (cpuStages s.1).2.1.1 with h0 | h1; exact h0
          have := hInv.memPresence.mpr h1; simp [hMG] at this
        have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
          rw [hM0, bv1_zero_and]
        have hER0 : v.arbOut.2.1.2.1 = 0#1 := by rw [hW.exRemEq, hRd0, hMB0]; decide
        simp only [hER0, ↓reduceIte]
        cases hEG : g.exG with
        | some e => rw [hEG] at hW2N; exact hW2N
        | none =>
          rw [hEG] at hW2N
          have hDM0 : v.arbOut.1.2.2.2.2.1 = 0#1 := hW.decMovProps.2.1 hES1
          rw [hDecPcHold hRd0 hMB0 (by rw [hDM0, bv1_and_zero])]; exact hW2N
  · -- (2) `memToNext`
    intro m' hMG' hBD0'
    change (nextPipeGhost v g).memG = some m' at hMG'
    dsimp only [nextPipeGhost] at hMG'
    rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
    · -- `memStuck = 0`: `m'` came from non-speculative `g.exG`
      simp only [hMS0, ↓reduceIte] at hMG'
      have hEM1 : v.arbOut.2.1.2.2.2.2.1 = 1#1 := by
        rcases bv1_cases v.arbOut.2.1.2.2.2.2.1 with h0 | h1; · simp [h0] at hMG'
        · exact h1
      simp only [hEM1, ↓reduceIte] at hMG'
      have hES0 : v.arbOut.2.1.2.2.2.1 = 0#1 := by
        rw [hW.exMovEq] at hEM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).1)
      have hER0 : v.arbOut.2.1.2.1 = 0#1 := by
        rw [hW.exMovEq] at hEM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).2)
      have hRd0 : v.wbCommit.2.1 = 0#1 := by
        rw [hW.exRemEq] at hER0
        rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
        rw [h1, bv1_one_or] at hER0; exact absurd hER0 (by decide)
      have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
        rw [hW.exRemEq, hRd0, bv1_zero_or] at hER0; exact hER0
      have hNotMB : ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) := fun ⟨a, b⟩ => by
        change (cpuStages s.1).2.1.1 = 1#1 at a; change (cpuStages s.1).2.1.2.2.2.2.2.1 = 1#1 at b
        rw [a, b] at hMB0; exact absurd hMB0 (by decide)
      have hE2D := hOld.exToDec m' hMG' hNotMB
      -- Since `mem'.branchDo = 0`, `branchUnit_pred_spec.2` gives
      -- `btfnPredNextPc m'.pc m'.inst = m'.nextPc`!
      have hNonSpec : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
          ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
        rcases bv1_cases (cpuStages s.1).2.1.1 with h0 | h1
        · simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, h0]
        · rw [h1, bv1_one_and] at hMB0
          simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hMB0]
      have hEs := hInv.stageSpec.exSpec m' hMG'
      have hNS := hEs.nonSpecMatch hNonSpec
      have hSM := hEs.stageMatch
      have hBr0 : (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
          (m'.ctrl.branchCtrl.toQ, m'.ctrl.predBranched, 0#1, m'.rs1Val, m'.pc.extractLsb' 1 31,
           m'.inst.extractLsb' 7 25,
           evalQFns AluBranchShift.srcPluginFn (0#1, m'.rs1Val, m'.rs2Val, m'.pc,
             m'.inst.extractLsb' 7 25, m'.ctrl.src1Ctrl.toQ, m'.ctrl.src2Ctrl.toQ,
             m'.ctrl.src2ForceZero, m'.ctrl.srcLessUns, m'.ctrl.srcUseSubLess, ()), ()))).branchDo =
          0#1 := by
        have hMemN := hStg.2.2.2.2.1 hMS0
        obtain ⟨_, _, hS1C, hS2C, hS2Z, hSLU, hSUS, _, _, hBrC, hPrC, _⟩ :=
          mkDecExCtrl_zero_projs (DecodeSpecs.rv32DecodeEval m'.inst).2.2.2.1
        dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
        have hSrcM : v.srcOut = evalQFns AluBranchShift.srcPluginFn
            (0#1, m'.rs1Val, m'.rs2Val, m'.pc, m'.inst.extractLsb' 7 25, m'.ctrl.src1Ctrl.toQ,
             m'.ctrl.src2Ctrl.toQ, m'.ctrl.src2ForceZero, m'.ctrl.srcLessUns,
             m'.ctrl.srcUseSubLess, ()) := by
          rw [v.hDp2.1, hSM.1, hSM.2.1, hSM.2.2.1, hSM.2.2.2.1, hS1C, hS2C, hS2Z, hSLU, hSUS]
          exact srcPluginFn_eq_of_rsUse m'.inst m'.pc _ m'.rs1Val _ m'.rs2Val hNS.2.2.2.2.1
            hSM.2.2.2.2.1 hSM.2.2.2.2.2
        have hBrM : v.exBrOut = evalQFns AluBranchShift.branchUnitFn
            (m'.ctrl.branchCtrl.toQ, m'.ctrl.predBranched, 0#1, m'.rs1Val,
             m'.pc.extractLsb' 1 31, m'.inst.extractLsb' 7 25, v.srcOut, ()) := by
          rw [v.hDp2.2.2.1, hSM.1, hSM.2.1, hSM.2.2.1, hSM.2.2.2.1, hBrC, hPrC]
          exact branchUnitFn_eq_of_rs1Use m'.inst (m'.pc.extractLsb' 1 31) _ m'.rs1Val v.srcOut
            hNS.2.2.2.2.1 hSM.2.2.2.2.1
        rw [hMemN.2.2.2.2.2.1,
          show (StageRegs.StageDatapathInRec.ofQ v.stgDp).exBranchDo = v.exBrOut.1 from
            v.hStages.2.2.2.2.2.2.2.2.1, hBrM, hSrcM] at hBD0'
        exact hBD0'
      have hPredEqNext : btfnPredNextPc m'.pc m'.inst = m'.nextPc := by
        have hBrP := branchUnit_pred_spec m'.pc m'.inst m'.rs1Val
          (evalQFns AluBranchShift.srcPluginFn (0#1, m'.rs1Val, m'.rs2Val, m'.pc,
            m'.inst.extractLsb' 7 25, m'.ctrl.src1Ctrl.toQ, m'.ctrl.src2Ctrl.toQ,
            m'.ctrl.src2ForceZero, m'.ctrl.srcLessUns, m'.ctrl.srcUseSubLess, ()))
          hNS.2.2.2.2.1 hEs.pcAligned
        have hExDat := hNS.2.2.2.2.2; dsimp only [InstExecMatchesDatapath] at hExDat
        rcases bv1_cases m'.ctrl.memEn with hM0 | hM1
        · have hM0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m'.inst)).ctrl.memEn =
              0#1 := hM0
          simp only [hM0', show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hExDat hBrP
          rw [hExDat.2.2.1, ← hNS.2.1, ← hNS.2.2.1]; exact hBrP.2 hBr0
        · have hM1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m'.inst)).ctrl.memEn =
              1#1 := hM1
          simp only [hM1', ↓reduceIte] at hExDat
          have hDecP := rv32Decode_bareMMode_props m'.inst hNS.2.2.2.2.1
          have hPr0 : m'.ctrl.predBranched = 0#1 := by
            rcases bv1_cases m'.ctrl.predBranched with h0 | h1; exact h0
            exact absurd ((hDecP.2.2.2.2.2.2 h1).1.symm.trans hM1) (by decide)
          have hPr0' :
              (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m'.inst)).ctrl.predBranched =
              0#1 := hPr0
          rw [hExDat.2.2.1]; unfold btfnPredNextPc; simp [hPr0']
      have hDecEqNext : (cpuDecomp s.1).1 = m'.nextPc := hE2D.trans hPredEqNext
      dsimp only [nextPipeGhost]
      simp only [hES0, ↓reduceIte]
      rcases bv1_cases (v.stitch.2.2.2.2.2.1 &&& v.arbOut.1.2.2.2.2.1) with hNF | hF
      · have hN : ¬(v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1) := fun ⟨a, b⟩ =>
          by rw [a, b] at hNF; exact absurd hNF (by decide)
        simp only [hN, ↓reduceIte]; rw [hDecPcHold hRd0 hMB0 hNF]; exact hDecEqNext
      · obtain ⟨hDV1, hDM1⟩ := (bv1_and_eq_one_iff _ _).mp hF
        simp only [hDV1, hDM1, and_self, ↓reduceIte]; exact hDecEqNext
    · -- `memStuck = 1`: `mem` holds `m'` (`memRem = 0`, `exStuck = 1`, `wbRedo = 0`)
      simp only [hMS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hMG'
      have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := by
        rcases bv1_cases v.arbOut.2.2.1.2.1 with h0 | h1; exact h0; simp [h1] at hMG'
      simp only [hMR0, ↓reduceIte] at hMG'
      have hRd0 : v.wbCommit.2.1 = 0#1 := hW.memRemEq.symm.trans hMR0
      have hES1 : v.arbOut.2.1.2.2.2.1 = 1#1 := by rw [hW.exStuckEq, hMS1, bv1_or_one]
      have hBD0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
        have hMemN := hStg.2.2.2.2.2.1 hMS1
        rw [hMemN.2.2.2.2.1] at hBD0'; exact hBD0'
      have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
        change (cpuStages s.1).2.1.2.2.2.2.2.1 = 0#1 at hBD0; rw [hBD0, bv1_and_zero]
      have hER0 : v.arbOut.2.1.2.1 = 0#1 := by rw [hW.exRemEq, hRd0, hMB0]; decide
      have hM2N := hOld.memToNext m' hMG' hBD0
      dsimp only [nextPipeGhost]
      simp only [hES1, hER0, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte]
      cases hEG : g.exG with
      | some e => rw [hEG] at hM2N; exact hM2N
      | none =>
        rw [hEG] at hM2N
        have hDM0 : v.arbOut.1.2.2.2.2.1 = 0#1 := hW.decMovProps.2.1 hES1
        rw [hDecPcHold hRd0 hMB0 (by rw [hDM0, bv1_and_zero])]; exact hM2N
  · -- (3) `exToDec`
    intro e' hEG' _
    change (nextPipeGhost v g).exG = some e' at hEG'
    dsimp only [nextPipeGhost] at hEG'
    rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
    · -- `exStuck = 0`: decode issued `e'`
      simp only [hES0, ↓reduceIte] at hEG'
      have hDM : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1 := by
        by_cases h : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1
        · exact h
        · simp [h] at hEG'
      simp only [hDM.1, hDM.2, and_self, ↓reduceIte, Option.some.injEq] at hEG'
      have hDR0 : v.arbOut.1.2.1 = 0#1 := (hW.decMovProps.1 hDM.2).2.2
      have hRd0 : v.wbCommit.2.1 = 0#1 := by
        rw [hW.decRemEq] at hDR0
        rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
        rw [h1, bv1_one_or] at hDR0; exact absurd hDR0 (by decide)
      have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
        rw [hW.decRemEq, hRd0, bv1_zero_or] at hDR0; exact hDR0
      subst hEG'
      exact hDecPcFire hRd0 hMB0 hDM.1 hDM.2
    · -- `exStuck = 1`: `ex` holds `e'`
      simp only [hES1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hEG'
      have hER0 : v.arbOut.2.1.2.1 = 0#1 := by
        rcases bv1_cases v.arbOut.2.1.2.1 with h0 | h1; exact h0; simp [h1] at hEG'
      simp only [hER0, ↓reduceIte] at hEG'
      have hRd0 : v.wbCommit.2.1 = 0#1 := by
        rw [hW.exRemEq] at hER0
        rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
        rw [h1, bv1_one_or] at hER0; exact absurd hER0 (by decide)
      have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
        rw [hW.exRemEq, hRd0, bv1_zero_or] at hER0; exact hER0
      have hNotMB : ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) := fun ⟨a, b⟩ => by
        change (cpuStages s.1).2.1.1 = 1#1 at a; change (cpuStages s.1).2.1.2.2.2.2.2.1 = 1#1 at b
        rw [a, b] at hMB0; exact absurd hMB0 (by decide)
      have hDM0 : v.arbOut.1.2.2.2.2.1 = 0#1 := hW.decMovProps.2.1 hES1
      rw [hDecPcHold hRd0 hMB0 (by rw [hDM0, bv1_and_zero])]
      exact hOld.exToDec e' hEG' hNotMB

/-- `absPc s'.1 = ghostOldestPc s' g'` follows directly from `CoreBareMModeInv`, stage presence,
and stage PC matches! -/
theorem absPcEq_preserve (s' : CoreBridge.CoreWithRams) (env' : Bao1xBusEnvState) (g' : PipeGhost)
    (hBare' : CoreBareMModeInv s')
    (hWbP : g'.wbG.isSome ↔ (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb.valid = 1#1)
    (hMemP : g'.memG.isSome ↔ (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid = 1#1)
    (hExP : g'.exG.isSome ↔ (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.valid = 1#1)
    (hSpec : PipeStageSpec s' env' g') :
    absPc s'.1 = ghostOldestPc s' g' := by
  rw [absPc_of_bareMMode s' hBare']; unfold ghostOldestPc
  cases hW : g'.wbG with
  | some w =>
    have h1 := hWbP.mp (by simp [hW]); simp only [h1, ↓reduceIte]
    exact (hSpec.wbSpec w hW).pcMatch
  | none =>
    have h0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb.valid = 0#1 := by
      rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb.valid with h | h1
      · exact h
      · have := hWbP.mpr h1; simp [hW] at this
    simp only [h0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
    cases hM : g'.memG with
    | some m =>
      have h1 := hMemP.mp (by simp [hM]); simp only [h1, ↓reduceIte]
      exact (hSpec.memSpec m hM).stageMatch.1
    | none =>
      have h0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid = 0#1 := by
        rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid with h | h1
        · exact h
        · have := hMemP.mpr h1; simp [hM] at this
      simp only [h0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
      cases hE : g'.exG with
      | some e =>
        have h1 := hExP.mp (by simp [hE]); simp only [h1, ↓reduceIte]
        exact (hSpec.exSpec e hE).stageMatch.1
      | none =>
        have h0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.valid = 0#1 := by
          rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.valid with h | h1
          · exact h
          · have := hExP.mpr h1; simp [hE] at this
        simp only [h0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]

/-! ## 3. Main Combined 1-Step Preservation Theorem (`pipeStage_step_preserve`) -/

/-- **Main 1-Step `PipeStageSpec` & `PipeGhostInv` Preservation Theorem
(`pipeStage_step_preserve`):**
Across any live `CoreBusStep` with preserved `CoreBareMModeInv`, `ICacheCodeCoherent`,
`DCacheMemCoherent`, `env'.codeMem = env.codeMem`, `env'.awPending = false`, and
`PipeStepSideConds`, the next ghost queue `g' = nextPipeGhost v g` satisfies `PipeGhostInv`
with exact commit (`wbCommit.fire = 1#1`) vs stutter (`wbCommit.fire = 0#1`) characterization! -/
theorem pipeStage_step_preserve (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost)
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g)
    (hBare' : CoreBareMModeInv s')
    (hIcCoh' : ICacheCodeCoherent img baseAddr s')
    (hDcCoh' : DCacheMemCoherent s' (applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem))
    (hCodeEq : env'.codeMem = env.codeMem) (hAwFalse' : env'.awPending = false) :
    ∃ g' : PipeGhost,
      PipeGhostInv img baseAddr s' env' g' ∧
      (qget((coreWbCommit s.1) .fire) = 1#1 →
        ∃ w, g.wbG = some w ∧ g'.archReg0 = w.applyRegs g.archReg0 ∧
          g'.archMem0 = w.applyMem g.archMem0 ∧ absPc s'.1 = w.nextPc) ∧
      (qget((coreWbCommit s.1) .fire) = 0#1 →
        g'.archReg0 = g.archReg0 ∧ g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1) := by
  let effIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  obtain ⟨v⟩ := stepCpuAclk_fullView s.1 effIn
  have hCpuEq : s'.1 = (cpuAclkStepFn s.1 effIn).1 := hStep.1.1
  have hV : PipeFullViewAt s.1 effIn s'.1 (cpuAclkStepFn s.1 effIn).2 := hCpuEq ▸ v
  have hW := pipeGhostInv_fullWave123 hInv hAux hNoRst hDbgIdle hSide hV
  have hPres := pipeGhost_presence_and_arch_preserve hInv hStep hNoRst hDbgIdle hSide hBare' hV hW
  have hWbSpec := wbStageSpec_preserve hInv hAux hStep hNoRst hDbgIdle hSide hBare' hCodeEq hV hW
  have hMemSpec := memStageSpec_preserve hInv hAux hStep hNoRst hDbgIdle hSide hBare' hCodeEq hV hW
  have hExSpec := exStageSpec_preserve hInv hAux hStep hNoRst hDbgIdle hSide hBare' hCodeEq hV hW
  have hPcChain := pipePcChainInv_preserve hInv hAux hNoRst hDbgIdle hSide hV hW
  let g' := nextPipeGhost hV g
  have hStageSpec : PipeStageSpec s' env' g' := ⟨hWbSpec, hMemSpec, hExSpec, hPcChain⟩
  have hAbsEq := absPcEq_preserve s' env' g' hBare' hPres.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.1
    hStageSpec
  have hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData) :=
    fun h1 h2 => (hSide.decInImg h1 h2).2.2
  refine ⟨g', ⟨hBare', hIcCoh', hDcCoh', hCodeEq.symm ▸ hInv.codeMemHasImg, hAwFalse',
    hPres.1, hPres.2.1, hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2.1, hStageSpec, hAbsEq⟩,
    fun hFire1 => ?_, fun hFire0 => ?_⟩
  · have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := by
      rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1
      · exfalso
        have hF0 : hV.wbCommit.1 = 0#1 := by
          rw [hV.hWbCommit.2, h0]; change (0#1 &&& _) = 0#1; simp
        exact absurd (hF0.symm.trans (hV.hWbCommit.1.symm ▸ hFire1)) (by decide)
      · exact h1
    cases hWG : g.wbG with
    | none => have := hInv.wbPresence.mpr hW1; simp [hWG] at this
    | some w =>
      have hCm := wb_commit_updates_arch_of_pipeGhostInv img baseAddr s s' env env' inp g w
        hInv hStep hNoRst hDbgIdle hWG hFire1 hDecNoExc hBare'.hadExcZero hBare'.excValidsZero
      refine ⟨w, rfl, hPres.1.trans hCm.2.1, hPres.2.1.trans hCm.2.2.1, hCm.2.2.2⟩
  · have hSt := wb_stutter_preserves_arch_of_pipeGhostInv img baseAddr s s' env env' inp g
      hInv hStep hNoRst hDbgIdle hFire0 hDecNoExc hBare'.hadExcZero hBare'.excValidsZero
    exact ⟨hPres.1.trans hSt.1, hPres.2.1.trans hSt.2.1, hSt.2.2⟩

/-! ## 4. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

end

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.pipeAuxInv_of_cleanEntry'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeAuxInv_of_cleanEntry

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.wbStageSpec_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wbStageSpec_preserve

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.memStageSpec_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memStageSpec_preserve

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.exStageSpec_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exStageSpec_preserve

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.pipePcChainInv_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipePcChainInv_preserve

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.absPcEq_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms absPcEq_preserve

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.pipeStage_step_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeStage_step_preserve

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines