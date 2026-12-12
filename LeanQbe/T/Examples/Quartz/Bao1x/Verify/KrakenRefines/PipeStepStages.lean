/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeStepHelpers
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x Live 1-Step `PipeGhostInv` Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeStepPreserve`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) 1-step preservation of `PipeGhostInv` (`WbStageSpec`,
`MemStageSpec`, `ExStageSpec`, `PipePcChainInv`, `wbPresence`, `memPresence`, `exPresence`,
`archReg0Eq`, `archMem0Eq`, `absPcEq`) and `PipeAuxInv` across live `CoreBusStep`.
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

/-! ## 1. Auxiliary Pipeline Invariant (`PipeAuxInv`) & Step Side-Conditions -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Auxiliary inductive invariant accompanying `PipeGhostInv` across multi-cycle `DIV`/`REM`,
4-tier `RegFile` write-buffer bypass, and `DataCache` Stage-A→B & refill tracking.
Holds vacuously/trivially on `Bao1xCleanCoreEntry`. -/
structure PipeAuxInv (s : CoreBridge.CoreWithRams) (g : PipeGhost) : Prop where
  wbBufCoherent : WbBufCoherent (cpuRegFile s.1)
  exBareMMode   : ∀ e, g.exG = some e → IsBareMModeRv32imInst e.inst
  storeDataDef  : ∀ e, (g.exG = some e ∨ g.memG = some e) →
    e.storeData = Lsu.lsuStoreAlignMod.eval (e.inst.extractLsb' 12 2, e.rs2Val, ()) ∧
    (e.ctrl.memEn = 1#1 → e.storeAddr = (evalQFns AluBranchShift.srcPluginFn
      (0#1, e.rs1Val, e.rs2Val, e.pc, e.inst.extractLsb' 7 25, e.ctrl.src1Ctrl.toQ,
       e.ctrl.src2Ctrl.toQ, e.ctrl.src2ForceZero, e.ctrl.srcLessUns,
       e.ctrl.srcUseSubLess, ())).2.2.1)
  dcLoaderPipeInv :
    let c := dcCtrl (cpuDCache s.1)
    let st := StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)
    dcCtrlLoaderValid c = 1#1 →
      (dcCtrlLoaderValidPrev c = 1#1 →
        (st.mem.valid = 1#1 → st.mem.ctrl.wb.memEn = 0#1) ∧
        (st.wb.valid = 1#1 → st.wb.ctrl.memEn = 0#1)) ∧
      (dcCtrlLoaderValidPrev c = 0#1 →
        st.wb.valid = 1#1 ∧ st.wb.ctrl.memEn = 1#1 ∧ st.wb.ctrl.memWr = 0#1)
  divCounterInv :
    ∀ m, g.memG = some m → m.ctrl.isDiv = 1#1 →
      let d := MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1
      let sg := (MulDiv.divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const (0#1, 0#1, 0#1, 0#1, 0#1, 1#1, m.inst.extractLsb' 13 1,
          m.ctrl.isRs1Signed, m.ctrl.isRs1Signed, m.rs1Val, m.rs2Val, ()))).interp
      (d.divDone = 0#1 →
        d.counter.toNat ≤ 32 ∧ d.rs2 = sg.2.1 ∧ d.needRevert = sg.2.2.1 ∧
        d.accumulator = (divIter sg.2.1 d.counter.toNat 0#32 sg.1).1 ∧
        d.rs1 = (divIter sg.2.1 d.counter.toNat 0#32 sg.1).2) ∧
      (d.divDone = 1#1 → d.counter = 33#6 ∧ d.divResult = m.wbData)
  memStageAInv :
    ∀ m, g.memG = some m → m.ctrl.memEn = 1#1 →
      let dc := DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)
      let set := m.storeAddr.extractLsb' 5 7
      let tag := m.storeAddr.extractLsb' 12 20
      m.storeAddr = (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.rfData ∧
      dc.stageA.req.wr = m.ctrl.memWr ∧
      dc.stageA.req.size = m.inst.extractLsb' 12 2 ∧
      dc.stageA.req.isLrsc = 0#1 ∧ dc.stageA.req.isAmo = 0#1 ∧
      dc.stageA.mask = m.storeMask ∧
      (∀ w : Fin 4, (s.2.dcacheTags w).rdReg = (s.2.dcacheTags w).mem set) ∧
      (m.ctrl.memWr = 0#1 →
        ∀ w : Fin 4,
          dc.stageA.collisions.extractLsb' w.val 1 = 0#1 →
          tagWordValid ((s.2.dcacheTags w).rdReg) = 1#1 →
          tagWordAddr ((s.2.dcacheTags w).rdReg) = tag →
          (s.2.dcacheData w).rdReg = g.archMem0.readWord32 (wordAlign32 m.storeAddr))
  wbStageBHitsMatch :
    ∀ w, g.wbG = some w → w.ctrl.memEn = 1#1 → w.ctrl.memWr = 1#1 →
      let dc := DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)
      let set := w.storeAddr.extractLsb' 5 7
      let tag := w.storeAddr.extractLsb' 12 20
      ∀ way : Fin 4,
        tagWordValid ((s.2.dcacheTags way).mem set) = 1#1 →
        tagWordAddr ((s.2.dcacheTags way).mem set) = tag →
        dc.stageB.waysHits.extractLsb' way.val 1 = 1#1

/-- `PipeAuxInv` holds immediately on any `Bao1xCleanCoreEntry` empty-pipeline state. -/
theorem pipeAuxInv_of_cleanEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (pc0 : BitVec 32)
    (g : PipeGhost) (hClean : Bao1xCleanCoreEntry img baseAddr s env pc0)
    (hWbNone : g.wbG = none) (hMemNone : g.memG = none) (hExNone : g.exG = none) :
    PipeAuxInv s g where
  wbBufCoherent := fun h => absurd (hClean.wbBufInvalid.symm.trans h) (by decide)
  exBareMMode := fun _ h => by simp [hExNone] at h
  storeDataDef := fun _ h => by rcases h with h | h <;> simp [hExNone, hMemNone] at h
  dcLoaderPipeInv := fun h => absurd (hClean.loadersIdle.2.symm.trans h) (by decide)
  divCounterInv := fun _ h => by simp [hMemNone] at h
  memStageAInv := fun _ h => by simp [hMemNone] at h
  wbStageBHitsMatch := fun _ h => by simp [hWbNone] at h

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Clean per-step side conditions for live `CoreBusStep` preservation of `PipeGhostInv`:
1. `decInImg`: when decode has a valid hit, `decodePc` is aligned and `icDecode.fetchData` is a
   bare-M-mode RV32IM instruction matching `env.codeMem.readWord32 decodePc`.
2. `decAccessOk`: decoded memory ops are aligned M2 accesses, and non-memory ops have aligned
   `nextPc` (no misaligned-instruction trap).
3. `decUnusedRegNoUnbypConflict`: unused `rs1`/`rs2` fields (`rs1Use = 0` or `rs2Use = 0`) do not
   collide with unbypassable writes in `ex`/`mem` (matching `ExStageSpec.nonSpecMatch`).
4. `noSubwordStoreLoadAlias`: same-word store-to-load pairs have overlapping byte masks
   (trivially implied when all stores are full-word `SW`). -/
structure PipeStepSideConds (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (g : PipeGhost) : Prop where
  decInImg :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
    let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧ IsBareMModeRv32imInst inst
  decAccessOk :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
    let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let rs1 := g.archReg3 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
    let rs2 := g.archReg3 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25, srcOut, ()))
    (c.memEn = 1#1 →
      Lsu.lsuIsMisalignedMod.eval (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 ∧
      InM2Addr srcOut.2.2.1) ∧
    (c.memEn = 0#1 → brOut.branchDo = 1#1 →
      (BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2)
  decUnusedRegNoUnbypConflict :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
    let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
    let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
    (d.rs1Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 15 5 →
        ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 → mem.inst.rd = inst.extractLsb' 15 5 →
        mem.ctrl.bypMem = 1#1)) ∧
    (d.rs2Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 20 5 →
        ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 → mem.inst.rd = inst.extractLsb' 20 5 →
        mem.ctrl.bypMem = 1#1))
  noSubwordStoreLoadAlias :
    ∀ w, g.wbG = some w → w.ctrl.memEn = 1#1 → w.ctrl.memWr = 1#1 →
      (∀ m, g.memG = some m → m.ctrl.memEn = 1#1 → m.ctrl.memWr = 0#1 →
        wordAlign32 m.storeAddr = wordAlign32 w.storeAddr →
        (m.storeMask &&& w.storeMask) ≠ 0#4) ∧
      (∀ e, g.exG = some e → e.ctrl.memEn = 1#1 → e.ctrl.memWr = 0#1 →
        wordAlign32 e.storeAddr = wordAlign32 w.storeAddr →
        (e.storeMask &&& w.storeMask) ≠ 0#4)
  dcacheUniqueTag :
    ∀ (set : BitVec 7) (w1 w2 : Fin 4),
      tagWordValid ((s.2.dcacheTags w1).mem set) = 1#1 →
      tagWordValid ((s.2.dcacheTags w2).mem set) = 1#1 →
      tagWordAddr ((s.2.dcacheTags w1).mem set) = tagWordAddr ((s.2.dcacheTags w2).mem set) →
      w1 = w2

/-! ## 2. Ghost-Entry Builder (`mkDecodeGhostEntry`) & Next Ghost State (`nextPipeGhost`) -/

/-- Construct the canonical `StageGhostEntry` for a newly decoded instruction `(pc, inst)`
evaluated against architectural state `(regs, mem)`. -/
@[expose] def mkDecodeGhostEntry (pc inst : BitVec 32) (regs : Fin 32 → BitVec 32) (mem : PhysMem) :
    StageGhostEntry :=
  let c      := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  let rs1    := regs ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
  let rs2    := regs ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
  let instHi := inst.extractLsb' 7 25
  let f3     := inst.extractLsb' 12 3
  let srcOut := evalQFns AluBranchShift.srcPluginFn
    (0#1, rs1, rs2, pc, instHi, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
     c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
  let aluOut := evalQFns AluBranchShift.intAluFn (c.aluCtrl.toQ, c.aluBwCtrl.toQ, srcOut, ())
  let brOut  := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
    (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, instHi, srcOut, ()))
  let sh1    := evalQFns AluBranchShift.shiftStage1Fn
    (({ shCtrl := c.shiftCtrl, src1 := srcOut.1, shamt := srcOut.2.1.extractLsb' 0 5 } :
        AluBranchShift.ShiftStage1In)).toQ
  let divRes := DatapathIsaSpecs.divRun (inst.extractLsb' 13 1) c.isRs1Signed rs1 rs2
  let memOut := evalQFns AluBranchShift.memResultMuxFn
    (({ memValid := 1#1, shCtrl := c.shiftCtrl, isDiv := c.isDiv, isCsr := 0#1,
        shiftRight := sh1, exRfData := aluOut, divResult := divRes, csrRead := 0#32 } :
        AluBranchShift.MemResultMuxIn)).toQ
  let mulRes := Rv32DatapathRef.mul3StageEval (MulOp.ofQ (inst.extractLsb' 12 2)) rs1 rs2
  let effAddr := srcOut.2.2.1
  let wbData :=
    if c.memEn = 1#1 then
      if c.memWr = 1#1 then 0#32
      else Lsu.lsuLoadFormatMod.eval
        (mem.readWord32 (wordAlign32 effAddr), effAddr.extractLsb' 0 2, f3, ())
    else if c.isMul = 1#1 then mulRes else memOut
  let nextPc :=
    if c.memEn = 1#1 then pc + 4#32
    else if brOut.branchDo = 1#1 then
      BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)
    else pc + 4#32
  { pc        := pc
  , inst      := inst
  , rs1Val    := rs1
  , rs2Val    := rs2
  , wbData    := wbData
  , nextPc    := nextPc
  , isStore   := (c.memEn == 1#1 && c.memWr == 1#1)
  , storeAddr := effAddr
  , storeData := Lsu.lsuStoreAlignMod.eval (f3.extractLsb' 0 2, rs2, ()) }

/-- `mkDecodeGhostEntry` satisfies `InstExecMatchesDatapath` and aligned `nextPc` whenever
`IsBareMModeRv32imInst inst` and the access/alignment side conditions hold. -/
theorem mkDecodeGhostEntry_execMatch (pc inst : BitVec 32) (regs : Fin 32 → BitVec 32)
    (mem : PhysMem) (hPcAl : pc.extractLsb' 0 2 = 0#2) (hBare : IsBareMModeRv32imInst inst)
    (hMemOk :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
      let rs1 := regs ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
      let rs2 := regs ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
      let srcOut := evalQFns AluBranchShift.srcPluginFn
        (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
         c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
      let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25, srcOut, ()))
      (c.memEn = 1#1 →
        Lsu.lsuIsMisalignedMod.eval
          (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 ∧
        InM2Addr srcOut.2.2.1) ∧
      (c.memEn = 0#1 → brOut.branchDo = 1#1 →
        (BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2)) :
    let e := mkDecodeGhostEntry pc inst regs mem
    e.nextPc.extractLsb' 0 2 = 0#2 ∧
    InstExecMatchesDatapath pc inst regs mem e.rd e.wbData e.nextPc (e.applyMem mem) := by
  have hPc4Al : (pc + 4#32).extractLsb' 0 2 = 0#2 := by
    have h0 : pc.getLsbD 0 = false := by
      have := congrArg (fun x : BitVec 2 => x.getLsbD 0) hPcAl; simpa using this
    have h1 : pc.getLsbD 1 = false := by
      have := congrArg (fun x : BitVec 2 => x.getLsbD 1) hPcAl; simpa using this
    have hlo : pc.toNat % 4 = 0 := by
      simp [BitVec.getLsbD, Nat.testBit] at h0 h1; omega
    apply BitVec.eq_of_toNat_eq
    have hTo : ((pc + 4#32).extractLsb' 0 2).toNat = (pc + 4#32).toNat % 4 := by
      simp [BitVec.extractLsb'_toNat]
    rw [hTo, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hDecP := rv32Decode_bareMMode_props inst hBare
  have hF3Lo : (inst.extractLsb' 12 3).extractLsb' 0 2 = inst.extractLsb' 12 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
  unfold mkDecodeGhostEntry InstExecMatchesDatapath StageGhostEntry.applyMem
    StageGhostEntry.rd StageGhostEntry.ctrl StageGhostEntry.decoded StageGhostEntry.storeMask
  dsimp only
  rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn with
    hM0 | hM1
  · rw [hM0]
    rw [ite_eq_right (by decide : ¬((0#1 : BitVec 1) = 1#1)),
      ite_eq_right (by decide : ¬((0#1 : BitVec 1) = 1#1)),
      ite_eq_right (by decide : ¬((0#1 : BitVec 1) = 1#1)),
      ite_eq_right (by simp : ¬(((0#1 == 1#1) && _) = true))]
    refine ⟨?_, hBare, rfl, rfl, rfl, rfl⟩
    split
    · rename_i hB; exact hMemOk.2 hM0 hB
    · exact hPc4Al
  · have hM := hMemOk.1 hM1
    rw [← hF3Lo] at hM
    rw [hM1]
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨hPc4Al, hBare, hM.1, hM.2, rfl, ?_⟩
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memWr with
      hW0 | hW1
    · rw [hW0]
      rw [ite_eq_right (by decide : ¬((0#1 : BitVec 1) = 1#1)),
        ite_eq_right (by decide : ¬((0#1 : BitVec 1) = 1#1)),
        ite_eq_right (by decide : ¬(((1#1 == 1#1) && (0#1 == 1#1)) = true))]
      exact ⟨rfl, rfl, rfl⟩
    · have hRf0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.rfWe = 0#1 :=
        (hDecP.2.2.2.1 hM1).2.2.2.2.2 hW1
      rw [hW1, hRf0]
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : ¬((0#1 : BitVec 1) = 1#1)),
        ite_eq_left (by decide : ((1#1 == 1#1) && (1#1 == 1#1)) = true)]
      exact ⟨rfl, by rw [hF3Lo]⟩

/-- Next ghost queue `nextPipeGhost` advancing `(wbG, memG, exG, archReg0, archMem0)` according
to live `PipeFullViewAt` arbitration, flush, commit, and newly decoded instruction. -/
@[expose] def nextPipeGhost {st : CpuAclkState.interp} {inp : CpuAclkIn.interp}
    {cpuN : CpuAclkState.interp} {coreO : VexCoreOut.interp}
    (v : PipeFullViewAt st inp cpuN coreO) (g : PipeGhost) : PipeGhost :=
  let wbCommitFire := v.wbCommit.1
  let wbStuck  := v.arbOut.2.2.2.1.2.2.2.1
  let wbRem    := v.arbOut.2.2.2.1.2.1
  let memStuck := v.arbOut.2.2.1.2.2.2.1
  let memMov   := v.arbOut.2.2.1.2.2.2.2.1
  let memRem   := v.arbOut.2.2.1.2.1
  let exStuck  := v.arbOut.2.1.2.2.2.1
  let exMov    := v.arbOut.2.1.2.2.2.2.1
  let exRem    := v.arbOut.2.1.2.1
  let decValid := v.stitch.2.2.2.2.2.1
  let decMov   := v.arbOut.1.2.2.2.2.1
  { archReg0 := if wbCommitFire = 1#1 then g.archReg1 else g.archReg0
  , archMem0 := if wbCommitFire = 1#1 then g.archMem1 else g.archMem0
  , wbG      := if wbStuck = 0#1 then (if memMov = 1#1 then g.memG else none)
                else if wbRem = 0#1 then g.wbG else none
  , memG     := if memStuck = 0#1 then (if exMov = 1#1 then g.exG else none)
                else if memRem = 0#1 then g.memG else none
  , exG      := if exStuck = 0#1 then
                  (if decValid = 1#1 ∧ decMov = 1#1 then
                    some (mkDecodeGhostEntry (cpuDecomp st).1 v.stitch.2.2.2.2.2.2.2.1
                      g.archReg3 g.archMem3)
                  else none)
                else if exRem = 0#1 then g.exG else none }

/-! ## 3. Wave-1–3 Bare-M-Mode Arbitration & Flush Summary (`PipeFullWave123`) -/

private theorem mmuLookup_bareMMode_dtlb (lIn : Mmu.MmuLookupIn.qtype.interp)
    (hSatp0 : lIn.2.1.1 = 0#1) (hPtw0 : lIn.1.2.2.1.1 = 0#3) (hGod0 : lIn.2.2.2.2.1 = 0#1) :
    let comb := Mmu.mmuLookup.eval lIn
    let dv := lIn.2.2.2.2.2.2.2.2.1
    comb.2.1 = ((AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
      (.const (dv.extractLsb' 17 3))).interp, 0#1, 1#1, 1#1, 0#1, 0#1, dv, ()) ∧
    comb.2.2.2.1 = 0#1 := by
  rcases lIn with ⟨⟨itlb, dtlb, ⟨pSt, pOh, pV1, pV0, pP1, pP0, pRsp, ⟨⟩⟩, ⟨⟩⟩,
    ⟨sm, sp, mxr, sum, mprv, ⟨⟩⟩, priv, mpp, god, iv, db, dw, dv, ⟨⟩⟩
  dsimp only at hSatp0 hPtw0 hGod0; subst hSatp0; subst hPtw0; subst hGod0
  let comb := Mmu.mmuLookup.eval
    ((itlb, dtlb, (0#3, pOh, pV1, pV0, pP1, pP0, pRsp, ()), ()),
     (0#1, sp, mxr, sum, mprv, ()), priv, mpp, 0#1, iv, db, dw, dv, ())
  have h1 : comb.2.1.2.1 = 0#1 := by change (_ &&& (0#1 &&& _)) = 0#1; simp
  have h2 : comb.2.1.2.2.1 = 1#1 := by
    change (BitVec.ofBool ((_ &&& (0#1 &&& _)) == 0#1) ||| _) = 1#1; simp [bv1_one_or]
  have h3 : comb.2.1.2.2.2.1 = 1#1 := by
    change (BitVec.ofBool ((_ &&& (0#1 &&& _)) == 0#1) ||| _) = 1#1; simp [bv1_one_or]
  have h4 : comb.2.1.2.2.2.2.1 = 0#1 := by change ((_ &&& (0#1 &&& _)) &&& _) = 0#1; simp
  have h5 : comb.2.1.2.2.2.2.2.1 = 0#1 := by change ((_ &&& (0#1 &&& _)) &&& _) = 0#1; simp
  have h6 : comb.2.1.2.2.2.2.2.2.1 = dv := by
    change (if ((_ &&& (0#1 &&& _)) != 0#1) = true then _ else dv) = dv; simp
  have h0 : comb.2.1.1 = (AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
      (.const (dv.extractLsb' 17 3))).interp := by
    change ((AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
      (.const (comb.2.1.2.2.2.2.2.2.1.extractLsb' 17 3))).interp
      ||| (0#1 &&& BitVec.ofBool (dw == 0#1))) = _
    rw [h6, bv1_zero_and, bv1_or_zero]
  have hPtw : comb.2.2.2.1 = 0#1 := by
    change (BitVec.ofBool (0#3 == 1#3) ||| BitVec.ofBool (0#3 == 3#3)) = 0#1; decide
  refine ⟨?_, hPtw⟩
  rcases hC : comb.2.1 with ⟨c0, c1, c2, c3, c4, c5, c6, ⟨⟩⟩
  rw [hC] at h0 h1 h2 h3 h4 h5 h6
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  rw [h0, h1, h2, h3, h4, h5, h6]

private theorem isIoRangeHi3_of_inM2 (addr : BitVec 32) (hM2 : InM2Addr addr) :
    (AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
      (.const ((addr.extractLsb' 12 20).extractLsb' 17 3))).interp = 0#1 := by
  have hHi : (addr.extractLsb' 12 20).extractLsb' 17 3 = 3#3 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((addr.extractLsb' 12 20).extractLsb' 17 3).toNat = addr.toNat / 2 ^ 29 := by
      simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      omega
    unfold InM2Addr at hM2
    rw [h1]; simp only [BitVec.toNat_ofNat]; omega
  rw [hHi]; decide

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Consolidated Wave-1–3 bare-M-mode facts derived from `PipeGhostInv` + `PipeFullViewAt`. -/
structure PipeFullWave123 {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp}
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO) :
    Prop where
  effRst0    : (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1 = 0#1
  dbgCtrl0   : (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.2.2.2.2.2.1.1 = debugCoreCtrlZero
  ptwMem0    : (cpuStages s.1).2.2.2.1.1 = 0#1
  ptwWb0     : (cpuStages s.1).2.2.2.1.2.1 = 0#1
  csrTrap0   : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1 ∧
               v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1
  mmuBypass  : let dv := (cpuStages s.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20
               v.mmuComb.2.1 = ((AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
                 (.const (dv.extractLsb' 17 3))).interp, 0#1, 1#1, 1#1, 0#1, 0#1, dv, ()) ∧
               v.mmuComb.2.2.2.1 = 0#1
  wbBusExc0  : v.wbCommit.2.2.1 = 0#1
  stitchRvc0 : v.stitch.2.2.2.2.2.1 = 1#1 → v.stitch.2.2.2.2.2.2.1 = 0#1
  stitchInj0 : v.stitch.2.2.2.2.1 = 0#1
  stitchV    : v.stitch.2.2.2.2.2.1 =
                 ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid &&&
                   qget((icDecode (cpuICache s.1)) .hitValid))
  stitchInst : v.stitch.2.2.2.2.2.1 = 1#1 →
                 v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData)
  decNoExc   : v.arbIn.2.1.2.2.2.2.2.1 = 0#1
  exFl0      : v.arbIn.2.2.1.2.2.2.1 = 0#1 ∧ v.arbIn.2.2.1.2.2.2.2.1 = 0#1 ∧
               v.arbIn.2.2.1.2.2.2.2.2.1 = 0#1
  wbFlEq     : v.arbIn.2.2.2.2.1.2.2.2.2.1 = v.wbCommit.2.1 ∧
               v.arbIn.2.2.2.2.1.2.2.2.2.2.1 = v.wbCommit.2.1
  exJmp0     : v.jumpIn.2.2.2.1.1 = 0#1
  csrJmp0    : v.jumpIn.2.1.1 = 0#1
  wbStuckEq  : v.arbOut.2.2.2.1.2.2.2.1 = v.wbCommit.2.2.2.1
  wbRemEq    : v.arbOut.2.2.2.1.2.1 = v.wbCommit.2.1
  memRemEq   : v.arbOut.2.2.1.2.1 = v.wbCommit.2.1
  memStuckEq : v.arbOut.2.2.1.2.2.2.1 = (v.arbIn.2.2.2.1.2.1 ||| v.wbCommit.2.2.2.1)
  memMovEq   : v.arbOut.2.2.1.2.2.2.2.1 =
                 (BitVec.ofBool (v.arbOut.2.2.1.2.2.2.1 == 0#1) &&&
                   BitVec.ofBool (v.wbCommit.2.1 == 0#1))
  exRemEq    : v.arbOut.2.1.2.1 =
                 (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1))
  exStuckEq  : v.arbOut.2.1.2.2.2.1 = (v.arbIn.2.2.1.2.1 ||| v.arbOut.2.2.1.2.2.2.1)
  exMovEq    : v.arbOut.2.1.2.2.2.2.1 =
                 (BitVec.ofBool (v.arbOut.2.1.2.2.2.1 == 0#1) &&&
                   BitVec.ofBool (v.arbOut.2.1.2.1 == 0#1))
  decRemEq   : v.arbOut.1.2.1 =
                 (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1))
  decMovProps :
    (v.arbOut.1.2.2.2.2.1 = 1#1 →
      v.arbIn.2.1.2.1 = 0#1 ∧ v.arbOut.2.1.2.2.2.1 = 0#1 ∧ v.arbOut.1.2.1 = 0#1) ∧
    (v.arbOut.2.1.2.2.2.1 = 1#1 → v.arbOut.1.2.2.2.2.1 = 0#1) ∧
    (v.arbOut.1.2.1 = 1#1 → v.arbOut.1.2.2.2.2.1 = 0#1)

theorem fourStageArb_props (inp : PipeArb.FourStageArbIn.interp) :
    let dec := inp.2.1; let ex := inp.2.2.1; let mem := inp.2.2.2.1; let wb := inp.2.2.2.2.1
    let o := PipeArb.fourStageArb.eval inp
    o.2.2.2.1.2.2.2.1 = (wb.2.1 ||| wb.2.2.1) ∧ o.2.2.2.1.2.1 = (wb.2.2.2.2.2.1 ||| wb.2.2.2.1) ∧
    o.2.2.1.2.1 = (mem.2.2.2.2.2.1 ||| (wb.2.2.2.2.1 ||| (wb.2.2.2.1 ||| mem.2.2.2.1))) ∧
    o.2.2.1.2.2.2.1 = (mem.2.1 ||| (mem.2.2.1 ||| o.2.2.2.1.2.2.2.1)) ∧
    o.2.2.1.2.2.2.2.1 =
      (BitVec.ofBool (o.2.2.1.2.2.2.1 == 0#1) &&& BitVec.ofBool (o.2.2.1.2.1 == 0#1)) ∧
    o.2.1.2.1 = (ex.2.2.2.2.2.1 ||| (mem.2.2.2.2.1 |||
      ((wb.2.2.2.2.1 ||| (wb.2.2.2.1 ||| mem.2.2.2.1)) ||| ex.2.2.2.1))) ∧
    o.2.1.2.2.2.1 = (ex.2.1 ||| (ex.2.2.1 ||| (o.2.2.1.2.2.2.1 ||| o.2.2.2.1.2.2.2.1))) ∧
    o.2.1.2.2.2.2.1 =
      (BitVec.ofBool (o.2.1.2.2.2.1 == 0#1) &&& BitVec.ofBool (o.2.1.2.1 == 0#1)) ∧
    o.1.2.1 = (dec.2.2.2.2.2.1 ||| (ex.2.2.2.2.1 |||
      ((mem.2.2.2.2.1 ||| ((wb.2.2.2.2.1 ||| (wb.2.2.2.1 ||| mem.2.2.2.1)) ||| ex.2.2.2.1)) |||
        dec.2.2.2.1))) ∧
    o.1.2.2.2.2.1 = (BitVec.ofBool (o.1.2.2.2.1 == 0#1) &&& BitVec.ofBool (o.1.2.1 == 0#1)) ∧
    o.1.2.2.2.2.2.1 = (dec.1 &&& o.1.2.2.2.2.1) ∧
    o.1.2.2.2.1 = (dec.2.1 ||| (dec.2.2.1 |||
      (o.2.1.2.2.2.1 ||| (o.2.2.1.2.2.2.1 ||| o.2.2.2.1.2.2.2.1)))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
theorem pipeGhostInv_fullWave123 {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO) :
    PipeFullWave123 v := by
  let effIn := feedCoreBusEnv env inp
  have hRst0 : (feedRamsToCpuAclk s.2 effIn).1 = 0#1 := hNoRst
  have hDbgC0 : (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.1 = debugCoreCtrlZero := hDbgIdle.1
  have hPtwM0 : (cpuStages s.1).2.2.2.1.1 = 0#1 := hInv.bareMMode.ptwShareZero.1
  have hPtwW0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := hInv.bareMMode.ptwShareZero.2
  let dcWbIn : DataCache.DCacheWbCombIn.interp :=
    (cpuDCache s.1, v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1, v.axiOut.1,
     v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ())
  let wbCIn : PipeArb.WbCommitIn.interp :=
    ((cpuStages s.1).2.2.1.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1, (cpuStages s.1).2.2.2.1.2.1,
     (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.1,
     v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1,
     v.dcComb.1.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.1, ())
  have hWbBus0 : v.wbCommit.2.2.1 = 0#1 := by
    cases hWG : g.wbG with
    | none =>
      have hW0 : (cpuStages s.1).2.2.1.1 = 0#1 := by
        rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1; exact h0
        have := hInv.wbPresence.mpr h1; simp [hWG] at this
      rw [v.hWbCommit.2]; exact ((wbCommit_eval_props wbCIn).2.1 hW0).2.1
    | some w =>
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := hInv.wbPresence.mp (by simp [hWG])
      have hWs := hInv.stageSpec.wbSpec w hWG
      have hMEq : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = w.ctrl.memEn := hWs.ctrlMatch.2.2.2.1
      rcases bv1_cases w.ctrl.memEn with hM0 | hM1
      · rw [v.hWbCommit.2]; exact ((wbCommit_eval_props wbCIn).2.2.1 (hMEq.trans hM0)).2.1
      · have hMs := hWs.memStageBMatch hM1
        have hDcV1 : v.dcWbValid = 1#1 := by rw [v.hW1.2.2.1, hW1, hMEq, hM1, hPtwW0]; decide
        have hDc := dcacheWbComb_m2_spec dcWbIn hDcV1 hMs.2.2.2.2.1 hMs.2.2.2.2.2.1
          hMs.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.1
          hMs.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [v.hWbCommit.2]
        exact ((wbCommit_eval_props wbCIn).2.2.2.1 hW1 (hMEq.trans hM1)
          (by dsimp only [wbCIn]; rw [v.hW1.2.2.2]; exact hDc.2.2.1)
          (by dsimp only [wbCIn]; rw [v.hW1.2.2.2]; exact hDc.1)
          (by dsimp only [wbCIn]; rw [v.hW1.2.2.2]; exact hDc.2.1)).1
  have hWbEnv0 : (cpuStages s.1).2.2.1.1 = 0#1 ∨
      (cpuStages s.1).2.2.1.2.2.2.1.1 = EnvCtrl.none.toQ := by
    cases hWG : g.wbG with
    | none =>
      left; rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1; exact h0
      have := hInv.wbPresence.mpr h1; simp [hWG] at this
    | some w => exact Or.inr (hInv.stageSpec.wbSpec w hWG).ctrlMatch.1
  have hCsrT0 : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1 ∧
      v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1 := by
    have hHad0 : (cpuCsrTrap s.1).2.1.2.2.1.2.2.2.1 = 0#1 := hInv.bareMMode.hadExcZero
    have hPi0 : (cpuCsrTrap s.1).2.1.1.1 = 0#1 := hInv.bareMMode.pendingIrqZero
    refine ⟨?_, ?_⟩
    · rw [v.hCsrMmu.1]
      change (v.csrEIn.1.2.1.2.2.1.2.2.2.1 ||| ((v.csrEIn.1.2.1.1.1 &&& _) &&& _)) = 0#1
      rw [v.hCsrMmu.2.1, hHad0, hPi0]; simp
    · rw [v.hCsrMmu.1]
      change (v.csrEIn.2.2.2.2.1.1 &&&
        BitVec.ofBool (asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 == EnvCtrl.xret.toQ)) = 0#1
      rcases hWbEnv0 with h0 | hNone
      · rw [v.hCsrMmu.2.2.1, h0]; simp
      · rw [v.hCsrMmu.2.2.1]
        have hN : asBv3 (cpuStages s.1).2.2.1.2.2.2.1.1 = EnvCtrl.none.toQ := hNone
        rw [hN]; simp [EnvCtrl.toQ]
  have hSatp0 : v.mmuLIn.2.1.1 = 0#1 := by
    rw [v.hCsrMmu.2.2.2.2.2.1, v.hCsrMmu.1]
    have hS0 : qget((cpuCsrTrap s.1) .file.satp.mode) = 0#1 := hInv.bareMMode.satpBare
    change qget(v.csrEIn.1 .file.satp.mode) = 0#1
    rw [v.hCsrMmu.2.1]; exact hS0
  have hMmuOut : let dv := (cpuStages s.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20
      v.mmuComb.2.1 = ((AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
        (.const (dv.extractLsb' 17 3))).interp, 0#1, 1#1, 1#1, 0#1, 0#1, dv, ()) ∧
      v.mmuComb.2.2.2.1 = 0#1 := by
    have hB := mmuLookup_bareMMode_dtlb v.mmuLIn hSatp0
      (v.hCsrMmu.2.2.2.2.1.symm ▸ hInv.bareMMode.ptwIdle)
      (v.hCsrMmu.2.2.2.2.2.2.1 hDbgC0)
    rw [v.hCsrMmu.2.2.2.1, ← v.hCsrMmu.2.2.2.2.2.2.2]; exact hB
  have hIbus : v.ibusCls.2.2.1 = 0#1 ∧ v.ibusCls.2.2.2.1 =
      ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid &&&
        qget((icDecode (cpuICache s.1)) .hitValid)) := by
    rw [v.hW2.2.2.2.1]
    rcases bv1_cases (cpuFetch s.1).2.2.2.2.1 with hS2_0 | hS2_1
    · rw [hS2_0]
      have hS2F : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1 := hS2_0
      rw [hS2F]
      refine ⟨by change (0#1 &&& _) = 0#1; simp, by change (0#1 &&& _) = (0#1 &&& _); simp⟩
    · obtain ⟨hPg', hAx', hEx', hRf'⟩ := hInv.bareMMode.icDecTlbBypass hS2_1
      have hPg : (cpuICache s.1).1.2.1.1.2.1 = 0#1 := hPg'
      have hAx : (cpuICache s.1).1.2.1.1.2.2.1 = 1#1 := hAx'
      have hEx : (cpuICache s.1).1.2.1.1.2.2.2.1 = 0#1 := hEx'
      have hRf : (cpuICache s.1).1.2.1.1.2.2.2.2.1 = 0#1 := hRf'
      have hF := itlbFault_bypass_zero (cpuICache s.1).1.2.2.2.1
      have hI2 : v.icRes.2.2.2.2.2.2.1 = 0#1 := by
        rw [v.hW2.2.2.1.2, hPg, hAx, hEx, hRf]; exact hF.1
      have hS2F : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 := hS2_1
      rw [hS2_1, hS2F, v.hW2.1, v.hW2.2.1, hRf, hI2]
      rcases bv1_cases (cpuICache s.1).1.2.2.1 with h0 | h1
      · have hHit0 : qget((icDecode (cpuICache s.1)) .hitValid) = 0#1 := h0
        rw [h0, hHit0]
        rcases bv1_cases v.icRes.2.2.2.2.1 with hE | hE <;>
          rw [hE] <;> exact ⟨by decide, by decide⟩
      · have hHit1 : qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 := h1
        have hErr0 : (cpuICache s.1).1.2.2.2.1 = 0#1 :=
          (hInv.icacheCoherent.decodeLatchCoherent hS2_1 hHit1).1
        have hI1 : v.icRes.2.2.2.2.1 = 0#1 := by
          rw [v.hW2.2.2.1.1, hPg, hAx, hEx, hRf]; exact hF.2 hErr0
        rw [h1, hHit1, hI1]; exact ⟨by decide, by decide⟩
  have hS2Bit1 : (cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1 = 0#1 := by
    have hAl := hInv.bareMMode.s2PcAligned
    have h0 : (cpuFetch s.1).2.2.2.2.2.1.getLsbD 1 = false := by
      have hG := congrArg (fun x : BitVec 2 => x.getLsbD 1) hAl
      simp only [BitVec.getLsbD_extractLsb', show (1 : Nat) < 2 by decide, decide_true,
        Bool.true_and, Nat.zero_add] at hG
      exact hG
    rw [bv1_extract_eq_ofBool, h0]; decide
  have hDbgFsm0 : (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.1 = 0#3 := hDbgIdle.2.1
  have hDbgInh0 : (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.2.1 = 0#1 := hDbgIdle.2.2
  have hSti := rvcStitcher_bareMMode_eval (cpuDecomp s.1) v.ibusCls.2.2.2.1 (cpuICache s.1).1.1
    (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.2.2.1
    hInv.bareMMode.decompBufZero hInv.bareMMode.decompThrow2Zero
  have hStiEq : v.stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp s.1))
      (.var 0#1) (.var v.ibusCls.2.2.2.1) (.var (cpuICache s.1).1.1)
      (.var 0#3) (.var (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.2.2.1)
      (.var 0#1)).interp := by
    rw [v.hW2.2.2.2.2.1, hS2Bit1, hDbgFsm0, hDbgInh0]
  have hStiV : v.stitch.2.2.2.2.2.1 =
      ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid &&&
        qget((icDecode (cpuICache s.1)) .hitValid)) := by
    rw [hStiEq, hSti.1, hIbus.2]
  have hStiInj0 : v.stitch.2.2.2.2.1 = 0#1 := by
    rw [hStiEq]; rfl
  have hStiRvc : v.stitch.2.2.2.2.2.1 = 1#1 → v.stitch.2.2.2.2.2.2.1 = 0#1 := fun h => by
    have hSH : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 :=
      (bv1_and_eq_one_iff _ _).mp (hStiV ▸ h)
    rw [hStiEq]
    exact (hSti.2.2 (by rw [← hSti.1, ← hStiEq]; exact h) (hSide.decInImg hSH.1 hSH.2).2.2.1).2.2.1
  have hStiInst : v.stitch.2.2.2.2.2.1 = 1#1 →
      v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData) := fun h => by
    have hSH : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 :=
      (bv1_and_eq_one_iff _ _).mp (hStiV ▸ h)
    rw [hStiEq]
    exact (hSti.2.2 (by rw [← hSti.1, ← hStiEq]; exact h) (hSide.decInImg hSH.1 hSH.2).2.2.1).2.2.2
  have hDecNoE : v.arbIn.2.1.2.2.2.2.2.1 = 0#1 := by
    rw [v.hArb.2.2.2.2.2.2.2.2.1, hIbus.1]
    rcases bv1_cases v.stitch.2.2.2.2.2.1 with h0 | h1
    · rw [h0]; simp
    · have hSH : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
          qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 :=
        (bv1_and_eq_one_iff _ _).mp (hStiV ▸ h1)
      have hLeg : v.dec.1 = 1#1 := by
        rw [v.hW2.2.2.2.2.2.1, hStiInst h1]
        exact (hSide.decInImg hSH.1 hSH.2).2.2.2.1
      rw [h1, hLeg]; decide
  have hExClean : (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).valid = 0#1 ∨
      ((StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.doEbreak = 0#1 ∧
       (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.isCsr = 0#1 ∧
       (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.isSfenceVma = 0#1 ∧
       (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.wb.envCtrl = EnvCtrl.none.toQ) := by
    cases hEG : g.exG with
    | none =>
      left; rcases bv1_cases (cpuStages s.1).1.1 with h0 | h1; exact h0
      have := hInv.exPresence.mpr h1; simp [hEG] at this
    | some e =>
      right
      have hBare := hAux.exBareMMode e hEG
      have hCtrlEq : (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl =
          StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn)
            (.const (DecodeSpecs.rv32DecodeEval e.inst).2.2.2.1) (.const 0#1)).interp :=
        (hInv.stageSpec.exSpec e hEG).stageMatch.2.2.2.1
      rw [hCtrlEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hMkDb : ∀ d : Decode.DecodedCtrlRec.qtype.interp,
            (StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
              (fn := QType.interpFn) (.const d) (.const 0#1)).interp).doEbreak = 0#1 := fun _ => rfl
        exact hMkDb _
      · exact hBare.2.2.1
      · exact hBare.2.2.2.2.2.2.1
      · have hEq : ∀ (d : Decode.DecodedCtrlRec.qtype.interp),
            (Decode.DecodedCtrlRec.ofQ d).envCtrl = .none →
            (StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
              (fn := QType.interpFn) (.const d) (.const 0#1)).interp).mem.wb.envCtrl =
              EnvCtrl.none.toQ := fun d h => by
          dsimp only [StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
            Decode.DecodedCtrlRec.ofQ] at h ⊢
          have hRaw : ∀ (x : BitVec 3), EnvCtrl.ofQ x = .none → x = EnvCtrl.none.toQ :=
            fun x hx => by
              rcases bv3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | rfl | exact absurd hx (by decide)
          exact hRaw _ h
        exact hEq (DecodeSpecs.rv32DecodeEval e.inst).2.2.2.1 hBare.2.2.2.2.2.2.2.2.1
  have hExFl0 := v.hArb.2.2.2.1 hExClean
  have hWbFl1 : v.arbIn.2.2.2.2.1.2.2.2.2.1 = v.wbCommit.2.1 := by
    rw [v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hWbBus0, hCsrT0.1, hCsrT0.2]
    simp
  have hWbFl2 : v.arbIn.2.2.2.2.1.2.2.2.2.2.1 = v.wbCommit.2.1 := by
    rw [v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hWbBus0]; simp
  have hExJmp0 : v.jumpIn.2.2.2.1.1 = 0#1 := v.hJmp.2.1 (by
    rcases hExClean with h0 | h1; exact Or.inl h0; exact Or.inr ⟨h1.2.1, h1.2.2.1⟩)
  have hCsrJmp0 : v.jumpIn.2.1.1 = 0#1 := by
    rw [v.hJmp.2.2.2.1, hCsrT0.1, hCsrT0.2]; decide
  have hA := fourStageArb_props v.arbIn
  rw [← v.hArb.1] at hA
  have hWbStEq : v.arbOut.2.2.2.1.2.2.2.1 = v.wbCommit.2.2.2.1 := by
    rw [hA.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp
  have hWbRemEq : v.arbOut.2.2.2.1.2.1 = v.wbCommit.2.1 := by
    rw [hA.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hWbFl2]; simp
  have hMemRemEq : v.arbOut.2.2.1.2.1 = v.wbCommit.2.1 := by
    rw [hA.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hWbFl1]
    simp
  have hMemStEq : v.arbOut.2.2.1.2.2.2.1 = (v.arbIn.2.2.2.1.2.1 ||| v.wbCommit.2.2.2.1) := by
    rw [hA.2.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.1, hWbStEq]; simp
  have hMemMovEq : v.arbOut.2.2.1.2.2.2.2.1 =
      (BitVec.ofBool (v.arbOut.2.2.1.2.2.2.1 == 0#1) &&&
        BitVec.ofBool (v.wbCommit.2.1 == 0#1)) := by
    rw [hA.2.2.2.2.1, hMemRemEq]
  have hExRemEq : v.arbOut.2.1.2.1 =
      (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1)) := by
    rw [hA.2.2.2.2.2.1, hExFl0.1, hExFl0.2.2, v.hArb.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hWbFl1]
    rcases bv1_cases v.wbCommit.2.1 with h1 | h1 <;>
    rcases bv1_cases ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) with h2 | h2 <;>
    rw [h1, h2] <;> decide
  have hExStEq : v.arbOut.2.1.2.2.2.1 = (v.arbIn.2.2.1.2.1 ||| v.arbOut.2.2.1.2.2.2.1) := by
    rw [hA.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.1, hMemStEq, hWbStEq]
    rcases bv1_cases v.arbIn.2.2.2.1.2.1 with h1 | h1 <;>
    rcases bv1_cases v.wbCommit.2.2.2.1 with h2 | h2 <;> rw [h1, h2] <;> simp
  have hExMovEq : v.arbOut.2.1.2.2.2.2.1 =
      (BitVec.ofBool (v.arbOut.2.1.2.2.2.1 == 0#1) &&&
        BitVec.ofBool (v.arbOut.2.1.2.1 == 0#1)) := hA.2.2.2.2.2.2.2.1
  have hDecRemEq : v.arbOut.1.2.1 =
      (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1)) := by
    have hInh0 : (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.2.1 = 0#1 := hDbgIdle.2.2
    rw [hA.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.1, hInh0, hDecNoE, hExFl0.1, hExFl0.2.1,
      v.hArb.2.2.2.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hWbFl1]
    rcases bv1_cases v.wbCommit.2.1 with h1 | h1 <;>
    rcases bv1_cases ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) with h2 | h2 <;>
    rw [h1, h2] <;> decide
  have hDecMovProps :
      (v.arbOut.1.2.2.2.2.1 = 1#1 →
        v.arbIn.2.1.2.1 = 0#1 ∧ v.arbOut.2.1.2.2.2.1 = 0#1 ∧ v.arbOut.1.2.1 = 0#1) ∧
      (v.arbOut.2.1.2.2.2.1 = 1#1 → v.arbOut.1.2.2.2.2.1 = 0#1) ∧
      (v.arbOut.1.2.1 = 1#1 → v.arbOut.1.2.2.2.2.1 = 0#1) := by
    have hM := hA.2.2.2.2.2.2.2.2.2.1
    have hS := hA.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨fun h1 => ?_, fun hES1 => ?_, fun hDR1 => ?_⟩
    · rw [hM] at h1
      obtain ⟨hSt0, hR0⟩ := (bv1_and_eq_one_iff _ _).mp h1
      have hSt0' : v.arbOut.1.2.2.2.1 = 0#1 := beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp hSt0)
      have hR0' : v.arbOut.1.2.1 = 0#1 := beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp hR0)
      rw [hS] at hSt0'
      have hSelf0 : v.arbIn.2.1.2.1 = 0#1 := by
        rcases bv1_cases v.arbIn.2.1.2.1 with h0 | h1'; exact h0
        rw [h1', bv1_one_or] at hSt0'; exact absurd hSt0' (by decide)
      have hES0 : v.arbOut.2.1.2.2.2.1 = 0#1 := by
        rcases bv1_cases v.arbOut.2.1.2.2.2.1 with h0 | h1'; exact h0
        rw [h1', bv1_one_or, bv1_or_one, bv1_or_one] at hSt0'; exact absurd hSt0' (by decide)
      exact ⟨hSelf0, hES0, hR0'⟩
    · rw [hM, hS, hES1, bv1_one_or, bv1_or_one, bv1_or_one]; simp
    · rw [hM, hDR1]; simp
  exact ⟨hRst0, hDbgC0, hPtwM0, hPtwW0, hCsrT0, hMmuOut, hWbBus0, hStiRvc, hStiInj0, hStiV,
    hStiInst, hDecNoE, hExFl0, ⟨hWbFl1, hWbFl2⟩, hExJmp0, hCsrJmp0, hWbStEq, hWbRemEq, hMemRemEq,
    hMemStEq, hMemMovEq, hExRemEq, hExStEq, hExMovEq, hDecRemEq, hDecMovProps⟩

/-! ## 4. Presence & Architectural/Ghost State Propagation -/

/-- Exact ghost-queue stage-presence and `(archReg_k, archMem_k)` propagation across 1 cycle. -/
theorem pipeGhost_presence_and_arch_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g)
    (hBare' : CoreBareMModeInv s')
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) :
    let g' := nextPipeGhost v g
    let st' := StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)
    g'.archReg0 = qvecGet (cpuRegFile s'.1).2.2.1 ∧
    g'.archMem0 = applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem ∧
    (g'.wbG.isSome ↔ st'.wb.valid = 1#1) ∧
    (g'.memG.isSome ↔ st'.mem.valid = 1#1) ∧
    (g'.exG.isSome ↔ st'.ex.valid = 1#1) ∧
    (v.arbOut.2.2.2.1.2.2.2.1 = 0#1 → v.wbCommit.2.1 = 0#1 →
      g'.archReg0 = g.archReg1 ∧ g'.archMem0 = g.archMem1) ∧
    (v.arbOut.2.2.2.1.2.2.2.1 = 1#1 → v.arbOut.2.2.2.1.2.1 = 0#1 →
      g'.archReg0 = g.archReg0 ∧ g'.archMem0 = g.archMem0 ∧ g'.wbG = g.wbG) ∧
    (v.arbOut.2.2.1.2.2.2.1 = 0#1 → v.wbCommit.2.1 = 0#1 →
      g'.archReg1 = g.archReg2 ∧ g'.archMem1 = g.archMem2) ∧
    (v.arbOut.2.2.1.2.2.2.1 = 1#1 → v.arbOut.2.2.1.2.1 = 0#1 →
      g'.archReg1 = g.archReg1 ∧ g'.archMem1 = g.archMem1 ∧ g'.memG = g.memG) ∧
    (v.arbOut.2.1.2.2.2.1 = 0#1 → v.arbOut.2.1.2.1 = 0#1 →
      g'.archReg2 = g.archReg3 ∧ g'.archMem2 = g.archMem3) ∧
    (v.arbOut.2.1.2.2.2.1 = 1#1 → v.arbOut.2.1.2.1 = 0#1 →
      g'.archReg2 = g.archReg2 ∧ g'.archMem2 = g.archMem2 ∧ g'.exG = g.exG) := by
  let wbCIn : PipeArb.WbCommitIn.interp :=
    ((cpuStages s.1).2.2.1.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1, (cpuStages s.1).2.2.2.1.2.1,
     (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.1,
     v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1,
     v.dcComb.1.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.1, ())
  have hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData) :=
    fun h1 h2 => (hSide.decInImg h1 h2).2.2
  have hArch : (nextPipeGhost v g).archReg0 = qvecGet (cpuRegFile s'.1).2.2.1 ∧
      (nextPipeGhost v g).archMem0 = applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem := by
    dsimp only [nextPipeGhost]
    rcases bv1_cases v.wbCommit.1 with hF0 | hF1
    · simp only [hF0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
      have hSt := wb_stutter_preserves_arch_of_pipeGhostInv img baseAddr s s' env env' inp g
        hInv hStep hNoRst hDbgIdle (v.hWbCommit.1 ▸ hF0) hDecNoExc
        hBare'.hadExcZero hBare'.excValidsZero
      exact ⟨hSt.1.symm, hSt.2.1.symm⟩
    · simp only [hF1, ↓reduceIte]
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 :=
        ((wbCommit_eval_props wbCIn).1 (v.hWbCommit.2 ▸ hF1)).1
      cases hWG : g.wbG with
      | none =>
        have := hInv.wbPresence.mpr hW1; simp [hWG] at this
      | some w =>
        have hCm := wb_commit_updates_arch_of_pipeGhostInv img baseAddr s s' env env' inp g w
          hInv hStep hNoRst hDbgIdle hWG (v.hWbCommit.1 ▸ hF1) hDecNoExc
          hBare'.hadExcZero hBare'.excValidsZero
        simp only [PipeGhost.archReg1, PipeGhost.archMem1, hWG, Option.elim]
        exact ⟨hCm.2.1.symm, hCm.2.2.1.symm⟩
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hInv.bareMMode.excValidsZero
    rw [hE0, hW.wbBusExc0]; simp
  have hForce0 := v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.2 hW.mmuBypass.2
  have hStg := stageRegsNext_full_vals (cpuStages s.1)
    (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
      v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
      v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
      v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
    v.stgDp hWbExc0 hForce0
  have hStgEq : StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1) =
      StageRegs.PipeStagesStateRec.ofQ (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        (0#1, (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
          v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
          v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
          v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
            ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ()),
         v.stgDp, ())).1 := by
    rw [v.hStages.1, hW.effRst0]
  have hWbPres : (nextPipeGhost v g).wbG.isSome ↔
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb.valid = 1#1 := by
    rw [hStgEq, hStg.2.2.2.2.2.2.1]
    dsimp only [nextPipeGhost, StageRegs.StageArbCtrlRec.ofQ]
    rcases bv1_cases v.arbOut.2.2.2.1.2.2.2.1 with hS0 | hS1
    · simp only [hS0, ↓reduceIte]
      rcases bv1_cases v.arbOut.2.2.1.2.2.2.2.1 with hM0 | hM1
      · simp [hM0]
      · simp only [hM1, ↓reduceIte, bv1_and_one]; exact hInv.memPresence
    · simp only [hS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte]
      rcases bv1_cases v.arbOut.2.2.2.1.2.1 with hR0 | hR1
      · simp only [hR0, show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, bv1_one_and, ↓reduceIte]
        exact hInv.wbPresence
      · simp [hR1]
  have hMemPres : (nextPipeGhost v g).memG.isSome ↔
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid = 1#1 := by
    rw [hStgEq, hStg.2.2.2.1]
    dsimp only [nextPipeGhost, StageRegs.StageArbCtrlRec.ofQ]
    rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hS0 | hS1
    · simp only [hS0, ↓reduceIte]
      rcases bv1_cases v.arbOut.2.1.2.2.2.2.1 with hM0 | hM1
      · simp [hM0]
      · simp only [hM1, ↓reduceIte, bv1_and_one]; exact hInv.exPresence
    · simp only [hS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte]
      rcases bv1_cases v.arbOut.2.2.1.2.1 with hR0 | hR1
      · simp only [hR0, show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, bv1_one_and, ↓reduceIte]
        exact hInv.memPresence
      · simp [hR1]
  have hExPres : (nextPipeGhost v g).exG.isSome ↔
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.valid = 1#1 := by
    rw [hStgEq, hStg.1]
    dsimp only [nextPipeGhost, StageRegs.StageArbCtrlRec.ofQ]
    rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hS0 | hS1
    · simp only [hS0, ↓reduceIte]
      rcases bv1_cases v.stitch.2.2.2.2.2.1 with hD0 | hD1
      · simp [hD0]
      · rcases bv1_cases v.arbOut.1.2.2.2.2.1 with hM0 | hM1
        · simp [hD1, hM0]
        · simp [hD1, hM1]
    · simp only [hS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte]
      rcases bv1_cases v.arbOut.2.1.2.1 with hR0 | hR1
      · simp only [hR0, show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, bv1_one_and, ↓reduceIte]
        exact hInv.exPresence
      · simp [hR1]
  have hWbAdvArch : v.arbOut.2.2.2.1.2.2.2.1 = 0#1 → v.wbCommit.2.1 = 0#1 →
      (nextPipeGhost v g).archReg0 = g.archReg1 ∧ (nextPipeGhost v g).archMem0 = g.archMem1 := by
    intro hWS0 hRd0
    have hCSt0 : v.wbCommit.2.2.2.1 = 0#1 := hW.wbStuckEq.symm.trans hWS0
    dsimp only [nextPipeGhost]
    cases hWG : g.wbG with
    | none =>
      have hW0 : (cpuStages s.1).2.2.1.1 = 0#1 := by
        rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1; exact h0
        have := hInv.wbPresence.mpr h1; simp [hWG] at this
      have hF0 : v.wbCommit.1 = 0#1 := by
        rcases bv1_cases v.wbCommit.1 with h0 | h1; exact h0
        exact absurd (((wbCommit_eval_props wbCIn).1 (v.hWbCommit.2 ▸ h1)).1.symm.trans hW0)
          (by decide)
      simp [hF0, PipeGhost.archReg1, PipeGhost.archMem1, hWG]
    | some w =>
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := hInv.wbPresence.mp (by simp [hWG])
      have hF1 : v.wbCommit.1 = 1#1 := by
        rcases bv1_cases v.wbCommit.1 with h0 | h1
        · exfalso
          rcases (wbCommit_eval_props wbCIn).2.2.2.2 hW1 (v.hWbCommit.2 ▸ h0)
              (v.hWbCommit.2 ▸ hW.wbBusExc0) with hR1 | hS1
          · exact absurd ((v.hWbCommit.2.symm ▸ hR1).symm.trans hRd0) (by decide)
          · exact absurd ((v.hWbCommit.2.symm ▸ hS1).symm.trans hCSt0) (by decide)
        · exact h1
      simp [hF1]
  have hWbHoldArch : v.arbOut.2.2.2.1.2.2.2.1 = 1#1 → v.arbOut.2.2.2.1.2.1 = 0#1 →
      (nextPipeGhost v g).archReg0 = g.archReg0 ∧ (nextPipeGhost v g).archMem0 = g.archMem0 ∧
      (nextPipeGhost v g).wbG = g.wbG := by
    intro hWS1 hWR0
    have hCSt1 : v.wbCommit.2.2.2.1 = 1#1 := hW.wbStuckEq.symm.trans hWS1
    have hF0 : v.wbCommit.1 = 0#1 := by
      rcases bv1_cases v.wbCommit.1 with h0 | h1; exact h0
      exfalso
      have hS0 : v.wbCommit.2.2.2.1 = 0#1 := by
        rw [v.hWbCommit.2]; exact ((wbCommit_eval_props wbCIn).1 (v.hWbCommit.2 ▸ h1)).2.2.2
      exact absurd (hS0.symm.trans hCSt1) (by decide)
    dsimp only [nextPipeGhost]
    simp [hF0, hWS1, hWR0]
  have hMemAdvArch : v.arbOut.2.2.1.2.2.2.1 = 0#1 → v.wbCommit.2.1 = 0#1 →
      (nextPipeGhost v g).archReg1 = g.archReg2 ∧ (nextPipeGhost v g).archMem1 = g.archMem2 := by
    intro hMS0 hRd0
    have hWS0 : v.arbOut.2.2.2.1.2.2.2.1 = 0#1 := by
      rw [hW.memStuckEq] at hMS0; rw [hW.wbStuckEq]
      rcases bv1_cases v.wbCommit.2.2.2.1 with h0 | h1; exact h0
      rw [h1, bv1_or_one] at hMS0; exact absurd hMS0 (by decide)
    have hMM1 : v.arbOut.2.2.1.2.2.2.2.1 = 1#1 := by rw [hW.memMovEq, hMS0, hRd0]; decide
    have hA0 := hWbAdvArch hWS0 hRd0
    have hWG' : (nextPipeGhost v g).wbG = g.memG := by dsimp only [nextPipeGhost]; simp [hWS0, hMM1]
    simp only [PipeGhost.archReg1, PipeGhost.archMem1, PipeGhost.archReg2, PipeGhost.archMem2,
      hWG', hA0.1, hA0.2, and_self]
  have hMemHoldArch : v.arbOut.2.2.1.2.2.2.1 = 1#1 → v.arbOut.2.2.1.2.1 = 0#1 →
      (nextPipeGhost v g).archReg1 = g.archReg1 ∧ (nextPipeGhost v g).archMem1 = g.archMem1 ∧
      (nextPipeGhost v g).memG = g.memG := by
    intro hMS1 hMR0
    have hMG' : (nextPipeGhost v g).memG = g.memG := by
      dsimp only [nextPipeGhost]; simp [hMS1, hMR0]
    have hRd0 : v.wbCommit.2.1 = 0#1 := hW.memRemEq.symm.trans hMR0
    rcases bv1_cases v.arbOut.2.2.2.1.2.2.2.1 with hWS0 | hWS1
    · have hMM0 : v.arbOut.2.2.1.2.2.2.2.1 = 0#1 := by rw [hW.memMovEq, hMS1]; simp
      have hWG' : (nextPipeGhost v g).wbG = none := by dsimp only [nextPipeGhost]; simp [hWS0, hMM0]
      have hA0 := hWbAdvArch hWS0 hRd0
      exact ⟨by simp [PipeGhost.archReg1, hWG', hA0.1],
        by simp [PipeGhost.archMem1, hWG', hA0.2], hMG'⟩
    · have hWR0 : v.arbOut.2.2.2.1.2.1 = 0#1 := hW.wbRemEq.trans hRd0
      have hH := hWbHoldArch hWS1 hWR0
      exact ⟨by simp [PipeGhost.archReg1, hH.2.2, hH.1],
        by simp [PipeGhost.archMem1, hH.2.2, hH.2.1], hMG'⟩
  have hExAdvArch : v.arbOut.2.1.2.2.2.1 = 0#1 → v.arbOut.2.1.2.1 = 0#1 →
      (nextPipeGhost v g).archReg2 = g.archReg3 ∧ (nextPipeGhost v g).archMem2 = g.archMem3 := by
    intro hES0 hER0
    have hRd0 : v.wbCommit.2.1 = 0#1 := by
      rw [hW.exRemEq] at hER0
      rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
      rw [h1, bv1_one_or] at hER0; exact absurd hER0 (by decide)
    have hMS0 : v.arbOut.2.2.1.2.2.2.1 = 0#1 := by
      rw [hW.exStuckEq] at hES0
      rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with h0 | h1; exact h0
      rw [h1, bv1_or_one] at hES0; exact absurd hES0 (by decide)
    have hEM1 : v.arbOut.2.1.2.2.2.2.1 = 1#1 := by rw [hW.exMovEq, hES0, hER0]; decide
    have hA1 := hMemAdvArch hMS0 hRd0
    have hMG' : (nextPipeGhost v g).memG = g.exG := by dsimp only [nextPipeGhost]; simp [hMS0, hEM1]
    simp only [PipeGhost.archReg2, PipeGhost.archMem2, PipeGhost.archReg3, PipeGhost.archMem3,
      hMG', hA1.1, hA1.2, and_self]
  have hExHoldArch : v.arbOut.2.1.2.2.2.1 = 1#1 → v.arbOut.2.1.2.1 = 0#1 →
      (nextPipeGhost v g).archReg2 = g.archReg2 ∧ (nextPipeGhost v g).archMem2 = g.archMem2 ∧
      (nextPipeGhost v g).exG = g.exG := by
    intro hES1 hER0
    have hEG' : (nextPipeGhost v g).exG = g.exG := by dsimp only [nextPipeGhost]; simp [hES1, hER0]
    have hRd0 : v.wbCommit.2.1 = 0#1 := by
      rw [hW.exRemEq] at hER0
      rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
      rw [h1, bv1_one_or] at hER0; exact absurd hER0 (by decide)
    rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
    · have hEM0 : v.arbOut.2.1.2.2.2.2.1 = 0#1 := by rw [hW.exMovEq, hES1]; simp
      have hMG' : (nextPipeGhost v g).memG = none := by
        dsimp only [nextPipeGhost]; simp [hMS0, hEM0]
      have hA1 := hMemAdvArch hMS0 hRd0
      exact ⟨by simp [PipeGhost.archReg2, hMG', hA1.1],
        by simp [PipeGhost.archMem2, hMG', hA1.2], hEG'⟩
    · have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := hW.memRemEq.trans hRd0
      have hH := hMemHoldArch hMS1 hMR0
      exact ⟨by simp [PipeGhost.archReg2, hH.2.2, hH.1],
        by simp [PipeGhost.archMem2, hH.2.2, hH.2.1], hEG'⟩
  exact ⟨hArch.1, hArch.2, hWbPres, hMemPres, hExPres,
    hWbAdvArch, hWbHoldArch, hMemAdvArch, hMemHoldArch, hExAdvArch, hExHoldArch⟩

/-! ## 5. WriteBack Stage Preservation (`wbStageSpec_preserve`) -/

private theorem readWord32_writeMasked32_ne (mem : PhysMem) (a b d : BitVec 32) (m : BitVec 4)
    (hNe : wordAlign32 a ≠ wordAlign32 b) :
    (mem.writeMasked32 (wordAlign32 b) d m).readWord32 (wordAlign32 a) =
      mem.readWord32 (wordAlign32 a) := by
  have hByte : ∀ k : Nat, k < 4 →
      mem.writeMasked32 (wordAlign32 b) d m (wordAlign32 a + BitVec.ofNat 32 k) =
        mem (wordAlign32 a + BitVec.ofNat 32 k) := fun k hk => by
    have hAl0 : ∀ x : BitVec 32, (wordAlign32 x).toNat % 4 = 0 := fun x => by
      have h0 : (wordAlign32 x).getLsbD 0 = false ∧ (wordAlign32 x).getLsbD 1 = false := by
        unfold wordAlign32; simp
      have h0' : (wordAlign32 x).toNat % 2 = 0 := by
        have := h0.1; simp [BitVec.getLsbD, Nat.testBit] at this; omega
      have h1' : (wordAlign32 x).toNat / 2 % 2 = 0 := by
        have := h0.2; simp [BitVec.getLsbD, Nat.testBit] at this; omega
      omega
    have hNeB : ∀ j : Nat, j < 4 →
        wordAlign32 a + BitVec.ofNat 32 k ≠ wordAlign32 b + BitVec.ofNat 32 j := fun j hj hEq => by
      have ha4 := hAl0 a; have hb4 := hAl0 b
      have haLt : (wordAlign32 a).toNat < 2 ^ 32 := (wordAlign32 a).isLt
      have hbLt : (wordAlign32 b).toNat < 2 ^ 32 := (wordAlign32 b).isLt
      have hNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
      have hSame : (wordAlign32 a).toNat = (wordAlign32 b).toNat := by omega
      exact hNe (BitVec.eq_of_toNat_eq hSame)
    have hWb : ∀ (m' : PhysMem) (ad : BitVec 32) (v0 : BitVec 8),
        wordAlign32 a + BitVec.ofNat 32 k ≠ ad →
        m'.writeByte ad v0 (wordAlign32 a + BitVec.ofNat 32 k) =
          m' (wordAlign32 a + BitVec.ofNat 32 k) := fun m' ad v0 hne => by
      unfold PhysMem.writeByte; simp [hne]
    have h0 := hNeB 0 (by decide); simp only [BitVec.add_zero] at h0
    have h1 := hNeB 1 (by decide); have h2 := hNeB 2 (by decide); have h3 := hNeB 3 (by decide)
    unfold PhysMem.writeMasked32
    split <;> (try rw [hWb _ _ _ h3]) <;>
    split <;> (try rw [hWb _ _ _ h2]) <;>
    split <;> (try rw [hWb _ _ _ h1]) <;>
    split <;> (try rw [hWb _ _ _ h0]) <;> rfl
  unfold PhysMem.readWord32
  have hb0 := hByte 0 (by decide); simp only [BitVec.add_zero] at hb0
  rw [hByte 3 (by decide), hByte 2 (by decide), hByte 1 (by decide), hb0]

private theorem wbCommit_stuck_and_redo (inp : PipeArb.WbCommitIn.interp) :
    let o := PipeArb.wbCommitEval.eval inp
    (inp.1 = 1#1 → inp.2.1 = 1#1 → inp.2.2.1 = 0#1 → inp.2.2.2.2.2.2.1 = 1#1 →
      o.2.2.2.1 = 1#1) ∧
    (inp.1 = 1#1 → inp.2.1 = 1#1 → inp.2.2.1 = 0#1 → inp.2.2.2.2.2.1 = 1#1 →
      o.2.1 = 1#1) := by
  rcases inp with ⟨wv, wme, wds, wrf, wenv, dcr, dch, dca, dcm, dcu, ⟨⟩⟩
  refine ⟨fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 => ?_⟩
  · subst h1; subst h2; subst h3; subst h4
    change (1#1 &&& ((1#1 &&& 1#1) ||| 0#1)) = 1#1; decide
  · subst h1; subst h2; subst h3; subst h4
    change ((1#1 &&& 1#1) &&& 1#1) = 1#1; decide

private theorem dcacheWbComb_sBLdrValid_implies (inp : DataCache.DCacheWbCombIn.interp)
    (h1 : (DataCache.dcacheWbCombMod.eval inp).2.2.1.2.2.1 = 1#1) :
    inp.2.1 = 1#1 ∧ (DataCache.dcacheWbCombMod.eval inp).1.2.2.2.1 = 1#1 := by
  rcases inp with ⟨⟨sA, ⟨pA, io, pg, aR, aW, exc, ref, ⟨⟩⟩,
    ⟨ways, ⟨wr, sz, lr, am, sw, al, ⟨⟩⟩, te, col, un, hits, msk, ⟨⟩⟩, ctrl, ⟨⟩⟩,
    wbV, stD, mcRdy, mrV, mrD, mrE, ⟨⟩⟩
  rcases bv1_cases wbV with rfl | rfl
  · exfalso
    have h0 : (DataCache.dcacheWbCombMod.eval ((sA, (pA, io, pg, aR, aW, exc, ref, ()),
        (ways, (wr, sz, lr, am, sw, al, ()), te, col, un, hits, msk, ()), ctrl, ()),
        0#1, stD, mcRdy, mrV, mrD, mrE, ())).2.2.1.2.2.1 = 0#1 := by
      change (0#1 &&& _) = 0#1; simp
    exact absurd (h0.symm.trans h1) (by decide)
  · refine ⟨rfl, ?_⟩
    rcases bv1_cases io with rfl | rfl
    · have hR1 := ((bv1_and_eq_one_iff _ _).mp h1).2
      have hR2 := ((bv1_and_eq_one_iff _ _).mp hR1).2
      have hHB0 := (bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hR2).1
      have hR3 := ((bv1_and_eq_one_iff _ _).mp hR2).2
      have hAb0 := (bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hR3).2
      change (BitVec.ofBool (1#1 == 0#1) ||| (BitVec.ofBool (_ == 0#1) &&&
        (if (0#1 != 0#1) = true then _ else (BitVec.ofBool (_ == 0#1) ||| _)))) = 1#1
      rw [hHB0, hAb0]; simp [bv1_one_or]
    · exfalso
      have h0 : (DataCache.dcacheWbCombMod.eval ((sA, (pA, 1#1, pg, aR, aW, exc, ref, ()),
        (ways, (wr, sz, lr, am, sw, al, ()), te, col, un, hits, msk, ()), ctrl, ()),
        1#1, stD, mcRdy, mrV, mrD, mrE, ())).2.2.1.2.2.1 = 0#1 := by
        change (1#1 &&& (BitVec.ofBool (1#1 == 0#1) &&& _)) = 0#1; simp
      exact absurd (h0.symm.trans h1) (by decide)

private theorem dcache_sBLoaderValid_zero_of_wbStuck0 (s : CoreBridge.CoreWithRams)
    {s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {coreO : VexCoreOut.interp}
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) (hWS0 : v.arbOut.2.2.2.1.2.2.2.1 = 0#1) :
    v.dcComb.2.2.1.2.2.1 = 0#1 := by
  rcases bv1_cases v.dcComb.2.2.1.2.2.1 with h0 | h1; exact h0
  exfalso
  have hCSt0 : v.wbCommit.2.2.2.1 = 0#1 := hW.wbStuckEq.symm.trans hWS0
  have hImp := dcacheWbComb_sBLdrValid_implies _ (v.hW1.2.2.2 ▸ h1)
  have hV1 : v.dcWbValid = 1#1 := hImp.1
  have hHalt1 : v.dcComb.1.2.2.2.1 = 1#1 := v.hW1.2.2.2.symm ▸ hImp.2
  have hWbMem1 : (cpuStages s.1).2.2.1.1 = 1#1 ∧
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := by
    rw [v.hW1.2.2.1, hW.ptwWb0, bv1_or_zero] at hV1
    exact (bv1_and_eq_one_iff _ _).mp hV1
  have hS1 : v.wbCommit.2.2.2.1 = 1#1 := by
    rw [v.hWbCommit.2]
    exact (wbCommit_stuck_and_redo _).1 hWbMem1.1 hWbMem1.2 hW.ptwWb0 hHalt1
  exact absurd (hS1.symm.trans hCSt0) (by decide)

private theorem dcache_loaderValid_zero_of_memMemEn_adv {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (_hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v)
    (hMemV1 : (cpuStages s.1).2.1.1 = 1#1)
    (hMemEn1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.wb.memEn = 1#1)
    (hRd0 : v.wbCommit.2.1 = 0#1) :
    dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 0#1 := by
  rcases bv1_cases (dcCtrlLoaderValid (dcCtrl (cpuDCache s.1))) with h0 | h1; exact h0
  exfalso
  have hLI := hAux.dcLoaderPipeInv h1
  rcases bv1_cases (dcCtrlLoaderValidPrev (dcCtrl (cpuDCache s.1))) with hP0 | hP1
  · obtain ⟨hWV1, hWEn1, _⟩ := hLI.2 hP0
    have hDcRedo1 : v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1 = 1#1 := by
      rw [v.hW1.2.2.2]
      have h1' : (cpuDCache s.1).2.2.2.1.2.2.2.2.2.2.2.1 = 1#1 := h1
      have hP0' : (cpuDCache s.1).2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 := hP0
      change (_ ||| ((cpuDCache s.1).2.2.2.1.2.2.2.2.2.2.2.1 &&&
        BitVec.ofBool ((cpuDCache s.1).2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1))) = 1#1
      rw [h1', hP0']; simp [bv1_or_one]
    have hR1 : v.wbCommit.2.1 = 1#1 := by
      rw [v.hWbCommit.2]
      exact (wbCommit_stuck_and_redo _).2 hWV1 hWEn1 hW.ptwWb0 hDcRedo1
    exact absurd (hR1.symm.trans hRd0) (by decide)
  · exact absurd ((hLI.1 hP1).1 hMemV1 |>.symm.trans hMemEn1) (by decide)

private theorem inM2Addr_wordAlign32 (a : BitVec 32) (hM2 : InM2Addr a) :
    InM2Addr (wordAlign32 a) := by
  unfold InM2Addr at hM2 ⊢; unfold wordAlign32
  have h0 : (a &&& 4294967292#32).toNat = a.toNat - a.toNat % 4 := by
    have hEq : (a &&& 4294967292#32) =
        BitVec.cast (by decide : 30 + 2 = 32) (a.extractLsb' 2 30 ++ 0#2) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_and]
      by_cases h2 : j < 2
      · simp only [h2, ↓reduceIte]
        have hF : (4294967292#32 : BitVec 32).getLsbD j = false := by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide
        rw [hF, Bool.and_false]
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide
      · simp only [h2, ↓reduceIte, show j - 2 < 30 by omega, decide_true, Bool.true_and,
          show 2 + (j - 2) = j by omega]
        have hT : (4294967292#32 : BitVec 32).getLsbD j = true := by
          have hEq' : (4294967292#32 : BitVec 32) = ~~~3#32 := by decide
          simp only [hEq', BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
          have h3 : (3#32 : BitVec 32).getLsbD j = false := by
            simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
            exact Nat.testBit_lt_two_pow (by
              have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega); omega)
          rw [h3]; rfl
        rw [hT, Bool.and_true]
    rw [hEq]
    have hLt32 : a.toNat < 2 ^ 32 := a.isLt
    simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero, BitVec.toNat_ofNat]
    omega
  rw [h0]; omega

set_option maxHeartbeats 600000 in
private theorem wbStageSpec_memStageBMatch_adv {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g) (hBare' : CoreBareMModeInv s')
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) (w' : StageGhostEntry) (hWG' : g.memG = some w')
    (hWS0 : v.arbOut.2.2.2.1.2.2.2.1 = 0#1) (hMM1 : v.arbOut.2.2.1.2.2.2.2.1 = 1#1)
    (hMem1 : w'.ctrl.memEn = 1#1) :
    let wb := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb
    let dc := DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)
    let g' := nextPipeGhost v g
    w'.ctrl.isMul = 0#1 ∧
    w'.storeAddr = (evalQFns AluBranchShift.srcPluginFn
      (0#1, w'.rs1Val, w'.rs2Val, w'.pc, w'.inst.extractLsb' 7 25, w'.ctrl.src1Ctrl.toQ,
       w'.ctrl.src2Ctrl.toQ, w'.ctrl.src2ForceZero, w'.ctrl.srcLessUns,
       w'.ctrl.srcUseSubLess, ())).2.2.1 ∧
    wb.rfData = w'.storeAddr ∧
    dc.stageBMmu.physicalAddress = w'.storeAddr ∧
    dc.stageBMmu.isIoAccess = 0#1 ∧ dc.stageBMmu.isPaging = 0#1 ∧
    dc.stageBMmu.allowRead = 1#1 ∧ dc.stageBMmu.allowWrite = 1#1 ∧
    dc.stageBMmu.exception = 0#1 ∧ dc.stageBMmu.refilling = 0#1 ∧
    dc.stageB.req.wr = w'.ctrl.memWr ∧
    dc.stageB.req.size = w'.inst.extractLsb' 12 2 ∧
    dc.stageB.req.isLrsc = 0#1 ∧ dc.stageB.req.isAmo = 0#1 ∧
    dc.stageB.unaligned = 0#1 ∧
    dc.stageB.mask = w'.storeMask ∧
    (dc.stageB.waysHits &&& dc.stageB.tagErrs) = 0#4 ∧
    (w'.ctrl.memWr = 1#1 →
      w'.ctrl.rfWe = 0#1 ∧
      w'.storeData = Lsu.lsuStoreAlignMod.eval (w'.inst.extractLsb' 12 2, w'.rs2Val, ()) ∧
      wb.storeData = w'.storeData ∧ dc.ctrl.loaderValid = 0#1) ∧
    (w'.ctrl.memWr = 0#1 → dc.stageB.waysHits ≠ 0#4 →
      (dc.stageB.collisions &&& dc.stageB.waysHits) = 0#4 →
      (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn)
        (.const dc.stageB.waysHits)
        (.const (t := QType.array (.bits 32) 4) dc.stageB.ways)).interp =
        g'.archMem0.readWord32 (wordAlign32 w'.storeAddr)) := by
  have hPres := pipeGhost_presence_and_arch_preserve hInv hStep hNoRst hDbgIdle hSide hBare' v hW
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hInv.bareMMode.excValidsZero
    rw [hE0, hW.wbBusExc0]; simp
  let arbT : StageRegs.StageArbCtrl.interp :=
    (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
      v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
      v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
      v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
  have hStg := stageRegsNext_full_vals (cpuStages s.1) arbT v.stgDp hWbExc0
    (v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.2 hW.mmuBypass.2)
  have hStgEq : StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1) =
      StageRegs.PipeStagesStateRec.ofQ (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        (0#1, arbT, v.stgDp, ())).1 := by rw [v.hStages.1, hW.effRst0]
  have hDcP := dcacheNext_stageAB_projs v.dcIn (v.hDc.2.2.1.trans hW.effRst0)
    (by rw [v.hDc.2.2.2.1]; exact hInv.bareMMode.dcFlushDone)
  have hMS0 : v.arbOut.2.2.1.2.2.2.1 = 0#1 := by
    rw [hW.memMovEq] at hMM1
    exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hMM1).1)
  have hRd0 : v.wbCommit.2.1 = 0#1 := by
    rw [hW.memMovEq] at hMM1
    exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hMM1).2)
  have hArch := hPres.2.2.2.2.2.1 hWS0 hRd0
  have hMs := hInv.stageSpec.memSpec w' hWG'
  have hWbNext := hStg.2.2.2.2.2.2.2.1 hWS0
  have hM1 : (cpuStages s.1).2.1.1 = 1#1 := hInv.memPresence.mp (by simp [hWG'])
  have hDecP := rv32Decode_bareMMode_props w'.inst hMs.execMatch.1
  dsimp only
  have hMmuEn1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.wb.memEn = 1#1 :=
    hMs.stageMatch.2.2.2.2.2.2.1.trans hMem1
  have hLdr0 := dcache_loaderValid_zero_of_memMemEn_adv hInv hAux v hW hM1 hMmuEn1 hRd0
  have hP2Ldr0 := dcache_sBLoaderValid_zero_of_wbStuck0 s v hW hWS0
  have hSA := hAux.memStageAInv w' hWG' hMem1
  have hEx := hMs.execMatch.2
  dsimp only [InstExecMatchesDatapath] at hEx
  have hM1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.memEn =
      1#1 := hMem1
  simp only [hM1', ↓reduceIte] at hEx
  have hStAddr : w'.storeAddr = (evalQFns AluBranchShift.srcPluginFn
      (0#1, w'.rs1Val, w'.rs2Val, w'.pc, w'.inst.extractLsb' 7 25, w'.ctrl.src1Ctrl.toQ,
       w'.ctrl.src2Ctrl.toQ, w'.ctrl.src2ForceZero, w'.ctrl.srcLessUns,
       w'.ctrl.srcUseSubLess, ())).2.2.1 := by
    rw [hSA.1, hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hAluAdd : w'.ctrl.aluCtrl = .addSub := (hDecP.2.2.2.1 hMem1).2.2.2.1
    rw [hAluAdd]; rfl
  have hDcAdv := hDcP.2.2.2.2.2.2.1 (by rw [v.hDc.2.2.2.2.2.2.2.1]; exact hWS0)
  have hDcMmu := hDcAdv.2.2.2.2.2.2 (by rw [v.hDc.2.2.2.1]; exact hLdr0)
    (by rw [v.hDc.2.2.2.2.1]; exact hP2Ldr0)
  have hDcInMs := v.hDc.2.2.2.2.2.2.1
  have hMmuAddr : (DataCache.DCacheMmuRspRec.ofQ v.dcIn.2.2.2.2.1.2.2.2.1).physicalAddress =
      w'.storeAddr := by
    rw [hDcInMs, hW.mmuBypass.1]
    dsimp only [DataCache.DCacheMmuRspRec.ofQ]
    have hRfEq : (cpuStages s.1).2.1.2.2.2.2.2.2.1 = w'.storeAddr := hSA.1.symm
    rw [hRfEq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h12 : i < 12
    · simp [h12]
    · simp [h12, show i - 12 < 20 by omega, show 12 + (i - 12) = i by omega]
  have hWbRf : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb.rfData = w'.storeAddr := by
    rw [hStgEq, hWbNext.2.2.2.2.1,
      show (StageRegs.StageDatapathInRec.ofQ v.stgDp).memRfWriteData = v.memRfComb from
        v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.1, v.hDp2.2.2.2.2.2]
    have hSM := hMs.stageMatch
    dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
    have hM1' : (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).valid = 1#1 := hM1
    have hShDis : w'.ctrl.shiftCtrl = .disable := (hDecP.2.2.2.1 hMem1).2.2.2.2.1
    have hDiv0 : w'.ctrl.isDiv = 0#1 := (hDecP.2.2.2.1 hMem1).2.1
    rw [hM1', hSM.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hShDis, hSM.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hDiv0, hSM.2.2.2.2.2.2.2.2.2.2.2.1]
    have hMuxEx : ∀ (shR exD dR cR : BitVec 32),
        evalQFns AluBranchShift.memResultMuxFn
          (1#1, ShiftCtrl.disable.toQ, 0#1, 0#1, shR, exD, dR, cR, ()) =
          exD := fun _ _ _ _ => rfl
    exact (hMuxEx _ _ _ _).trans hSA.1.symm
  have hDcCol := dcacheNext_collisions_and_loader_projs v.dcIn (v.hDc.2.2.1.trans hW.effRst0)
    (by rw [v.hDc.2.2.2.1]; exact hLdr0)
  have hTagRdEq : ∀ i : Fin 4, qvecGet v.dcIn.2.2.2.2.2.2.2.1.2.1 i =
      (s.2.dcacheTags i).rdReg := fun i => by
    rw [v.hDc.2.2.2.2.2.2.2.2]; rcases i with ⟨k, hk⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hDataRdEq : ∀ i : Fin 4, qvecGet v.dcIn.2.2.2.2.2.2.2.1.1 i =
      (s.2.dcacheData i).rdReg := fun i => by
    rw [v.hDc.2.2.2.2.2.2.2.2]; rcases i with ⟨k, hk⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hHitsEq : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits =
      (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
        (.const v.dcIn.2.2.2.2.2.2.2.1.2.1) (.const (w'.storeAddr.extractLsb' 12 20))).interp := by
    rw [v.hDc.1, hDcAdv.2.2.2.2.2.1, show v.dcIn.2.2.2.2.1.2.2.2.1.1.extractLsb' 12 20 =
      w'.storeAddr.extractLsb' 12 20 by
      rw [show v.dcIn.2.2.2.2.1.2.2.2.1.1 = w'.storeAddr from hMmuAddr]]
  have hErrsEq : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.tagErrs =
      (CacheCommon.wayTagErrors4 (var := QType.interp) (fn := QType.interpFn)
        (.const v.dcIn.2.2.2.2.2.2.2.1.2.1)).interp := by
    rw [v.hDc.1, hDcAdv.2.2.2.2.1]
  have hNoTagErr : ((DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits &&&
      (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.tagErrs) = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    let wk : Fin 4 := ⟨k, hk⟩
    have hBit : ∀ x : BitVec 4, x.getLsbD k = (x.extractLsb' wk.val 1 == 1#1) := fun x => by
      rw [bv1_extract_eq_ofBool]
      cases h : x.getLsbD wk.val <;> simp
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hH :
        (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits.getLsbD k = true
    · have hH1 : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits.extractLsb'
          wk.val 1 = 1#1 := by
        have := hBit (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits
        rw [hH] at this; exact beq_iff_eq.mp this.symm
      rw [hHitsEq, wayHits4_bit_iff, hTagRdEq wk, hSA.2.2.2.2.2.2.1 wk] at hH1
      have hAddrRe : BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32)
          (((tagWordAddr ((s.2.dcacheTags wk).mem (w'.storeAddr.extractLsb' 5 7)) ++
            w'.storeAddr.extractLsb' 5 7) ++ w'.storeAddr.extractLsb' 2 3) ++ 0#2) =
          wordAlign32 w'.storeAddr := by
        rw [hH1.2]; unfold wordAlign32
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        have hMask : ∀ j : Nat, j < 32 → 2 ≤ j → (4294967292#32 : BitVec 32).getLsbD j = true :=
          fun j hj h2 => by
            have hEq : (4294967292#32 : BitVec 32) = ~~~3#32 := by decide
            simp only [hEq, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
            have h3 : (3#32 : BitVec 32).getLsbD j = false := by
              simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
              exact Nat.testBit_lt_two_pow (by
                have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h2; omega)
            rw [h3]; rfl
        by_cases h2 : j < 2
        · simp only [h2, ↓reduceIte, BitVec.getLsbD_and]
          have h0 : (4294967292#32 : BitVec 32).getLsbD j = false := by
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide
          rw [h0, Bool.and_false]
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide
        · rw [BitVec.getLsbD_and, hMask j hj (by omega), Bool.and_true]
          by_cases h5 : j < 5
          · simp [h2, show j - 2 < 3 by omega, show 2 + (j - 2) = j by omega]
          · by_cases h12 : j < 12
            · simp [h2, show j - 2 - 3 < 7 by omega, show ¬(j - 2 < 3) by omega,
                show 5 + (j - 2 - 3) = j by omega]
            · simp [h2, show j - 2 - 3 - 7 < 20 by omega, show ¬(j - 2 < 3) by omega,
                show ¬(j - 2 - 3 < 7) by omega, show 12 + (j - 2 - 3 - 7) = j by omega]
      have hStAddr' : w'.storeAddr = (evalQFns AluBranchShift.srcPluginFn
          (0#1, w'.rs1Val, w'.rs2Val, w'.pc, w'.inst.extractLsb' 7 25,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.src1Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.src2Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.src2ForceZero,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.srcLessUns,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.srcUseSubLess,
           ())).2.2.1 := hStAddr
      have hInM2 : InM2Addr (wordAlign32 w'.storeAddr) := by
        have hM2 := hEx.2.1
        rw [← hMs.rs1Match, ← hMs.rs2Match, ← hStAddr'] at hM2
        exact inM2Addr_wordAlign32 w'.storeAddr hM2
      have hCoh := hInv.dcacheCoherent.validDataCoherent wk
        (w'.storeAddr.extractLsb' 5 7) (w'.storeAddr.extractLsb' 2 3)
        hH1.1 (hAddrRe.symm ▸ hInM2) (fun h => absurd (hLdr0.symm.trans h.1) (by decide))
      have hE0 : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.tagErrs.extractLsb'
          wk.val 1 = 0#1 := by
        rw [hErrsEq, wayTagErrors4_bit_eq, hTagRdEq wk, hSA.2.2.2.2.2.2.1 wk]; exact hCoh.1
      have hEF : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.tagErrs.getLsbD k =
          false := by
        have := hBit (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.tagErrs
        rw [hE0] at this; exact this
      simp [hEF]
    · simp [hH]
  have hStAddr' : w'.storeAddr = (evalQFns AluBranchShift.srcPluginFn
      (0#1, w'.rs1Val, w'.rs2Val, w'.pc, w'.inst.extractLsb' 7 25,
       (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.src1Ctrl.toQ,
       (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.src2Ctrl.toQ,
       (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.src2ForceZero,
       (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.srcLessUns,
       (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.srcUseSubLess,
       ())).2.2.1 := hStAddr
  have hUn0 : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.unaligned = 0#1 := by
    have hRfRaw : (cpuStages s.1).2.1.2.2.2.2.2.2.1 = w'.storeAddr := hSA.1.symm
    rw [v.hDc.1, hDcAdv.2.2.2.1, hDcInMs]
    dsimp only
    rw [hRfRaw, v.hDc.2.2.2.1, hSA.2.2.1]
    have hLo2 : (w'.storeAddr.extractLsb' 0 12).extractLsb' 0 2 = w'.storeAddr.extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hLo2]
    have hU := hEx.1; rw [← hMs.rs1Match, ← hMs.rs2Match, ← hStAddr'] at hU
    have hF3Lo : (w'.inst.extractLsb' 12 3).extractLsb' 0 2 = w'.inst.extractLsb' 12 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
    rw [hF3Lo] at hU; exact hU
  have hM2Addr : InM2Addr w'.storeAddr := by
    have hM2 := hEx.2.1; rw [← hMs.rs1Match, ← hMs.rs2Match, ← hStAddr'] at hM2; exact hM2
  refine ⟨(hDecP.2.2.2.1 hMem1).1, hStAddr, hWbRf,
    by rw [v.hDc.1, hDcMmu]; exact hMmuAddr,
    by rw [v.hDc.1, hDcMmu, hDcInMs, hW.mmuBypass.1]
       change (AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
         (.const (((cpuStages s.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20).extractLsb' 17 3))).interp
         = 0#1
       rw [show (cpuStages s.1).2.1.2.2.2.2.2.2.1 = w'.storeAddr from hSA.1.symm]
       exact isIoRangeHi3_of_inM2 w'.storeAddr hM2Addr,
    by rw [v.hDc.1, hDcMmu, hDcInMs, hW.mmuBypass.1]; rfl,
    by rw [v.hDc.1, hDcMmu, hDcInMs, hW.mmuBypass.1]; rfl,
    by rw [v.hDc.1, hDcMmu, hDcInMs, hW.mmuBypass.1]; rfl,
    by rw [v.hDc.1, hDcMmu, hDcInMs, hW.mmuBypass.1]; rfl,
    by rw [v.hDc.1, hDcMmu, hDcInMs, hW.mmuBypass.1]; rfl,
    by rw [v.hDc.1, hDcAdv.2.1, v.hDc.2.2.2.1]; exact hSA.2.1,
    by rw [v.hDc.1, hDcAdv.2.1, v.hDc.2.2.2.1]; exact hSA.2.2.1,
    by rw [v.hDc.1, hDcAdv.2.1, v.hDc.2.2.2.1]; exact hSA.2.2.2.1,
    by rw [v.hDc.1, hDcAdv.2.1, v.hDc.2.2.2.1]; exact hSA.2.2.2.2.1,
    hUn0,
    by rw [v.hDc.1, hDcAdv.2.2.1, v.hDc.2.2.2.1]; exact hSA.2.2.2.2.2.1,
    hNoTagErr,
    fun hWr1 => ⟨(hDecP.2.2.2.1 hMem1).2.2.2.2.2 hWr1,
      (hAux.storeDataDef w' (Or.inr hWG')).1,
      by rw [hStgEq, hWbNext.2.2.2.2.2, hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
         exact (hAux.storeDataDef w' (Or.inr hWG')).1.symm,
      by rw [v.hDc.1]
         exact hDcP.2.1 (by rw [v.hDc.2.2.2.1]; exact hLdr0)
           (by rw [v.hDc.2.2.2.2.1]; exact hP2Ldr0)⟩,
    fun hWr0 hHitsNe hCol0 => ?_⟩
  · -- Load data: `oneHotSelect4 waysHits ways = g'.archMem0.readWord32 (wordAlign32 w'.storeAddr)`
    have hExHit : ∃ wk : Fin 4,
        (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits.extractLsb'
          wk.val 1 = 1#1 := Classical.byContradiction fun hAll => by
      apply hHitsNe; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_zero]
      cases hT : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits.getLsbD k
      · rfl
      · exact False.elim (hAll ⟨⟨k, hk⟩, by rw [bv1_extract_eq_ofBool, hT]; decide⟩)
    obtain ⟨wk, hWkHit⟩ := hExHit
    have hWkTag : tagWordValid ((s.2.dcacheTags wk).mem (w'.storeAddr.extractLsb' 5 7)) = 1#1 ∧
        tagWordAddr ((s.2.dcacheTags wk).mem (w'.storeAddr.extractLsb' 5 7)) =
          w'.storeAddr.extractLsb' 12 20 := by
      rw [hHitsEq, wayHits4_bit_iff, hTagRdEq wk, hSA.2.2.2.2.2.2.1 wk] at hWkHit; exact hWkHit
    have hUniq : ∀ w2 : Fin 4, w2 ≠ wk →
        (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits.extractLsb'
          w2.val 1 = 0#1 := fun w2 hNe => by
      rcases bv1_cases
        ((DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.waysHits.extractLsb'
        w2.val 1) with h0 | h1; exact h0
      rw [hHitsEq, wayHits4_bit_iff, hTagRdEq w2, hSA.2.2.2.2.2.2.1 w2] at h1
      exact absurd (hSide.dcacheUniqueTag _ w2 wk h1.1 hWkTag.1 (h1.2.trans hWkTag.2.symm)) hNe
    rw [oneHotSelect4_eq_of_unique _ _ wk hWkHit
        (fun w2 h2 => Classical.byContradiction
          (fun hNe => absurd ((hUniq w2 hNe).symm.trans h2) (by decide))),
      v.hDc.1, hDcAdv.1, hDataRdEq wk]
    have hColWk0 : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB.collisions.extractLsb'
        wk.val 1 = 0#1 := by
      have hAnd0 := congrArg (BitVec.extractLsb' wk.val 1) hCol0
      have hDist : ∀ (a b : BitVec 4), (a &&& b).extractLsb' wk.val 1 =
          (a.extractLsb' wk.val 1 &&& b.extractLsb' wk.val 1) := fun a b => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_and, hi]
      rw [hDist, hWkHit, bv1_and_one] at hAnd0
      simpa using hAnd0
    have hColEq := hDcCol.2.1 (by rw [v.hDc.2.2.2.2.2.2.2.1]; exact hWS0)
    rw [v.hDc.1, hColEq, v.hDc.2.2.2.1] at hColWk0
    have hDistOr : ∀ (a b : BitVec 4), (a ||| b).extractLsb' wk.val 1 =
        (a.extractLsb' wk.val 1 ||| b.extractLsb' wk.val 1) := fun a b => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_or, hi]
    rw [hDistOr] at hColWk0
    have hSACol0 : (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageA.collisions.extractLsb'
        wk.val 1 = 0#1 := by
      rcases bv1_cases
        ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageA.collisions.extractLsb'
        wk.val 1) with h0 | h1; exact h0
      rw [h1, bv1_one_or] at hColWk0; exact absurd hColWk0 (by decide)
    have hDataMem0 := hSA.2.2.2.2.2.2.2 hWr0 wk hSACol0
      (hSA.2.2.2.2.2.2.1 wk ▸ hWkTag.1) (hSA.2.2.2.2.2.2.1 wk ▸ hWkTag.2)
    rw [hDataMem0, hArch.2]
    cases hWbOld : g.wbG with
    | none => simp [PipeGhost.archMem1, hWbOld]
    | some wb0 =>
      simp only [PipeGhost.archMem1, hWbOld, Option.elim, StageGhostEntry.applyMem]
      cases hStB : wb0.isStore with
      | false => rfl
      | true =>
        by_cases hSameW : wordAlign32 w'.storeAddr = wordAlign32 wb0.storeAddr
        · exfalso
          have hWs0 := hInv.stageSpec.wbSpec wb0 hWbOld
          have hStDef := hWs0.isStoreDef; rw [hStB] at hStDef
          have hWbEn1 : wb0.ctrl.memEn = 1#1 := by
            rcases bv1_cases wb0.ctrl.memEn with h0 | h1
            · rw [h0] at hStDef; simp at hStDef
            · exact h1
          have hWbWr1 : wb0.ctrl.memWr = 1#1 := by
            rcases bv1_cases wb0.ctrl.memWr with h0 | h1
            · rw [h0] at hStDef; simp at hStDef
            · exact h1
          have hMaskNe := (hSide.noSubwordStoreLoadAlias wb0 hWbOld hWbEn1 hWbWr1).1
            w' hWG' hMem1 hWr0 hSameW
          have hAlExt : ∀ (x : BitVec 32) (lo len : Nat), 2 ≤ lo → lo + len ≤ 32 →
              (wordAlign32 x).extractLsb' lo len = x.extractLsb' lo len :=
                fun x lo len hlo hhi => by
            unfold wordAlign32; apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
              BitVec.getLsbD_and]
            have hM : (4294967292#32 : BitVec 32).getLsbD (lo + i) = true := by
              have hEq : (4294967292#32 : BitVec 32) = ~~~3#32 := by decide
              simp only [hEq, BitVec.getLsbD_not, show lo + i < 32 by omega, decide_true,
                Bool.true_and]
              have h3 : (3#32 : BitVec 32).getLsbD (lo + i) = false := by
                simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
                exact Nat.testBit_lt_two_pow (by
                  have : 2 ^ 2 ≤ 2 ^ (lo + i) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega)
              rw [h3]; rfl
            rw [hM, Bool.and_true]
          have hSetEq : wb0.storeAddr.extractLsb' 5 7 = w'.storeAddr.extractLsb' 5 7 := by
            have h := congrArg (BitVec.extractLsb' 5 7) hSameW
            rw [hAlExt _ 5 7 (by omega) (by omega), hAlExt _ 5 7 (by omega) (by omega)] at h
            exact h.symm
          have hTagEq : wb0.storeAddr.extractLsb' 12 20 = w'.storeAddr.extractLsb' 12 20 := by
            have h := congrArg (BitVec.extractLsb' 12 20) hSameW
            rw [hAlExt _ 12 20 (by omega) (by omega), hAlExt _ 12 20 (by omega) (by omega)] at h
            exact h.symm
          have hWbHitWk := hAux.wbStageBHitsMatch wb0 hWbOld hWbEn1 hWbWr1 wk
            (by rw [hSetEq]; exact hWkTag.1) (by rw [hSetEq, hTagEq]; exact hWkTag.2)
          have hWbMs := hWs0.memStageBMatch hWbEn1
          have hWbV1 : (cpuStages s.1).2.2.1.1 = 1#1 := hInv.wbPresence.mp (by simp [hWbOld])
          have hWbEnRaw : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 :=
            hWs0.ctrlMatch.2.2.2.1.trans hWbEn1
          have hDcV1 : v.dcWbValid = 1#1 := by
            rw [v.hW1.2.2.1, hWbV1, hWbEnRaw, hW.ptwWb0]; decide
          have hHitsNe0 : (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.waysHits ≠
              0#4 := fun h0 => by
            have h1 := congrArg (BitVec.extractLsb' wk.val 1) h0
            have hZ : (0#4 : BitVec 4).extractLsb' wk.val 1 = 0#1 := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
            rw [hWbHitWk, hZ] at h1; exact absurd h1 (by decide)
          have hP2Props : v.dcComb.2.2.1.2.1 = 0#1 ∧ v.dcComb.2.2.1.2.2.2.1 = 0#1 ∧
              v.dcComb.2.2.1.2.2.2.2.1 = 0#1 := by
            have hDcM := dcacheWbComb_m2_spec
              ((cpuDCache s.1), v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1, v.axiOut.1,
               v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ())
              hDcV1 hWbMs.2.2.2.2.1 hWbMs.2.2.2.2.2.1
              hWbMs.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.2.1
              hWbMs.2.2.2.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.1
              hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [v.hW1.2.2.2]
            refine ⟨hDcM.2.2.2.1, ?_, ?_⟩
            · change ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.isAmo &&& _) =
                0#1
              rw [hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp
            · change ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.isLrsc &&& _) =
                0#1
              rw [hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp
          have hCpuWr1 : v.dcIn.2.2.2.2.2.1.1 &&&
              (BitVec.ofBool ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageBMmu.isIoAccess
                == 0#1) &&&
              ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.wr &&&
              (BitVec.ofBool (BitVec.ofBool ((DataCache.DataCacheStateRec.ofQ
                (cpuDCache s.1)).stageB.waysHits == 0#4) == 0#1) &&&
              (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.1 == 0#1) &&&
              (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.2.1 == 0#1) &&&
               BitVec.ofBool (v.dcIn.2.2.1.2.1 == 0#1)))))) = 1#1 := by
            rw [v.hDc.2.2.2.2.2.2.2.1, v.hDc.2.2.2.2.1]; dsimp only
            rw [hDcV1, hWbMs.2.2.2.2.1, hWbMs.2.2.2.2.2.2.2.2.2.2.1, hWbWr1,
              hP2Props.1, hP2Props.2.1, hP2Props.2.2, beq_false_of_ne hHitsNe0]; decide
          have hAddrLo : (DataCache.DataCacheStateRec.ofQ
              (cpuDCache s.1)).stageBMmu.physicalAddress.extractLsb' 2 10 =
              v.dcIn.2.2.2.2.1.2.2.1.extractLsb' 2 10 := by
            have hRfRaw : (cpuStages s.1).2.1.2.2.2.2.2.2.1 = w'.storeAddr := hSA.1.symm
            have hLo10 : (w'.storeAddr.extractLsb' 0 12).extractLsb' 2 10 =
                w'.storeAddr.extractLsb' 2 10 := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
            rw [hWbMs.2.2.2.1, hDcInMs]; dsimp only; rw [hRfRaw, hLo10]
            have h := congrArg (BitVec.extractLsb' 2 10) hSameW
            rw [hAlExt _ 2 10 (by omega) (by omega), hAlExt _ 2 10 (by omega) (by omega)] at h
            exact h.symm
          have hCol1 : (Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
              (.const (v.dcIn.2.2.2.2.2.1.1 &&&
                (BitVec.ofBool ((DataCache.DataCacheStateRec.ofQ
                  (cpuDCache s.1)).stageBMmu.isIoAccess == 0#1) &&&
                ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.wr &&&
                (BitVec.ofBool (BitVec.ofBool ((DataCache.DataCacheStateRec.ofQ
                  (cpuDCache s.1)).stageB.waysHits == 0#4) == 0#1) &&&
                (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.1 == 0#1) &&&
                (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.2.1 == 0#1) &&&
                 BitVec.ofBool (v.dcIn.2.2.1.2.1 == 0#1))))))))
              (.const ((DataCache.DataCacheStateRec.ofQ
                (cpuDCache s.1)).stageBMmu.physicalAddress.extractLsb' 2 10))
              (.const (v.dcIn.2.2.2.2.1.2.2.1.extractLsb' 2 10))
              (.const (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageA.mask)
              (.const (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.mask)).interp =
              1#1 := by
            rw [hCpuWr1, hAddrLo, hSA.2.2.2.2.2.1, hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            dsimp only [Lsu.wrCollides, QExpr.interp, QUnop.interp, QBinop.interp]
            rw [beq_self_eq_true, beq_false_of_ne hMaskNe]; decide
          rw [hCol1] at hColWk0
          simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte, hWbHitWk,
            bv1_or_one] at hColWk0
          exact absurd hColWk0 (by decide)
        · exact (readWord32_writeMasked32_ne g.archMem0 w'.storeAddr wb0.storeAddr
            wb0.storeData wb0.storeMask hSameW).symm

set_option maxHeartbeats 600000 in
/-- WriteBack stage specification preservation across 1 live `CoreBusStep`. -/
theorem wbStageSpec_preserve {img : ByteArray} {baseAddr : BitVec 32}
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
    ∀ w', g'.wbG = some w' → WbStageSpec s' env' w' g'.archReg0 g'.archMem0 := by
  have hPres := pipeGhost_presence_and_arch_preserve hInv hStep hNoRst hDbgIdle hSide hBare' v hW
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hInv.bareMMode.excValidsZero
    rw [hE0, hW.wbBusExc0]; simp
  let arbT : StageRegs.StageArbCtrl.interp :=
    (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
      v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
      v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
      v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
  have hStg := stageRegsNext_full_vals (cpuStages s.1) arbT v.stgDp hWbExc0
    (v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.2 hW.mmuBypass.2)
  have hStgEq : StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1) =
      StageRegs.PipeStagesStateRec.ofQ (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        (0#1, arbT, v.stgDp, ())).1 := by rw [v.hStages.1, hW.effRst0]
  have hDcP := dcacheNext_stageAB_projs v.dcIn (v.hDc.2.2.1.trans hW.effRst0)
    (by rw [v.hDc.2.2.2.1]; exact hInv.bareMMode.dcFlushDone)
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
  dsimp only; intro w' hWG'
  dsimp only [nextPipeGhost] at hWG'
  rcases bv1_cases v.arbOut.2.2.2.1.2.2.2.1 with hWS0 | hWS1
  · -- Case 1: `wbStuck = 0#1`, `mem` advances into `wb'`
    simp only [hWS0, ↓reduceIte] at hWG'
    have hMM1 : v.arbOut.2.2.1.2.2.2.2.1 = 1#1 := by
      rcases bv1_cases v.arbOut.2.2.1.2.2.2.2.1 with h0 | h1
      · simp [h0] at hWG'
      · exact h1
    simp only [hMM1, ↓reduceIte] at hWG'
    have hMS0 : v.arbOut.2.2.1.2.2.2.1 = 0#1 := by
      rw [hW.memMovEq] at hMM1
      exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hMM1).1)
    have hRd0 : v.wbCommit.2.1 = 0#1 := by
      rw [hW.memMovEq] at hMM1
      exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hMM1).2)
    have hArch := hPres.2.2.2.2.2.1 hWS0 hRd0
    have hMs := hInv.stageSpec.memSpec w' hWG'
    have hM1 : (cpuStages s.1).2.1.1 = 1#1 := hInv.memPresence.mp (by simp [hWG'])
    have hWbNext := hStg.2.2.2.2.2.2.2.1 hWS0
    have hDecP := rv32Decode_bareMMode_props w'.inst hMs.execMatch.1
    refine ⟨hCodeEq.symm ▸ hMs.fetchedCode, hMs.pcAligned, hMs.nextPcAligned,
      hArch.1.symm ▸ hMs.rs1Match, hArch.1.symm ▸ hMs.rs2Match, hMs.isStoreDef,
      hArch.1.symm ▸ hArch.2.symm ▸ hMs.execMatch,
      by rw [hStgEq, hWbNext.1]; exact hMs.stageMatch.1,
      by rw [hStgEq, hWbNext.2.1]; exact hMs.stageMatch.2.1,
      by rw [hStgEq, hWbNext.2.2.1]; exact hMs.stageMatch.2.2.1, ?_, ?_, ?_, ?_⟩
    · -- ctrlMatch
      rw [hStgEq, hWbNext.2.2.2.1]
      exact ⟨hMs.stageMatch.2.2.2.1, hMs.stageMatch.2.2.2.2.1, hMs.stageMatch.2.2.2.2.2.1,
        hMs.stageMatch.2.2.2.2.2.2.1, hMs.stageMatch.2.2.2.2.2.2.2.1,
        hMs.stageMatch.2.2.2.2.2.2.2.2.1, hMs.stageMatch.2.2.2.2.2.2.2.2.2.1⟩
    · -- mulDataMatch
      intro hMul1
      refine ⟨(hDecP.2.2.2.2.1 hMul1).1, ?_⟩
      obtain ⟨s1Init, hS1⟩ := hMs.mulStage1Match hMul1
      have hMulWb' : (cpuMulDiv s'.1).2.2.1 =
          (MulDiv.mulStage2Next (var := QType.interp) (fn := QType.interpFn)
            (.const 0#1) (.const (cpuMulDiv s.1).2.1) (.const (cpuMulDiv s.1).2.2.1)).interp := by
        rw [v.hRfMd.2, hMdP.2.2, hWS0]; rfl
      have hEx := hMs.execMatch.2
      dsimp only [InstExecMatchesDatapath] at hEx
      have hM0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.memEn =
          0#1 := (hDecP.2.2.2.2.1 hMul1).1
      have hMul1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.isMul =
          1#1 := hMul1
      simp only [hM0, show (0#1 : BitVec 1) ≠ 1#1 by decide, hMul1', ↓reduceIte] at hEx
      have hS1' : (cpuMulDiv s.1).2.1 = (MulDiv.mulStage1Next (.const 0#1)
          (.const (w'.inst.extractLsb' 12 2)) (.const w'.rs1Val) (.const w'.rs2Val)
          (.const s1Init)).interp := hS1
      change evalQFns MulDiv.mulWbResultFn (w'.inst.extractLsb' 12 2,
        (cpuMulDiv s'.1).2.2.1.1, (cpuMulDiv s'.1).2.2.1.2.1, ()) = w'.wbData
      rw [hMulWb', hS1', mul_stage1_stage2_wb_spec, hMs.rs1Match, hMs.rs2Match]
      exact hEx.2.1.symm
    · -- aluDataMatch
      intro hMem0 hMul0
      rw [hStgEq, hWbNext.2.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).memRfWriteData = v.memRfComb from
          v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.1, v.hDp2.2.2.2.2.2]
      have hEx := hMs.execMatch.2
      dsimp only [InstExecMatchesDatapath] at hEx
      have hM0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.memEn =
          0#1 := hMem0
      have hMul0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.isMul =
          0#1 := hMul0
      simp only [hM0', hMul0', show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hEx
      have hSM := hMs.stageMatch
      dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
      have hM1' : (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).valid = 1#1 := hM1
      have hCsr0 : (StageRegs.MemStageRec.ofQ (cpuStages s.1).2.1).ctrl.isCsr = 0#1 :=
        hSM.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hM1', hSM.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSM.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hCsr0, hSM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rcases bv1_cases w'.ctrl.isDiv with hDiv0 | hDiv1
      · rw [hDiv0]
        have hMuxEq : ∀ (shC : BitVec 2) (shR exD d1 d2 c1 c2 : BitVec 32),
            evalQFns AluBranchShift.memResultMuxFn (1#1, shC, 0#1, 0#1, shR, exD, d1, c1, ()) =
            evalQFns AluBranchShift.memResultMuxFn (1#1, shC, 0#1, 0#1, shR, exD, d2, c2, ()) :=
          fun _ _ _ _ _ _ _ => rfl
        have hDiv0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w'.inst)).ctrl.isDiv =
            0#1 := hDiv0
        rw [hEx.2.1, hDiv0', ← hMs.rs1Match, ← hMs.rs2Match]
        dsimp only [AluBranchShift.MemResultMuxIn.toQ]
        exact hMuxEq _ _ _ _ _ _ _
      · have hDD1 : (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).divDone = 1#1 := by
          have hH0 : v.arbIn.2.2.2.1.2.1 = 0#1 := by
            rw [hW.memStuckEq] at hMS0
            rcases bv1_cases v.arbIn.2.2.2.1.2.1 with h0 | h1; exact h0
            rw [h1, bv1_one_or] at hMS0; exact absurd hMS0 (by decide)
          have hMDivRaw : (cpuStages s.1).2.1.2.2.2.1.2.2.2.1 = 1#1 :=
            hSM.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hDiv1
          rw [v.hArb.2.2.2.2.1, hM1, hMDivRaw] at hH0
          simp only [bv1_one_and] at hH0
          rcases bv1_cases (cpuMulDiv s.1).1.2.2.2.2.1 with h0 | h1
          · rw [h0] at hH0; exact absurd hH0 (by decide)
          · exact h1
        have hDR := hMs.divDoneMatch hDiv1 hDD1
        rw [hDiv1]
        have hMuxDiv : ∀ (shC : BitVec 2) (shR exD dR cR : BitVec 32),
            evalQFns AluBranchShift.memResultMuxFn
              (1#1, shC, 1#1, 0#1, shR, exD, dR, cR, ()) = dR :=
          fun _ _ _ _ _ => rfl
        exact (hMuxDiv _ _ _ _ _).trans hDR
    · -- memStageBMatch
      intro hMem1
      exact wbStageSpec_memStageBMatch_adv hInv hAux hStep hNoRst hDbgIdle hSide hBare' v hW
        w' hWG' hWS0 hMM1 hMem1
  · -- Case 2: `wbStuck = 1#1`, `wb` holds `g.wbG`
    simp only [hWS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hWG'
    have hWR0 : v.arbOut.2.2.2.1.2.1 = 0#1 := by
      rcases bv1_cases v.arbOut.2.2.2.1.2.1 with h0 | h1; exact h0; simp [h1] at hWG'
    simp only [hWR0, ↓reduceIte] at hWG'
    have hHold := hPres.2.2.2.2.2.2.1 hWS1 hWR0
    have hWs := hInv.stageSpec.wbSpec w' hWG'
    have hWbNext := hStg.2.2.2.2.2.2.2.2 hWS1
    have hDcHold := hDcP.2.2.2.2.2.1 (by rw [v.hDc.2.2.2.2.2.2.2.1]; exact hWS1)
    refine ⟨hCodeEq.symm ▸ hWs.fetchedCode, hWs.pcAligned, hWs.nextPcAligned,
      hHold.1.symm ▸ hWs.rs1Match, hHold.1.symm ▸ hWs.rs2Match, hWs.isStoreDef,
      hHold.1.symm ▸ hHold.2.1.symm ▸ hWs.execMatch,
      by rw [hStgEq, hWbNext.1]; exact hWs.pcMatch,
      by rw [hStgEq, hWbNext.2.1]; exact hWs.funct3Match,
      by rw [hStgEq, hWbNext.2.1]; exact hWs.rdMatch,
      by rw [hStgEq, hWbNext.2.2.1]; exact hWs.ctrlMatch,
      fun hMul1 => by
        have hMW : (cpuMulDiv s'.1).2.2.1 = (cpuMulDiv s.1).2.2.1 := by
          rw [v.hRfMd.2, hMdP.2.2, hWS1]
          exact mulStage2Next_hold (cpuMulDiv s.1).2.1 (cpuMulDiv s.1).2.2.1
        have hM := hWs.mulDataMatch hMul1
        exact ⟨hM.1, by
          change evalQFns MulDiv.mulWbResultFn (w'.inst.extractLsb' 12 2,
            (cpuMulDiv s'.1).2.2.1.1, (cpuMulDiv s'.1).2.2.1.2.1, ()) = w'.wbData
          rw [hMW]; exact hM.2⟩,
      fun hMem0 hMul0 => by
        rw [hStgEq, hWbNext.2.2.2.1]; exact hWs.aluDataMatch hMem0 hMul0,
      fun hMem1 => by
        have hM := hWs.memStageBMatch hMem1
        have hDcEqB : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageB =
            (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB := by
          rw [v.hDc.1, hDcHold.1, v.hDc.2.2.2.1]
        have hDcEqM : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageBMmu =
            (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageBMmu := by
          rw [v.hDc.1, hDcHold.2, v.hDc.2.2.2.1]
        dsimp only
        rw [hStgEq, hWbNext.2.2.2.1, hWbNext.2.2.2.2, hDcEqB, hDcEqM, hHold.2.1]
        refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun hWr1 => ?_, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hSt := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hWr1
        refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, ?_⟩
        have hP2Ldr0 : v.dcComb.2.2.1.2.2.1 = 0#1 := by
          rw [v.hW1.2.2.2]
          have hWrEq : (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.wr = 1#1 :=
            hM.2.2.2.2.2.2.2.2.2.2.1.trans hWr1
          have hAmoEq : (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.isAmo = 0#1 :=
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rcases hDC : cpuDCache s.1 with ⟨sA, sBMmu, ⟨ways, ⟨wr, sz, lr, am, sw, al, ⟨⟩⟩,
            te, col, un, hits, msk, ⟨⟩⟩, ctrl, ⟨⟩⟩
          rw [hDC] at hWrEq hAmoEq
          dsimp only [DataCache.DataCacheStateRec.ofQ, DataCache.DCacheStageBRec.ofQ,
            Lsu.LsuDcReqRec.ofQ] at hWrEq hAmoEq
          subst hWrEq; subst hAmoEq
          change (_ &&& (_ &&& (BitVec.ofBool ((_ ||| (1#1 &&& BitVec.ofBool (0#1 == 0#1))) == 0#1)
            &&& _))) = 0#1
          simp [bv1_or_one]
        rw [v.hDc.1]
        exact hDcP.2.1 (by rw [v.hDc.2.2.2.1]; exact hSt.2.2.2)
          (by rw [v.hDc.2.2.2.2.1]; exact hP2Ldr0)⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
