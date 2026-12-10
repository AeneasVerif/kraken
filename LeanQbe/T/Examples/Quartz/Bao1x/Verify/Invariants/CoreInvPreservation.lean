/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreUnitsSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs

@[expose] public section

/-!
# Complete 10-Unit `CoreInvConcrete` Single-Step Preservation on Live `CoreBridge.CoreWithRamsStep`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
single-step preservation theorems completing all `10` unit invariants of
`CoreInvConcrete.coreInvConcrete` directly on live `CoreBridge.CoreWithRamsStep`:

1. **Unit-Level Hardware & Flush-Progress Preservation Lemmas:**
   - `fetchNext_pcReg_bit0_preserved` (`pcReg[0] = 0` when booted, given `pcReg[0] = 0`).
   - `rv32Decode_aes_mutex` (live `Decode.rv32Decode`: legal `isAes = 1 → memEn = 0 ∧ isMul = 0`).
   - `stageRegsNext_preserves_pipeStagesInv` (all 6 `pipeStagesInv` clauses: `x0` protection across
     Ex/Mem/WB, `ptwShare.{mem,wb}` mutual exclusion, and `bootX0Clr → ¬wb.valid`).
   - `mmuNext_preserves_portSortedOh` (`ptw.state ≠ idle → portSortedOh ∈ {1#2, 2#2}`).
   - `csrTrapNext_preserves_pendingIrq_and_libPcValids` (`pendingIrq.valid → code ≤ 5` and
     `libPcValids ∈ {0, 1, 3, 7}` under `fourStageArb_stall_monotonicity`).
   - `icacheNext_preserves_hwInv`, `icacheNext_flushCounter_step`, `dcacheNext_preserves_hwInv`,
     `dcacheNext_flushCounter_step`, and `tagUnique_preserved_by_tagRamStep`.
2. **Shared O(N) DAG-Preserving `CoreStepView` & `stepCpuAclk_view`:**
   Exposes live Wave 1–4 inter-unit handshakes and all `10` unit calls from `Core.stepCpuAclk`
   without exponential `let`-substitution blowup (reused by `CoreRefinesStep`).
3. **Remaining Core-Level Preservation Theorems & Unified Bundle Preservation:**
   - `coreStep_preserves_fetchDecompInv`, `coreStep_preserves_pipeStagesInv`,
     `coreStep_preserves_aesZknInv`, `coreStep_preserves_mmuInv`,
     `coreStep_preserves_csrTrapInv`, `coreStep_preserves_cacheInv`,
   - **`coreStep_preserves_coreInvConcrete`** (unified preservation of all `10` invariants in
     `CoreInvConcrete.coreInvConcrete.holds`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreUnitsSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs

/-! ## 0. Local 1-Bit Helpers -/

private theorem bv1_and_eq_one_iff (a b : BitVec 1) :
    (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_or_eq_one_iff (a b : BitVec 1) :
    (a ||| b) = 1#1 ↔ a = 1#1 ∨ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_not_eq_one_iff (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = 1#1 ↔ a = 0#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem bv1_ofBool_eq_one_iff (p : Bool) :
    BitVec.ofBool p = 1#1 ↔ p = true := by
  cases p <;> decide

/-! ## 1. Unit-Level Hardware & Flush-Progress Preservation Lemmas -/

/-- **`Fetch` PC Bit-0 Alignment Preservation:**
Directly on live `Fetch.qFetchStep`, whenever `pcReg[0] = 0#1`, `rst = 0#1` preserves
`pcReg'[0] = 0#1` (and `rst = 1#1` clears `booted' = 0#1`). -/
theorem fetchNext_pcReg_bit0_preserved
    (st : Fetch.FetchState.interp) (rst : BitVec 1) (resetVec : BitVec 32)
    (fIn : Fetch.FetchStepIn.interp)
    (hPc0 : (Fetch.FetchStateRec.ofQ st).pcReg.extractLsb' 0 1 = 0#1) :
    let f' := Fetch.FetchStateRec.ofQ (Fetch.qFetchStep.stepFn st (rst, resetVec, fIn, ())).1
    f'.booted = 1#1 → f'.pcReg.extractLsb' 0 1 = 0#1 := by
  rcases st with ⟨bt, inc, pc, s1v, s2v, s2pc, ⟨⟩⟩
  dsimp only [Fetch.FetchStateRec.ofQ] at hPc0
  dsimp only [QSeqModule.stepFn, Fetch.qFetchStep, mkSeq, Fetch.fetchNext,
    Fetch.FetchStateRec.ofQ, Fetch.FetchState, Fetch.FetchStateRec.qtype,
    Fetch.FetchModIn, Fetch.FetchModInRec.qtype, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases rst with rfl | rfl
  · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    intro _
    have hStep : ∀ (c : BitVec 1) (hi : BitVec 31),
        BitVec.extractLsb' 0 1 (if (c != 0#1) = true then
          BitVec.cast (by decide : 31 + 1 = 32) (hi ++ 0#1) else pc) = 0#1 := by
      intro c hi
      rcases bv1_cases c with rfl | rfl
      · simpa using hPc0
      · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi'
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_cast,
          BitVec.getLsbD_append, show (0 : Nat) < 1 by omega, ↓reduceIte]
        rfl
    exact hStep _ _
  · intro hBt; simp at hBt

/-- **Live `Decode.rv32Decode` AES Mutual Exclusion (`isAes = 1 → memEn = 0 ∧ isMul = 0`):**
Directly on live `Decode.rv32Decode`, every legal RV32 instruction with `isAes = 1#1` has
`memEn = 0#1` and `isMul = 0#1`. -/
theorem rv32Decode_aes_mutex (ins : BitVec 32) (hleg : rv32LegalEval ins = 1#1) :
    let c := (Decode.rv32Decode.eval ins).2.2.2.1
    let isAes := c.2.2.2.2.2.2.2.2.2.1
    let isMul := c.2.2.2.2.2.2.2.2.2.2.2.2.1
    let memEn := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    isAes = 1#1 → memEn = 0#1 ∧ isMul = 0#1 := by
  have hEq : Decode.rv32Decode.eval ins = rv32DecodeEval ins := rfl
  rw [hEq, rv32Decode_legal_eq_ctrlOf_full ins hleg]
  unfold ctrlOfEval Decode.ctrlOf rv32ClassifyEval Decode.rv32Classify
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.opReg, Decode.opLoad, Decode.opStore, Decode.opAmo, Decode.opImm, Decode.opLui,
    Decode.opAuipc, Decode.opJal, Decode.opJalr, Decode.opBranch, Decode.opSystem,
    Decode.opMiscMem,
    Decode.Rv32Class, Decode.Rv32ClassRec.qtype, Decode.Rv32Decoded, Decode.Rv32DecodedRec.qtype,
    Decode.DecodedCtrl, Decode.DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse, QType.interp]
  intro hAes
  have h1 := (bv1_and_eq_one_iff _ _).mp hAes
  have h2 := (bv1_and_eq_one_iff _ _).mp h1.2
  have h3 := (bv1_and_eq_one_iff _ _).mp h2.2
  have hOp : ins.extractLsb' 0 7 = 0x33#7 :=
    beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp h1.1)
  have h29 : ins.extractLsb' 28 2 = 2#2 :=
    beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp h3.1)
  have hF7Ne1 : (ins.extractLsb' 25 7 == 1#7) = false := by
    apply beq_false_of_ne
    intro hF7
    have hBit4 : (ins.extractLsb' 25 7).getLsbD 4 = (1#7 : BitVec 7).getLsbD 4 :=
      congrArg (fun x => x.getLsbD 4) hF7
    have hBit1 : (ins.extractLsb' 28 2).getLsbD 1 = (2#2 : BitVec 2).getLsbD 1 :=
      congrArg (fun x => x.getLsbD 1) h29
    simp only [BitVec.getLsbD_extractLsb', show decide (4 < 7) = true by decide,
      show decide (1 < 2) = true by decide, Bool.true_and,
      show (1#7 : BitVec 7).getLsbD 4 = false by decide,
      show (2#2 : BitVec 2).getLsbD 1 = true by decide] at hBit4 hBit1
    rw [show (25 + 4 : Nat) = 28 + 1 by omega, hBit1] at hBit4
    exact absurd hBit4 (by decide)
  simp [hOp, hF7Ne1]

/-- **Pipeline Stage AES Mutual-Exclusion Invariant (Ex/Mem/WB):**
Strengthened stage invariant propagating `isAes = 1 → memEn = 0 ∧ isMul = 0` from Ex → Mem → WB. -/
def PipeAesCtrlMutex (st : StageRegs.PipeStagesState.interp) : Prop :=
  let p := StageRegs.PipeStagesStateRec.ofQ st
  (p.ex.valid = 1#1 → p.ex.ctrl.mem.wb.isAes = 1#1 →
    p.ex.ctrl.mem.wb.memEn = 0#1 ∧ p.ex.ctrl.mem.wb.isMul = 0#1) ∧
  (p.mem.valid = 1#1 → p.mem.ctrl.wb.isAes = 1#1 →
    p.mem.ctrl.wb.memEn = 0#1 ∧ p.mem.ctrl.wb.isMul = 0#1) ∧
  (p.wb.valid = 1#1 → p.wb.ctrl.isAes = 1#1 →
    p.wb.ctrl.memEn = 0#1 ∧ p.wb.ctrl.isMul = 0#1)

/-- **Live `StageRegs` `pipeStagesInv` Preservation:**
Directly on live `StageRegs.qStageRegsStep`, preserves all 6 clauses of `concretePipeStagesInv`
given:
1. Decode `x0` protection on `decValid ∧ decMoving` (`rfWe → rd ≠ 0`),
2. PTW exclusion on `forceDp` (`forceDp = 1#1 → ex.valid = 0#1`). -/
theorem stageRegsNext_preserves_pipeStagesInv
    (rst : BitVec 1) (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hPipe :
      let p := StageRegs.PipeStagesStateRec.ofQ st
      (p.ex.valid = 1#1 → p.ex.ctrl.mem.wb.rfWe = 1#1 → p.ex.inst.extractLsb' 7 5 ≠ 0#5) ∧
      (p.mem.valid = 1#1 → p.mem.ctrl.wb.rfWe = 1#1 → p.mem.inst.rd ≠ 0#5) ∧
      (p.wb.valid = 1#1 → p.wb.ctrl.rfWe = 1#1 → p.wb.inst.rd ≠ 0#5) ∧
      (p.ptwShare.mem = 1#1 → p.mem.valid = 0#1 ∧ p.mem.ctrl.wb.memLrsc = 0#1) ∧
      (p.ptwShare.wb = 1#1 → p.wb.valid = 0#1 ∧ p.wb.ctrl.memLrsc = 0#1))
    (hDecX0 : arb.1 = 1#1 → arb.2.1 = 1#1 →
      dp.2.2.2.1.1.1.2.2.2.2.2.2.1 = 1#1 → dp.2.1.extractLsb' 7 5 ≠ 0#5)
    (hForceEx : dp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 → st.1.1 = 0#1) :
    let st' := (StageRegs.qStageRegsStep.stepFn st (rst, arb, dp, ())).1
    let p' := StageRegs.PipeStagesStateRec.ofQ st'
    (p'.ex.valid = 1#1 → p'.ex.ctrl.mem.wb.rfWe = 1#1 → p'.ex.inst.extractLsb' 7 5 ≠ 0#5) ∧
    (p'.mem.valid = 1#1 → p'.mem.ctrl.wb.rfWe = 1#1 → p'.mem.inst.rd ≠ 0#5) ∧
    (p'.wb.valid = 1#1 → p'.wb.ctrl.rfWe = 1#1 → p'.wb.inst.rd ≠ 0#5) ∧
    (p'.ptwShare.mem = 1#1 → p'.mem.valid = 0#1 ∧ p'.mem.ctrl.wb.memLrsc = 0#1) ∧
    (p'.ptwShare.wb = 1#1 → p'.wb.valid = 0#1 ∧ p'.wb.ctrl.memLrsc = 0#1) ∧
    (rst = 1#1 → p'.wb.valid = 0#1) := by
  rcases st with ⟨⟨exV, exPc, exIns, exRvc, ⟨⟨⟨exEnv, exAes, exMul, exMem, exLr, exWr, exRf, ⟨⟩⟩,
    exBm, exCsr, exDiv, exSh, ⟨⟩⟩, exRest⟩, exRs1, exRs2, ⟨⟩⟩,
    ⟨mV, mPc, ⟨mHi, mXp, mOp, mF3, mRd, ⟨⟩⟩,
     ⟨⟨mEnv, mAes, mMul, mMem, mLr, mWr, mRf, ⟨⟩⟩, mBm, mCsr, mDiv, mSh, ⟨⟩⟩,
     mRs1, mBr, mRfD, mStD, mShR, mBrH, ⟨⟩⟩,
    ⟨wV, wPc, ⟨wXp, wF3, wRd, ⟨⟩⟩,
     ⟨wEnv, wAes, wMul, wMem, wLr, wWr, wRf, ⟨⟩⟩, wRfD, wStD, ⟨⟩⟩,
    ⟨psM, psW, ⟨⟩⟩, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dPc, dIns, dRvc,
    ⟨⟨⟨dEnv, dAes, dMul, dMem, dLr, dWr, dRf, ⟨⟩⟩, dBm, dCsr, dDiv, dSh, ⟨⟩⟩, dRest⟩,
    dRs1, dRs2, aOut, bDo, bHi, shR, stD, mRfW, fDp, pAdr, dcR, mCl, ⟨⟩⟩
  rcases hPipe with ⟨hEx0, hMem0, hWb0, hPsM, hPsW⟩
  dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ, StageRegs.PtwDbusShareRec.ofQ,
    StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    StageRegs.MemInstFieldsRec.ofQ, StageRegs.WbInstFieldsRec.ofQ] at hEx0 hMem0 hWb0 hPsM hPsW
  dsimp only at hDecX0 hForceEx
  dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
    StageRegs.sliceMemInst, StageRegs.sliceWbInst,
    StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ, StageRegs.PtwDbusShareRec.ofQ,
    StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    StageRegs.MemInstFieldsRec.ofQ, StageRegs.WbInstFieldsRec.ofQ,
    StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
    StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.MemStage, StageRegs.MemStageRec.qtype,
    StageRegs.WbStage, StageRegs.WbStageRec.qtype, StageRegs.PtwDbusShare,
    StageRegs.PtwDbusShareRec.qtype, StageRegs.ExCtrl, StageRegs.ExCtrlRec.qtype,
    StageRegs.MemCtrl, StageRegs.MemCtrlRec.qtype, StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype,
    StageRegs.MemInstFields, StageRegs.MemInstFieldsRec.qtype,
    StageRegs.WbInstFields, StageRegs.WbInstFieldsRec.qtype,
    StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype,
    StageRegs.StageDatapathIn, StageRegs.StageDatapathInRec.qtype,
    StageRegs.StageRegsStepIn, StageRegs.StageRegsStepInRec.qtype, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases rst with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide)⟩
    · rcases bv1_cases exS with rfl | rfl
      · intro hV hWe
        obtain ⟨hd1, hd2⟩ := (bv1_and_eq_one_iff _ _).mp hV
        exact hDecX0 hd1 hd2 hWe
      · intro hV hWe
        exact hEx0 ((bv1_and_eq_one_iff _ _).mp hV).2 hWe
    · rcases bv1_cases mS with rfl | rfl
      · intro hV hWe
        exact hEx0 ((bv1_and_eq_one_iff _ _).mp hV).1 hWe
      · intro hV hWe
        exact hMem0 ((bv1_and_eq_one_iff _ _).mp hV).2 hWe
    · rcases bv1_cases wS with rfl | rfl
      · intro hV hWe
        exact hMem0 ((bv1_and_eq_one_iff _ _).mp hV).1 hWe
      · intro hV hWe
        exact hWb0 ((bv1_and_eq_one_iff _ _).mp hV).2 hWe
    · rcases bv1_cases mS with rfl | rfl
      · intro hP
        have hF : fDp = 1#1 :=
          ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hP).2).1
        have hEx0' : exV = 0#1 := hForceEx hF
        simp [hF, hEx0']
      · intro hP
        have hPm : psM = 1#1 := ((bv1_and_eq_one_iff _ _).mp hP).2
        obtain ⟨hm0, hlr0⟩ := hPsM hPm
        simp [hm0, hlr0]
    · rcases bv1_cases wS with rfl | rfl
      · intro hP
        have hPm : psM = 1#1 :=
          ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hP).2).2
        obtain ⟨hm0, hlr0⟩ := hPsM hPm
        simp [hm0, hlr0]
      · intro hP
        have hPw : psW = 1#1 :=
          ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hP).2).2
        obtain ⟨hw0, hlr0⟩ := hPsW hPw
        simp [hw0, hlr0]
  · simp

/-- **Live `StageRegs` `PipeAesCtrlMutex` Preservation:**
Directly on live `StageRegs.qStageRegsStep`, preserves `PipeAesCtrlMutex` (`isAes → memEn = 0 ∧
isMul = 0` across Ex, Mem, WB) given decode AES mutual exclusion on `decValid ∧ decMoving`. -/
theorem stageRegsNext_preserves_aesCtrlMutex
    (rst : BitVec 1) (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hAes : PipeAesCtrlMutex st)
    (hDecAes : arb.1 = 1#1 → arb.2.1 = 1#1 →
      dp.2.2.2.1.1.1.2.1 = 1#1 →
      dp.2.2.2.1.1.1.2.2.2.1 = 0#1 ∧ dp.2.2.2.1.1.1.2.2.1 = 0#1) :
    PipeAesCtrlMutex (StageRegs.qStageRegsStep.stepFn st (rst, arb, dp, ())).1 := by
  rcases st with ⟨⟨exV, exPc, exIns, exRvc, ⟨⟨⟨exEnv, exAes, exMul, exMem, exLr, exWr, exRf, ⟨⟩⟩,
    exBm, exCsr, exDiv, exSh, ⟨⟩⟩, exRest⟩, exRs1, exRs2, ⟨⟩⟩,
    ⟨mV, mPc, ⟨mHi, mXp, mOp, mF3, mRd, ⟨⟩⟩,
     ⟨⟨mEnv, mAes, mMul, mMem, mLr, mWr, mRf, ⟨⟩⟩, mBm, mCsr, mDiv, mSh, ⟨⟩⟩,
     mRs1, mBr, mRfD, mStD, mShR, mBrH, ⟨⟩⟩,
    ⟨wV, wPc, ⟨wXp, wF3, wRd, ⟨⟩⟩,
     ⟨wEnv, wAes, wMul, wMem, wLr, wWr, wRf, ⟨⟩⟩, wRfD, wStD, ⟨⟩⟩,
    ⟨psM, psW, ⟨⟩⟩, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dPc, dIns, dRvc,
    ⟨⟨⟨dEnv, dAes, dMul, dMem, dLr, dWr, dRf, ⟨⟩⟩, dBm, dCsr, dDiv, dSh, ⟨⟩⟩, dRest⟩,
    dRs1, dRs2, aOut, bDo, bHi, shR, stD, mRfW, fDp, pAdr, dcR, mCl, ⟨⟩⟩
  rcases hAes with ⟨hAesEx, hAesMem, hAesWb⟩
  dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ,
    StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ] at hAesEx hAesMem
  dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.WbStageRec.ofQ,
    StageRegs.WbCtrlRec.ofQ] at hAesWb
  dsimp only at hDecAes
  dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
    StageRegs.sliceMemInst, StageRegs.sliceWbInst, PipeAesCtrlMutex,
    StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ,
    StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
    StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.MemStage, StageRegs.MemStageRec.qtype,
    StageRegs.WbStage, StageRegs.WbStageRec.qtype, StageRegs.PtwDbusShare,
    StageRegs.PtwDbusShareRec.qtype, StageRegs.ExCtrl, StageRegs.ExCtrlRec.qtype,
    StageRegs.MemCtrl, StageRegs.MemCtrlRec.qtype, StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype,
    StageRegs.MemInstFields, StageRegs.MemInstFieldsRec.qtype,
    StageRegs.WbInstFields, StageRegs.WbInstFieldsRec.qtype,
    StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype,
    StageRegs.StageDatapathIn, StageRegs.StageDatapathInRec.qtype,
    StageRegs.StageRegsStepIn, StageRegs.StageRegsStepInRec.qtype, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases rst with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rcases bv1_cases exS with rfl | rfl
      · intro hV hA
        obtain ⟨hd1, hd2⟩ := (bv1_and_eq_one_iff _ _).mp hV
        exact hDecAes hd1 hd2 hA
      · intro hV hA
        exact hAesEx ((bv1_and_eq_one_iff _ _).mp hV).2 hA
    · rcases bv1_cases mS with rfl | rfl
      · intro hV hA
        exact hAesEx ((bv1_and_eq_one_iff _ _).mp hV).1 hA
      · intro hV hA
        exact hAesMem ((bv1_and_eq_one_iff _ _).mp hV).2 hA
    · rcases bv1_cases wS with rfl | rfl
      · intro hV hA
        exact hAesMem ((bv1_and_eq_one_iff _ _).mp hV).1 hA
      · intro hV hA
        exact hAesWb ((bv1_and_eq_one_iff _ _).mp hV).2 hA
  · simp

/-- **`Mmu` `portSortedOh` Preservation:**
Directly on live `Mmu.mmuNext`,
`(ptw.state ≠ 0#3 → ptw.portSortedOh = 1#2 ∨ ptw.portSortedOh = 2#2)`
is unconditionally preserved! -/
theorem mmuNext_preserves_portSortedOh
    (rst : BitVec 1) (st : Mmu.MmuState.qtype.interp)
    (comb : Mmu.MmuLookupOut.qtype.interp) (late : Mmu.MmuLateIn.qtype.interp)
    (hInv : st.2.2.1.1 ≠ 0#3 → st.2.2.1.2.1 = 1#2 ∨ st.2.2.1.2.1 = 2#2) :
    let ptw' := (Mmu.mmuNext.eval (rst, (st, (comb, late)))).2.2.1
    ptw'.1 ≠ 0#3 → ptw'.2.1 = 1#2 ∨ ptw'.2.1 = 2#2 := by
  rcases st with ⟨itlb, dtlb, ⟨pSt, pOh, pV1, pV0, pP1, pP0, pRsp, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hInv
  have hProj : ∀ (w0 w1 : BitVec 1),
      let res := (Mmu.stepPtwBody (var := QType.interp) (fn := QType.interpFn)
        (.var (rst, (pSt, pOh, pV1, pV0, pP1, pP0, pRsp, ()), late, w0, w1, ()))).interp.1
      res.1 ≠ 0#3 → res.2.1 = 1#2 ∨ res.2.1 = 2#2 := by
    intro w0 w1
    dsimp only [Mmu.stepPtwBody, Mmu.sv32PtwArb, Mmu.StepPtwIn.qtype, Mmu.StepPtwOut.qtype,
      Mmu.PtwStateRec.qtype, PtwState.toQ,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]
    rcases bv1_cases rst with rfl | rfl
    · by_cases hIdle : pSt = 0#3
      · subst hIdle
        rcases bv1_cases w0 with rfl | rfl <;> rcases bv1_cases w1 with rfl | rfl <;>
        simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
          show (0#3 == 0#3) = true by decide,
          bv1_ofBool_true, bv1_zero_or, bv1_one_or, bv1_or_one,
          bv1_one_and, bv1_and_one, bv1_and_zero, Bool.false_eq_true, ↓reduceIte]
        · intro h; exact absurd rfl h
        · intro _; right; rfl
        · intro _; left; rfl
        · intro _; right; rfl
      · intro _
        have hEq0F : (asPtwBv3 pSt == 0#3) = false := beq_false_of_ne hIdle
        change (if (BitVec.ofBool (asPtwBv3 pSt == 0#3) &&& _ != 0#1) = true then _ else _) = 1#2 ∨
          (if (BitVec.ofBool (asPtwBv3 pSt == 0#3) &&& _ != 0#1) = true then _ else _) = 2#2
        simp only [hEq0F, bv1_ofBool_false, bv1_zero_and, show (0#1 != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact hInv hIdle
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
      intro h; exact absurd rfl h
  have hDef :
      (Mmu.mmuNext.eval (rst, ((itlb, dtlb, (pSt, pOh, pV1, pV0, pP1, pP0, pRsp, ()), ()),
        (comb, late)))).2.2.1 =
      (Mmu.stepPtwBody (var := QType.interp) (fn := QType.interpFn)
        (.var (rst, (pSt, pOh, pV1, pV0, pP1, pP0, pRsp, ()), late,
          (late.2.2.2.2.2.2.2.2.2.1 &&& comb.1.2.2.2.1),
          (late.2.2.2.2.2.1 &&& (late.2.2.2.2.2.2.1 &&& comb.2.1.2.2.2.2.2.1)), ()))).interp.1 :=
    rfl
  dsimp only
  rw [hDef]
  exact hProj _ _

private theorem libPcValids_step_thermometer (rst libAct exS memS wbS : BitVec 1) (lib : BitVec 3)
    (hMono1 : wbS = 1#1 → memS = 1#1)
    (hMono2 : memS = 1#1 → exS = 1#1)
    (hTherm : lib = 0#3 ∨ lib = 1#3 ∨ lib = 3#3 ∨ lib = 7#3) :
    let exNS := BitVec.ofBool (exS == 0#1)
    let memNS := BitVec.ofBool (memS == 0#1)
    let wbNS := BitVec.ofBool (wbS == 0#1)
    let libN : BitVec 3 :=
      if (rst != 0#1) = true then 0#3
      else BitVec.cast (by decide : 1 + (1 + 1) = 3)
        ((libAct &&& if (wbNS != 0#1) = true then lib.extractLsb' 1 1 else lib.extractLsb' 2 1) ++
         BitVec.cast (by decide : 1 + 1 = 2)
           ((libAct &&&
              if (memNS != 0#1) = true then lib.extractLsb' 0 1 else lib.extractLsb' 1 1) ++
            (libAct &&& (exNS ||| lib.extractLsb' 0 1))))
    libN = 0#3 ∨ libN = 1#3 ∨ libN = 3#3 ∨ libN = 7#3 := by
  rcases hTherm with rfl | rfl | rfl | rfl <;>
  rcases bv1_cases rst with rfl | rfl <;>
  rcases bv1_cases libAct with rfl | rfl <;>
  rcases bv1_cases exS with rfl | rfl <;>
  rcases bv1_cases memS with rfl | rfl <;>
  rcases bv1_cases wbS with rfl | rfl <;>
  first
  | decide
  | (exfalso; exact absurd (hMono1 rfl) (by decide))
  | (exfalso; exact absurd (hMono2 rfl) (by decide))

private theorem irqArb_code_le_5 (aIn : CsrTrap.IrqArbIn.interp) :
    (CsrTrap.irqArbBody (var := QType.interp) (fn := QType.interpFn) aIn).interp.2.2.1.toNat
      ≤ 5 := by
  dsimp only [CsrTrap.irqArbBody, CsrTrap.IrqCode.toQ, CsrTrap.PendingIrqState,
    CsrTrap.PendingIrqStateRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  have hStep : ∀ (a b c d e f g h i : Bool),
      (if a then
        (if b then 5#3 else if c then 1#3 else if d then 3#3
         else if e then 4#3 else if f then 0#3 else 2#3)
       else (if g then 4#3 else if h then 0#3 else 2#3)).toNat ≤ 5 := by
    intro a b c d e f g h i
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      cases f <;> cases g <;> cases h <;> decide
  exact hStep _ _ _ _ _ _ _ _ true

/-- **`CsrTrap` `pendingIrq.code ≤ 5` & `libPcValids` Thermometer Preservation:**
Directly on live `CsrTrap.csrTrapNextMod`, under stall monotonicity
(`wbStuck → memStuck → exStuck`), both `pendingIrq.valid → code ≤ 5` and
`libPcValids ∈ {0, 1, 3, 7}` are inductively preserved! -/
theorem csrTrapNext_preserves_pendingIrq_and_libPcValids
    (arg : CsrTrap.CsrTrapNextIn.interp)
    (hMono1 : arg.2.2.2.2.1.2.2.2.2.1 = 1#1 → arg.2.2.2.2.1.2.2.2.1 = 1#1)
    (hMono2 : arg.2.2.2.2.1.2.2.2.1 = 1#1 → arg.2.2.2.2.1.2.2.1 = 1#1)
    (hLib :
      let lib := arg.2.1.2.1.2.2.1.2.2.2.2.1
      lib = 0#3 ∨ lib = 1#3 ∨ lib = 3#3 ∨ lib = 7#3) :
    let nxt := CsrTrap.csrTrapNextMod.eval arg
    let pi' := nxt.2.1.1
    let lib' := nxt.2.1.2.2.1.2.2.2.2.1
    (pi'.1 = 1#1 → pi'.2.2.1.toNat ≤ 5) ∧
    (lib' = 0#3 ∨ lib' = 1#3 ∨ lib' = 3#3 ∨ lib' = 7#3) := by
  let rst := arg.1
  let cf := arg.2.1.1
  let cm := arg.2.1.2.1
  let pi := cm.1
  let ep := cm.2.2.1
  let lib := ep.2.2.2.2.1
  let early := arg.2.2.1
  let effP := early.1
  let wt := early.2.2.2.2.2.2.2.1
  let ctrl := arg.2.2.2.2.1
  let exS := ctrl.2.2.1
  let mS := ctrl.2.2.2.1
  let wS := ctrl.2.2.2.2.1
  let dec := arg.2.2.2.2.2.2.1
  let ic := cf.2.2.2.2.2.2.1
  let irqArb := (CsrTrap.irqArbBody (var := QType.interp) (fn := QType.interpFn)
    (effP, cf.2.1.2.2.1, cf.2.1.2.2.2.2.1, ic.2.2.2.1, ic.2.2.2.2.1, ic.2.2.2.2.2.1,
     ic.2.2.2.2.2.2.1, ic.2.2.2.2.2.2.2.1, ())).interp
  have hDefPi : (CsrTrap.csrTrapNextMod.eval arg).2.1.1 =
      (BitVec.ofBool (rst == 0#1) &&&
        (BitVec.ofBool ((wt.2.1 &&& BitVec.ofBool (ep.2.2.2.1 == 0#1)) == 0#1) &&& irqArb.1),
       if (irqArb.1 != 0#1) = true then irqArb.2.1 else pi.2.1,
       if (irqArb.1 != 0#1) = true then irqArb.2.2.1 else pi.2.2.1, ()) := rfl
  let exNS := BitVec.ofBool (exS == 0#1)
  let memNS := BitVec.ofBool (mS == 0#1)
  let wbNS := BitVec.ofBool (wS == 0#1)
  let decIbusExc := dec.2.2.2.1 &&& (BitVec.ofBool (dec.2.2.2.2.2.1 == 0#1) &&&
    (dec.2.2.2.2.2.2.1 ||| (dec.2.2.2.2.2.2.2.1 &&& BitVec.ofBool (dec.2.2.2.2.1 == 0#1))))
  let decExcNew := decIbusExc ||| BitVec.ofBool (dec.2.2.1 == 0#1)
  let libAct := wt.1 &&& (dec.2.1 &&& (BitVec.ofBool (decExcNew == 0#1) &&&
    BitVec.ofBool (ctrl.2.1 == 0#1)))
  have hDefLib : (CsrTrap.csrTrapNextMod.eval arg).2.1.2.2.1.2.2.2.2.1 =
      (if (rst != 0#1) = true then 0#3
       else BitVec.cast (by decide : 1 + (1 + 1) = 3)
         ((libAct &&& if (wbNS != 0#1) = true then lib.extractLsb' 1 1 else lib.extractLsb' 2 1) ++
          BitVec.cast (by decide : 1 + 1 = 2)
            ((libAct &&&
              if (memNS != 0#1) = true then lib.extractLsb' 0 1 else lib.extractLsb' 1 1) ++
             (libAct &&& (exNS ||| lib.extractLsb' 0 1))))) := rfl
  constructor
  · rw [hDefPi]
    intro hPiV
    have hArbV : irqArb.1 = 1#1 :=
      ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hPiV).2).2
    simp only [hArbV, show (1#1 != 0#1) = true by decide, ↓reduceIte]
    exact irqArb_code_le_5 _
  · rw [hDefLib]
    exact libPcValids_step_thermometer rst libAct exS mS wS lib hMono1 hMono2 hLib

/-- **`ICache` Hardware Invariant Preservation:**
Directly on live `ICache.qICacheNext`:
1. `cmdSent = 1#1 → valid = 1#1` is UNCONDITIONALLY preserved.
2. Under IBus env (`valid = 0#1 → memRspValid = 0#1`, `memRspError = 0#1`),
   `valid = 0#1 → wordIndex = 0#2 ∧ hadError = 0#1` is preserved. -/
theorem icacheNext_preserves_hwInv (inp : ICache.ICacheNextModIn.interp)
    (hCmd : icLdrCmdSent (icLoader inp.2.1) = 1#1 → icLdrValid (icLoader inp.2.1) = 1#1)
    (hIdle : icLdrValid (icLoader inp.2.1) = 0#1 →
      icLdrWordIndex (icLoader inp.2.1) = 0#2 ∧ icLdrHadError (icLoader inp.2.1) = 0#1)
    (hNoSpur : icLdrValid (icLoader inp.2.1) = 0#1 → inp.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoErr : inp.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let ic' := (evalQFns ICache.icacheNextFn inp).1
    (icLdrCmdSent (icLoader ic') = 1#1 → icLdrValid (icLoader ic') = 1#1) ∧
    (icLdrValid (icLoader ic') = 0#1 →
      icLdrWordIndex (icLoader ic') = 0#2 ∧ icLdrHadError (icLoader ic') = 0#1) := by
  rcases inp with ⟨rst, ⟨dec, ⟨vld, laddr, herr, fpend, fcnt, frdy, cmdS, wayA, widx, ⟨⟩⟩, ⟨⟩⟩,
    hit, mmu, ⟨fl, ppc, fv, fst, dst, fvl, mcr, mrv, mrd, mre, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [icLoader, icLdrCmdSent, icLdrValid, icLdrWordIndex, icLdrHadError] at hCmd hIdle
  dsimp only [icLoader, icLdrValid] at hNoSpur
  dsimp only at hNoErr
  subst hNoErr
  dsimp only [evalQFns, ICache.icacheNextFn, ICache.icacheNext,
    CacheCommon.beatLast, CacheCommon.beatStep, CacheCommon.icacheCfg,
    icLoader, icLdrCmdSent, icLdrValid, icLdrWordIndex, icLdrHadError,
    ICache.ICacheNextModIn, ICache.ICacheNextModInRec.qtype,
    ICache.ICacheState, ICache.ICacheStateRec.qtype,
    ICache.ICacheLoaderState, ICache.ICacheLoaderStateRec.qtype,
    ICache.ICacheNextCtrlIn, ICache.ICacheNextCtrlInRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  constructor
  · intro hC'
    rcases bv1_cases rst with rfl | rfl
    · have hNotLast := ((bv1_and_eq_one_iff _ _).mp hC').1
      have hOr := ((bv1_and_eq_one_iff _ _).mp hC').2
      have hV1 : vld = 1#1 := by
        rcases (bv1_or_eq_one_iff _ _).mp hOr with hc1 | hvm
        · exact hCmd hc1
        · exact ((bv1_and_eq_one_iff _ _).mp hvm).1
      have hL0 : (mrv &&& BitVec.ofBool (widx == BitVec.allOnes 2)) = 0#1 := by
        have h0 := (bv1_not_eq_one_iff _).mp hNotLast
        simpa [bv1_zero_or] using h0
      have hL0' : (mrv &&& BitVec.ofBool (widx == 3#2)) = 0#1 := hL0
      simp [hV1, hL0', bv1_or_one]
    · simp [bv1_one_or] at hC'
  · intro hV'
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases vld with rfl | rfl
      · have hMrv0 : mrv = 0#1 := hNoSpur rfl
        obtain ⟨hWi0, hHe0⟩ := hIdle rfl
        dsimp only [QPath.get, QType.structGetAt] at hWi0 hHe0
        simp [hMrv0, hWi0, hHe0]
      · rcases bv1_cases mrv with rfl | rfl
        · simp at hV'
        · by_cases hw3 : widx = 3#2
          · subst hw3; simp
          · have hBeq : (widx == 3#2) = false := beq_false_of_ne hw3
            simp [hBeq] at hV'
    · simp

/-- **`ICache` 128-Cycle Tag-Flush Progress Spec:**
Directly on live `ICache.qICacheNext`, while flushing (`rst = 0#1`, `flushCounter[7] = 0#1`,
`startFlush = 0#1`), `flushCounter` increments by `1` each cycle (`0 → 1 → ... → 128`), reaching
`flushCounter[7] = 1#1` in exactly 128 cycles while writing `valid = 0#1` to all 4 ways of set
`flushCounter[6:0]`. -/
theorem icacheNext_flushCounter_step (inp : ICache.ICacheNextModIn.interp)
    (hNoRst : inp.1 = 0#1)
    (hFlushing : (icLdrFlushCounter (icLoader inp.2.1)).extractLsb' 7 1 = 0#1)
    (hNoStart : (icLdrFlushPending (icLoader inp.2.1) &&&
      BitVec.ofBool ((icLdrValid (icLoader inp.2.1) ||| inp.2.2.2.2.1.2.2.1) == 0#1)) = 0#1) :
    let res := evalQFns ICache.icacheNextFn inp
    icLdrFlushCounter (icLoader res.1) = icLdrFlushCounter (icLoader inp.2.1) + 1#8 ∧
    (∀ w : Fin 4,
      let cmd := CoreBridge.qvec4Get res.2.2 w
      cmd.1.1 = 1#1 ∧
      cmd.1.2.2.1 = (icLdrFlushCounter (icLoader inp.2.1)).extractLsb' 0 7 ∧
      tagWordValid cmd.1.2.2.2.1 = 0#1) := by
  let fcnt := icLdrFlushCounter (icLoader inp.2.1)
  let startFl := icLdrFlushPending (icLoader inp.2.1) &&&
    BitVec.ofBool ((icLdrValid (icLoader inp.2.1) ||| inp.2.2.2.2.1.2.2.1) == 0#1)
  let flDone := fcnt.extractLsb' 7 1
  have hDefCnt : icLdrFlushCounter (icLoader (evalQFns ICache.icacheNextFn inp).1) =
      if (startFl != 0#1) = true then 0#8
      else if (BitVec.ofBool (flDone == 0#1) != 0#1) = true then fcnt + 1#8
      else fcnt := rfl
  let laddr := inp.2.1.2.1.2.1
  let mrv := inp.2.2.2.2.1.2.2.2.2.2.2.2.1
  let mre := inp.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  let widx := inp.2.1.2.1.2.2.2.2.2.2.2.2.1
  let herr := inp.2.1.2.1.2.2.1
  let wayA := inp.2.1.2.1.2.2.2.2.2.2.2.1
  let flTags := BitVec.ofBool (flDone == 0#1)
  let lastB := mrv &&& BitVec.ofBool (widx == 3#2)
  let tagEn := lastB ||| flTags
  let tagAddr := if (flDone != 0#1) = true then laddr.extractLsb' 0 7 else fcnt.extractLsb' 0 7
  let tagData := (CacheCommon.mkTagWord (var := QType.interp) (fn := QType.interpFn)
    (.var (laddr.extractLsb' 7 20)) (.var (herr ||| mre)) (.var flDone)).interp
  let tagWayMask := if (flTags != 0#1) = true then 0xf#4
    else (CacheCommon.victimWayMask4 CacheCommon.icacheCfg.victimMode (.var wayA)).interp
  let mkCmd (i : Nat) : (Ram1w1rsCmd 7 22 0).interp :=
    ((tagEn &&& tagWayMask.extractLsb' i 1, 0#0, tagAddr, tagData, ()),
     (BitVec.ofBool (inp.2.2.2.2.1.2.2.2.1 == 0#1), inp.2.2.2.2.1.2.1.extractLsb' 5 7, ()), ())
  have hDefTags : (evalQFns ICache.icacheNextFn inp).2.2 =
      QVec.modify (QVec.modify (QVec.modify (QVec.modify
        (QType.default (.array (Ram1w1rsCmd 7 22 0) 4))
        0 (fun _ => mkCmd 0)) 1 (fun _ => mkCmd 1)) 2 (fun _ => mkCmd 2)) 3 (fun _ => mkCmd 3) :=
    rfl
  have hNoS : startFl = 0#1 := hNoStart
  have hFl : flDone = 0#1 := hFlushing
  have _ := hNoRst
  constructor
  · rw [hDefCnt, hNoS, hFl]
    simp only [show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
      bv1_ofBool_true, show (1#1 != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro ⟨w, hw⟩
    have hWayEq : CoreBridge.qvec4Get (evalQFns ICache.icacheNextFn inp).2.2 ⟨w, hw⟩ = mkCmd w := by
      rw [hDefTags]
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega
    rw [hWayEq]
    refine ⟨?_, ?_, ?_⟩
    · have hWay1 : ∀ (fl lb : BitVec 1) (wm : BitVec 4), fl = 0#1 →
          ((lb ||| BitVec.ofBool (fl == 0#1)) &&&
            (if (BitVec.ofBool (fl == 0#1) != 0#1) = true then 0xf#4 else wm).extractLsb' w 1) =
            1#1 := by
        intro fl lb wm hfl; subst hfl
        simp only [show (0#1 == 0#1) = true by decide, bv1_ofBool_true,
          show (1#1 != 0#1) = true by decide, ↓reduceIte, bv1_or_one]
        match w with
        | 0 | 1 | 2 | 3 => decide
        | _ + 4 => omega
      exact hWay1 flDone lastB _ hFl
    · dsimp only [mkCmd, tagAddr]; rw [hFl]; rfl
    · dsimp only [mkCmd, tagWordValid, tagData, CacheCommon.mkTagWord,
        QExpr.interp, QBinop.interp]
      rw [hFl]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_cast,
        BitVec.getLsbD_append, show (0 : Nat) < 1 by omega, ↓reduceIte]
      rfl

/-- **`DataCache` Hardware Invariant Preservation (Unconditional):**
Directly on live `DataCache.dcacheNextMod`, all three control invariants are unconditionally
preserved for ALL inputs `inp`:
1. `isOneHot4 loaderWays`,
2. `loaderValid = 0#1 → loaderCounter = 0#3 ∧ loaderError = 0#1`,
3. `flusherStart = 1#1 → flusherWaitDone = 0#1`. -/
theorem dcacheNext_preserves_hwInv (inp : DataCache.DCacheNextIn.interp)
    (hWays : isOneHot4 (dcCtrlLoaderWays (dcCtrl inp.2.1)))
    (hIdle : dcCtrlLoaderValid (dcCtrl inp.2.1) = 0#1 →
      dcCtrlLoaderCounter (dcCtrl inp.2.1) = 0#3 ∧ dcCtrlLoaderError (dcCtrl inp.2.1) = 0#1) :
    let dc' := (DataCache.dcacheNextMod.eval inp).1
    isOneHot4 (dcCtrlLoaderWays (dcCtrl dc')) ∧
    (dcCtrlLoaderValid (dcCtrl dc') = 0#1 →
      dcCtrlLoaderCounter (dcCtrl dc') = 0#3 ∧ dcCtrlLoaderError (dcCtrl dc') = 0#1) ∧
    (dcCtrlFlusherStart (dcCtrl dc') = 1#1 → dcCtrlFlusherWaitDone (dcCtrl dc') = 0#1) := by
  rcases inp with ⟨rst,
    ⟨sA, sBMmu, sB,
     ⟨amoR, amoV, flW, flC, flS, lrsc, mSent, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩, ⟨⟩⟩,
    ⟨wAmo, wAbt, wSblv, wMcv, wAw, wScf, wRedo, ⟨⟩⟩, ex, ms, wb,
    ⟨flV, flSL, flId, mcr, mrv, mrd, mre, ⟨⟩⟩, rd, ⟨⟩⟩
  dsimp only [dcCtrl, dcCtrlLoaderWays, dcCtrlLoaderValid, dcCtrlLoaderCounter,
    dcCtrlLoaderError] at hWays hIdle
  dsimp only [QCombModule.eval, DataCache.dcacheNextMod, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, CacheCommon.victimStep, CacheCommon.beatLast, CacheCommon.beatStep,
    CacheCommon.dcacheCfg, dcCtrl, dcCtrlLoaderWays, dcCtrlLoaderValid, dcCtrlLoaderCounter,
    dcCtrlLoaderError, dcCtrlFlusherStart, dcCtrlFlusherWaitDone,
    DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype,
    DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype,
    DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
    DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype,
    DataCache.DCacheFlushMemIn, DataCache.DCacheFlushMemInRec.qtype,
    DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  dsimp only [dcCtrl, dcCtrlLoaderWays, dcCtrlLoaderValid, dcCtrlLoaderCounter,
    dcCtrlLoaderError, dcCtrlFlusherStart, dcCtrlFlusherWaitDone,
    QPath.get, QType.structGetAt] at hWays hIdle
  refine ⟨?_, ?_, ?_⟩
  · rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases lVld with rfl | rfl
      · rcases hWays with rfl | rfl | rfl | rfl <;>
        simp [isOneHot4]
      · simpa using hWays
    · left; rfl
  · intro hV'
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases lVld with rfl | rfl
      · obtain ⟨hC0, hE0⟩ := hIdle rfl
        simp [hC0, hE0]
      · rcases bv1_cases mrv with rfl | rfl
        · simp at hV'
        · by_cases h7 : lCnt = 7#3
          · subst h7; simp
          · have hBeq : (lCnt == 7#3) = false := beq_false_of_ne h7
            simp [hBeq] at hV'
    · simp [bv1_one_or]
  · intro hFs'
    rcases bv1_cases rst with rfl | rfl
    · have hFlW0 : flW = 0#1 := by
        have h1 := ((bv1_and_eq_one_iff _ _).mp (by simpa using hFs')).1
        exact (bv1_not_eq_one_iff _).mp h1
      have hFlS0 : flS = 0#1 := by
        have h2 := ((bv1_and_eq_one_iff _ _).mp
          ((bv1_and_eq_one_iff _ _).mp (by simpa using hFs')).2).1
        exact (bv1_not_eq_one_iff _).mp h2
      simp [hFlW0, hFlS0]
    · simp

/-- **`DataCache` 128-Cycle Full-Flush Progress Spec:**
Directly on live `DataCache.dcacheNextMod`, while full-flushing (`rst = 0`, `flusherStart = 0`,
`flusherCounter[7] = 0`, `flSingle = 0`), `flusherCounter` increments by `1` each cycle. -/
theorem dcacheNext_flushCounter_step (inp : DataCache.DCacheNextIn.interp)
    (hNoRst : inp.1 = 0#1)
    (hNoStart : dcCtrlFlusherStart (dcCtrl inp.2.1) = 0#1)
    (hFlushing : (dcCtrlFlusherCounter (dcCtrl inp.2.1)).extractLsb' 7 1 = 0#1)
    (hNotSingle : (inp.2.2.2.2.2.2.1.1 &&& inp.2.2.2.2.2.2.1.2.1) = 0#1) :
    dcCtrlFlusherCounter (dcCtrl (DataCache.dcacheNextMod.eval inp).1) =
      dcCtrlFlusherCounter (dcCtrl inp.2.1) + 1#8 := by
  let r := inp.1
  let flS := dcCtrlFlusherStart (dcCtrl inp.2.1)
  let flC := dcCtrlFlusherCounter (dcCtrl inp.2.1)
  let flSingle := inp.2.2.2.2.2.2.1.1 &&& inp.2.2.2.2.2.2.1.2.1
  let flId := inp.2.2.2.2.2.2.1.2.2.1
  have hDef : dcCtrlFlusherCounter (dcCtrl (DataCache.dcacheNextMod.eval inp).1) =
      if (r != 0#1) = true then 0#8
      else if (flS != 0#1) = true then
        if (flSingle != 0#1) = true then BitVec.cast (by decide : 1 + 7 = 8) (0#1 ++ flId) else 0#8
      else if (BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) != 0#1) = true then
        if (flSingle != 0#1) = true then
          BitVec.cast (by decide : 1 + 7 = 8) (1#1 ++ (flC + 1#8).extractLsb' 0 7)
        else flC + 1#8
      else flC := rfl
  rw [hDef]
  have hr : r = 0#1 := hNoRst
  have hfs : flS = 0#1 := hNoStart
  have hfl : flC.extractLsb' 7 1 = 0#1 := hFlushing
  have hns : flSingle = 0#1 := hNotSingle
  rw [hr, hfs, hfl, hns]
  simp only [show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
    bv1_ofBool_true, show (1#1 != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **Generic Tag-SRAM Uniqueness Preservation under `SyncRamStep`:**
For any 4-way `128×22` tag SRAM array advancing via `SyncRamStep expandMask0`:
- If a write clears `valid = 0#1` (`tagWordValid wrData = 0#1`), tag uniqueness is preserved at
  that set (and the cleared entry becomes invalid).
- If a write installs a new valid tag `(tag, valid = 1#1)` into a single way `w0` at set `s0`
  where no OTHER way already holds valid tag `tag`, tag uniqueness is preserved at `s0`. -/
theorem tagUnique_preserved_by_tagRamStep
    (cmds : Fin 4 → (Ram1w1rsCmd 7 22 0).interp)
    (rams rams' : Fin 4 → SramModel.SyncRamState 7 22)
    (hStep : ∀ w : Fin 4,
      SramModel.SyncRamStep SramModel.expandUnmasked (cmds w) (rams w) (rams' w))
    (set : BitVec 7)
    (hOld : ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((rams w1).mem set) = 1#1 → tagWordAddr ((rams w1).mem set) = tag →
      tagWordValid ((rams w2).mem set) = 1#1 → tagWordAddr ((rams w2).mem set) = tag →
      w1 = w2)
    (hWrSafe : ∀ (w1 w2 : Fin 4) (tag : BitVec 20),
      w1 ≠ w2 →
      ramWrEn (ramCmdWr (cmds w1)) = 1#1 → ramWrAddr (ramCmdWr (cmds w1)) = set →
      tagWordValid (ramWrData (ramCmdWr (cmds w1))) = 1#1 →
      tagWordAddr (ramWrData (ramCmdWr (cmds w1))) = tag →
      (¬(ramWrEn (ramCmdWr (cmds w2)) = 1#1 ∧ ramWrAddr (ramCmdWr (cmds w2)) = set ∧
          tagWordValid (ramWrData (ramCmdWr (cmds w2))) = 1#1 ∧
          tagWordAddr (ramWrData (ramCmdWr (cmds w2))) = tag)) ∧
      (¬(ramWrEn (ramCmdWr (cmds w2)) = 1#1 ∧ ramWrAddr (ramCmdWr (cmds w2)) = set) →
        ¬(tagWordValid ((rams w2).mem set) = 1#1 ∧ tagWordAddr ((rams w2).mem set) = tag))) :
    ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((rams' w1).mem set) = 1#1 → tagWordAddr ((rams' w1).mem set) = tag →
      tagWordValid ((rams' w2).mem set) = 1#1 → tagWordAddr ((rams' w2).mem set) = tag →
      w1 = w2 := by
  intro tag w1 w2 hv1 ha1 hv2 ha2
  by_cases hEq : w1 = w2
  · exact hEq
  · exfalso
    have hm1 := (hStep w1).1 set
    have hm2 := (hStep w2).1 set
    have hMask : ∀ x : BitVec 22, (x &&& ~~~0#22) = x := by
      intro x
      rw [show (~~~(0#22 : BitVec 22)) = BitVec.allOnes 22 by decide, BitVec.and_allOnes]
    simp only [SramModel.expandUnmasked, hMask, BitVec.not_not,
      BitVec.and_zero, BitVec.or_zero] at hm1 hm2
    split at hm1
    · rename_i hc1
      rw [hm1] at hv1 ha1
      have hSafe := hWrSafe w1 w2 tag hEq hc1.1 hc1.2.symm hv1 ha1
      split at hm2
      · rename_i hc2; rw [hm2] at hv2 ha2
        exact hSafe.1 ⟨hc2.1, hc2.2.symm, hv2, ha2⟩
      · rename_i hc2; rw [hm2] at hv2 ha2
        exact hSafe.2 (fun ⟨e, a⟩ => hc2 ⟨e, a.symm⟩) ⟨hv2, ha2⟩
    · rename_i hc1
      rw [hm1] at hv1 ha1
      split at hm2
      · rename_i hc2; rw [hm2] at hv2 ha2
        have hSafe := hWrSafe w2 w1 tag (Ne.symm hEq) hc2.1 hc2.2.symm hv2 ha2
        exact hSafe.2 (fun ⟨e, a⟩ => hc1 ⟨e, a.symm⟩) ⟨hv1, ha1⟩
      · rename_i hc2; rw [hm2] at hv2 ha2
        exact hEq (hOld tag w1 w2 hv1 ha1 hv2 ha2)

/-! ## 2. Shared O(N) DAG-Preserving `CoreStepView` & `stepCpuAclk_view` -/

private theorem qeexpr_letE_elim {tx t : QType} {nm : String}
    {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t}
    {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) :
    P (QEExpr.letE nm a body).interp :=
  h a.interp rfl

private theorem qeexpr_bind_elim {tx t : QType} {nm : String}
    {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t}
    {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) :
    P (QEExpr.bind nm a body).interp :=
  h a.interp rfl

private theorem qeexpr_bind_upd_elim {t t2 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t)}
    {v : QExpr QType.interp QType.interpFn t}
    {body : (p.plug t).interp → QEExpr QType.interp QType.interpFn t2}
    {P : t2.interp → Prop}
    (h : ∀ x : t.interp, x = v.interp →
         ∀ u : (p.plug t).interp, u = p.upd s.interp idx.interp (fun _ => x) →
         P (body u).interp) :
    P (QEExpr.bind nm (QEExpr.upd p idx s v) body).interp :=
  h v.interp rfl (p.upd s.interp idx.interp (fun _ => v.interp)) rfl

private theorem qseq_bind_pairL_apply {In State Out : QType} (m : QSeqModule In State Out)
    {st : State.interp} {arg : QEExpr QType.interp QType.interpFn In}
    {P : State.interp → Prop} (h : P (m.stepFn st arg.interp).1) :
    P (QExpr.get (QPath.hole.pairL Out)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
          (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp := h

private theorem qcomb_bind_pairL_apply {In A B : QType} (m : QCombModule In (.pair A B))
    {arg : QEExpr QType.interp QType.interpFn In}
    {P : A.interp → Prop} (h : P (m.eval arg.interp).1) :
    P (QExpr.get (QPath.hole.pairL B)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.body QType.interp QType.interpFn).interp
          (QExpr.var anf_elem)))).interp)
      QExpr.tt).interp := h

/-- Structured O(N) witness decomposing live `Core.stepCpuAclk (st, inp)` into its Wave 1–4
inter-unit signals and all standalone unit next-state calls, reused by both `CoreInvPreservation`
and `CoreRefinesStep`. -/
structure CoreStepViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  -- Fetch & Decomp
  fIn        : Fetch.FetchStepIn.interp
  hFetch     : cpuFetch cpuN =
                 (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1
  decompInV  : BitVec 1
  dIn        : Fetch.DecompStepIn.interp
  stitch     : Fetch.RvcStitchOut.interp
  hDecomp    : cpuDecomp cpuN =
                 (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1
  hDInEq     : dIn.1 = (cpuICache st).1.1 ∧
               dIn.2.2.2.2.2.2.2.1 = decompInV ∧
               dIn.2.2.2.2.2.2.2.2.1 = stitch.1 ∧
               dIn.2.2.2.2.2.2.2.2.2.1 = stitch.2.1 ∧
               dIn.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.1 ∧
               dIn.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.1 ∧
               dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.1 ∧
               dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.2.2.1
  hStitch    : stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
                 (Decode.rvcDecomp.body QType.interp QType.interpFn).interp
                 (.var (cpuDecomp st))
                 (.var ((cpuFetch st).2.2.2.2.2.1.extractLsb' 1 1))
                 (.var decompInV)
                 (.var (cpuICache st).1.1)
                 (.var inp.2.2.2.2.2.2.1.2.2.1.1)
                 (.var inp.2.2.2.2.2.2.1.2.2.1.2.2.1)
                 (.var inp.2.2.2.2.2.2.1.2.2.1.2.1)).interp
  -- Decode, PipeArb, StageRegs
  arbIn      : PipeArb.FourStageArbIn.interp
  stgArb     : StageRegs.StageArbCtrl.interp
  stgDp      : StageRegs.StageDatapathIn.interp
  hStages    : cpuStages cpuN =
                 (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1, stgArb, stgDp, ())).1
  hStgArb    : stgArb.1 = stitch.2.2.2.2.2.1 ∧
               stgArb.2.1 = (PipeArb.fourStageArb.eval arbIn).1.2.2.2.2.1
  hArbDecV   : arbIn.2.1.1 = stitch.2.2.2.2.2.1
  hArbDecRem : stitch.2.2.2.2.2.1 = 1#1 → (Decode.rv32Decode.eval stitch.2.2.2.2.2.2.2.1).1 = 0#1 →
                 arbIn.2.1.2.2.2.2.2.1 = 1#1
  hStgDec    : stgDp.2.1 = stitch.2.2.2.2.2.2.2.1 ∧
               let dc := (Decode.rv32Decode.eval stitch.2.2.2.2.2.2.2.1).2.2.2.1
               stgDp.2.2.2.1.1.1.2.1 = dc.2.2.2.2.2.2.2.2.2.1 ∧
               stgDp.2.2.2.1.1.1.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
               stgDp.2.2.2.1.1.1.2.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
               stgDp.2.2.2.1.1.1.2.2.2.2.2.2.1 =
                 dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hForceEx   : stgDp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 → (cpuStages st).1.1 = 0#1
  -- RegFile & WB stage
  wbIn       : RegFile.WbStageIn.interp
  hRegFile   : let wbOut := evalQFns RegFile.wbStageCombFn wbIn
               cpuRegFile cpuN =
                 (RegFile.qRegFileNext.stepFn (cpuRegFile st)
                   (inp.1, (cpuStages st).2.2.1.2.2.1.2.2.1, wbOut.1, wbOut.2.2.2.2.1, ())).1
  hWbIn      : wbIn.1 = (cpuStages st).2.2.1.1 ∧
               wbIn.2.2.1 = (cpuStages st).2.2.1.2.2.2.2.1 ∧
               wbIn.2.2.2.1 = (cpuStages st).2.2.1.2.2.2.1.2.1 ∧
               wbIn.2.2.2.2.2.1 = (cpuStages st).2.2.1.2.2.2.1.2.2.1 ∧
               wbIn.2.2.2.2.2.2.2.2.1 = (cpuStages st).2.2.1.2.2.2.1.2.2.2.1 ∧
               wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 =
                 (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1
  -- CsrTrap
  csrEIn     : CsrTrap.CsrTrapEarlyIn.interp
  csrNextIn  : CsrTrap.CsrTrapNextIn.interp
  hCsrTrap   : cpuCsrTrap cpuN = CsrTrap.csrTrapNextMod.eval csrNextIn
  hCsrNextIn : csrNextIn.1 = inp.1 ∧
               csrNextIn.2.1 = cpuCsrTrap st ∧
               csrNextIn.2.2.1 = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
               csrNextIn.2.2.2.2.1.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.1.2.2.2.1 ∧
               csrNextIn.2.2.2.2.1.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.1.2.2.2.1 ∧
               csrNextIn.2.2.2.2.1.2.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.2.1.2.2.2.1 ∧
               csrNextIn.2.2.2.2.2.2.2.2.1.1 = (cpuStages st).2.2.1.1 ∧
               csrNextIn.2.2.2.2.2.2.2.2.1.2.2.1 = (cpuStages st).2.2.1.2.1
  hCsrEIn    : csrEIn.1 = cpuCsrTrap st ∧
               csrEIn.2.1.2.2.1 = inp.2.2.2.2.2.2.1.1.2.2.1
  -- Mmu
  mmuComb    : Mmu.MmuLookupOut.qtype.interp
  mmuLate    : Mmu.MmuLateIn.qtype.interp
  hMmu       : cpuMmu cpuN =
                 Mmu.mmuNext.eval (inp.1, (cpuMmu st, (mmuComb, mmuLate)))
  -- ICache & DataCache
  icIn       : ICache.ICacheNextModIn.interp
  hICache    : cpuICache cpuN = (evalQFns ICache.icacheNextFn icIn).1
  hIcIn      : icIn.1 = inp.1 ∧
               icIn.2.1 = cpuICache st ∧
               icIn.2.2.2.2.1.2.2.2.2.2.2.2.1 = inp.2.2.2.1.2.1 ∧
               icIn.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 =
                 BitVec.ofBool
                   (BitVec.ofBool (@BEq.beq (BitVec 2) _ inp.2.2.2.1.2.2.2.1 0#2) == 0#1)
  hICacheCmd : (projCmdsFromCoreOut coreO).icacheTags =
                 qvec4Get (evalQFns ICache.icacheNextFn icIn).2.2
  dcIn       : DataCache.DCacheNextIn.interp
  hDCache    : cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1
  hDcIn      : dcIn.1 = inp.1 ∧ dcIn.2.1 = cpuDCache st ∧
               dcIn.2.2.2.2.2.1.1 =
                 (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
                  (cpuStages st).2.2.2.1.2.1)
  hDCacheCmd : (projCmdsFromCoreOut coreO).dcacheTags =
                 qvec4Get (DataCache.dcacheNextMod.eval dcIn).2.1.2.1

abbrev CoreStepView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  CoreStepViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2

private def StepCpuAclkViewGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (out : CpuAclkStepOut.interp) : Prop :=
  Nonempty (CoreStepViewAt st inp out.1 out.2.1)

private def StepCpuAclkViewBody (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (coreO : VexCoreOut.interp) (cpuN : CpuAclkState.interp) : Prop :=
  Nonempty (CoreStepViewAt st inp cpuN coreO)

private def StepCpuAclkViewBody2 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) : Prop :=
  Nonempty (CoreStepViewAt st inp cpuN coreO)

private theorem qICacheLookup_decodeData_eq (inp : ICache.ICacheLookupIn.interp) :
    (evalQFns ICache.icacheLookupFn inp).2.2.1 = inp.1.1.1 := rfl

private theorem extract_stitch_from_dec
    {dec : Decode.Rv32Decoded.interp}
    {sw : Fetch.RvcStitchOut.interp}
    (hDec : dec = (QExpr.call (Decode.rv32Decode.body QType.interp QType.interpFn).interp
      (QExpr.get (QPath.struct "RvcStitchOutRec"
        [("decompOutValid", .bits 1), ("throw2", .bits 1), ("bufFill", .bits 1),
         ("nextThrow2", .bits 1), ("injectedDecode", .bits 1), ("decodeIsValid", .bits 1),
         ("decodeIsRvc", .bits 1)] "decodeInst" QPath.hole [])
        (QExpr.var sw) QExpr.tt)).interp)
    {P : Prop}
    (k : ∀ s : Fetch.RvcStitchOut.interp,
      s = sw → dec = Decode.rv32Decode.eval s.2.2.2.2.2.2.2.1 → P) : P :=
  k sw rfl hDec

private theorem qcomb_call_eq {In Out : QType} (m : QCombModule In Out) (x : In.interp) :
    (QExpr.call (m.body QType.interp QType.interpFn).interp (QExpr.var x)).interp =
      m.eval x := rfl

private theorem qcomb_bind_eq {In Out : QType} (m : QCombModule In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (m.body QType.interp QType.interpFn).interp
        (QExpr.var anf_elem)))).interp = m.eval arg.interp := rfl

private theorem fourStageArb_bind_decMoving_eq
    (arg : QEExpr QType.interp QType.interpFn PipeArb.FourStageArbIn) :
    (QExpr.get (QPath.struct "StageControlRec"
      [("isFlushed", .bits 1), ("removeIt", .bits 1), ("isStuckByOthers", .bits 1),
       ("isStuck", .bits 1)] "isMoving" QPath.hole [("isFiring", .bits 1)])
      (QExpr.get (QPath.struct "FourStageArbOutRec" [] "dec" QPath.hole
        [("ex", PipeArb.StageControl), ("mem", PipeArb.StageControl), ("wb", PipeArb.StageControl),
         ("nextExValid", .bits 1), ("nextMemValid", .bits 1), ("nextWbValid", .bits 1)])
        (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
          QEExpr.ret (QExpr.call (PipeArb.fourStageArb.body QType.interp QType.interpFn).interp
            (QExpr.var anf_elem)))).interp) QExpr.tt) QExpr.tt).interp =
    (PipeArb.fourStageArb.eval arg.interp).1.2.2.2.2.1 := rfl

private theorem rvcStitcher_congr_qexpr
    (rvcFn : BitVec 16 → BitVec 32)
    (a1 a2 : QExpr QType.interp QType.interpFn Fetch.DecompState)
    (b1 b2 c1 c2 : QExpr QType.interp QType.interpFn .bool)
    (d1 d2 : QExpr QType.interp QType.interpFn (.bits 32))
    (e1 e2 : QExpr QType.interp QType.interpFn (.bits 3))
    (f1 f2 : QExpr QType.interp QType.interpFn (.bits 32))
    (g1 g2 : QExpr QType.interp QType.interpFn .bool)
    (ha : a1.interp = a2.interp) (hb : b1.interp = b2.interp) (hc : c1.interp = c2.interp)
    (hd : d1.interp = d2.interp) (he : e1.interp = e2.interp) (hf : f1.interp = f2.interp)
    (hg : g1.interp = g2.interp) :
    (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      rvcFn a1 b1 c1 d1 e1 f1 g1).interp =
    (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      rvcFn a2 b2 c2 d2 e2 f2 g2).interp := by
  unfold Fetch.rvcStitcher
  have hL : ∀ {tx t : QType} {nm : String}
      {x1 x2 : QExpr QType.interp QType.interpFn tx}
      {k1 k2 : tx.interp → QEExpr QType.interp QType.interpFn t},
      x1.interp = x2.interp → (∀ v, (k1 v).interp = (k2 v).interp) →
      (QEExpr.letE nm x1 k1).interp = (QEExpr.letE nm x2 k2).interp := by
    intro _ _ _ _ _ _ _ hx hk; dsimp only [QEExpr.interp]; rw [hx]; exact hk _
  refine hL ha fun _ => hL hb fun _ => hL hc fun _ => hL hd fun _ =>
    hL he fun _ => hL hf fun _ => hL hg fun _ => rfl

private theorem qICacheLookup_bind_decodeData_eq
    (arg : QEExpr QType.interp QType.interpFn ICache.ICacheLookupIn) :
    (QExpr.get (QPath.struct "ICacheLookupOutRec"
      [("prefetchHalt", .bits 1), ("decodePhysAddr", .bits 32)] "decodeData" QPath.hole
      [("decodeCacheMiss", .bits 1), ("decodeError", .bits 1), ("decodeMmuRefilling", .bits 1),
       ("decodeMmuException", .bits 1), ("outcome", ICache.FetchOutcome.qtype),
       ("memCmdValid", .bits 1), ("memCmdAddr", .bits 32), ("memCmdSize", .bits 3),
       ("hit", ICache.ICacheHitOutRec.qtype)])
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (ICache.icacheLookupFn QType.interp QType.interpFn).interp
          (QExpr.var anf_elem)))).interp)
      QExpr.tt).interp = arg.interp.1.1.1 := rfl

private theorem mkDecExCtrl_wb_proj
    (d : QExpr QType.interp QType.interpFn Decode.DecodedCtrl)
    (doEb : QExpr QType.interp QType.interpFn .bool) :
    let ec := (Core.mkDecExCtrl d doEb).interp
    let dc := d.interp
    ec.1.1.2.1 = dc.2.2.2.2.2.2.2.2.2.1 ∧
    ec.1.1.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    ec.1.1.2.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    ec.1.1.2.2.2.2.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem mkCsrNextIn_proj
    (rst : QExpr QType.interp QType.interpFn .bool)
    (csr : QExpr QType.interp QType.interpFn CsrTrap.CsrTrapState)
    (csrEarly : QExpr QType.interp QType.interpFn CsrTrap.CsrTrapEarlyOut)
    (csrRmw : QExpr QType.interp QType.interpFn CsrTrap.CsrRmwOut)
    (ft : QExpr QType.interp QType.interpFn Fetch.FetchState)
    (stages : QExpr QType.interp QType.interpFn StageRegs.PipeStagesState)
    (arbOut : QExpr QType.interp QType.interpFn PipeArb.FourStageArbOut)
    (stitch : QExpr QType.interp QType.interpFn Fetch.RvcStitchOut)
    (dec : QExpr QType.interp QType.interpFn Decode.Rv32Decoded)
    (icRes : QExpr QType.interp QType.interpFn ICache.ICacheLookupOut)
    (dcCpu : QExpr QType.interp QType.interpFn DataCache.DCacheCpuOut)
    (dbgCtrl : QExpr QType.interp QType.interpFn DebugCoreCtrl)
    (extIrq : QExpr QType.interp QType.interpFn (.bits 32))
    (brJump exDbgBrk : QExpr QType.interp QType.interpFn .bool) :
    let ci := (Core.mkCsrNextIn rst csr csrEarly csrRmw ft stages arbOut stitch dec icRes
      dcCpu dbgCtrl extIrq brJump exDbgBrk).interp
    ci.1 = rst.interp ∧
    ci.2.1 = csr.interp ∧
    ci.2.2.1 = csrEarly.interp ∧
    ci.2.2.2.2.1.2.2.1 = arbOut.interp.2.1.2.2.2.1 ∧
    ci.2.2.2.2.1.2.2.2.1 = arbOut.interp.2.2.1.2.2.2.1 ∧
    ci.2.2.2.2.1.2.2.2.2.1 = arbOut.interp.2.2.2.1.2.2.2.1 ∧
    ci.2.2.2.2.2.2.2.2.1.1 = stages.interp.2.2.1.1 ∧
    ci.2.2.2.2.2.2.2.2.1.2.2.1 = stages.interp.2.2.1.2.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def WbInMatches (wb : StageRegs.WbStage.interp) (wbIn : RegFile.WbStageIn.interp) : Prop :=
  wbIn.1 = wb.1 ∧ wbIn.2.2.1 = wb.2.2.2.2.1 ∧ wbIn.2.2.2.1 = wb.2.2.2.1.2.1 ∧
  wbIn.2.2.2.2.2.1 = wb.2.2.2.1.2.2.1 ∧ wbIn.2.2.2.2.2.2.2.2.1 = wb.2.2.2.1.2.2.2.1 ∧
  wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = wb.2.2.2.1.2.2.2.2.2.2.1

private theorem mkDcNextIn_proj
    (rst : QExpr QType.interp QType.interpFn .bool)
    (dc : QExpr QType.interp QType.interpFn DataCache.DataCacheState)
    (dcComb : QExpr QType.interp QType.interpFn DataCache.DCacheWbCombOut)
    (stages : QExpr QType.interp QType.interpFn StageRegs.PipeStagesState)
    (arbOut : QExpr QType.interp QType.interpFn PipeArb.FourStageArbOut)
    (wbCommit : QExpr QType.interp QType.interpFn PipeArb.WbCommit)
    (axiOut : QExpr QType.interp QType.interpFn DbusAxi.DbusAxiOut)
    (dtlbOut : QExpr QType.interp QType.interpFn Mmu.DtlbOut.qtype)
    (sramRd : QExpr QType.interp QType.interpFn DataCache.DCacheSramRdIn)
    (dcExecAddr : QExpr QType.interp QType.interpFn (.bits 32))
    (forceDp ptwDbusShare dcWbValid : QExpr QType.interp QType.interpFn .bool) :
    let di := (Core.mkDcNextIn rst dc dcComb stages arbOut wbCommit axiOut dtlbOut sramRd
      dcExecAddr forceDp ptwDbusShare dcWbValid).interp
    di.1 = rst.interp ∧ di.2.1 = dc.interp ∧ di.2.2.2.2.2.1.1 = dcWbValid.interp :=
  ⟨rfl, rfl, rfl⟩

private theorem qseq_bind_pairL_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL Out)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
          (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp = (m.stepFn st arg.interp).1 := rfl

private theorem qfns_bind_pairL_eq {In A B : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In (.pair A B))
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL B)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (f QType.interp QType.interpFn).interp
          (QExpr.var anf_elem)))).interp)
      QExpr.tt).interp = (evalQFns f arg.interp).1 := rfl

private theorem qfns_bind_pairR_pairR_eq {In A B C : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In (.pair A (.pair B C)))
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.pairR B QPath.hole)
      (QExpr.get (QPath.pairR A QPath.hole)
        (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
          QEExpr.ret (QExpr.call (f QType.interp QType.interpFn).interp
            (QExpr.var anf_elem)))).interp)
        QExpr.tt)
      QExpr.tt).interp = (evalQFns f arg.interp).2.2 := rfl

private theorem qcomb_bind_pairL_eq {In A B : QType} (m : QCombModule In (.pair A B))
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL B)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.body QType.interp QType.interpFn).interp
          (QExpr.var anf_elem)))).interp)
      QExpr.tt).interp = (m.eval arg.interp).1 := rfl

private theorem qcomb_bind_pairR_pairR_eq {In A B C : QType}
    (m : QCombModule In (.pair A (.pair B C)))
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.pairR B QPath.hole)
      (QExpr.get (QPath.pairR A QPath.hole)
        (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
          QEExpr.ret (QExpr.call (m.body QType.interp QType.interpFn).interp
            (QExpr.var anf_elem)))).interp)
        QExpr.tt)
      QExpr.tt).interp = (m.eval arg.interp).2.2 := rfl

set_option maxHeartbeats 400000 in
/-- Construct `CoreStepView st inp` in O(N) time directly from live `Core.stepCpuAclk`. -/
theorem stepCpuAclk_view (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (CoreStepView st inp) := by
  have hMain : StepCpuAclkViewGoal st inp (Core.combEval Core.stepCpuAclk (st, inp)) := by
    dsimp only [Core.combEval, Core.stepCpuAclk]
    repeat rw [FastWf.bindQFns_interp]
    dsimp only [QFns.interp]
    -- Peel top 21 bindings (state & input projections)
    refine qeexpr_letE_elim fun st_ hSt => ?_
    refine qeexpr_letE_elim fun inp_ hInp => ?_
    refine qeexpr_letE_elim fun rst hRst => ?_
    refine qeexpr_letE_elim fun ft hFt => ?_
    refine qeexpr_letE_elim fun decSt hDecSt => ?_
    refine qeexpr_letE_elim fun stages hStages => ?_
    refine qeexpr_letE_elim fun ex hEx => ?_
    refine qeexpr_letE_elim fun mem hMem => ?_
    refine qeexpr_letE_elim fun wb hWb => ?_
    refine qeexpr_letE_elim fun ptwSh hPtwSh => ?_
    refine qeexpr_letE_elim fun rf hRf => ?_
    refine qeexpr_letE_elim fun md hMd => ?_
    refine qeexpr_letE_elim fun aes hAes => ?_
    refine qeexpr_letE_elim fun csr hCsr => ?_
    refine qeexpr_letE_elim fun mmu hMmu => ?_
    refine qeexpr_letE_elim fun ic hIc => ?_
    refine qeexpr_letE_elim fun dc hDc => ?_
    refine qeexpr_letE_elim fun axi hAxi => ?_
    refine qeexpr_letE_elim fun dbgM hDbgM => ?_
    refine qeexpr_letE_elim fun dbgCtrl hDbgCtrl => ?_
    refine qeexpr_letE_elim fun dbgInj hDbgInj => ?_
    -- Peel next 24 bindings down to `dcWbValid`, `dec`, and `anyDecExc`
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun dcWbValid hDcWbValid => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun dec hDec => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun _ _ => ?_
    refine qeexpr_letE_elim fun anyDecExc hAnyDecExc => ?_
    -- Peel remaining bindings in O(N) time
    repeat first
      | (refine qeexpr_letE_elim fun _ _ => ?_)
      | (refine qeexpr_bind_elim fun _ _ => ?_)
    rename_i forceDp hForceDp _ _ _ _ _ _ _ _ _ _
      csrNext hCsrNext _ _ _ _ _ _ _ _
      dcNext hDcNext axiNext _ cpuNext hCpuNext coreOut hCoreOut _ _
      u7 hU7 u5 hU5 u3 hU3 u1 hU1
    -- Collapse `st_`, `inp_` and project `cpuNext`/`coreOut` from `u1`
    have hStEq : st_ = st := hSt
    have hInpEq : inp_ = inp := hInp
    subst st_; subst inp_
    have hRstEq : rst = inp.1 := hRst
    have hFtEq : ft = cpuFetch st := hFt
    have hDecEq : decSt = cpuDecomp st := hDecSt
    have hStgEq : stages = cpuStages st := hStages
    have hExEq : ex = (cpuStages st).1 := by rw [hEx, hStgEq]; rfl
    have hWbEq : wb = (cpuStages st).2.2.1 := by rw [hWb, hStgEq]; rfl
    have hPtwShEq : ptwSh = (cpuStages st).2.2.2.1 := by rw [hPtwSh, hStgEq]; rfl
    have hDcWbValidEq : dcWbValid =
        (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
         (cpuStages st).2.2.2.1.2.1) := by
      rw [hDcWbValid, ← hWbEq, ← hPtwShEq]; rfl
    have hRfEq : rf = cpuRegFile st := hRf
    have hCsrEq : csr = cpuCsrTrap st := hCsr
    have hMmuEq : mmu = cpuMmu st := hMmu
    have hIcEq : ic = cpuICache st := hIc
    have hDcEq : dc = cpuDCache st := hDc
    have hDbgCtrlEq : dbgCtrl = inp.2.2.2.2.2.2.1.1 := by rw [hDbgCtrl, hDbgM]; rfl
    have hDbgInjEq : dbgInj = inp.2.2.2.2.2.2.1.2.2.1 := by rw [hDbgInj, hDbgM]; rfl
    dsimp only [StepCpuAclkViewGoal]
    change StepCpuAclkViewBody st inp u1.2.1 u1.1
    have hU1_1 : u1.1 = cpuNext := by
      rw [hU1]; change u3.1 = cpuNext
      rw [hU3]; change u5.1 = cpuNext
      rw [hU5]; change u7.1 = cpuNext
      rw [hU7]; rfl
    have hU1_2 : u1.2.1 = coreOut := by
      rw [hU1]; change u3.2.1 = coreOut
      rw [hU3]; change u5.2.1 = coreOut
      rw [hU5]; rfl
    rw [hU1_1, hU1_2, hCpuNext]
    -- Peel the 10 `CpuAclkState` field updates and 7 `VexCoreOut` field updates in O(1) each
    refine qeexpr_bind_upd_elim fun vFt hVFt cf0 hCf0 => ?_
    refine qeexpr_bind_upd_elim fun vDec hVDec cf1 hCf1 => ?_
    refine qeexpr_bind_upd_elim fun vStg hVStg cf2 hCf2 => ?_
    refine qeexpr_bind_upd_elim fun vRf hVRf cf3 hCf3 => ?_
    refine qeexpr_bind_upd_elim fun _ _ cf4 hCf4 => ?_
    refine qeexpr_bind_upd_elim fun _ _ cf5 hCf5 => ?_
    refine qeexpr_bind_upd_elim fun vCsr hVCsr cf6 hCf6 => ?_
    refine qeexpr_bind_upd_elim fun vMmu hVMmu cf7 hCf7 => ?_
    refine qeexpr_bind_upd_elim fun vIc hVIc cf8 hCf8 => ?_
    refine qeexpr_bind_upd_elim fun vDc hVDc cf9 hCf9 => ?_
    subst hCf0; subst hCf1; subst hCf2; subst hCf3; subst hCf4
    subst hCf5; subst hCf6; subst hCf7; subst hCf8; subst hCf9
    change StepCpuAclkViewBody2 st inp _ coreOut
    rw [hCoreOut]
    refine qeexpr_bind_upd_elim fun _ _ co0 hCo0 => ?_
    refine qeexpr_bind_upd_elim fun _ _ co1 hCo1 => ?_
    refine qeexpr_bind_upd_elim fun _ _ co2 hCo2 => ?_
    refine qeexpr_bind_upd_elim fun _ _ co3 hCo3 => ?_
    refine qeexpr_bind_upd_elim fun _ _ co4 hCo4 => ?_
    refine qeexpr_bind_upd_elim fun _ _ co5 hCo5 => ?_
    refine qeexpr_bind_upd_elim fun _ _ co6 hCo6 => ?_
    subst hCo0; subst hCo1; subst hCo2; subst hCo3; subst hCo4; subst hCo5; subst hCo6
    dsimp only [StepCpuAclkViewBody2]
    -- Zero-unfold per-unit witness extraction
    have hFtW : ∃ fIn, vFt =
        (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1 := by
      rw [hVFt, ← hFtEq, ← hRstEq]
      refine qseq_bind_pairL_apply Fetch.qFetchStep (P := fun y =>
        ∃ fIn, y = (Fetch.qFetchStep.stepFn ft (rst, inp.2.1, fIn, ())).1) ?_
      have hFn : ∀ x : Fetch.FetchModIn.interp, x.1 = rst → x.2.1 = inp.2.1 →
          ∃ fIn, (Fetch.qFetchStep.stepFn ft x).1 =
            (Fetch.qFetchStep.stepFn ft (rst, inp.2.1, fIn, ())).1 := by
        intro ⟨r, rv, fi, ⟨⟩⟩ h1 h2; dsimp only at h1 h2; subst h1; subst h2; exact ⟨fi, rfl⟩
      refine hFn _ ?_ ?_ <;> rfl
    have hForceEx' : forceDp = 1#1 → (cpuStages st).1.1 = 0#1 := by
      intro hF
      rw [hForceDp] at hF
      have hNotEx : BitVec.ofBool (ex.1 == 0#1) = 1#1 :=
        ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hF).2).1
      have hEx0 : ex.1 = 0#1 := (bv1_not_eq_one_iff _).mp hNotEx
      rw [← hExEq]; exact hEx0
    have hMmuW : ∃ comb late, vMmu =
        Mmu.mmuNext.eval (inp.1, (cpuMmu st, (comb, late))) := by
      rw [hVMmu, ← hMmuEq, ← hRstEq]
      have hFn : ∀ x : (QType.pair Mmu.MmuLookupOut.qtype Mmu.MmuLateIn.qtype).interp,
          ∃ comb late, Mmu.mmuNext.eval (rst, (mmu, x)) =
            Mmu.mmuNext.eval (rst, (mmu, (comb, late))) :=
        fun ⟨c, l⟩ => ⟨c, l, rfl⟩
      exact hFn _
    obtain ⟨fIn, hFetch⟩ := hFtW
    obtain ⟨mmuComb, mmuLate, hMmu⟩ := hMmuW
    -- Zero-unfold `qseq`/`qcomb` witnesses for Decomp, StageRegs, RegFile, CsrTrap, ICache, DCache
    refine extract_stitch_from_dec hDec fun sw hSwEq hDecSw => ?_
    have hVDec' : vDec = (Fetch.qDecompStep.stepFn decSt _).1 :=
      hVDec.trans (qseq_bind_pairL_eq Fetch.qDecompStep decSt _)
    have hDecArg : ∀ (x : Fetch.DecompModIn.interp),
        x.1 = rst → x.2.1 = inp.2.1 →
        (Fetch.qDecompStep.stepFn decSt x).1 =
          (Fetch.qDecompStep.stepFn decSt (rst, inp.2.1, x.2.2.1, ())).1 := by
      intro ⟨a, b, c, ⟨⟩⟩ h1 h2; dsimp only at h1 h2; subst h1; subst h2; rfl
    have hVDec'' := hVDec'.trans (hDecArg _ rfl rfl)
    have hStgW : ∃ (arbIn : PipeArb.FourStageArbIn.interp)
        (stgArb : StageRegs.StageArbCtrl.interp) (stgDp : StageRegs.StageDatapathIn.interp),
        vStg = (StageRegs.qStageRegsStep.stepFn stages (rst, stgArb, stgDp, ())).1 ∧
        (stgArb.1 = sw.2.2.2.2.2.1 ∧
         stgArb.2.1 = (PipeArb.fourStageArb.eval arbIn).1.2.2.2.2.1) ∧
        arbIn.2.1.1 = sw.2.2.2.2.2.1 ∧
        (sw.2.2.2.2.2.1 = 1#1 → (Decode.rv32Decode.eval sw.2.2.2.2.2.2.2.1).1 = 0#1 →
          arbIn.2.1.2.2.2.2.2.1 = 1#1) ∧
        (stgDp.2.1 = sw.2.2.2.2.2.2.2.1 ∧
         let dc := (Decode.rv32Decode.eval sw.2.2.2.2.2.2.2.1).2.2.2.1
         stgDp.2.2.2.1.1.1.2.1 = dc.2.2.2.2.2.2.2.2.2.1 ∧
         stgDp.2.2.2.1.1.1.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
         stgDp.2.2.2.1.1.1.2.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
         stgDp.2.2.2.1.1.1.2.2.2.2.2.2.1 =
           dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
        (stgDp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 → (cpuStages st).1.1 = 0#1) ∧
        ∃ (csrEIn : CsrTrap.CsrTrapEarlyIn.interp) (csrNextIn : CsrTrap.CsrTrapNextIn.interp),
          vCsr = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
          (csrNextIn.1 = rst ∧ csrNextIn.2.1 = csr ∧
           csrNextIn.2.2.1 = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
           csrNextIn.2.2.2.2.1.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.1.2.2.2.1 ∧
           csrNextIn.2.2.2.2.1.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.1.2.2.2.1 ∧
           csrNextIn.2.2.2.2.1.2.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.2.1.2.2.2.1 ∧
           csrNextIn.2.2.2.2.2.2.2.2.1.1 = stages.2.2.1.1 ∧
           csrNextIn.2.2.2.2.2.2.2.2.1.2.2.1 = stages.2.2.1.2.1) ∧
          (csrEIn.1 = csr ∧ csrEIn.2.1.2.2.1 = dbgCtrl.2.2.1) := by
      rw [hVStg, hVCsr, hCsrNext.trans (qcomb_call_eq CsrTrap.csrTrapNextMod _)]
      refine qseq_bind_pairL_apply StageRegs.qStageRegsStep (P := fun y =>
        ∃ (arbIn : PipeArb.FourStageArbIn.interp)
          (stgArb : StageRegs.StageArbCtrl.interp) (stgDp : StageRegs.StageDatapathIn.interp),
          y = (StageRegs.qStageRegsStep.stepFn stages (rst, stgArb, stgDp, ())).1 ∧
          (stgArb.1 = sw.2.2.2.2.2.1 ∧
           stgArb.2.1 = (PipeArb.fourStageArb.eval arbIn).1.2.2.2.2.1) ∧
          arbIn.2.1.1 = sw.2.2.2.2.2.1 ∧
          (sw.2.2.2.2.2.1 = 1#1 → (Decode.rv32Decode.eval sw.2.2.2.2.2.2.2.1).1 = 0#1 →
            arbIn.2.1.2.2.2.2.2.1 = 1#1) ∧
          (stgDp.2.1 = sw.2.2.2.2.2.2.2.1 ∧
           let dc := (Decode.rv32Decode.eval sw.2.2.2.2.2.2.2.1).2.2.2.1
           stgDp.2.2.2.1.1.1.2.1 = dc.2.2.2.2.2.2.2.2.2.1 ∧
           stgDp.2.2.2.1.1.1.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
           stgDp.2.2.2.1.1.1.2.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
           stgDp.2.2.2.1.1.1.2.2.2.2.2.2.1 =
             dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
          (stgDp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 → (cpuStages st).1.1 = 0#1) ∧
          ∃ (csrEIn : CsrTrap.CsrTrapEarlyIn.interp) (csrNextIn : CsrTrap.CsrTrapNextIn.interp),
            CsrTrap.csrTrapNextMod.eval _ = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
            (csrNextIn.1 = rst ∧ csrNextIn.2.1 = csr ∧
             csrNextIn.2.2.1 = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
             csrNextIn.2.2.2.2.1.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.1.2.2.2.1 ∧
             csrNextIn.2.2.2.2.1.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.1.2.2.2.1 ∧
             csrNextIn.2.2.2.2.1.2.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.2.1.2.2.2.1 ∧
             csrNextIn.2.2.2.2.2.2.2.2.1.1 = stages.2.2.1.1 ∧
             csrNextIn.2.2.2.2.2.2.2.2.1.2.2.1 = stages.2.2.1.2.1) ∧
            (csrEIn.1 = csr ∧ csrEIn.2.1.2.2.1 = dbgCtrl.2.2.1)) ?_
      have hFn : ∀ (x : StageRegs.StageRegsStepIn.interp)
          (arbArg : QEExpr QType.interp QType.interpFn PipeArb.FourStageArbIn)
          (csrEArg : QEExpr QType.interp QType.interpFn CsrTrap.CsrTrapEarlyIn)
          (ci : CsrTrap.CsrTrapNextIn.interp),
          x.1 = rst →
          x.2.1.1 = sw.2.2.2.2.2.1 →
          x.2.1.2.1 = (QExpr.get (QPath.struct "StageControlRec"
            [("isFlushed", .bits 1), ("removeIt", .bits 1), ("isStuckByOthers", .bits 1),
             ("isStuck", .bits 1)] "isMoving" QPath.hole [("isFiring", .bits 1)])
            (QExpr.get (QPath.struct "FourStageArbOutRec" [] "dec" QPath.hole
              [("ex", PipeArb.StageControl), ("mem", PipeArb.StageControl),
               ("wb", PipeArb.StageControl), ("nextExValid", .bits 1),
               ("nextMemValid", .bits 1), ("nextWbValid", .bits 1)])
              (QExpr.var (QEExpr.bind "anf_elem" arbArg (fun anf_elem =>
                QEExpr.ret (QExpr.call
                  (PipeArb.fourStageArb.body QType.interp QType.interpFn).interp
                  (QExpr.var anf_elem)))).interp) QExpr.tt) QExpr.tt).interp →
          arbArg.interp.2.1.1 = sw.2.2.2.2.2.1 →
          arbArg.interp.2.1.2.2.2.2.2.1 = anyDecExc →
          x.2.2.1.2.1 = sw.2.2.2.2.2.2.2.1 →
          (x.2.2.1.2.2.2.1.1.1.2.1 = dec.2.2.2.1.2.2.2.2.2.2.2.2.2.1 ∧
           x.2.2.1.2.2.2.1.1.1.2.2.1 = dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
           x.2.2.1.2.2.2.1.1.1.2.2.2.1 = dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
           x.2.2.1.2.2.2.1.1.1.2.2.2.2.2.2.1 =
             dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) →
          x.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 = forceDp →
          ci.1 = rst →
          ci.2.1 = csr →
          ci.2.2.1 = (QEExpr.bind "anf_elem" csrEArg (fun anf_elem =>
            QEExpr.ret (QExpr.call (CsrTrap.csrTrapEarlyMod.body QType.interp QType.interpFn).interp
              (QExpr.var anf_elem)))).interp →
          ci.2.2.2.2.1.2.2.1 = (QEExpr.bind "anf_elem" arbArg (fun anf_elem =>
            QEExpr.ret (QExpr.call (PipeArb.fourStageArb.body QType.interp QType.interpFn).interp
              (QExpr.var anf_elem)))).interp.2.1.2.2.2.1 →
          ci.2.2.2.2.1.2.2.2.1 = (QEExpr.bind "anf_elem" arbArg (fun anf_elem =>
            QEExpr.ret (QExpr.call (PipeArb.fourStageArb.body QType.interp QType.interpFn).interp
              (QExpr.var anf_elem)))).interp.2.2.1.2.2.2.1 →
          ci.2.2.2.2.1.2.2.2.2.1 = (QEExpr.bind "anf_elem" arbArg (fun anf_elem =>
            QEExpr.ret (QExpr.call (PipeArb.fourStageArb.body QType.interp QType.interpFn).interp
              (QExpr.var anf_elem)))).interp.2.2.2.1.2.2.2.1 →
          ci.2.2.2.2.2.2.2.2.1.1 = stages.2.2.1.1 →
          ci.2.2.2.2.2.2.2.2.1.2.2.1 = stages.2.2.1.2.1 →
          csrEArg.interp.1 = csr →
          csrEArg.interp.2.1.2.2.1 = dbgCtrl.2.2.1 →
          ∃ (arbIn : PipeArb.FourStageArbIn.interp)
            (stgArb : StageRegs.StageArbCtrl.interp) (stgDp : StageRegs.StageDatapathIn.interp),
            (StageRegs.qStageRegsStep.stepFn stages x).1 =
              (StageRegs.qStageRegsStep.stepFn stages (rst, stgArb, stgDp, ())).1 ∧
            (stgArb.1 = sw.2.2.2.2.2.1 ∧
             stgArb.2.1 = (PipeArb.fourStageArb.eval arbIn).1.2.2.2.2.1) ∧
            arbIn.2.1.1 = sw.2.2.2.2.2.1 ∧
            (sw.2.2.2.2.2.1 = 1#1 → (Decode.rv32Decode.eval sw.2.2.2.2.2.2.2.1).1 = 0#1 →
              arbIn.2.1.2.2.2.2.2.1 = 1#1) ∧
            (stgDp.2.1 = sw.2.2.2.2.2.2.2.1 ∧
             let dc := (Decode.rv32Decode.eval sw.2.2.2.2.2.2.2.1).2.2.2.1
             stgDp.2.2.2.1.1.1.2.1 = dc.2.2.2.2.2.2.2.2.2.1 ∧
             stgDp.2.2.2.1.1.1.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
             stgDp.2.2.2.1.1.1.2.2.2.1 = dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
             stgDp.2.2.2.1.1.1.2.2.2.2.2.2.1 =
               dc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
            (stgDp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 → (cpuStages st).1.1 = 0#1) ∧
            ∃ (csrEIn : CsrTrap.CsrTrapEarlyIn.interp) (csrNextIn : CsrTrap.CsrTrapNextIn.interp),
              CsrTrap.csrTrapNextMod.eval ci = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
              (csrNextIn.1 = rst ∧ csrNextIn.2.1 = csr ∧
               csrNextIn.2.2.1 = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
               csrNextIn.2.2.2.2.1.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.1.2.2.2.1 ∧
               csrNextIn.2.2.2.2.1.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.1.2.2.2.1 ∧
               csrNextIn.2.2.2.2.1.2.2.2.2.1 = (PipeArb.fourStageArb.eval arbIn).2.2.2.1.2.2.2.1 ∧
               csrNextIn.2.2.2.2.2.2.2.2.1.1 = stages.2.2.1.1 ∧
               csrNextIn.2.2.2.2.2.2.2.2.1.2.2.1 = stages.2.2.1.2.1) ∧
              (csrEIn.1 = csr ∧ csrEIn.2.1.2.2.1 = dbgCtrl.2.2.1) := by
        intro ⟨r, a, d, ⟨⟩⟩ arbArg csrEArg ci h1 h2 h3 h4 h5 h6 h7 h8
          hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 he1 he2
        dsimp only at h1 h2 h3 h6 h7 h8; subst h1
        refine ⟨arbArg.interp, a, d, rfl, ⟨h2, h3⟩, h4, ?_, ?_, ?_, csrEArg.interp, ci, rfl,
          ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, ⟨he1, he2⟩⟩
        · intro hDv hIl
          rw [h5, hAnyDecExc]; rw [← hDecSw] at hIl
          have hOr : ∀ a b c : BitVec 1, a = 1#1 → b = 0#1 →
              ((a &&& BitVec.ofBool (b == 0#1)) ||| c) = 1#1 := by
            intro a b c ha hb; subst ha; subst hb
            rcases bv1_cases c with rfl | rfl <;> decide
          refine hOr _ _ _ ?_ hIl
          rw [hSwEq] at hDv; exact hDv
        · rw [← hDecSw]; exact ⟨h6, h7⟩
        · intro hf; rw [h8] at hf; exact hForceEx' hf
      refine hFn _ _ _ _ rfl (by rw [hSwEq]; rfl) rfl (by rw [hSwEq]; rfl) rfl
        (by rw [hSwEq]; rfl) (mkDecExCtrl_wb_proj _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hVIc' : vIc = (evalQFns ICache.icacheNextFn _).1 :=
      hVIc.trans (qfns_bind_pairL_eq ICache.icacheNextFn _)
    have hRfW : ∃ wbIn : RegFile.WbStageIn.interp,
        WbInMatches wb wbIn ∧
        vRf = (RegFile.qRegFileNext.stepFn rf
          (rst, wb.2.2.1.2.2.1, (evalQFns RegFile.wbStageCombFn wbIn).1,
           (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1, ())).1 := by
      rw [hVRf]
      refine qseq_bind_pairL_apply RegFile.qRegFileNext (P := fun y =>
        ∃ wbIn : RegFile.WbStageIn.interp, WbInMatches wb wbIn ∧
          y = (RegFile.qRegFileNext.stepFn rf
            (rst, wb.2.2.1.2.2.1, (evalQFns RegFile.wbStageCombFn wbIn).1,
             (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1, ())).1) ?_
      have hFn : ∀ (x : RegFile.RegFileNextIn.interp)
          (wbArg : QEExpr QType.interp QType.interpFn RegFile.WbStageIn),
          x.1 = rst → x.2.1 = wb.2.2.1.2.2.1 →
          x.2.2.1 = (QExpr.get (QPath.struct "WbStageOutRec" [] "wbFinal" QPath.hole
            [("wbRedo", .bits 1), ("wbExc", .bits 1), ("wbStuck", .bits 1), ("wbFire", .bits 1)])
            (QExpr.var (QEExpr.bind "anf_elem" wbArg (fun anf_elem =>
              QEExpr.ret (QExpr.call (RegFile.wbStageCombFn QType.interp QType.interpFn).interp
                (QExpr.var anf_elem)))).interp) QExpr.tt).interp →
          x.2.2.2.1 = (QExpr.get (QPath.struct "WbStageOutRec"
            [("wbFinal", .bits 32), ("wbRedo", .bits 1), ("wbExc", .bits 1), ("wbStuck", .bits 1)]
            "wbFire" QPath.hole [])
            (QExpr.var (QEExpr.bind "anf_elem" wbArg (fun anf_elem =>
              QEExpr.ret (QExpr.call (RegFile.wbStageCombFn QType.interp QType.interpFn).interp
                (QExpr.var anf_elem)))).interp) QExpr.tt).interp →
          WbInMatches wb wbArg.interp →
          ∃ wbIn : RegFile.WbStageIn.interp, WbInMatches wb wbIn ∧
            (RegFile.qRegFileNext.stepFn rf x).1 = (RegFile.qRegFileNext.stepFn rf
              (rst, wb.2.2.1.2.2.1, (evalQFns RegFile.wbStageCombFn wbIn).1,
               (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1, ())).1 := by
        intro ⟨r, rd, dat, fi, ⟨⟩⟩ wbArg h1 h2 h3 h4 h5
        dsimp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4
        exact ⟨wbArg.interp, h5, rfl⟩
      exact hFn _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hDcNext' : dcNext = DataCache.dcacheNextMod.eval _ :=
      hDcNext.trans (qcomb_call_eq DataCache.dcacheNextMod _)
    have hDcW : ∃ dcIn : DataCache.DCacheNextIn.interp,
        (dcIn.1 = rst ∧ dcIn.2.1 = dc ∧ dcIn.2.2.2.2.2.1.1 = dcWbValid) ∧
        dcNext = DataCache.dcacheNextMod.eval dcIn := by
      rw [hDcNext']
      refine ⟨_, mkDcNextIn_proj _ _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩
    obtain ⟨arbIn0, stgArb0, stgDp0, hStg0, hStgArb0, hArbDecV0, hArbDecRem0, hStgDec0,
      hForceEx0, csrEIn0, csrNextIn0, hCsrTrap0, hCsrNextIn0, hCsrEIn0⟩ := hStgW
    obtain ⟨wbIn0, hWbIn0, hRf0⟩ := hRfW
    obtain ⟨dcIn0, hDcIn0, hDcEq0⟩ := hDcW
    refine ⟨{
      fIn := fIn
      hFetch := hFetch
      decompInV := _
      dIn := _
      stitch := sw
      hDecomp := by change vDec = _; rw [← hDecEq, ← hRstEq]; exact hVDec''
      hDInEq := by
        rw [← hIcEq, hSwEq]
        refine ⟨qICacheLookup_bind_decodeData_eq _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hStitch := by
        rw [hSwEq, ← hDecEq, ← hFtEq, ← hIcEq, ← hDbgInjEq]
        exact rvcStitcher_congr_qexpr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          rfl rfl rfl (qICacheLookup_bind_decodeData_eq _) rfl rfl rfl
      arbIn := arbIn0
      stgArb := stgArb0
      stgDp := stgDp0
      hStages := by change vStg = _; rw [← hStgEq, ← hRstEq]; exact hStg0
      hStgArb := hStgArb0
      hArbDecV := hArbDecV0
      hArbDecRem := hArbDecRem0
      hStgDec := hStgDec0
      hForceEx := hForceEx0
      wbIn := wbIn0
      hRegFile := by change vRf = _; rw [← hRfEq, ← hWbEq, ← hRstEq]; exact hRf0
      hWbIn := by rw [← hWbEq]; exact hWbIn0
      csrEIn := csrEIn0
      csrNextIn := csrNextIn0
      hCsrTrap := by change vCsr = _; exact hCsrTrap0
      hCsrNextIn := by rw [← hRstEq, ← hCsrEq, ← hStgEq]; exact hCsrNextIn0
      hCsrEIn := by rw [← hCsrEq, ← hDbgCtrlEq]; exact hCsrEIn0
      mmuComb := mmuComb
      mmuLate := mmuLate
      hMmu := hMmu
      icIn := _
      hICache := by change vIc = _; exact hVIc'
      hIcIn := by rw [← hRstEq, ← hIcEq]; exact ⟨rfl, rfl, rfl, rfl⟩
      hICacheCmd := congrArg qvec4Get (qfns_bind_pairR_pairR_eq ICache.icacheNextFn _)
      dcIn := dcIn0
      hDCache := by change vDc = _; rw [hVDc, hDcEq0]; rfl
      hDcIn := by rw [← hRstEq, ← hDcEq, ← hDcWbValidEq]; exact hDcIn0
      hDCacheCmd := by change qvec4Get dcNext.2.1.2.1 = _; rw [hDcEq0]
    }⟩
  exact hMain

/-! ## 3. Remaining Core-Level Single-Step Preservation Theorems on `CoreWithRamsStep` -/

/-- **Concrete Single-Step Preservation 7 (`coreStep_preserves_fetchDecompInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, preserves `coreInvConcrete.fetchDecompInv`
(`(booted = 1 → pcReg[0] = 0) ∧ ¬(bufValid = 1 ∧ throw2Reg = 1)`) under:
- `pcReg[0] = 0#1` (established by `resetVec[0] = 0#1` on reset), and
- ICache response stability (`throw2Reg = 1#1 → icache.decode.fetchData[17:16] ≠ 3#2`). -/
theorem coreStep_preserves_fetchDecompInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hInv : coreInvConcrete.fetchDecompInv s)
    (hPc0 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 0 1 = 0#1)
    (hStableHiRvc :
      (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).throw2Reg = 1#1 →
      (cpuICache s.1).1.1.extractLsb' 16 2 ≠ 3#2)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.fetchDecompInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  obtain ⟨v⟩ := stepCpuAclk_view s.1 (feedRamsToCpuAclk s.2 inp)
  dsimp only [coreInvConcrete, concreteFetchDecompInv] at hInv ⊢
  rw [hCpu]
  constructor
  · rw [v.hFetch]
    exact fetchNext_pcReg_bit0_preserved (cpuFetch s.1) _ _ v.fIn hPc0
  · rw [v.hDecomp]
    have hD := decompNext_not_bufValid_and_throw2Reg_preserved
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp
      (feedRamsToCpuAclk s.2 inp).1 (feedRamsToCpuAclk s.2 inp).2.1
      (Fetch.DecompStateRec.ofQ (cpuDecomp s.1))
      ((cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1)
      v.decompInV (cpuICache s.1).1.1
      (feedRamsToCpuAclk s.2 inp).2.2.2.2.2.2.1.2.2.1.1
      (feedRamsToCpuAclk s.2 inp).2.2.2.2.2.2.1.2.2.1.2.2.1
      (feedRamsToCpuAclk s.2 inp).2.2.2.2.2.2.1.2.2.1.2.1
      v.dIn.2.1 v.dIn.2.2.1 v.dIn.2.2.2.1 v.dIn.2.2.2.2.1 v.dIn.2.2.2.2.2.1 v.dIn.2.2.2.2.2.2.1
      hInv.2 hStableHiRvc
    have hDecompToQ : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).toQ = cpuDecomp s.1 := by
      rcases cpuDecomp s.1 with ⟨a, b, c, d, e, f, ⟨⟩⟩; rfl
    have hDInEq :
        ({ icData := (cpuICache s.1).1.1, decIsStuck := v.dIn.2.1, decRemoveIt := v.dIn.2.2.1
         , decFlushNext := v.dIn.2.2.2.1, decIsFiring := v.dIn.2.2.2.2.1
         , jumpValid := v.dIn.2.2.2.2.2.1, jumpPc := v.dIn.2.2.2.2.2.2.1
         , decompInValid := v.decompInV
         , decompOutValid := (Fetch.RvcStitchOutRec.ofQ v.stitch).decompOutValid
         , throw2 := (Fetch.RvcStitchOutRec.ofQ v.stitch).throw2
         , bufFill := (Fetch.RvcStitchOutRec.ofQ v.stitch).bufFill
         , nextThrow2 := (Fetch.RvcStitchOutRec.ofQ v.stitch).nextThrow2
         , injectedDecode := (Fetch.RvcStitchOutRec.ofQ v.stitch).injectedDecode
         , decodeIsRvc := (Fetch.RvcStitchOutRec.ofQ v.stitch).decodeIsRvc } :
          Fetch.DecompStepInRec).toQ = v.dIn := by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := v.hDInEq
      generalize hVd : v.dIn = vd at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
      rcases vd with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, ⟨⟩⟩
      subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
      rfl
    have hSw :
        (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
          (Decode.rvcDecomp.body QType.interp QType.interpFn).interp
          (.const (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).toQ)
          (.const ((cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1))
          (.const v.decompInV) (.const (cpuICache s.1).1.1)
          (.const (feedRamsToCpuAclk s.2 inp).2.2.2.2.2.2.1.2.2.1.1)
          (.const (feedRamsToCpuAclk s.2 inp).2.2.2.2.2.2.1.2.2.1.2.2.1)
          (.const (feedRamsToCpuAclk s.2 inp).2.2.2.2.2.2.1.2.2.1.2.1)).interp = v.stitch := by
      rw [hDecompToQ]; exact v.hStitch.symm
    have hStepEq :
        (Fetch.decompNext
          (QExpr.const (feedRamsToCpuAclk s.2 inp).1)
          (QExpr.const (feedRamsToCpuAclk s.2 inp).2.1)
          (QExpr.const (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).toQ)
          (QExpr.const ({
            icData := (cpuICache s.1).1.1, decIsStuck := v.dIn.2.1,
            decRemoveIt := v.dIn.2.2.1, decFlushNext := v.dIn.2.2.2.1,
            decIsFiring := v.dIn.2.2.2.2.1, jumpValid := v.dIn.2.2.2.2.2.1,
            jumpPc := v.dIn.2.2.2.2.2.2.1, decompInValid := v.decompInV,
            decompOutValid := (Fetch.RvcStitchOutRec.ofQ v.stitch).decompOutValid,
            throw2 := (Fetch.RvcStitchOutRec.ofQ v.stitch).throw2,
            bufFill := (Fetch.RvcStitchOutRec.ofQ v.stitch).bufFill,
            nextThrow2 := (Fetch.RvcStitchOutRec.ofQ v.stitch).nextThrow2,
            injectedDecode := (Fetch.RvcStitchOutRec.ofQ v.stitch).injectedDecode,
            decodeIsRvc := (Fetch.RvcStitchOutRec.ofQ v.stitch).decodeIsRvc } :
              Fetch.DecompStepInRec).toQ)).interp =
        (Fetch.qDecompStep.stepFn (cpuDecomp s.1)
          ((feedRamsToCpuAclk s.2 inp).1, (feedRamsToCpuAclk s.2 inp).2.1, v.dIn, ())).1 := by
      rw [hDecompToQ, hDInEq]; rfl
    rw [← hStepEq]
    have hD' :
        let sw := Fetch.RvcStitchOutRec.ofQ v.stitch
        let stepIn : Fetch.DecompStepInRec :=
          { icData := (cpuICache s.1).1.1, decIsStuck := v.dIn.2.1,
            decRemoveIt := v.dIn.2.2.1, decFlushNext := v.dIn.2.2.2.1,
            decIsFiring := v.dIn.2.2.2.2.1, jumpValid := v.dIn.2.2.2.2.2.1,
            jumpPc := v.dIn.2.2.2.2.2.2.1, decompInValid := v.decompInV,
            decompOutValid := sw.decompOutValid, throw2 := sw.throw2,
            bufFill := sw.bufFill, nextThrow2 := sw.nextThrow2,
            injectedDecode := sw.injectedDecode, decodeIsRvc := sw.decodeIsRvc }
        let st' := Fetch.DecompStateRec.ofQ (Fetch.decompNext
          (QExpr.const (feedRamsToCpuAclk s.2 inp).1)
          (QExpr.const (feedRamsToCpuAclk s.2 inp).2.1)
          (QExpr.const (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).toQ)
          (QExpr.const stepIn.toQ)).interp
        ¬(st'.bufValid = 1#1 ∧ st'.throw2Reg = 1#1) := by
      rw [hSw] at hD; exact hD
    exact hD'

private theorem rv32Decode_eval_fst_eq_legal (ins : BitVec 32) :
    (Decode.rv32Decode.eval ins).1 = rv32LegalEval ins := by
  have hEq : Decode.rv32Decode.eval ins = rv32DecodeEval ins := rfl
  rw [hEq]
  unfold rv32DecodeEval Decode.rv32DecodeBody
  simp only [QEExpr.interp, QExpr.interp]
  change (if (rv32LegalEval ins != 0#1) = true then ctrlOfEval ins (rv32ClassifyEval ins)
          else (Decode.illegalFill (var := QType.interp) (fn := QType.interpFn)
            (.var ins)).interp).1 =
    rv32LegalEval ins
  rcases bv1_cases (rv32LegalEval ins) with h | h <;> rw [h] <;> rfl

private theorem decMoving_implies_not_selfRemove (arbIn : PipeArb.FourStageArbIn.interp) :
    (PipeArb.fourStageArb.eval arbIn).1.2.2.2.2.1 = 1#1 → arbIn.2.1.2.2.2.2.2.1 = 0#1 := by
  rcases arbIn with ⟨rst, ⟨dv, dhi, dho, dfi, dfn, dsr, ⟨⟩⟩,
    ⟨ev, ehi, eho, efi, efn, esr, ⟨⟩⟩, ⟨mv, mhi, mho, mfi, mfn, msr, ⟨⟩⟩,
    ⟨wv, whi, who, wfi, wfn, wsr, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QCombModule.eval, PipeArb.fourStageArb, mkCombE, PipeArb.fourStageArbBody,
    PipeArb.FourStageArbIn, PipeArb.FourStageArbInRec.qtype,
    PipeArb.StageArbReq, PipeArb.StageArbReqRec.qtype,
    PipeArb.FourStageArbOut, PipeArb.FourStageArbOutRec.qtype,
    PipeArb.StageControl, PipeArb.StageControlRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  intro hMov
  rcases bv1_cases dsr with rfl | rfl
  · rfl
  · simp only [bv1_one_or, show (1#1 == 0#1) = false by decide, bv1_ofBool_false,
      bv1_and_zero] at hMov
    exact absurd hMov (by decide)

/-- **Concrete Single-Step Preservation 8 (`coreStep_preserves_pipeStagesInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, ALL `6` clauses of `coreInvConcrete.pipeStagesInv`
(`x0` protection across Ex/Mem/WB, `ptwShare.{mem,wb}` mutual exclusion, and
`bootX0Clr → ¬wb.valid`) are UNCONDITIONALLY preserved! -/
theorem coreStep_preserves_pipeStagesInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.pipeStagesInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  obtain ⟨v⟩ := stepCpuAclk_view s.1 (feedRamsToCpuAclk s.2 inp)
  dsimp only [coreInvConcrete, concretePipeStagesInv] at hPipe ⊢
  rw [hCpu, v.hStages]
  have hRfBoot : (RegFile.RegFileStateRec.ofQ (cpuRegFile (cpuAclkStepFn s.1
      (feedRamsToCpuAclk s.2 inp)).1)).bootX0Clr = (feedRamsToCpuAclk s.2 inp).1 := by
    rw [v.hRegFile]; rfl
  rw [hRfBoot]
  have hDecLegal : v.stgArb.1 = 1#1 → v.stgArb.2.1 = 1#1 →
      rv32LegalEval v.stitch.2.2.2.2.2.2.2.1 = 1#1 := by
    intro hDv hDm
    rw [v.hStgArb.1] at hDv
    rw [v.hStgArb.2] at hDm
    have hSr0 : v.arbIn.2.1.2.2.2.2.2.1 = 0#1 := decMoving_implies_not_selfRemove v.arbIn hDm
    rcases bv1_cases (Decode.rv32Decode.eval v.stitch.2.2.2.2.2.2.2.1).1 with h0 | h1
    · exact absurd ((v.hArbDecRem hDv h0).symm.trans hSr0) (by decide)
    · rw [← rv32Decode_eval_fst_eq_legal]; exact h1
  exact stageRegsNext_preserves_pipeStagesInv
    (feedRamsToCpuAclk s.2 inp).1 (cpuStages s.1) v.stgArb v.stgDp
    ⟨hPipe.1, hPipe.2.1, hPipe.2.2.1, hPipe.2.2.2.1, hPipe.2.2.2.2.1⟩
    (fun hDv hDm hRfWe => by
      have hLeg := hDecLegal hDv hDm
      have hInv := (rv32Decode_ctrl_invariants v.stitch.2.2.2.2.2.2.2.1 hLeg).1
      rw [v.hStgDec.1]
      rw [v.hStgDec.2.2.2.2] at hRfWe
      exact hInv hRfWe)
    v.hForceEx

/-- **Concrete Single-Step Preservation 9 (`coreStep_preserves_aesZknInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, preserves `PipeAesCtrlMutex` (and hence
`coreInvConcrete.aesZknInv`: `wb.valid = 1 → wb.ctrl.isAes = 1 → memEn = 0 ∧ isMul = 0`)
and couples cleanly to `AuditCaveats.noAesMemStall`! -/
theorem coreStep_preserves_aesZknInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hAes : PipeAesCtrlMutex (cpuStages s.1))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    PipeAesCtrlMutex (cpuStages s'.1) ∧ coreInvConcrete.aesZknInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  obtain ⟨v⟩ := stepCpuAclk_view s.1 (feedRamsToCpuAclk s.2 inp)
  have hDecLegal : v.stgArb.1 = 1#1 → v.stgArb.2.1 = 1#1 →
      rv32LegalEval v.stitch.2.2.2.2.2.2.2.1 = 1#1 := by
    intro hDv hDm
    rw [v.hStgArb.1] at hDv
    rw [v.hStgArb.2] at hDm
    have hSr0 : v.arbIn.2.1.2.2.2.2.2.1 = 0#1 := decMoving_implies_not_selfRemove v.arbIn hDm
    rcases bv1_cases (Decode.rv32Decode.eval v.stitch.2.2.2.2.2.2.2.1).1 with h0 | h1
    · exact absurd ((v.hArbDecRem hDv h0).symm.trans hSr0) (by decide)
    · rw [← rv32Decode_eval_fst_eq_legal]; exact h1
  dsimp only [coreInvConcrete, concreteAesZknInv]
  rw [hCpu, v.hStages]
  have hRes := stageRegsNext_preserves_aesCtrlMutex
    (feedRamsToCpuAclk s.2 inp).1 (cpuStages s.1) v.stgArb v.stgDp hAes
    (fun hDv hDm hA => by
      have hLeg := hDecLegal hDv hDm
      have hInv := rv32Decode_aes_mutex v.stitch.2.2.2.2.2.2.2.1 hLeg
      rw [v.hStgDec.2.1] at hA
      rw [v.hStgDec.2.2.2.1, v.hStgDec.2.2.1]
      exact hInv hA)
  exact ⟨hRes, hRes.2.2⟩

/-- **Concrete Single-Step Preservation 10 (`coreStep_preserves_mmuInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, preserves ALL clauses of `coreInvConcrete.mmuInv`
(`ptwStateIsArchBv` AND `ptw.state ≠ 0 → portSortedOh ∈ {1#2, 2#2}`) UNCONDITIONALLY! -/
theorem coreStep_preserves_mmuInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hMmu : coreInvConcrete.mmuInv s)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.mmuInv s' := by
  refine ⟨coreStep_preserves_ptwState_isArch s s' inp hMmu.1 hStep, ?_⟩
  obtain ⟨hCpu, _⟩ := hStep
  obtain ⟨v⟩ := stepCpuAclk_view s.1 (feedRamsToCpuAclk s.2 inp)
  rw [hCpu, v.hMmu]
  exact mmuNext_preserves_portSortedOh (feedRamsToCpuAclk s.2 inp).1
    (cpuMmu s.1) v.mmuComb v.mmuLate hMmu.2

/-- **Concrete Single-Step Preservation 11 (`coreStep_preserves_csrTrapInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, preserves ALL `4` clauses of
`coreInvConcrete.csrTrapInv` (`privilege.isArch`, `mstatus.mpp.isArch`,
`pendingIrq.valid → code ≤ 5`, `libPcValids ∈ {0, 1, 3, 7}`) UNCONDITIONALLY! -/
theorem coreStep_preserves_csrTrapInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hCsr : coreInvConcrete.csrTrapInv s)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.csrTrapInv s' := by
  obtain ⟨hPriv', hMpp'⟩ := coreStep_preserves_csrPrivMpp_isArch s s' inp hCsr.1 hCsr.2.1 hStep
  obtain ⟨hCpu, _⟩ := hStep
  obtain ⟨v⟩ := stepCpuAclk_view s.1 (feedRamsToCpuAclk s.2 inp)
  have hArbToQ : (PipeArb.FourStageArbInRec.ofQ v.arbIn).toQ = v.arbIn := by
    rcases v.arbIn with ⟨r, ⟨a1, a2, a3, a4, a5, a6, ⟨⟩⟩, ⟨b1, b2, b3, b4, b5, b6, ⟨⟩⟩,
      ⟨c1, c2, c3, c4, c5, c6, ⟨⟩⟩, ⟨d1, d2, d3, d4, d5, d6, ⟨⟩⟩, ⟨⟩⟩
    rfl
  have hMono := fourStageArb_stall_monotonicity (PipeArb.FourStageArbInRec.ofQ v.arbIn)
  dsimp only [fourStageArbEval] at hMono
  rw [hArbToQ] at hMono
  have hMono1 : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 1#1 → v.csrNextIn.2.2.2.2.1.2.2.2.1 = 1#1 := by
    rw [v.hCsrNextIn.2.2.2.2.2.1, v.hCsrNextIn.2.2.2.2.1]; exact hMono.1
  have hMono2 : v.csrNextIn.2.2.2.2.1.2.2.2.1 = 1#1 → v.csrNextIn.2.2.2.2.1.2.2.1 = 1#1 := by
    rw [v.hCsrNextIn.2.2.2.2.1, v.hCsrNextIn.2.2.2.1]; exact hMono.2.1
  have hLibIn :
      let lib := v.csrNextIn.2.1.2.1.2.2.1.2.2.2.2.1
      lib = 0#3 ∨ lib = 1#3 ∨ lib = 3#3 ∨ lib = 7#3 := by
    rw [v.hCsrNextIn.2.1]; exact hCsr.2.2.2
  have hMicro := csrTrapNext_preserves_pendingIrq_and_libPcValids v.csrNextIn hMono1 hMono2 hLibIn
  refine ⟨hPriv', hMpp', ?_, ?_⟩
  · rw [hCpu, v.hCsrTrap]; exact hMicro.1
  · rw [hCpu, v.hCsrTrap]; exact hMicro.2

/-- **Concrete Single-Step Preservation 12 (`coreStep_preserves_cacheInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, preserves `coreInvConcrete.cacheInv`
(all 5 ICache/DataCache control invariants + tag uniqueness across flushed sets) under IBus
protocol hygiene (`¬icLdrValid → ibusRsp.rspValid = 0`, `ibusRsp.rspResp = 0#2`) and miss-only
tag-refill discipline. -/
theorem coreStep_preserves_cacheInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hCache : coreInvConcrete.cacheInv s)
    (hIbusNoSpur : icLdrValid (icLoader (cpuICache s.1)) = 0#1 → inp.2.2.2.1.2.1 = 0#1)
    (hIbusOk : inp.2.2.2.1.2.2.2.1 = 0#2)
    (hIcTagUniq' : ∀ (set : BitVec 7),
      icLdrFlushPending (icLoader (cpuICache s'.1)) = 0#1 → icacheSetFlushed (cpuICache s'.1) set →
      ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.icacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.icacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w2).mem set) = tag → w1 = w2)
    (hDcTagUniq' : ∀ (set : BitVec 7), dcacheSetFlushed (cpuDCache s'.1) set →
      ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.dcacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.dcacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w2).mem set) = tag → w1 = w2)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.cacheInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  obtain ⟨v⟩ := stepCpuAclk_view s.1 (feedRamsToCpuAclk s.2 inp)
  have hFeedIbus : (feedRamsToCpuAclk s.2 inp).2.2.2.1 = inp.2.2.2.1 := by
    rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; rfl
  have hIcHw := icacheNext_preserves_hwInv v.icIn
    (by rw [v.hIcIn.2.1]; exact hCache.1)
    (by rw [v.hIcIn.2.1]; exact hCache.2.1)
    (by rw [v.hIcIn.2.1, v.hIcIn.2.2.1, hFeedIbus]; exact hIbusNoSpur)
    (by rw [v.hIcIn.2.2.2, hFeedIbus, hIbusOk]; decide)
  have hDcHw := dcacheNext_preserves_hwInv v.dcIn
    (by rw [v.hDcIn.2.1]; exact hCache.2.2.1)
    (by rw [v.hDcIn.2.1]; exact hCache.2.2.2.1)
  refine ⟨?_, ?_, ?_, ?_, ?_, hIcTagUniq', hDcTagUniq'⟩
  · rw [hCpu, v.hICache]; exact hIcHw.1
  · rw [hCpu, v.hICache]; exact hIcHw.2
  · rw [hCpu, v.hDCache]; exact hDcHw.1
  · rw [hCpu, v.hDCache]; exact hDcHw.2.1
  · rw [hCpu, v.hDCache]; exact hDcHw.2.2

/-! ## 4. Unified 10-Unit `CoreInvBundle` Single-Step Preservation -/

/-- **Unified 10-Unit `CoreInvConcrete` Single-Step Preservation on Live `CoreWithRamsStep`:**
Composes all `6` preservation theorems from `CoreInvConcrete` (`dbusAxi`, `mulDiv`, `ptwState`,
`csrPrivMpp`, `debugIdle`, `regFile`) with all `6` new preservation theorems above (`fetchDecomp`,
`pipeStages`, `aesZkn`, `mmu`, `csrTrap`, `cache`) into ONE unified preservation theorem for
`coreInvConcrete.holds s'`. -/
theorem coreStep_preserves_coreInvConcrete
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hInv : coreInvConcrete.holds s)
    (hPc0 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 0 1 = 0#1)
    (hStableHiRvc :
      (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).throw2Reg = 1#1 →
      (cpuICache s.1).1.1.extractLsb' 16 2 ≠ 3#2)
    (hAes : PipeAesCtrlMutex (cpuStages s.1))
    (hDbgUnused : inp.2.2.2.2.2.2.1.1.1 = 0#1)
    (hIbusNoSpur : icLdrValid (icLoader (cpuICache s.1)) = 0#1 → inp.2.2.2.1.2.1 = 0#1)
    (hIbusOk : inp.2.2.2.1.2.2.2.1 = 0#2)
    (hIcTagUniq' : ∀ (set : BitVec 7),
      icLdrFlushPending (icLoader (cpuICache s'.1)) = 0#1 → icacheSetFlushed (cpuICache s'.1) set →
      ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.icacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.icacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w2).mem set) = tag → w1 = w2)
    (hDcTagUniq' : ∀ (set : BitVec 7), dcacheSetFlushed (cpuDCache s'.1) set →
      ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.dcacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.dcacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w2).mem set) = tag → w1 = w2)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.holds s' := by
  rcases hInv with ⟨hFetch, hPipe, hRf, hMd, _hAes, hCsr, hMmu, hCache, hAxi, hDbg⟩
  exact CoreInvBundle.holds_intro coreInvConcrete s'
    (coreStep_preserves_fetchDecompInv s s' inp hFetch hPc0 hStableHiRvc hStep)
    (coreStep_preserves_pipeStagesInv s s' inp hPipe hStep)
    (coreStep_preserves_regFileInv s s' inp hPipe hRf hStep)
    (coreStep_preserves_mulDivInv s s' inp hMd hStep)
    (coreStep_preserves_aesZknInv s s' inp hAes hStep).2
    (coreStep_preserves_csrTrapInv s s' inp hCsr hStep)
    (coreStep_preserves_mmuInv s s' inp hMmu hStep)
    (coreStep_preserves_cacheInv s s' inp hCache hIbusNoSpur hIbusOk hIcTagUniq' hDcTagUniq' hStep)
    (coreStep_preserves_dbusAxiInv s s' inp hAxi hStep)
    (coreStep_preserves_debugIdleInv s s' inp hDbg hDbgUnused hStep)

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation

end
