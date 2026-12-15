/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInvBase
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x Pipeline Hardware Invariant, Cache-Memory Coherence & Stage Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) live `coreWbCommit`, `PipeStepView`, shared `CoreBusStep`
helpers, preservation/commit/stutter theorems, and axiom hygiene checks.
Definitions and standalone live unit lemmas live in `PipeInvBase` and are re-exported here.
-/

set_option autoImplicit false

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

/-! ### 3B. Live `coreWbCommit`, `StageRegs` Helpers & O(N) `PipeStepView` -/

/-- Live WriteBack commit/fire Moore classifier on `Core.CpuAclkState.interp`. -/
@[expose] def coreWbCommit (st : Core.CpuAclkState.interp) : PipeArb.WbCommit.interp :=
  let _wb := qget(st.stages.wb); let ptwWb := qget(st.stages.ptwShare.wb)
  let _axiOut := DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)
  let dcWbValid := (qget(_wb.valid) &&& qget(_wb.ctrl.memEn)) ||| ptwWb
  let _dcComb := DataCache.dcacheWbCombMod.eval
    (cpuDCache st, dcWbValid, qget(_wb.storeData), qget(_axiOut.cmdReady),
     qget(_axiOut.rsp.valid), qget(_axiOut.rsp.data), qget(_axiOut.rsp.error), ())
  let _dcCpu := qget(_dcComb.cpu)
  PipeArb.wbCommitEval.eval
    (qget(_wb.valid), qget(_wb.ctrl.memEn), ptwWb, qget(_wb.ctrl.rfWe), qget(_wb.ctrl.envCtrl),
     qget(_dcCpu.redo), qget(_dcCpu.wbHaltIt), qget(_dcCpu.wbAccessError),
     qget(_dcCpu.wbMmuException), qget(_dcCpu.wbUnalignedAccess), ())

private theorem stageRegsNext_ptwShare_zero_preserved
    (rst : BitVec 1) (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hPtw0 : qget(st.ptwShare.mem) = 0#1 ∧ qget(st.ptwShare.wb) = 0#1)
    (hForce0 : dp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let _st' := (StageRegs.qStageRegsStep.stepFn st (rst, arb, dp, ())).1
    qget(_st'.ptwShare.mem) = 0#1 ∧ qget(_st'.ptwShare.wb) = 0#1 := by
  rcases st with ⟨ex, mem, wb, ⟨psM, psW, ⟨⟩⟩, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dPc, dIns, dRvc, dC, dRs1, dRs2, aOut, bDo, bHi, shR, stD, mRf, fDp, pAdr, dcR,
    mCl, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hPtw0; dsimp only at hForce0
  rcases hPtw0 with ⟨hM0, hW0⟩; subst hM0; subst hW0; subst hForce0
  dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
    StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype, StageRegs.PtwDbusShare,
    StageRegs.PtwDbusShareRec.qtype, StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype,
    StageRegs.StageDatapathIn, StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
    StageRegs.StageRegsStepInRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QType.interp]; simp

set_option genSizeOf false in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Full O(N) DAG-preserving Wave 1–4 witness on live `Core.stepCpuAclk (st, inp)`. -/
private structure PipeStepViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  axiOut       : DbusAxi.DbusAxiOut.interp
  dcWbValid    : BitVec 1
  dcComb       : DataCache.DCacheWbCombOut.interp
  hW1          : axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) ∧
                 qget(coreO.dbusAxi) = axiOut ∧
                 dcWbValid = (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
                   (cpuStages st).2.2.2.1.2.1) ∧
                 dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
                   (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
                   axiOut.2.1.2.1, ())
  csrEIn       : CsrTrap.CsrTrapEarlyIn.interp
  csrEarly     : CsrTrap.CsrTrapEarlyOut.interp
  mmuLIn       : Mmu.MmuLookupIn.qtype.interp
  mmuComb      : Mmu.MmuLookupOut.qtype.interp
  hCsrMmu      : csrEarly = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
                 csrEIn.1 = cpuCsrTrap st ∧
                 csrEIn.2.2.2.2.1 = ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
                   (cpuStages st).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
                 mmuComb = Mmu.mmuLookup.eval mmuLIn ∧ mmuLIn.1 = cpuMmu st ∧
                 mmuLIn.2.1.1 = csrEarly.2.1.1.1
  icRes        : ICache.ICacheLookupOut.interp
  ibusCls      : Fetch.IbusRspOut.interp
  stitch       : Fetch.RvcStitchOut.interp
  dec          : Decode.Rv32Decoded.interp
  icFlush      : BitVec 1
  wbOut        : RegFile.WbStageOut.interp
  hW2          : icRes.2.2.2.1 = BitVec.ofBool ((cpuICache st).1.2.2.1 == 0#1) ∧
                 icRes.2.2.2.2.2.1 = (cpuICache st).1.2.1.1.2.2.2.2.1 ∧
                 (let f := (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
                   (.var (cpuICache st).1.2.1.1.2.1) (.var (cpuICache st).1.2.1.1.2.2.1)
                   (.var (cpuICache st).1.2.1.1.2.2.2.1) (.var (cpuICache st).1.2.1.1.2.2.2.2.1)
                   (.var (cpuICache st).1.2.2.2.1)).interp
                  icRes.2.2.2.2.1 = f.2.1 ∧ icRes.2.2.2.2.2.2.1 = f.2.2.1) ∧
                 ibusCls = (Fetch.ibusRspClass (var := QType.interp) (fn := QType.interpFn)
                   (.var (cpuFetch st).2.2.2.2.1) (.var icRes.2.2.2.2.2.1)
                   (.var icRes.2.2.2.2.2.2.1) (.var icRes.2.2.2.1)
                   (.var icRes.2.2.2.2.1)).interp ∧
                 stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
                   (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp st))
                   (.var ((cpuFetch st).2.2.2.2.2.1.extractLsb' 1 1)) (.var ibusCls.2.2.2.1)
                   (.var (cpuICache st).1.1) (.var inp.2.2.2.2.2.2.1.2.2.1.1)
                   (.var inp.2.2.2.2.2.2.1.2.2.1.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.2.1)).interp ∧
                 dec = Decode.rv32Decode.eval stitch.2.2.2.2.2.2.2.1 ∧
                 icFlush = (stitch.2.2.2.2.2.1 &&&
                   (BitVec.ofBool (stitch.2.2.2.2.2.2.2.1.extractLsb' 14 1 == 0#1) &&&
                    (stitch.2.2.2.2.2.2.2.1.extractLsb' 12 1 &&&
                     (BitVec.ofBool (stitch.2.2.2.2.2.2.2.1.extractLsb' 6 1 == 0#1) &&&
                      stitch.2.2.2.2.2.2.2.1.extractLsb' 3 1)))) ∧
                 wbOut = evalQFns RegFile.wbStageCombFn ((cpuStages st).2.2.1.1,
                   (cpuStages st).2.2.1.2.2.1.2.1, (cpuStages st).2.2.1.2.2.2.2.1,
                   (cpuStages st).2.2.1.2.2.2.1.2.1, (cpuAesZkn st).2.1,
                   (cpuStages st).2.2.1.2.2.2.1.2.2.1, (cpuMulDiv st).2.2.1.1,
                   (cpuMulDiv st).2.2.1.2.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
                   (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.1,
                   dcComb.1.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
                   dcComb.1.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, ())
  wbCommit     : PipeArb.WbCommit.interp
  arbIn        : PipeArb.FourStageArbIn.interp
  arbOut       : PipeArb.FourStageArbOut.interp
  jumpIn       : PipeArb.JumpArbIn.interp
  jumpOut      : PipeArb.JumpArbOut.interp
  hWbCommit    : wbCommit = coreWbCommit st ∧
                 wbCommit = PipeArb.wbCommitEval.eval ((cpuStages st).2.2.1.1,
                   (cpuStages st).2.2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
                   (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
                   dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ())
  hArb         : arbOut = PipeArb.fourStageArb.eval arbIn ∧
                 ((cpuStages st).1.1 = 0#1 →
                   (dcCtrlFlusherCounter (dcCtrl (cpuDCache st))).extractLsb' 7 1 = 1#1 →
                   arbIn.2.2.1.2.1 = 0#1) ∧
                 (let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
                  (ex.valid = 0#1 ∨ (ex.ctrl.doEbreak = 0#1 ∧ ex.ctrl.mem.isCsr = 0#1 ∧
                    ex.ctrl.isSfenceVma = 0#1 ∧ ex.ctrl.mem.wb.envCtrl = EnvCtrl.none.toQ)) →
                  arbIn.2.2.1.2.2.2.1 = 0#1 ∧ arbIn.2.2.1.2.2.2.2.1 = 0#1 ∧
                  arbIn.2.2.1.2.2.2.2.2.1 = 0#1) ∧
                 ((cpuStages st).2.1.1 = 0#1 → arbIn.2.2.2.1.2.1 = 0#1) ∧
                 arbIn.2.1.1 = stitch.2.2.2.2.2.1 ∧
                 arbIn.2.1.2.2.2.1 = inp.2.2.2.2.2.2.1.2.2.1.2.1 ∧
                 arbIn.2.1.2.2.2.2.2.1 =
                   ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1) ∧
                 arbIn.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.1.2.2.1 = 0#1 ∧
                 arbIn.2.2.2.1.2.2.2.1 = 0#1 ∧
                 arbIn.2.2.2.1.2.2.2.2.1 =
                   ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1) ∧
                 arbIn.2.2.2.1.2.2.2.2.2.1 = 0#1 ∧ arbIn.2.2.2.2.1.2.1 = wbCommit.2.2.2.1 ∧
                 arbIn.2.2.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.2.1.2.2.2.1 = 0#1 ∧
                 arbIn.2.2.2.2.1.2.2.2.2.1 = (wbCommit.2.1 ||| (wbCommit.2.2.1 |||
                   (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) ∧
                 arbIn.2.2.2.2.1.2.2.2.2.2.1 = (wbCommit.2.1 ||| wbCommit.2.2.1)
  hJmp         : jumpOut = PipeArb.jumpArb.eval jumpIn ∧
                 (((StageRegs.ExStageRec.ofQ (cpuStages st).1).valid = 0#1 ∨
                   ((StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.mem.isCsr = 0#1 ∧
                    (StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.isSfenceVma = 0#1)) →
                  jumpIn.2.2.2.1.1 = 0#1) ∧
                 jumpIn.1 = (wbCommit.2.1, (cpuStages st).2.2.1.2.1, ()) ∧
                 jumpIn.2.1.1 =
                   (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
                 jumpIn.2.2.1 = (((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1),
                   BitVec.cast (by decide : 31 + 1 = 32)
                     ((cpuStages st).2.1.2.2.2.2.2.2.2.2.2.1 ++ 0#1), ()) ∧
                 jumpIn.2.2.2.1.2.1 = (cpuDecomp st).1 ∧
                 jumpIn.2.2.2.2.1.1 = (stitch.2.2.2.2.2.1 &&&
                   dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
                 jumpIn.2.2.2.2.1.2.1 = (cpuDecomp st).1 +
                   (if (BitVec.ofBool (asBv2 dec.2.2.2.1.2.2.1 == BranchCtrl.jal.toQ) != 0#1) = true
                    then (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
                            (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp
                    else (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
                            (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp)
  fIn          : Fetch.FetchStepIn.interp
  dIn          : Fetch.DecompStepIn.interp
  stgDp        : StageRegs.StageDatapathIn.interp
  csrNextIn    : CsrTrap.CsrTrapNextIn.interp
  mmuLate      : Mmu.MmuLateIn.qtype.interp
  icIn         : ICache.ICacheNextModIn.interp
  dcIn         : DataCache.DCacheNextIn.interp
  hW4a         : cpuFetch cpuN =
                   (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1 ∧
                 fIn.2.1 = (cpuDecomp st).2.2.2.2.2.1 ∧
                 fIn.2.2.2.2.2.2.2.2.2.2.1 = jumpOut.1 ∧ fIn.2.2.2.2.2.2.2.2.2.2.2.1 = jumpOut.2.1 ∧
                 cpuDecomp cpuN =
                   (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1 ∧
                 dIn.1 = (cpuICache st).1.1 ∧ dIn.2.1 = arbOut.1.2.2.2.1 ∧
                 dIn.2.2.1 = arbOut.1.2.1 ∧ dIn.2.2.2.2.1 = arbOut.1.2.2.2.2.2.1 ∧
                 dIn.2.2.2.2.2.1 = jumpOut.1 ∧ dIn.2.2.2.2.2.2.1 = jumpOut.2.1 ∧
                 dIn.2.2.2.2.2.2.2.1 = ibusCls.2.2.2.1 ∧ dIn.2.2.2.2.2.2.2.2.1 = stitch.1 ∧
                 dIn.2.2.2.2.2.2.2.2.2.1 = stitch.2.1 ∧ dIn.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.1 ∧
                 dIn.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.1 ∧
                 dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.1 ∧
                 dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.2.2.1 ∧
                 cpuStages cpuN = (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1,
                   (stitch.2.2.2.2.2.1, arbOut.1.2.2.2.2.1, arbOut.2.1.2.2.2.1,
                    arbOut.2.1.2.2.2.2.1, arbOut.2.1.2.1, arbOut.2.2.1.2.2.2.1,
                    arbOut.2.2.1.2.2.2.2.1, arbOut.2.2.1.2.1, arbOut.2.2.2.1.2.2.2.1,
                    arbOut.2.2.2.1.2.1, (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
                      ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)), ()),
                   stgDp, ())).1 ∧
                 stgDp.1 = (cpuDecomp st).1 ∧
                 (mmuComb.2.2.2.1 = 0#1 → stgDp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) ∧
                 cpuRegFile cpuN = (RegFile.qRegFileNext.stepFn (cpuRegFile st)
                   (inp.1, (cpuStages st).2.2.1.2.2.1.2.2.1, wbOut.1, wbOut.2.2.2.2.1, ())).1
  hW4b         : cpuCsrTrap cpuN = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
                 csrNextIn.1 = inp.1 ∧ csrNextIn.2.1 = cpuCsrTrap st ∧
                 csrNextIn.2.2.1 = csrEarly ∧
                 csrNextIn.2.2.2.2.1.2.2.2.2.2.1 =
                   ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1) ∧
                 csrNextIn.2.2.2.2.2.2.1 = (stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.1,
                   (BitVec.ofBool (stitch.2.2.2.2.2.1 == 0#1) ||| dec.1), (cpuFetch st).2.2.2.2.1,
                   icRes.2.2.2.1, icRes.2.2.2.2.2.1, icRes.2.2.2.2.2.2.1,
                   icRes.2.2.2.2.1, (cpuFetch st).2.2.2.2.2.1.extractLsb' 2 30, ()) ∧
                 csrNextIn.2.2.2.2.2.2.2.1 = ((cpuStages st).1.1,
                   (cpuStages st).1.2.2.2.2.1.1.2.2.1, (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1,
                   (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).1.2.2.2.2.1.1.1.1,
                   (cpuStages st).1.2.2.1, ()) ∧
                 cpuMmu cpuN = Mmu.mmuNext.eval (inp.1, (cpuMmu st, (mmuComb, mmuLate))) ∧
                 cpuICache cpuN = (evalQFns ICache.icacheNextFn icIn).1 ∧
                 icIn.1 = inp.1 ∧ icIn.2.1 = cpuICache st ∧
                 icIn.2.2.2.1.1 = (mmuComb.1.2.2.2.2.1, mmuComb.1.2.1, mmuComb.1.1,
                   mmuComb.1.2.2.1, mmuComb.1.2.2.2.1, ()) ∧ icIn.2.2.2.2.1.1 = icFlush ∧
                 (inp.1 = 0#1 → (Fetch.FetchStateRec.ofQ (cpuFetch cpuN)).s2Valid = 1#1 →
                   icIn.2.2.2.2.1.2.2.2.2.1 = 0#1 ∨
                   (Fetch.FetchStateRec.ofQ (cpuFetch st)).s2Valid = 1#1) ∧
                 cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1 ∧
                 dcIn.1 = inp.1 ∧ dcIn.2.1 = cpuDCache st ∧
                 dcIn.2.2.2.2.2.2.1.1 =
                   ((cpuStages st).1.1 &&&
                    (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
                 cpuDbusAxi cpuN = DbusAxi.dbusAxiNext.eval (inp.1, (cpuDbusAxi st,
                   (dcComb.2.1.1, (dcComb.2.1.2.1, dcComb.2.1.2.2.2.1, dcComb.2.1.2.2.2.2.1,
                    dcComb.2.1.2.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.2.1,
                    dcComb.2.1.2.2.2.2.2.2.2.1, ()), inp.2.2.2.2.1.1, inp.2.2.2.2.1.2.1,
                    inp.2.2.2.2.1.2.2.1.2.2.2.1, inp.2.2.2.2.1.2.2.2.1,
                    inp.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1, inp.2.2.2.2.1.2.2.2.2.1.2.2.1,
                    inp.2.2.2.2.1.2.2.2.2.1.2.1, ())))

private abbrev PipeStepView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  PipeStepViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2

private theorem fetchNext_s2Valid_of_s1OutRdy0
    (ft : Fetch.FetchState.interp) (rv : BitVec 32) (fIn : Fetch.FetchStepIn.interp)
    (hS1Out0 : (BitVec.ofBool (fIn.2.2.1 == 0#1) &&& ((BitVec.ofBool (ft.2.2.2.2.1 == 0#1) |||
        (fIn.2.2.2.1 ||| BitVec.ofBool (fIn.2.2.2.2.1 == 0#1))) &&&
        BitVec.ofBool (fIn.2.2.2.2.2.1 == 0#1))) = 0#1)
    (hS2' : (Fetch.FetchStateRec.ofQ
      (Fetch.qFetchStep.stepFn ft (0#1, rv, fIn, ())).1).s2Valid = 1#1) :
    (Fetch.FetchStateRec.ofQ ft).s2Valid = 1#1 := by
  let s1OutRdy := BitVec.ofBool (fIn.2.2.1 == 0#1) &&& ((BitVec.ofBool (ft.2.2.2.2.1 == 0#1) |||
    (fIn.2.2.2.1 ||| BitVec.ofBool (fIn.2.2.2.2.1 == 0#1))) &&&
    BitVec.ofBool (fIn.2.2.2.2.2.1 == 0#1))
  have hDef : (Fetch.FetchStateRec.ofQ
      (Fetch.qFetchStep.stepFn ft (0#1, rv, fIn, ())).1).s2Valid =
      if (0#1 != 0#1) = true then 0#1 else if (s1OutRdy != 0#1) = true then
        ft.2.2.2.1 &&& (BitVec.ofBool (fIn.2.2.2.2.2.2.1 == 0#1) &&&
          BitVec.ofBool (fIn.2.2.2.2.2.2.2.2.1 == 0#1))
      else BitVec.ofBool (fIn.2.2.2.2.2.2.2.2.1 == 0#1) &&& ft.2.2.2.2.1 := rfl
  rw [hDef, show s1OutRdy = 0#1 from hS1Out0] at hS2'
  simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hS2'
  exact ((bv1_and_eq_one_iff _ _).mp hS2').2

/-- **O(N) DAG-Preserving `Core.stepCpuAclk` Full Pipeline View (`stepCpuAclk_pipeView`):** -/
private theorem stepCpuAclk_pipeView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (PipeStepView st inp) := by
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView st inp
  have hAxiOut := v.hW1.1; have hDcWbV := v.hW1.2.1; have hDcComb := v.hW1.2.2.1
  have hCsrEarly := v.hW1.2.2.2.1; have hCsrEIn := v.hW1.2.2.2.2.1
  have hMmuComb := v.hW1.2.2.2.2.2.1; have hMmuLIn := v.hW1.2.2.2.2.2.2
  have hIcMmu := v.hW2.1; have hIcRes := v.hW2.2.1; have hIbusCls := v.hW2.2.2.1
  have hStitch := v.hW2.2.2.2.1; have hDec := v.hW2.2.2.2.2.1
  have hIcFlush := v.hW2.2.2.2.2.2.1; have hWbOut := v.hW2.2.2.2.2.2.2
  have hWbCom := v.hW3.1; have hArbOut := v.hW3.2.2.2.2.1; have hJumpOut := v.hW3.2.2.2.2.2.1
  have hS1OutRdy := v.hW3.2.2.2.2.2.2.2.2.1; have hForceDp := v.hW3.2.2.2.2.2.2.2.2.2.2.1
  have hJ1 := v.hJmpDet.1; have hJ21 := v.hJmpDet.2.1; have hJ221 := v.hJmpDet.2.2.2.1
  have hJ2221 := v.hJmpDet.2.2.2.2.1; have hJ2222 := v.hJmpDet.2.2.2.2.2
  have hFtN := v.hW4Front.1; have hDecN := v.hW4Front.2.1; have hIcN := v.hW4Front.2.2.1
  have hFIn := v.hW4Front.2.2.2.1; have hDIn := v.hW4Front.2.2.2.2.1
  have hIcNextIn := v.hW4Front.2.2.2.2.2
  have hStgN := v.hW4Pipe.1; have hStgArb := v.hW4Pipe.2.1; have hStgDp := v.hW4Pipe.2.2.1
  have hRfN := v.hW4Pipe.2.2.2.1
  have hPm := v.hW4PrivMem
  have hCsrN := hPm.1; have hCsrNextIn := hPm.2.1; have hMmuN := hPm.2.2.1
  have hPm16 := hPm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hDcN := hPm16.1; have hDcIn1 := hPm16.2.1; have hDcIn21 := hPm16.2.2.1
  have hDcInFl := hPm16.2.2.2.2.2.2.2.2.2.1
  have hAxiN := hPm16.2.2.2.2.2.2.2.2.2.2.2.1; have hAxiNextIn := hPm16.2.2.2.2.2.2.2.2.2.2.2.2
  have hWbCommitEq : v.wbCommit = coreWbCommit st := by
    rw [hWbCom]; dsimp only [coreWbCommit, QPath.get, QType.structGetAt]
    have hDc1 : v.dcComb = DataCache.dcacheWbCombMod.eval
        (cpuDCache st, ((st.2.2.1.2.2.1.1 &&& st.2.2.1.2.2.1.2.2.2.1.2.2.2.1) |||
          st.2.2.1.2.2.2.1.2.1), st.2.2.1.2.2.1.2.2.2.2.2.1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.2.1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.1, ()) := by
      rw [hDcComb, hDcWbV, hAxiOut]; rfl
    rw [hDc1]; congr 1
  have hResch0 : ((StageRegs.ExStageRec.ofQ (cpuStages st).1).valid = 0#1 ∨
      ((StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.mem.isCsr = 0#1 ∧
       (StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.isSfenceVma = 0#1)) →
      CoreCpuStepView.canonReschedNxt st v.csrEarly.1 = 0#1 := fun hOk => by
    dsimp only [CoreCpuStepView.canonReschedNxt, CoreCpuStepView.canonCsrWriteSatp]
    rcases hOk with hV0 | ⟨hC0, hS0⟩
    · have hV' : qget(st.stages).1.1 = 0#1 := hV0
      rw [hV']; simp
    · have hC' : qget(st.stages).1.2.2.2.2.1.1.2.2.1 = 0#1 := hC0
      have hS' : qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 = 0#1 := hS0
      rw [hS', hC']; simp
  have hArbDet := v.hArbDet
  refine ⟨{
    axiOut := v.axiOut, dcWbValid := v.dcWbValid, dcComb := v.dcComb
    hW1 := ⟨hAxiOut, v.hCoreOut.2.2.2.2.2.2.1, hDcWbV, hDcComb⟩
    csrEIn := v.csrEIn, csrEarly := v.csrEarly, mmuLIn := v.mmuLIn, mmuComb := v.mmuComb
    hCsrMmu := ⟨hCsrEarly, by rw [hCsrEIn], by rw [hCsrEIn],
      hMmuComb, by rw [hMmuLIn], by rw [hMmuLIn]⟩
    icRes := v.icRes, ibusCls := v.ibusCls, stitch := v.stitch, dec := v.dec, icFlush := v.icFlush
    wbOut := v.wbOut
    hW2 := ⟨by rw [hIcRes]; rfl, by rw [hIcRes]; rfl,
      ⟨by rw [hIcRes]; rfl, by rw [hIcRes]; rfl⟩,
      hIbusCls, by
        have hD : v.icRes.2.2.1 = (cpuICache st).1.1 := by rw [hIcRes]; rfl
        rw [hStitch, hD],
      hDec, hIcFlush, hWbOut⟩
    wbCommit := v.wbCommit, arbIn := v.arbIn, arbOut := v.arbOut
    jumpIn := v.jumpIn, jumpOut := v.jumpOut
    hWbCommit := ⟨hWbCommitEq, hWbCom⟩
    hArb := ⟨hArbOut,
      fun hEx0 hFl1 => by
        rw [hArbDet]
        have hH0 : v.dcComb.1.1 = 0#1 := by
          rw [hDcComb]
          change BitVec.ofBool
            ((dcCtrlFlusherCounter (dcCtrl (cpuDCache st))).extractLsb' 7 1 == 0#1) = 0#1
          rw [hFl1]; decide
        change (v.dcComb.1.1 ||| ((cpuStages st).1.1 &&& _)) = 0#1
        rw [hH0, hEx0]; simp,
      fun hExOk => by
        rw [hArbDet]
        change (qget(st.stages).1.1 &&& (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&& _)) = 0#1 ∧
          (CoreCpuStepView.canonReschedNxt st v.csrEarly.1 |||
            CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1) = 0#1 ∧
          CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1 = 0#1
        rcases hExOk with hV0 | ⟨hEb0, hCsr0, hSf0, hEnv0⟩
        · have hV' : qget(st.stages).1.1 = 0#1 := hV0
          have h2 : CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1 = 0#1 := by
            dsimp only [CoreCpuStepView.canonCsrSelfExc]; rw [hV']; simp
          rw [hV', h2, hResch0 (Or.inl hV0)]; simp
        · have hEb' : qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 := hEb0
          have hCsr' : qget(st.stages).1.2.2.2.2.1.1.2.2.1 = 0#1 := hCsr0
          have hEnv' : qget(st.stages).1.2.2.2.2.1.1.1.1 = EnvCtrl.none.toQ := hEnv0
          have h2 : CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1 = 0#1 := by
            dsimp only [CoreCpuStepView.canonCsrSelfExc]
            rw [hCsr', hEnv']; simp [EnvCtrl.toQ]
          rw [hEb', h2, hResch0 (Or.inr ⟨hCsr0, hSf0⟩)]; simp,
      fun hM0 => by rw [hArbDet]; change ((cpuStages st).2.1.1 &&& _) = 0#1; rw [hM0]; simp,
      by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet],
      by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet],
      by rw [hArbDet], by rw [hArbDet], by rw [hArbDet]⟩
    hJmp := ⟨hJumpOut, fun hOk => by rw [hJ2221]; exact hResch0 hOk, hJ1, hJ21, hJ221,
      by rw [hJ2221], by rw [hJ2222], by rw [hJ2222]; rfl⟩
    fIn := v.fIn, dIn := v.dIn, stgDp := v.stgDp, csrNextIn := v.csrNextIn
    mmuLate := v.mmuLateIn, icIn := v.icNextIn, dcIn := v.dcIn
    hW4a := ⟨hFtN, by rw [hFIn], by rw [hFIn], by rw [hFIn], hDecN,
      by rw [hDIn, hIcRes]; rfl, by rw [hDIn], by rw [hDIn], by rw [hDIn], by rw [hDIn],
      by rw [hDIn], by rw [hDIn], by rw [hDIn], by rw [hDIn], by rw [hDIn], by rw [hDIn],
      by rw [hDIn], by rw [hDIn], hStgN.trans (by rw [hStgArb]), by rw [hStgDp],
      fun hPtw0 => by rw [hStgDp, hForceDp, hPtw0]; simp, hRfN⟩
    hW4b := ⟨hCsrN, by rw [hCsrNextIn], by rw [hCsrNextIn], by rw [hCsrNextIn],
      by rw [hCsrNextIn], by rw [hCsrNextIn], by rw [hCsrNextIn], hMmuN, hIcN,
      by rw [hIcNextIn], by rw [hIcNextIn], by rw [hIcNextIn, hIcMmu], by rw [hIcNextIn],
      fun hR0 hS2' => by
        rw [hIcNextIn]
        change BitVec.ofBool (v.s1OutRdy == 0#1) = 0#1 ∨
          (Fetch.FetchStateRec.ofQ (cpuFetch st)).s2Valid = 1#1
        rcases bv1_cases v.s1OutRdy with h0 | h1
        · right
          exact fetchNext_s2Valid_of_s1OutRdy0 (cpuFetch st) inp.2.1 v.fIn
            (by rw [hFIn]; exact hS1OutRdy.symm.trans h0)
            ((congrArg (fun x => (Fetch.FetchStateRec.ofQ x).s2Valid)
              (hFtN.trans (by rw [hR0]))).symm.trans hS2')
        · left; rw [h1]; rfl,
      hDcN, hDcIn1, hDcIn21, by rw [hDcInFl], hAxiN.trans (by rw [hAxiNextIn]; rfl)⟩ }⟩

/-! ### 3C. Shared `CoreBusStep` Helpers (`axiAndEnv`, `wbMemDcache`, `jumpArb`, `absPc`) -/

private theorem stage_valid_zero_of_none {α : Type} {o : Option α} {v : BitVec 1}
    (hPres : o.isSome ↔ v = 1#1) (hNone : o = none) : v = 0#1 := by
  rcases bv1_cases v with h0 | h1; exact h0; exfalso; have := hPres.mpr h1; simp [hNone] at this

private theorem busCmdOfCoreOut_eq_of_dbusAxi (out : VexCoreOut.interp)
    (ao : DbusAxi.DbusAxiOut.interp) (hAx : qget(out.dbusAxi) = ao) :
    busCmdOfCoreOut out =
      { ibusCmdValid := qget(out.ibusCmd.cmdValid)
      , ibusCmdAddr  := qget(out.ibusCmd.cmdAddr)
      , awValid := qget(ao.axiAw.valid), awAddr := qget(ao.axiAw.addr), awId := qget(ao.axiAw.id)
      , wValid := qget(ao.axiW.valid), wData := qget(ao.axiW.payload.data)
      , wStrb := qget(ao.axiW.payload.strb), bReady := qget(ao.axiBReady)
      , arValid := qget(ao.axiAr.valid), arAddr := qget(ao.axiAr.addr)
      , arLen := qget(ao.axiAr.len), arId := qget(ao.axiAr.id), rReady := qget(ao.axiRReady) } := by
  rcases out with ⟨_, _, _, _, _, _, ax, _, ⟨⟩⟩
  have h : ax = ao := hAx; subst h; rfl

private theorem pipeStep_axiAndEnv_exact {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (hInv : PipeGhostInv img baseAddr s env g)
    (hStep : CoreBusStep s env inp s' env') (hNoRst : qget(inp.rst) = 0#1)
    (v : PipeStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))) :
    qget((cpuDbusAxi s'.1) .forkAddrEn) = 1#1 ∧ qget((cpuDbusAxi s'.1) .forkDataEn) = 1#1 ∧
    env'.awPending = false ∧ applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem =
      if qget(v.axiOut.cmdReady) = 1#1 ∧ v.dcComb.2.1.1 = 1#1 ∧ v.dcComb.2.1.2.1 = 1#1 then
        g.archMem0.writeMasked32 (wordAlign32 v.dcComb.2.1.2.2.2.1)
          v.dcComb.2.1.2.2.2.2.1 v.dcComb.2.1.2.2.2.2.2.1
      else g.archMem0 := by
  obtain ⟨⟨hCpuEq, _⟩, hEnvStep⟩ := hStep; let effIn := feedCoreBusEnv env inp
  have hEffRst : (feedRamsToCpuAclk s.2 effIn).1 = 0#1 := by
    rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; exact hNoRst
  have hDbusIn : (feedRamsToCpuAclk s.2 effIn).2.2.2.2.1 = env.dbusAxiRsp := by
    rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; rfl
  have hLast1 : v.dcComb.2.1.2.2.2.2.2.2.2.1 = 1#1 := by rw [v.hW1.2.2.2]; rfl
  have hCmdEq := busCmdOfCoreOut_eq_of_dbusAxi
    (cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 effIn)).2
    (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)) (v.hW1.2.1.trans v.hW1.1)
  have hAxiEq : cpuDbusAxi s'.1 = DbusAxi.dbusAxiNext.eval (0#1, (cpuDbusAxi s.1,
      (v.dcComb.2.1.1, (v.dcComb.2.1.2.1, v.dcComb.2.1.2.2.2.1, v.dcComb.2.1.2.2.2.2.1,
       v.dcComb.2.1.2.2.2.2.2.1, v.dcComb.2.1.2.2.2.2.2.2.1, 1#1, ()),
       1#1, 1#1, env.bValid, 1#1, env.rValid, 0#2, env.rData, ()))) := by
    rw [hCpuEq, v.hW4b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hEffRst, hLast1, hDbusIn]; rfl
  rw [hAxiEq, hEnvStep, v.hW1.1, hInv.archMem0Eq, hCmdEq]
  exact dbusAxiNext_applyPendingWrites_exact (cpuDbusAxi s.1) v.dcComb.2.1.1 v.dcComb.2.1.2.1
    v.dcComb.2.1.2.2.2.1 v.dcComb.2.1.2.2.2.2.1 v.dcComb.2.1.2.2.2.2.2.1 v.dcComb.2.1.2.2.2.2.2.2.1
    env qget((cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 effIn)).2 .ibusCmd.cmdValid)
    qget((cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 effIn)).2 .ibusCmd.cmdAddr)
    hInv.bareMMode.coreInv.2.2.2.2.2.2.2.2.1.1 hInv.bareMMode.coreInv.2.2.2.2.2.2.2.2.1.2
    hInv.bareMMode.dbusForkEnOne.1 hInv.bareMMode.dbusForkEnOne.2 hInv.awPendingFalse

private theorem pipeStep_wbMem_dcacheSpec {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {w : StageGhostEntry} {regs0 : Fin 32 → BitVec 32}
    {mem0 : PhysMem} (hWs : WbStageSpec s env w regs0 mem0) (v : PipeStepView s.1 inp)
    (hW1 : (cpuStages s.1).2.2.1.1 = 1#1) (hMem1 : w.ctrl.memEn = 1#1) :
    let dc := v.dcComb; let cpu := dc.1; let mem := dc.2.1
    cpu.2.2.2.2.2.2.1 = 0#1 ∧ cpu.2.2.2.2.2.2.2.1 = 0#1 ∧ cpu.2.2.2.2.2.2.2.2.1 = 0#1 ∧
    dc.2.2.1.2.1 = 0#1 ∧
    (w.ctrl.memWr = 1#1 → mem.1 = 1#1 ∧ mem.2.1 = 1#1 ∧ mem.2.2.2.1 = w.storeAddr ∧
      mem.2.2.2.2.1 = w.storeData ∧ mem.2.2.2.2.2.1 = w.storeMask ∧
      cpu.2.2.2.1 = BitVec.ofBool (qget(v.axiOut.cmdReady) == 0#1) ∧
      cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1) ∧
    (w.ctrl.memWr = 0#1 → mem.2.1 = 0#1 ∧
      (cpu.2.2.2.1 = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
        cpu.2.2.2.2.2.1 = mem0.readWord32 (wordAlign32 w.storeAddr))) := by
  have hMs := hWs.memStageBMatch hMem1
  have hMemEq : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := hWs.ctrlMatch.2.2.2.1.trans hMem1
  have hDcV1 : v.dcWbValid = 1#1 := by rw [v.hW1.2.2.1, hW1, hMemEq]; simp [bv1_one_or]
  have hDc := dcacheWbComb_m2_spec (cpuDCache s.1, v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1,
    v.axiOut.1, v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ()) hDcV1
    hMs.2.2.2.2.1 hMs.2.2.2.2.2.1 hMs.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.1
    hMs.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [v.hW1.2.2.2]
  refine ⟨hDc.1, hDc.2.1, hDc.2.2.1, hDc.2.2.2.1, fun hWr1 => ?_, fun hWr0 => ?_⟩
  · have hStSpec := hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hWr1
    have hStDc := hDc.2.2.2.2.1 (hMs.2.2.2.2.2.2.2.2.2.2.1.trans hWr1)
    exact ⟨hStDc.1, hStDc.2.1, hStDc.2.2.1.trans hMs.2.2.2.1, hStDc.2.2.2.1.trans hStSpec.2.2.1,
      hStDc.2.2.2.2.1.trans hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hStDc.2.2.2.2.2.1,
      hStDc.2.2.2.2.2.2 hStSpec.2.2.2⟩
  · have hLdDc := hDc.2.2.2.2.2 (hMs.2.2.2.2.2.2.2.2.2.2.1.trans hWr0)
    exact ⟨hLdDc.1, fun hH0 hR0 => by
      have hHC := hLdDc.2.2 hH0 hR0
      exact hLdDc.2.1.trans (hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hWr0 hHC.1 hHC.2)⟩

private theorem pipeStep_jumpArb_spec {st : CpuAclkState.interp} {inp : CpuAclkIn.interp}
    (v : PipeStepView st inp) :
    v.jumpOut.1 = (v.jumpIn.1.1 ||| v.jumpIn.2.1.1 ||| v.jumpIn.2.2.1.1 |||
                   v.jumpIn.2.2.2.1.1 ||| v.jumpIn.2.2.2.2.1.1) ∧
    v.jumpOut.2.1 = if v.jumpIn.1.1 = 1#1 then v.jumpIn.1.2.1
      else if v.jumpIn.2.1.1 = 1#1 then v.jumpIn.2.1.2.1
      else if v.jumpIn.2.2.1.1 = 1#1 then v.jumpIn.2.2.1.2.1
      else if v.jumpIn.2.2.2.1.1 = 1#1 then v.jumpIn.2.2.2.1.2.1
      else v.jumpIn.2.2.2.2.1.2.1 := by
  have hJp := jumpArb_priority_spec (PipeArb.JumpArbInRec.ofQ v.jumpIn)
  have hToQ : (PipeArb.JumpArbInRec.ofQ v.jumpIn).toQ = v.jumpIn := by
    rcases v.jumpIn with ⟨⟨a1, a2, ⟨⟩⟩, ⟨b1, b2, ⟨⟩⟩, ⟨c1, c2, ⟨⟩⟩, ⟨d1, d2, ⟨⟩⟩, ⟨e1, e2, ⟨⟩⟩, ⟨⟩⟩
    rfl
  dsimp only [jumpArbEval] at hJp
  rw [hToQ, show (PipeArb.jumpArbBody (var := QType.interp) (fn := QType.interpFn)
    (.const v.jumpIn)).interp = v.jumpOut by rw [v.hJmp.1]; rfl] at hJp; exact hJp

private theorem stageRegs_decomp_next_pc_vals
    (st : StageRegs.PipeStagesState.interp) (decSt : Fetch.DecompState.interp)
    (rv : BitVec 32) (arb : StageRegs.StageArbCtrl.interp)
    (dp : StageRegs.StageDatapathIn.interp) (dIn : Fetch.DecompStepIn.interp)
    (hDpPc : dp.1 = decSt.1) :
    let st' := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let dPc' := (Fetch.DecompStateRec.ofQ
      (Fetch.qDecompStep.stepFn decSt (0#1, rv, dIn, ())).1).decodePc
    st'.wb.valid = (if (arb.2.2.2.2.2.2.2.2.1 == 0#1) then (st.2.1.1 &&& arb.2.2.2.2.2.2.1)
                    else BitVec.ofBool (arb.2.2.2.2.2.2.2.2.2.1 == 0#1) &&& st.2.2.1.1) ∧
    st'.wb.pc = (if (BitVec.ofBool (arb.2.2.2.2.2.2.2.2.1 == 0#1) &&&
                     BitVec.ofBool (arb.2.2.2.2.2.2.2.2.2.2.1 == 0#1) != 0#1) = true
                 then st.2.1.2.1 else st.2.2.1.2.1) ∧
    st'.mem.valid = (if (arb.2.2.2.2.2.1 == 0#1) then (st.1.1 &&& arb.2.2.2.1)
                     else BitVec.ofBool (arb.2.2.2.2.2.2.2.1 == 0#1) &&& st.2.1.1) ∧
    st'.mem.pc = (if (arb.2.2.2.2.2.1 == 0#1) then st.1.2.1 else st.2.1.2.1) ∧
    st'.ex.valid = (if (arb.2.2.1 == 0#1) then (arb.1 &&& arb.2.1)
                    else BitVec.ofBool (arb.2.2.2.2.1 == 0#1) &&& st.1.1) ∧
    st'.ex.pc = (if (arb.2.2.1 == 0#1) then decSt.1 else st.1.2.1) ∧
    dPc' = (if ((dIn.2.2.2.2.2.1 &&& (BitVec.ofBool (dIn.2.1 == 0#1) ||| dIn.2.2.1)) != 0#1) = true
            then dIn.2.2.2.2.2.2.1
            else if ((dIn.2.2.2.2.1 &&&
              BitVec.ofBool (dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1)) != 0#1) = true
            then decSt.1 + (if (dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 != 0#1) = true then 2#32 else 4#32)
            else decSt.1) := by
  rcases st with ⟨⟨exV, exPc, exR⟩, ⟨mV, mPc, mR⟩, ⟨wV, wPc, wR⟩, ptw, ⟨⟩⟩
  rcases decSt with ⟨dPc, dRest⟩; rcases dp with ⟨dpPc, dpRest⟩
  rcases arb with ⟨dV, dM, exS, exM, exR', mS, mM, mR', wS, wR', wE, ⟨⟩⟩
  rcases dIn with ⟨icD, dStk, dRem, dFln, dFire, jV, jP, dInV, dOutV, th2, bF, nT2, injD, rvc, ⟨⟩⟩
  dsimp only at hDpPc; subst hDpPc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases bv1_cases wS with rfl | rfl <;> rfl
  · rfl
  · rcases bv1_cases mS with rfl | rfl <;> rfl
  · rcases bv1_cases mS with rfl | rfl <;> rfl
  · rcases bv1_cases exS with rfl | rfl <;> rfl
  · rcases bv1_cases exS with rfl | rfl <;> rfl
  · rfl

private theorem fourStageArb_eval_props (inp : PipeArb.FourStageArbIn.interp) :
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
    o.1.2.2.2.2.2.1 = (dec.1 &&& o.1.2.2.2.2.1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shared Wave 1–3 bare-M-mode fact bundle derived from `PipeGhostInv` + `PipeStepView`. -/
private structure Wave123Facts {st : CpuAclkState.interp} {inp : CpuAclkIn.interp}
    (v : PipeStepView st inp) : Prop where
  effRst0    : inp.1 = 0#1
  wbBusExc0  : v.wbCommit.2.2.1 = 0#1
  wbDcExc0   : v.csrEarly.2.2.2.2.2.2.1 = 0#1
  anyTrap0   : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1
  wbIsXret0  : v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1
  ibusExc0   : v.ibusCls.2.2.1 = 0#1
  stitchVal  : v.stitch.2.2.2.2.2.1 = v.ibusCls.2.2.2.1
  inVOk      : v.ibusCls.2.2.2.1 = 1#1 → (Fetch.FetchStateRec.ofQ (cpuFetch st)).s2Valid = 1#1 ∧
               qget((icDecode (cpuICache st)) .hitValid) = 1#1 ∧
               v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache st)) .fetchData) ∧
               v.dec.1 = 1#1 ∧ v.icFlush = 0#1
  icFl0OfIn0 : v.ibusCls.2.2.2.1 = 0#1 → v.icFlush = 0#1
  arbJmp     : v.arbIn.2.1.2.2.2.2.2.1 = 0#1 ∧ v.arbIn.2.1.2.2.2.1 = 0#1 ∧
               v.arbIn.2.2.2.2.1.2.2.2.2.1 = v.wbCommit.2.1 ∧
               v.arbIn.2.2.2.2.1.2.2.2.2.2.1 = v.wbCommit.2.1 ∧ v.jumpIn.2.1.1 = 0#1

private theorem pipeGhostInv_step_wave123 {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (hInv : PipeGhostInv img baseAddr s env g) (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
    (v : PipeStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))) : Wave123Facts v := by
  have hEffRst : (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1 = 0#1 := hNoRst
  have hEffDbg : DebugMooreQuiescent
      (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.2.2.2.2.2.1 := hDbgIdle
  have hCsrEv := v.hCsrMmu.1; have hCsrESt := v.hCsrMmu.2.1; have hCsrEWb := v.hCsrMmu.2.2.1
  have hIcMiss := v.hW2.1; have hIcRef := v.hW2.2.1
  have hIcErr := v.hW2.2.2.1.1; have hIcMmuEx := v.hW2.2.2.1.2
  have hIbusCls := v.hW2.2.2.2.1; have hStitch := v.hW2.2.2.2.2.1
  have hDec := v.hW2.2.2.2.2.2.1; have hIcFlush := v.hW2.2.2.2.2.2.2.1
  have hWbNoFault : v.wbCommit.2.2.1 = 0#1 ∧ v.csrEarly.2.2.2.2.2.2.1 = 0#1 ∧
      (v.csrEIn.2.2.2.2.1.1 = 0#1 ∨ v.csrEIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ) := by
    cases hWG : g.wbG with
    | none =>
      have hW0 : (cpuStages s.1).2.2.1.1 = 0#1 := stage_valid_zero_of_none hInv.wbPresence hWG
      exact ⟨by rw [v.hWbCommit.2]; exact ((wbCommit_eval_props _).2.1 hW0).2.1,
        by rw [hCsrEv]; change (v.csrEIn.2.2.2.2.1.1 &&& _) = 0#1; rw [hCsrEWb, hW0]; simp,
        Or.inl (by rw [hCsrEWb]; exact hW0)⟩
    | some w =>
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := hInv.wbPresence.mp (by simp [hWG])
      have hWs := hInv.stageSpec.wbSpec w hWG
      have hEnvNone : (cpuStages s.1).2.2.1.2.2.2.1.1 = EnvCtrl.none.toQ := hWs.ctrlMatch.1
      rcases bv1_cases w.ctrl.memEn with hM0 | hM1
      · have hMem0 : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1 := hWs.ctrlMatch.2.2.2.1.trans hM0
        exact ⟨by rw [v.hWbCommit.2]; exact ((wbCommit_eval_props _).2.2.1 hMem0).2.1,
          by rw [hCsrEv]; change (_ &&& (v.csrEIn.2.2.2.2.1.2.1 &&& _)) = 0#1
             rw [hCsrEWb, hMem0]; simp, Or.inr (by rw [hCsrEWb]; exact hEnvNone)⟩
      · have hMem1 : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := hWs.ctrlMatch.2.2.2.1.trans hM1
        have hDc := pipeStep_wbMem_dcacheSpec hWs v hW1 hM1
        exact ⟨by rw [v.hWbCommit.2]; exact ((wbCommit_eval_props _).2.2.2.1 hW1 hMem1
            hDc.2.2.1 hDc.1 hDc.2.1).1,
          by rw [hCsrEv]
             change (_ &&& (_ &&& (_ &&& (v.csrEIn.2.2.2.2.1.2.2.2.2.2.1 |||
               (v.csrEIn.2.2.2.2.1.2.2.2.2.2.2.1 ||| v.csrEIn.2.2.2.2.1.2.2.2.2.2.2.2.1))))) = 0#1
             rw [hCsrEWb, hDc.1, hDc.2.2.1, hDc.2.1]; simp,
           Or.inr (by rw [hCsrEWb]; exact hEnvNone)⟩
  have hHad0 : (cpuCsrTrap s.1).2.1.2.2.1.2.2.2.1 = 0#1 := hInv.bareMMode.hadExcZero
  have hPi0 : (cpuCsrTrap s.1).2.1.1.1 = 0#1 := hInv.bareMMode.pendingIrqZero
  have hAnyTrap0 : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1 := by
    rw [hCsrEv]; change (v.csrEIn.1.2.1.2.2.1.2.2.2.1 ||| ((v.csrEIn.1.2.1.1.1 &&& _) &&& _)) = 0#1
    rw [hCsrESt, hHad0, hPi0]; simp
  have hXret0 : v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1 := by
    rw [hCsrEv]
    change (v.csrEIn.2.2.2.2.1.1 &&&
      BitVec.ofBool (asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 == EnvCtrl.xret.toQ)) = 0#1
    rcases hWbNoFault.2.2 with h0 | hNone; · rw [h0]; simp
    · have hN : asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ := hNone
      rw [hN]; simp [EnvCtrl.toQ]
  have hIbusExc0 : v.ibusCls.2.2.1 = 0#1 := by
    rw [hIbusCls]
    change ((cpuFetch s.1).2.2.2.2.1 &&& (BitVec.ofBool (v.icRes.2.2.2.2.2.1 == 0#1) &&&
      (v.icRes.2.2.2.2.2.2.1 |||
        (BitVec.ofBool (v.icRes.2.2.2.1 == 0#1) &&& v.icRes.2.2.2.2.1)))) = 0#1
    rcases bv1_cases (cpuFetch s.1).2.2.2.2.1 with hS2_0 | hS2_1; · rw [hS2_0]; simp
    · obtain ⟨hPg', hAx', hEx', hRf'⟩ := hInv.bareMMode.icDecTlbBypass hS2_1
      have hPg : (cpuICache s.1).1.2.1.1.2.1 = 0#1 := hPg'
      have hAx : (cpuICache s.1).1.2.1.1.2.2.1 = 1#1 := hAx'
      have hEx : (cpuICache s.1).1.2.1.1.2.2.2.1 = 0#1 := hEx'
      have hRf : (cpuICache s.1).1.2.1.1.2.2.2.2.1 = 0#1 := hRf'
      have hF := itlbFault_bypass_zero (cpuICache s.1).1.2.2.2.1
      rw [hS2_1, hIcRef, hRf, show v.icRes.2.2.2.2.2.2.1 = 0#1 by
        rw [hIcMmuEx, hPg, hAx, hEx, hRf]; exact hF.1, hIcMiss]
      rcases bv1_cases (cpuICache s.1).1.2.2.1 with hHv0 | hHv1; · rw [hHv0]; simp
      · have hHe0 : (cpuICache s.1).1.2.2.2.1 = 0#1 :=
          (hInv.icacheCoherent.decodeLatchCoherent hS2_1 hHv1).1
        rw [hHv1, show v.icRes.2.2.2.2.1 = 0#1 by
          rw [hIcErr, hPg, hAx, hEx, hRf]; exact hF.2 hHe0]; simp
  have hInVImp : v.ibusCls.2.2.2.1 = 1#1 → (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 := fun hIn1 => by
    rw [hIbusCls] at hIn1
    change ((cpuFetch s.1).2.2.2.2.1 &&& BitVec.ofBool (((cpuFetch s.1).2.2.2.2.1 &&&
      (v.icRes.2.2.2.2.2.1 ||| (v.icRes.2.2.2.2.2.2.1 |||
        (v.icRes.2.2.2.1 ||| v.icRes.2.2.2.2.1)))) == 0#1)) = 1#1 at hIn1
    have hS2 := ((bv1_and_eq_one_iff _ _).mp hIn1).1
    have hNH := (bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hIn1).2
    rw [hS2, bv1_one_and, hIcMiss] at hNH; refine ⟨hS2, ?_⟩
    rcases bv1_cases (cpuICache s.1).1.2.2.1 with h0 | h1
    · rw [h0] at hNH; simp [bv1_one_or, bv1_or_one] at hNH
    · exact h1
  have hS2B1 : (cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1 = 0#1 :=
    (bv32_extract01_of_extract02 _ hInv.bareMMode.s2PcAligned).2
  have hFsm0 : (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.2.2.2.2.2.1.2.2.1.1 = 0#3 :=
    hEffDbg.2.1
  have hInh0 : (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.2.2.2.2.2.1.2.2.1.2.1 = 0#1 :=
    hEffDbg.2.2
  have hSw := rvcStitcher_bareMMode_eval (cpuDecomp s.1) v.ibusCls.2.2.2.1 (cpuICache s.1).1.1
    (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.2.2.2.2.2.1.2.2.1.2.2.1
    hInv.bareMMode.decompBufZero hInv.bareMMode.decompThrow2Zero
  have hStEq : v.stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp s.1))
      (.var 0#1) (.var v.ibusCls.2.2.2.1) (.var (cpuICache s.1).1.1) (.var 0#3)
      (.var (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.2.2.2.2.2.1.2.2.1.2.2.1)
      (.var 0#1)).interp := by rw [hStitch, hS2B1, hFsm0, hInh0]
  have hStVal : v.stitch.2.2.2.2.2.1 = v.ibusCls.2.2.2.1 := by rw [hStEq]; exact hSw.1
  have hStInst : v.ibusCls.2.2.2.1 = 1#1 →
      v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData) ∧
      v.dec.1 = 1#1 ∧ v.icFlush = 0#1 := fun hIn1 => by
    obtain ⟨hS2, hHv⟩ := hInVImp hIn1; have hRv := hDecNoExc hS2 hHv
    have hInstEq : v.stitch.2.2.2.2.2.2.2.1 = (cpuICache s.1).1.1 := by
      rw [hStEq]; exact (hSw.2.2 hIn1 hRv.1).2.2.2
    have hFi0 : DecodeSpecs.isFenceI (cpuICache s.1).1.1 = 0#1 := hRv.2.2.2.2.2.2.2.2.2
    exact ⟨hInstEq, by rw [hDec, hInstEq]; exact hRv.2.1, by
      rw [hIcFlush, hInstEq]; change (_ &&& DecodeSpecs.isFenceI (cpuICache s.1).1.1) = 0#1
      rw [hFi0]; simp⟩
  have hArb5 := v.hArb.2.2.2.2.2
  have hDecFl := hArb5.1; have hDecSR := hArb5.2.1
  have hWbFlN := hArb5.2.2.2.2.2.2.2.2.2.2.1; have hWbSR := hArb5.2.2.2.2.2.2.2.2.2.2.2
  exact
    { effRst0 := hEffRst, wbBusExc0 := hWbNoFault.1, wbDcExc0 := hWbNoFault.2.1,
      anyTrap0 := hAnyTrap0, wbIsXret0 := hXret0, ibusExc0 := hIbusExc0, stitchVal := hStVal,
      inVOk := fun h1 =>
        ⟨(hInVImp h1).1, (hInVImp h1).2, (hStInst h1).1, (hStInst h1).2.1, (hStInst h1).2.2⟩,
      icFl0OfIn0 := fun h0 => by rw [hIcFlush, hStVal, h0]; simp,
      arbJmp := ⟨by rw [hDecSR, hIbusExc0, hStVal]
                    rcases bv1_cases v.ibusCls.2.2.2.1 with h0 | h1
                    · rw [h0]; simp
                    · rw [h1, (hStInst h1).2.1]; decide,
        by rw [hDecFl]; exact hEffDbg.2.2,
        by rw [hWbFlN, hWbNoFault.1, hAnyTrap0, hXret0]; simp,
        by rw [hWbSR, hWbNoFault.1]; simp,
        by rw [v.hJmp.2.2.2.1, hAnyTrap0, hXret0]; simp⟩ }

private theorem envCtrl_toQ_ofQ (b : BitVec 3) : (EnvCtrl.ofQ b).toQ = b := by
  rcases bv3_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mkDecExCtrl_bare_proj (d : Decode.DecodedCtrl.interp) :
    let e := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
      (fn := QType.interpFn) (.const d) (.const 0#1)).interp
    let dr := Decode.DecodedCtrlRec.ofQ d
    e.doEbreak = 0#1 ∧ e.mem.isCsr = dr.isCsr ∧ e.isSfenceVma = dr.isSfenceVma ∧
    (dr.envCtrl = .none → e.mem.wb.envCtrl = EnvCtrl.none.toQ) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  rw [show (StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn)
    (.const d) (.const 0#1)).interp).mem.wb.envCtrl = (Decode.DecodedCtrlRec.ofQ d).envCtrl.toQ from
    (envCtrl_toQ_ofQ _).symm, h]

private theorem pipeStep_absPc_from_nonWb {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (hInv : PipeGhostInv img baseAddr s env g)
    (hCpuEq : s'.1 = (cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))).1)
    (v : PipeStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))) (hW : Wave123Facts v)
    (hRedo0 : v.wbCommit.2.1 = 0#1) (hStuck0 : v.wbCommit.2.2.2.1 = 0#1)
    (hHadExc' : qget((cpuCsrTrap s'.1) .micro.excPipe.hadException) = 0#1)
    (hExcValids' : qget((cpuCsrTrap s'.1) .micro.excPipe.excValids) = 0#4) :
    absPc s'.1 = if (cpuStages s.1).2.1.1 = 1#1 then (cpuStages s.1).2.1.2.1
      else if (cpuStages s.1).1.1 = 1#1 then (cpuStages s.1).1.2.1 else (cpuDecomp s.1).1 := by
  have hW4 := v.hW4a.2.2.2.2
  have hDecomp := hW4.1; have hDStuck := hW4.2.2.1; have hDRem := hW4.2.2.2.1
  have hDFire := hW4.2.2.2.2.1; have hDJmpV := hW4.2.2.2.2.2.1
  have hW4s := hW4.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStages := hW4s.1; have hStgDpPc := hW4s.2.1
  have hArbOut := v.hArb.1; have hExHalt0 := v.hArb.2.1; have hExCtrlF := v.hArb.2.2.1
  have hMemHalt0 := v.hArb.2.2.2.1; have hDecV := v.hArb.2.2.2.2.1
  have hA7 := v.hArb.2.2.2.2.2.2.2
  have hExHbo := hA7.1; have hMemHbo := hA7.2.1; have hMemFlIt := hA7.2.2.1
  have hMemFlN := hA7.2.2.2.1; have hMemSR := hA7.2.2.2.2.1
  have hWbHalt := hA7.2.2.2.2.2.1; have hWbHbo := hA7.2.2.2.2.2.2.1
  have hWbFlIt := hA7.2.2.2.2.2.2.2.1
  let mkArbCtrl (ao : PipeArb.FourStageArbOut.interp) : StageRegs.StageArbCtrl.interp :=
    (v.stitch.2.2.2.2.2.1, ao.1.2.2.2.2.1, ao.2.1.2.2.2.1, ao.2.1.2.2.2.2.1, ao.2.1.2.1,
     ao.2.2.1.2.2.2.1, ao.2.2.1.2.2.2.2.1, ao.2.2.1.2.1, ao.2.2.2.1.2.2.2.1, ao.2.2.2.1.2.1,
     BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
       ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1), ())
  have hStages' : cpuStages (cpuAclkStepFn s.1
      (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))).1 =
      (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        ((feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1,
         mkArbCtrl (PipeArb.fourStageArb.eval v.arbIn), v.stgDp, ())).1 :=
    hStages.trans (congrArg (fun ao => (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
      ((feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1,
       mkArbCtrl ao, v.stgDp, ())).1) hArbOut)
  rw [absPc_of_zeroExc s'.1 hHadExc' hExcValids', hCpuEq, hStages', hDecomp, hW.effRst0]
  have hNxt := stageRegs_decomp_next_pc_vals (cpuStages s.1) (cpuDecomp s.1)
    (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.1
    (mkArbCtrl (PipeArb.fourStageArb.eval v.arbIn)) v.stgDp v.dIn hStgDpPc
  rw [hNxt.1, hNxt.2.1, hNxt.2.2.1, hNxt.2.2.2.1,
    hNxt.2.2.2.2.1, hNxt.2.2.2.2.2.1, hNxt.2.2.2.2.2.2]
  dsimp only [mkArbCtrl]
  have hA := fourStageArb_eval_props v.arbIn
  have hWbSt0 : (PipeArb.fourStageArb.eval v.arbIn).2.2.2.1.2.2.2.1 = 0#1 := by
    rw [hA.1, hWbHalt, hWbHbo, hStuck0]; decide
  have hWbFlN0 : v.arbIn.2.2.2.2.1.2.2.2.2.1 = 0#1 := hW.arbJmp.2.2.1.trans hRedo0
  have hExcV0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hInv.bareMMode.excValidsZero
  have hWbExcV0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    rw [hExcV0, hW.wbBusExc0]; simp
  have hMemRem0 : (PipeArb.fourStageArb.eval v.arbIn).2.2.1.2.1 = 0#1 := by
    rw [hA.2.2.1, hMemSR, hWbFlN0, hWbFlIt, hMemFlIt]; decide
  rcases bv1_cases (cpuStages s.1).2.1.1 with hM0 | hM1
  · have hMemSt0 : (PipeArb.fourStageArb.eval v.arbIn).2.2.1.2.2.2.1 = 0#1 := by
      rw [hA.2.2.2.1, hMemHalt0 hM0, hMemHbo, hWbSt0]; decide
    have hMemFlN0 : v.arbIn.2.2.2.1.2.2.2.2.1 = 0#1 := by rw [hMemFlN, hM0]; simp
    rcases bv1_cases (cpuStages s.1).1.1 with hE0 | hE1
    · have hExC := hExCtrlF (Or.inl hE0)
      have hExSt0 : (PipeArb.fourStageArb.eval v.arbIn).2.1.2.2.2.1 = 0#1 := by
        rw [hA.2.2.2.2.2.2.1, hExHalt0 hE0 hInv.bareMMode.dcFlushDone, hExHbo,
          hMemSt0, hWbSt0]; decide
      have hDecRem0 : (PipeArb.fourStageArb.eval v.arbIn).1.2.1 = 0#1 := by
        rw [hA.2.2.2.2.2.2.2.2.1, hW.arbJmp.1, hExC.2.1, hMemFlN0, hWbFlN0, hWbFlIt, hMemFlIt,
          hExC.1, hW.arbJmp.2.1]; decide
      rw [hWbSt0, hM0, hMemSt0, hE0, hExSt0]
      simp only [beq_self_eq_true, ↓reduceIte, bv1_zero_and, show (0#1 : BitVec 1) ≠ 1#1 by decide]
      rcases bv1_cases v.stitch.2.2.2.2.2.1 with hDV0 | hDV1
      · rw [hDV0, bv1_zero_and]; simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
        have hJmp0 : v.jumpOut.1 = 0#1 := by
          rw [(pipeStep_jumpArb_spec v).1, v.hJmp.2.2.1, hRedo0, hW.arbJmp.2.2.2.2,
            v.hJmp.2.2.2.2.1, hM0, v.hJmp.2.1 (Or.inl hE0), v.hJmp.2.2.2.2.2.2.1, hDV0]; simp
        have hFire0 : v.dIn.2.2.2.2.1 = 0#1 := by
          rw [hDFire, hArbOut, hA.2.2.2.2.2.2.2.2.2.2, hDecV, hDV0]; simp
        rw [hDJmpV, hJmp0, hFire0]; simp
      · rcases bv1_cases (PipeArb.fourStageArb.eval v.arbIn).1.2.2.2.1 with hDS0 | hDS1
        · rw [hDV1, show (PipeArb.fourStageArb.eval v.arbIn).1.2.2.2.2.1 = 1#1 by
            rw [hA.2.2.2.2.2.2.2.2.2.1, hDS0, hDecRem0]; decide]; simp
        · have hDM0 : (PipeArb.fourStageArb.eval v.arbIn).1.2.2.2.2.1 = 0#1 := by
            rw [hA.2.2.2.2.2.2.2.2.2.1, hDS1]; simp
          rw [hDV1, hDM0, hDStuck, hDRem, hDFire, hArbOut, hA.2.2.2.2.2.2.2.2.2.2, hDS1, hDecRem0,
            hDM0]; simp
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hInv.exPresence.mpr hE1)
      have hEs := hInv.stageSpec.exSpec e he
      have hNS : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
          ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
        simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hM0]
      rw [hNS] at hEs; have hRv := (hEs.nonSpecMatch rfl).2.2.2.2.1
      have hCtrl : (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl = StageRegs.ExCtrlRec.ofQ
          (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn)
            (.const (DecodeSpecs.rv32DecodeEval e.inst).2.2.2.1) (.const 0#1)).interp :=
        hEs.stageMatch.2.2.2.1
      have hProj := mkDecExCtrl_bare_proj (DecodeSpecs.rv32DecodeEval e.inst).2.2.2.1
      have hExC := hExCtrlF (Or.inr ⟨by rw [hCtrl]; exact hProj.1,
        by rw [hCtrl, hProj.2.1]; exact hRv.2.2.1,
        by rw [hCtrl, hProj.2.2.1]; exact hRv.2.2.2.2.2.2.1,
        by rw [hCtrl]; exact hProj.2.2.2 hRv.2.2.2.2.2.2.2.2.1⟩)
      have hExRem0 : (PipeArb.fourStageArb.eval v.arbIn).2.1.2.1 = 0#1 := by
        rw [hA.2.2.2.2.2.1, hExC.2.2, hMemFlN0, hWbFlN0, hWbFlIt, hMemFlIt, hExC.1]; decide
      rw [hWbSt0, hM0, hMemSt0, hE1]
      rcases bv1_cases (PipeArb.fourStageArb.eval v.arbIn).2.1.2.2.2.1 with hES0 | hES1
      · rw [show (PipeArb.fourStageArb.eval v.arbIn).2.1.2.2.2.2.1 = 1#1 by
          rw [hA.2.2.2.2.2.2.2.1, hES0, hExRem0]; decide]; simp
      · rw [show (PipeArb.fourStageArb.eval v.arbIn).2.1.2.2.2.2.1 = 0#1 by
          rw [hA.2.2.2.2.2.2.2.1, hES1]; simp, hES1, hExRem0]; simp
  · rcases bv1_cases (PipeArb.fourStageArb.eval v.arbIn).2.2.1.2.2.2.1 with hMS0 | hMS1
    · have hMF1 : (PipeArb.fourStageArb.eval v.arbIn).2.2.1.2.2.2.2.1 = 1#1 := by
        rw [hA.2.2.2.2.1, hMS0, hMemRem0]; decide
      simp [hWbSt0, hWbExcV0, hM1, hMF1]
    · have hMF0 : (PipeArb.fourStageArb.eval v.arbIn).2.2.1.2.2.2.2.1 = 0#1 := by
        rw [hA.2.2.2.2.1, hMS1]; simp
      simp [hWbSt0, hM1, hMF0, hMS1, hMemRem0]

/-! ### 3D. Main Exported Theorems -/

/-- **Main Bare-M-Mode Preservation Theorem (`pipeGhostInv_preserve_bareMMode`):**
Directly on live `CoreBusStep`, preserves all `26` fields of `CoreBareMModeInv` AND
`env'.awPending = false` on non-trapping 32-bit RV32IM cycles (zero circular
`CoreCommitDispatchOk`). -/
theorem pipeGhostInv_preserve_bareMMode (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost)
    (hInv : PipeGhostInv img baseAddr s env g) (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hIbusNoSpur : icLdrValid (icLoader (cpuICache s.1)) = 0#1 → env.burstActive = false)
    (hDecRv32im : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      IsBareMModeRv32imInst inst ∧
      (btfnPredNextPc (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc inst).extractLsb' 0 2 =
        0#2)
    (hExNoCsrMgmt : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.isCsr = 0#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.memMgmt = 0#1)
    (hIcTagUniq' : ∀ (set : BitVec 7), icLdrFlushPending (icLoader (cpuICache s'.1)) = 0#1 →
      icacheSetFlushed (cpuICache s'.1) set → ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.icacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.icacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w2).mem set) = tag → w1 = w2)
    (hDcTagUniq' : ∀ (set : BitVec 7), dcacheSetFlushed (cpuDCache s'.1) set →
      ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.dcacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.dcacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w2).mem set) = tag → w1 = w2) :
    CoreBareMModeInv s' ∧ env'.awPending = false := by
  have hCoreStep := hStep.1; have hCpuEq := hCoreStep.1; let effIn := feedCoreBusEnv env inp
  obtain ⟨v⟩ := stepCpuAclk_pipeView s.1 (feedRamsToCpuAclk s.2 effIn)
  have hW := pipeGhostInv_step_wave123 hInv hNoRst hDbgIdle (fun h1 h2 => (hDecRv32im h1 h2).1) v
  have hCsrEv := v.hCsrMmu.1; have hCsrESt := v.hCsrMmu.2.1; have hCsrEWb := v.hCsrMmu.2.2.1
  have hMmuComb := v.hCsrMmu.2.2.2.1; have hMmuLSt := v.hCsrMmu.2.2.2.2.1
  have hMmuLSatp := v.hCsrMmu.2.2.2.2.2
  have hIbusCls := v.hW2.2.2.2.1; have hStitch := v.hW2.2.2.2.2.1; have hDec := v.hW2.2.2.2.2.2.1
  have hJmpWb := v.hJmp.2.2.1; have hJmpMem := v.hJmp.2.2.2.2.1
  have hJmpExPc := v.hJmp.2.2.2.2.2.1; have hJmpPredV := v.hJmp.2.2.2.2.2.2.1
  have hJmpPredPc := v.hJmp.2.2.2.2.2.2.2
  have hFetch := v.hW4a.1; have hFT2 := v.hW4a.2.1; have hFJmpV := v.hW4a.2.2.1
  have hFJmpPc := v.hW4a.2.2.2.1; have hW4d := v.hW4a.2.2.2.2
  have hDecomp := hW4d.1; have hDIc := hW4d.2.1; have hDFire := hW4d.2.2.2.2.1
  have hDJmpV := hW4d.2.2.2.2.2.1; have hDJmpPc := hW4d.2.2.2.2.2.2.1
  have hW4ds := hW4d.2.2.2.2.2.2.2
  have hDInV := hW4ds.1; have hDS1 := hW4ds.2.1; have hDS2 := hW4ds.2.2.1
  have hDS3 := hW4ds.2.2.2.1; have hDS4 := hW4ds.2.2.2.2.1; have hDS5 := hW4ds.2.2.2.2.2.1
  have hDS6 := hW4ds.2.2.2.2.2.2.1; have hStages := hW4ds.2.2.2.2.2.2.2.1
  have hStgF0 := hW4ds.2.2.2.2.2.2.2.2.2.1; have hRegFile := hW4ds.2.2.2.2.2.2.2.2.2.2
  have hCsrTrap := v.hW4b.1; have hCRst := v.hW4b.2.1; have hCSt := v.hW4b.2.2.1
  have hCEarly := v.hW4b.2.2.2.1; have hCMemBr := v.hW4b.2.2.2.2.1
  have hCDec := v.hW4b.2.2.2.2.2.1; have hCExe := v.hW4b.2.2.2.2.2.2.1
  have hW4m := v.hW4b.2.2.2.2.2.2.2
  have hMmuEq := hW4m.1; have hICache := hW4m.2.1; have hIcRst := hW4m.2.2.1
  have hIcSt := hW4m.2.2.2.1; have hIcTlb := hW4m.2.2.2.2.1; have hIcFl := hW4m.2.2.2.2.2.1
  have hIcS2Keep := hW4m.2.2.2.2.2.2.1; have hDCache := hW4m.2.2.2.2.2.2.2.1
  have hDcRst := hW4m.2.2.2.2.2.2.2.2.1; have hDcSt := hW4m.2.2.2.2.2.2.2.2.2.1
  have hDcFl := hW4m.2.2.2.2.2.2.2.2.2.2.1
  have hCoreInv' := coreStep_preserves_coreInvConcrete s s' effIn hInv.bareMMode.coreInv
    (bv32_extract01_of_extract02 _ hInv.bareMMode.pcRegAligned).1
    (fun h => absurd (hInv.bareMMode.decompThrow2Zero.symm.trans h) (by decide))
    hInv.bareMMode.aesMutex (congrArg Prod.fst hDbgIdle.1)
    (fun hIdle => env.ibusRsp_props.2.2.1 (hIbusNoSpur hIdle)) env.ibusRsp_props.2.1
    hIcTagUniq' hDcTagUniq' hCoreStep
  have hAes' := (coreStep_preserves_aesZknInv s s' effIn hInv.bareMMode.aesMutex hCoreStep).1
  have hMmu := mmu_bareMMode_bypass_and_ptwIdle (feedRamsToCpuAclk s.2 effIn).1 (cpuMmu s.1)
    v.mmuLIn v.mmuLate hMmuLSt
    (by rw [hMmuLSatp, hCsrEv]; change v.csrEIn.1.1.2.2.1.1 = 0#1
        rw [hCsrESt]; exact hInv.bareMMode.satpBare) hInv.bareMMode.ptwIdle
  have hJmpAl : v.jumpOut.1 = 1#1 → v.jumpOut.2.1.extractLsb' 0 2 = 0#2 := fun hJv => by
    have hJp := pipeStep_jumpArb_spec v; rw [hJp.2]
    rcases bv1_cases v.jumpIn.1.1 with h1 | h1
    · rw [h1, hW.arbJmp.2.2.2.2]; simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
      rcases bv1_cases v.jumpIn.2.2.1.1 with h3 | h3
      · rw [h3]; simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
        rcases bv1_cases v.jumpIn.2.2.2.1.1 with h4 | h4
        · rw [h4]; simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
          have h5 : v.jumpIn.2.2.2.2.1.1 = 1#1 := by
            have hOr := hJp.1; rw [hJv, h1, hW.arbJmp.2.2.2.2, h3, h4] at hOr
            simpa [bv1_zero_or] using hOr.symm
          rw [hJmpPredV, hW.stitchVal] at h5
          obtain ⟨hIn1, hPred1⟩ := (bv1_and_eq_one_iff _ _).mp h5
          obtain ⟨hS2, hHv, hInstEq, _, _⟩ := hW.inVOk hIn1
          have hInstEq' : v.stitch.2.2.2.2.2.2.2.1 = (cpuICache s.1).1.1 := hInstEq
          have hPredAl : (btfnPredNextPc (cpuDecomp s.1).1 (cpuICache s.1).1.1).extractLsb' 0 2 =
            0#2 := (hDecRv32im hS2 hHv).2
          rw [hJmpPredPc, hInstEq']; unfold btfnPredNextPc at hPredAl
          have hP1' : (Decode.Rv32DecodedRec.ofQ
              (DecodeSpecs.rv32DecodeEval (cpuICache s.1).1.1)).ctrl.predBranched = 1#1 := by
            change (Decode.Rv32DecodedRec.ofQ
              (Decode.rv32Decode.eval (cpuICache s.1).1.1)).ctrl.predBranched = 1#1
            rw [← hInstEq', ← hDec]; exact hPred1
          simp only [hP1', ↓reduceIte] at hPredAl
          have hBrEq : (asBv2 v.dec.2.2.2.1.2.2.1 == BranchCtrl.jal.toQ) = decide
              ((Decode.Rv32DecodedRec.ofQ
                (DecodeSpecs.rv32DecodeEval (cpuICache s.1).1.1)).ctrl.branchCtrl = .jal) := by
            rw [show v.dec = DecodeSpecs.rv32DecodeEval (cpuICache s.1).1.1 by
              rw [hDec, hInstEq']; rfl]
            exact (show ∀ x : BitVec 2,
              (x == BranchCtrl.jal.toQ) = decide (BranchCtrl.ofQ x = .jal) by decide) _
          rw [hBrEq]; by_cases hJ : (Decode.Rv32DecodedRec.ofQ
              (DecodeSpecs.rv32DecodeEval (cpuICache s.1).1.1)).ctrl.branchCtrl = .jal <;>
            simp [hJ] at hPredAl ⊢ <;> exact hPredAl
        · rw [h4, hJmpExPc]; exact hInv.bareMMode.decodePcAligned
      · rw [h3]; simp only [↓reduceIte]
        have hM1 := (bv1_and_eq_one_iff _ _).mp (by rw [hJmpMem] at h3; exact h3)
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hInv.memPresence.mpr hM1.1)
        have hMs := hInv.stageSpec.memSpec m hm
        have hBrPc : BitVec.cast (by decide : 31 + 1 = 32)
            ((cpuStages s.1).2.1.2.2.2.2.2.2.2.2.2.1 ++ 0#1) = m.nextPc :=
          hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hM1.2
        rw [hJmpMem]; dsimp only; rw [hBrPc]; exact hMs.nextPcAligned
    · rw [h1]; simp only [↓reduceIte]
      have hWb1 : (cpuStages s.1).2.2.1.1 = 1#1 := by
        rw [hJmpWb] at h1; rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1'
        · exfalso; rw [v.hWbCommit.2] at h1
          exact absurd (((wbCommit_eval_props _).2.1 h0).1.symm.trans h1) (by decide)
        · exact h1'
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hWb1)
      have hWpc : (cpuStages s.1).2.2.1.2.1 = w.pc := (hInv.stageSpec.wbSpec w hw).pcMatch
      rw [hJmpWb]; dsimp only; rw [hWpc]; exact (hInv.stageSpec.wbSpec w hw).pcAligned
  have hFt := fetchNext_bareMMode_preserve (cpuFetch s.1) (feedRamsToCpuAclk s.2 effIn).2.1 v.fIn
    hInv.bareMMode.pcRegAligned hInv.bareMMode.s2PcAligned
    (hFT2.trans hInv.bareMMode.decompThrow2Zero)
    (fun hJv => by rw [hFJmpPc]; exact hJmpAl (hFJmpV ▸ hJv))
  have hDecP := decompNext_bareMMode_preserve (cpuDecomp s.1) (feedRamsToCpuAclk s.2 effIn).2.1
    v.dIn v.stitch ((cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1) v.ibusCls.2.2.2.1
    (cpuICache s.1).1.1 (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.2.2.1
    hInv.bareMMode.decompBufZero hInv.bareMMode.decompThrow2Zero hInv.bareMMode.decodePcAligned
    (bv32_extract01_of_extract02 _ hInv.bareMMode.s2PcAligned).2
    (by have hF : (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.1 = 0#3 := hDbgIdle.2.1
        have hI : (feedRamsToCpuAclk s.2 effIn).2.2.2.2.2.2.1.2.2.1.2.1 = 0#1 := hDbgIdle.2.2
        rw [hStitch, hF, hI])
    ⟨hDIc, hDInV, hDS1, hDS2, hDS3, hDS4, hDS5, hDS6⟩
    (fun hIn1 => (hDecRv32im (hW.inVOk hIn1).1 (hW.inVOk hIn1).2.1).1.1)
    (fun hFire => by
      rw [hDFire, v.hArb.1, (fourStageArb_eval_props v.arbIn).2.2.2.2.2.2.2.2.2.2,
        v.hArb.2.2.2.2.1, hW.stitchVal] at hFire; exact ((bv1_and_eq_one_iff _ _).mp hFire).1)
    (fun hJv => by rw [hDJmpPc]; exact hJmpAl (hDJmpV ▸ hJv))
  have hCsrWr0 : csrWrFireOf v.csrNextIn = 0#1 := by
    unfold csrWrFireOf; rw [hCExe]; rcases bv1_cases (cpuStages s.1).1.1 with h0 | h1
    · rw [h0]; simp
    · change (_ &&& (_ &&&
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.isCsr &&& _))) = 0#1
      rw [(hExNoCsrMgmt h1).1]; simp
  have hCsr := csrTrapNext_bareMMode_preserve v.csrNextIn v.csrEIn
    (hCRst.trans hW.effRst0) (hCEarly.trans hCsrEv) (hCsrESt.trans hCSt.symm)
    (by rw [hCSt]; exact hInv.bareMMode.privMachine) (by rw [hCSt]; exact hInv.bareMMode.satpBare)
    (by rw [hCSt]; exact hInv.bareMMode.mieZero) (by rw [hCSt]; exact hInv.bareMMode.sieZero)
    (by rw [hCSt]; exact hInv.bareMMode.hadExcZero)
    (by rw [hCSt]; exact hInv.bareMMode.excValidsZero)
    (by rw [hCSt]; exact hInv.bareMMode.pendingIrqZero)
    (by cases hWG : g.wbG with
        | none => exact Or.inl (by rw [hCsrEWb]; exact stage_valid_zero_of_none hInv.wbPresence hWG)
        | some w => exact Or.inr (by rw [hCsrEWb]; exact (hInv.stageSpec.wbSpec w hWG).ctrlMatch.1))
    (by rw [← hCsrEv]; exact hW.wbDcExc0) hCsrWr0
    (fun _ => by
      rw [hCDec]; refine ⟨?_, ?_⟩
      · have hIb := hW.ibusExc0; rw [hIbusCls] at hIb
        change ((cpuFetch s.1).2.2.2.2.1 &&& (BitVec.ofBool (v.icRes.2.2.2.2.2.1 == 0#1) &&&
          (v.icRes.2.2.2.2.2.2.1 |||
            (v.icRes.2.2.2.2.1 &&& BitVec.ofBool (v.icRes.2.2.2.1 == 0#1))))) = 0#1
        rw [BitVec.and_comm v.icRes.2.2.2.2.1]; exact hIb
      · rw [hW.stitchVal]; rcases bv1_cases v.ibusCls.2.2.2.1 with h0 | h1
        · rw [h0]; simp [bv1_one_or]
        · rw [h1, (hW.inVOk h1).2.2.2.1]; simp)
    (fun hNoMemBr => by
      rw [hCExe]; rcases bv1_cases (cpuStages s.1).1.1 with h0 | h1; exact Or.inl h0
      right; obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hInv.exPresence.mpr h1)
      have hNS : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
          ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
        rw [hCMemBr] at hNoMemBr; rcases bv1_cases (cpuStages s.1).2.1.1 with hm0 | hm1
        · simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hm0]
        · rw [hm1, bv1_one_and] at hNoMemBr
          simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hm1, hNoMemBr]
      have hEs := hInv.stageSpec.exSpec e he; rw [hNS] at hEs
      have hRv := (hEs.nonSpecMatch rfl).2.2.2.2.1; have hCtrl := hEs.stageMatch.2.2.2.1
      have hProj := mkDecExCtrl_bare_proj (DecodeSpecs.rv32DecodeEval e.inst).2.2.2.1
      exact ⟨by change (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.isCsr = 0#1
                rw [hCtrl, hProj.2.1]; exact hRv.2.2.1,
        by change (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.envCtrl =
             EnvCtrl.none.toQ; rw [hCtrl]; exact hProj.2.2.2 hRv.2.2.2.2.2.2.2.2.1⟩)
  have hIcFl0 : v.icFlush = 0#1 := by
    rcases bv1_cases v.ibusCls.2.2.2.1 with h0 | h1
    · exact hW.icFl0OfIn0 h0
    · exact (hW.inVOk h1).2.2.2.2
  have hIc := icacheNext_bareMMode_preserve v.icIn (hIcRst.trans hW.effRst0)
    (by rw [hIcSt]; exact hInv.bareMMode.icFlushPendZero)
    (by rw [hIcSt]; exact hInv.bareMMode.icFlushDone) (hIcFl.trans hIcFl0)
    (by rw [hIcTlb, hMmuComb]; exact ⟨hMmu.2.1, hMmu.1, hMmu.2.2.1, hMmu.2.2.2.1⟩)
  have hDc := dcacheNext_bareMMode_preserve v.dcIn (hDcRst.trans hW.effRst0)
    (by rw [hDcSt]; exact hInv.bareMMode.dcFlushWaitDoneZero)
    (by rw [hDcSt]; exact hInv.bareMMode.dcFlushStartZero)
    (by rw [hDcSt]; exact hInv.bareMMode.dcFlushDone)
    (by rw [hDcFl]; rcases bv1_cases (cpuStages s.1).1.1 with h0 | h1; · rw [h0]; simp
        · have hMg0 : (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 :=
            (hExNoCsrMgmt h1).2; rw [h1, hMg0]; simp)
  have hAxiEnv := pipeStep_axiAndEnv_exact hInv hStep hNoRst v
  exact ⟨
    { coreInv := hCoreInv', aesMutex := hAes',
      bootX0ClrZero := by rw [hCpuEq, hRegFile]; exact hW.effRst0,
      fetchBooted := by rw [hCpuEq, hFetch, hW.effRst0]; exact hFt.1,
      privMachine := by rw [hCpuEq, hCsrTrap]; exact hCsr.1,
      satpBare := by rw [hCpuEq, hCsrTrap]; exact hCsr.2.1,
      mieZero := by rw [hCpuEq, hCsrTrap]; exact hCsr.2.2.1,
      sieZero := by rw [hCpuEq, hCsrTrap]; exact hCsr.2.2.2.1,
      hadExcZero := by rw [hCpuEq, hCsrTrap]; exact hCsr.2.2.2.2.1,
      excValidsZero := by rw [hCpuEq, hCsrTrap]; exact hCsr.2.2.2.2.2.1,
      pendingIrqZero := by rw [hCpuEq, hCsrTrap]; exact hCsr.2.2.2.2.2.2,
      decompBufZero := by rw [hCpuEq, hDecomp, hW.effRst0]; exact hDecP.1,
      decompThrow2Zero := by rw [hCpuEq, hDecomp, hW.effRst0]; exact hDecP.2.1,
      pcRegAligned := by rw [hCpuEq, hFetch, hW.effRst0]; exact hFt.2.1,
      s2PcAligned := by rw [hCpuEq, hFetch, hW.effRst0]; exact hFt.2.2,
      decodePcAligned := by rw [hCpuEq, hDecomp, hW.effRst0]; exact hDecP.2.2.1,
      dcFlushWaitDoneZero := by rw [hCpuEq, hDCache]; exact hDc.1,
      dcFlushStartZero := by rw [hCpuEq, hDCache]; exact hDc.2.1,
      dcFlushDone := by rw [hCpuEq, hDCache]; exact hDc.2.2,
      icFlushPendZero := by rw [hCpuEq, hICache]; exact hIc.1,
      icFlushDone := by rw [hCpuEq, hICache]; exact hIc.2.1,
      icFlushReadyPrevOne := by rw [hCpuEq, hICache]; exact hIc.2.2.1,
      ptwIdle := by rw [hCpuEq, hMmuEq, hMmuComb]; exact hMmu.2.2.2.2.2.2.2.2,
      ptwShareZero := by
        rw [hCpuEq, hStages]
        exact stageRegsNext_ptwShare_zero_preserved _ (cpuStages s.1) _ v.stgDp
          hInv.bareMMode.ptwShareZero (hStgF0 (by rw [hMmuComb]; exact hMmu.2.2.2.2.2.2.2.1)),
      dbusForkEnOne := ⟨hAxiEnv.1, hAxiEnv.2.1⟩,
      icDecTlbBypass := fun hS2' => by
        rw [hCpuEq, hICache]; apply hIc.2.2.2; rw [hCpuEq] at hS2'
        rcases hIcS2Keep hW.effRst0 hS2' with h0 | hOld; · exact Or.inl h0
        · right; rw [hIcSt]; exact hInv.bareMMode.icDecTlbBypass hOld },
    hAxiEnv.2.2.1⟩

/-- **Main WriteBack Retirement Theorem (`wb_commit_updates_arch_of_pipeGhostInv`):**
On ANY cycle of `CoreBusStep` where `wb.valid = 1` retires (`(coreWbCommit s.1).fire = 1#1`),
live `RegFile` + `DataCache` + `DbusAxi` + `Bao1xBusEnvState` + `absPc` advance
`(archReg0, archMem0, absPc)` by **EXACTLY** `InstExecMatchesDatapath` on `wbG`! -/
theorem wb_commit_updates_arch_of_pipeGhostInv (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost) (w : StageGhostEntry)
    (hInv : PipeGhostInv img baseAddr s env g) (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hWbG : g.wbG = some w) (hCommit : qget((coreWbCommit s.1) .fire) = 1#1)
    (hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
    (hHadExc' : qget((cpuCsrTrap s'.1) .micro.excPipe.hadException) = 0#1)
    (hExcValids' : qget((cpuCsrTrap s'.1) .micro.excPipe.excValids) = 0#4) :
    InstExecMatchesDatapath w.pc w.inst g.archReg0 g.archMem0 w.rd w.wbData w.nextPc
      (w.applyMem g.archMem0) ∧
    qvecGet (cpuRegFile s'.1).2.2.1 = regFileWrite g.archReg0 w.rd w.wbData ∧
    applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem = w.applyMem g.archMem0 ∧
    absPc s'.1 = w.nextPc := by
  have hCpuEq := hStep.1.1; let effIn := feedCoreBusEnv env inp
  obtain ⟨v⟩ := stepCpuAclk_pipeView s.1 (feedRamsToCpuAclk s.2 effIn)
  have hW := pipeGhostInv_step_wave123 hInv hNoRst hDbgIdle hDecNoExc v
  have hWs := hInv.stageSpec.wbSpec w hWbG
  have hWbV1 : (cpuStages s.1).2.2.1.1 = 1#1 := hInv.wbPresence.mp (by simp [hWbG])
  have hWbOut := v.hW2.2.2.2.2.2.2.2
  have hRegFile := v.hW4a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hFire1 : v.wbCommit.1 = 1#1 := v.hWbCommit.1.symm ▸ hCommit
  have hCP := (wbCommit_eval_props _).1 (v.hWbCommit.2 ▸ hFire1)
  have hRedo0 : v.wbCommit.2.1 = 0#1 := v.hWbCommit.2.symm ▸ hCP.2.1
  have hStuck0 : v.wbCommit.2.2.2.1 = 0#1 := v.hWbCommit.2.symm ▸ hCP.2.2.2
  have hPtwWb0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := hInv.bareMMode.ptwShareZero.2
  have hAxiEnv := pipeStep_axiAndEnv_exact hInv hStep hNoRst v
  have hRegsOfWb : (w.ctrl.rfWe = 1#1 → v.wbOut.1 = w.wbData) → v.wbOut.2.2.2.2.1 = w.ctrl.rfWe →
      qvecGet (cpuRegFile s'.1).2.2.1 = regFileWrite g.archReg0 w.rd w.wbData := fun hFin hFi => by
    rw [hCpuEq, hRegFile, hFi, hInv.archReg0Eq]; dsimp only [StageGhostEntry.rd]
    rcases bv1_cases w.ctrl.rfWe with hWe0 | hWe1
    · rw [hWe0]; simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, regFileWrite_x0]
      exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hInv.bareMMode.bootX0ClrZero
    · have hRdEq : (cpuStages s.1).2.2.1.2.2.1.2.2.1 = w.inst.extractLsb' 7 5 := hWs.rdMatch
      have hRdNz : (cpuStages s.1).2.2.1.2.2.1.2.2.1 ≠ 0#5 :=
        hInv.bareMMode.coreInv.2.1.2.2.1 hWbV1 (hWs.ctrlMatch.2.2.2.2.2.2.trans hWe1)
      rw [hWe1, hFin hWe1]; simp only [↓reduceIte]
      rw [regFileNext_regs_fire_ne_zero (cpuRegFile s.1) _ _ _ hInv.bareMMode.bootX0ClrZero hRdNz]
      funext r; dsimp only [regFileWrite]; simp only [hRdEq]
  have hMemEq : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = w.ctrl.memEn := hWs.ctrlMatch.2.2.2.1
  have hRegAndMem : qvecGet (cpuRegFile s'.1).2.2.1 = regFileWrite g.archReg0 w.rd w.wbData ∧
      applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem = w.applyMem g.archMem0 := by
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
    rcases bv1_cases w.ctrl.memEn with hMem0 | hMem1
    · have hStF : w.isStore = false := by simp [hWs.isStoreDef, hMem0]
      have hDcV0 : v.dcWbValid = 0#1 := by rw [v.hW1.2.2.1, hMemEq, hMem0, hPtwWb0]; simp
      have hCmdV0 : v.dcComb.2.1.1 = 0#1 := by
        rw [v.hW1.2.2.2]; exact (dcacheWbComb_invalid_spec _ hDcV0).1
      refine ⟨?_, by rw [hAxiEnv.2.2.2, hCmdV0]; simp [StageGhostEntry.applyMem, hStF]⟩
      rcases bv1_cases w.ctrl.isMul with hMul0 | hMul1
      · have hAlu := wbStageComb_alu_spec wbIn hWbV1 hWs.ctrlMatch.2.1
          (hWs.ctrlMatch.2.2.1.trans hMul0) (hMemEq.trans hMem0) hPtwWb0
        exact hRegsOfWb (fun _ => by
            rw [show v.wbOut = evalQFns RegFile.wbStageCombFn wbIn from hWbOut, hAlu.1]
            exact hWs.aluDataMatch hMem0 hMul0)
          (by rw [show v.wbOut = evalQFns RegFile.wbStageCombFn wbIn from hWbOut, hAlu.2]
              exact hWs.ctrlMatch.2.2.2.2.2.2)
      · have hMul := wbStageComb_mul_spec wbIn hWbV1 hWs.ctrlMatch.2.1
          (hWs.ctrlMatch.2.2.1.trans hMul1) (hMemEq.trans hMem0) hPtwWb0
        have hF3Lo : (cpuStages s.1).2.2.1.2.2.1.2.1.extractLsb' 0 2 = w.inst.extractLsb' 12 2 := by
          rw [show (cpuStages s.1).2.2.1.2.2.1.2.1 = w.inst.extractLsb' 12 3 from hWs.funct3Match]
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, Nat.lt_trans hi (by decide : 2 < 3)]
        exact hRegsOfWb (fun _ => by
            rw [show v.wbOut = evalQFns RegFile.wbStageCombFn wbIn from hWbOut, hMul.1]
            dsimp only [wbIn]; rw [hF3Lo]; exact (hWs.mulDataMatch hMul1).2)
          (by rw [show v.wbOut = evalQFns RegFile.wbStageCombFn wbIn from hWbOut, hMul.2]
              exact hWs.ctrlMatch.2.2.2.2.2.2)
    · have hMs := hWs.memStageBMatch hMem1; have hDc := pipeStep_wbMem_dcacheSpec hWs v hWbV1 hMem1
      have hCP2 := (wbCommit_eval_props ((cpuStages s.1).2.2.1.1,
        (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1, (cpuStages s.1).2.2.2.1.2.1,
        (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.1,
        v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1,
        v.dcComb.1.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.1, ())).2.2.2.1 hWbV1
        (hMemEq.trans hMem1) hDc.2.2.1 hDc.1 hDc.2.1
      have hDcRedo0 := hCP2.2.2.1 (v.hWbCommit.2 ▸ hRedo0)
      have hDcHalt0 := hCP2.2.2.2 (v.hWbCommit.2 ▸ hStuck0)
      rcases bv1_cases w.ctrl.memWr with hWr0 | hWr1
      · have hStF : w.isStore = false := by simp [hWs.isStoreDef, hMem1, hWr0]
        have hLd := hDc.2.2.2.2.2 hWr0
        have hLdWb := wbStageComb_load_spec wbIn hWbV1 hWs.ctrlMatch.2.1
          (hWs.ctrlMatch.2.2.1.trans hMs.1) (hMemEq.trans hMem1) (hWs.ctrlMatch.2.2.2.2.1 hMem1)
        have hWbDataEq : Lsu.lsuLoadFormatMod.eval (g.archMem0.readWord32 (wordAlign32 w.storeAddr),
            w.storeAddr.extractLsb' 0 2, w.inst.extractLsb' 12 3, ()) = w.wbData := by
          have hEx := hWs.execMatch.2; dsimp only [InstExecMatchesDatapath] at hEx
          have hM1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn =
            1#1 := hMem1
          have hW0' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memWr =
            0#1 := hWr0
          simp only [hM1', hW0', show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hEx
          have hAddrEq : w.storeAddr = (evalQFns AluBranchShift.srcPluginFn (0#1,
              g.archReg0 ⟨(w.inst.extractLsb' 15 5).toNat, (w.inst.extractLsb' 15 5).isLt⟩,
              g.archReg0 ⟨(w.inst.extractLsb' 20 5).toNat, (w.inst.extractLsb' 20 5).isLt⟩,
              w.pc, w.inst.extractLsb' 7 25, w.ctrl.src1Ctrl.toQ, w.ctrl.src2Ctrl.toQ,
              w.ctrl.src2ForceZero, w.ctrl.srcLessUns, w.ctrl.srcUseSubLess, ())).2.2.1 := by
            rw [← hWs.rs1Match, ← hWs.rs2Match]; exact hMs.2.1
          rw [hAddrEq]; exact hEx.2.2.2.2.1.symm
        have hRfD : (cpuStages s.1).2.2.1.2.2.2.2.1 = w.storeAddr := hMs.2.2.1
        have hF3 : (cpuStages s.1).2.2.1.2.2.1.2.1 = w.inst.extractLsb' 12 3 := hWs.funct3Match
        exact ⟨hRegsOfWb (fun _ => by
            rw [show v.wbOut = evalQFns RegFile.wbStageCombFn wbIn from hWbOut, hLdWb.1]
            dsimp only [wbIn]
            rw [hLd.2 hDcHalt0 hDcRedo0, hRfD, hF3]; exact hWbDataEq)
          (by rw [show v.wbOut = evalQFns RegFile.wbStageCombFn wbIn from hWbOut,
                hLdWb.2 hDcRedo0 hDc.2.2.1 hDc.1 hDc.2.1 hDcHalt0]
              exact hWs.ctrlMatch.2.2.2.2.2.2),
          by rw [hAxiEnv.2.2.2, hLd.1]; simp [StageGhostEntry.applyMem, hStF]⟩
      · have hStT : w.isStore = true := by rw [hWs.isStoreDef, hMem1, hWr1]; decide
        have hStSpec := hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hWr1; have hSt := hDc.2.2.2.2.1 hWr1
        have hCmdRdy1 : qget(v.axiOut.cmdReady) = 1#1 := by
          have hH := hSt.2.2.2.2.2.1; rw [hDcHalt0] at hH
          rcases bv1_cases qget(v.axiOut.cmdReady) with h0 | h1
          · rw [h0] at hH; exact absurd hH (by decide)
          · exact h1
        have hWbFire0 : v.wbOut.2.2.2.2.1 = 0#1 := by
          rw [hWbOut]; exact wbStageComb_noFire_of_invalid_or_noWe _
            (Or.inr (hWs.ctrlMatch.2.2.2.2.2.2.trans hStSpec.1))
        exact ⟨hRegsOfWb (fun h1 => absurd (hStSpec.1.symm.trans h1) (by decide))
            (hWbFire0.trans hStSpec.1.symm),
          by rw [hAxiEnv.2.2.2, hCmdRdy1, hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1]
             simp [StageGhostEntry.applyMem, hStT]⟩
  have hAbsNext : absPc s'.1 = w.nextPc := by
    rw [pipeStep_absPc_from_nonWb hInv hCpuEq v hW hRedo0 hStuck0 hHadExc' hExcValids']
    have hWbToNext := hInv.stageSpec.pcChain.wbToNext w hWbG
    cases hMG : g.memG with
    | some m =>
      rw [hMG] at hWbToNext
      have hM1 : (cpuStages s.1).2.1.1 = 1#1 := hInv.memPresence.mp (by simp [hMG])
      simp only [hM1, ↓reduceIte]; exact (hInv.stageSpec.memSpec m hMG).stageMatch.1.trans hWbToNext
    | none =>
      rw [hMG] at hWbToNext
      have hM0 : (cpuStages s.1).2.1.1 = 0#1 := stage_valid_zero_of_none hInv.memPresence hMG
      simp only [hM0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
      cases hEG : g.exG with
      | some e =>
        rw [hEG] at hWbToNext
        have hE1 : (cpuStages s.1).1.1 = 1#1 := hInv.exPresence.mp (by simp [hEG])
        simp only [hE1, ↓reduceIte]
        exact (hInv.stageSpec.exSpec e hEG).stageMatch.1.trans hWbToNext
      | none =>
        rw [hEG] at hWbToNext
        have hE0 : (cpuStages s.1).1.1 = 0#1 := stage_valid_zero_of_none hInv.exPresence hEG
        simp only [hE0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]; exact hWbToNext
  exact ⟨hWs.execMatch, hRegAndMem.1, hRegAndMem.2, hAbsNext⟩

/-- **Main WriteBack Stutter Theorem (`wb_stutter_preserves_arch_of_pipeGhostInv`):**
On ANY cycle of `CoreBusStep` where `wb` does not commit (`(coreWbCommit s.1).fire = 0#1`),
`(archReg0, archMem0, absPc)` is strictly unchanged! -/
theorem wb_stutter_preserves_arch_of_pipeGhostInv (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost)
    (hInv : PipeGhostInv img baseAddr s env g) (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hStutter : qget((coreWbCommit s.1) .fire) = 0#1)
    (hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
    (hHadExc' : qget((cpuCsrTrap s'.1) .micro.excPipe.hadException) = 0#1)
    (hExcValids' : qget((cpuCsrTrap s'.1) .micro.excPipe.excValids) = 0#4) :
    qvecGet (cpuRegFile s'.1).2.2.1 = g.archReg0 ∧
    applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem = g.archMem0 ∧
    absPc s'.1 = absPc s.1 := by
  have hCpuEq := hStep.1.1; let effIn := feedCoreBusEnv env inp
  obtain ⟨v⟩ := stepCpuAclk_pipeView s.1 (feedRamsToCpuAclk s.2 effIn)
  have hW := pipeGhostInv_step_wave123 hInv hNoRst hDbgIdle hDecNoExc v
  have hWbOut := v.hW2.2.2.2.2.2.2.2
  have hW4 := v.hW4a.2.2.2.2
  have hDecomp := hW4.1; have hDRem := hW4.2.2.2.1
  have hDJmpV := hW4.2.2.2.2.2.1; have hDJmpPc := hW4.2.2.2.2.2.2.1
  have hW4s := hW4.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStages := hW4s.1; have hStgDpPc := hW4s.2.1; have hRegFile := hW4s.2.2.2
  have hFire0 : v.wbCommit.1 = 0#1 := v.hWbCommit.1.symm ▸ hStutter
  have hPtwWb0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := hInv.bareMMode.ptwShareZero.2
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
  have hWbFire0 : v.wbOut.2.2.2.2.1 = 0#1 := by
    rw [show v.wbOut = evalQFns RegFile.wbStageCombFn wbIn from hWbOut,
      wbStageComb_fire_eq_rfWe_and_commit wbIn (cpuStages s.1).2.2.1.2.2.2.1.1]
    dsimp only [wbIn]; rw [← v.hWbCommit.2, hFire0]; simp
  have hRegsEq : qvecGet (cpuRegFile s'.1).2.2.1 = g.archReg0 := by
    rw [hCpuEq, hRegFile, hWbFire0, hInv.archReg0Eq]
    exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hInv.bareMMode.bootX0ClrZero
  have hAxiEnv := pipeStep_axiAndEnv_exact hInv hStep hNoRst v
  have hNoWrAccept : ¬(qget(v.axiOut.cmdReady) = 1#1 ∧ v.dcComb.2.1.1 = 1#1 ∧
      v.dcComb.2.1.2.1 = 1#1) := by
    rintro ⟨hRdy, hV1, hWr1⟩
    cases hWG : g.wbG with
    | none =>
      have hW0 : (cpuStages s.1).2.2.1.1 = 0#1 := stage_valid_zero_of_none hInv.wbPresence hWG
      have hDcV0 : v.dcWbValid = 0#1 := by rw [v.hW1.2.2.1, hW0, hPtwWb0]; simp
      have h0 : v.dcComb.2.1.1 = 0#1 := by
        rw [v.hW1.2.2.2]; exact (dcacheWbComb_invalid_spec _ hDcV0).1
      exact absurd (h0.symm.trans hV1) (by decide)
    | some w =>
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := hInv.wbPresence.mp (by simp [hWG])
      have hWs := hInv.stageSpec.wbSpec w hWG
      have hMemEq : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = w.ctrl.memEn := hWs.ctrlMatch.2.2.2.1
      rcases bv1_cases w.ctrl.memEn with hMem0 | hMem1
      · have hDcV0 : v.dcWbValid = 0#1 := by rw [v.hW1.2.2.1, hMemEq, hMem0, hPtwWb0]; simp
        have h0 : v.dcComb.2.1.1 = 0#1 := by
          rw [v.hW1.2.2.2]; exact (dcacheWbComb_invalid_spec _ hDcV0).1
        exact absurd (h0.symm.trans hV1) (by decide)
      · have hDc := pipeStep_wbMem_dcacheSpec hWs v hW1 hMem1
        rcases bv1_cases w.ctrl.memWr with hW0 | hW1'
        · exact absurd ((hDc.2.2.2.2.2 hW0).1.symm.trans hWr1) (by decide)
        · have hSt := hDc.2.2.2.2.1 hW1'
          have hHalt0 : v.dcComb.1.2.2.2.1 = 0#1 := by rw [hSt.2.2.2.2.2.1, hRdy]; decide
          have hF1 : v.wbCommit.1 = 1#1 := by
            rw [v.hWbCommit.2]
            exact ((wbCommit_eval_props ((cpuStages s.1).2.2.1.1,
              (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1, (cpuStages s.1).2.2.2.1.2.1,
              (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.1,
              v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1,
              v.dcComb.1.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.1, ())).2.2.2.1 hW1
              (hMemEq.trans hMem1) hDc.2.2.1 hDc.1 hDc.2.1).2.1 hSt.2.2.2.2.2.2 hHalt0
          exact absurd (hF1.symm.trans hFire0) (by decide)
  have hAbsEq : absPc s'.1 = absPc s.1 := by
    rcases bv1_cases (cpuStages s.1).2.2.1.1 with hW0 | hW1
    · have hRedo0 : v.wbCommit.2.1 = 0#1 := by
        rw [v.hWbCommit.2]; exact ((wbCommit_eval_props _).2.1 hW0).1
      have hStuck0 : v.wbCommit.2.2.2.1 = 0#1 := by
        rw [v.hWbCommit.2]; exact ((wbCommit_eval_props _).2.1 hW0).2.2 hPtwWb0
      rw [pipeStep_absPc_from_nonWb hInv hCpuEq v hW hRedo0 hStuck0 hHadExc' hExcValids',
        absPc_of_bareMMode s hInv.bareMMode]
      have hStageW0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 := hW0
      simp only [hStageW0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]; rfl
    · let mkArbCtrl (ao : PipeArb.FourStageArbOut.interp) : StageRegs.StageArbCtrl.interp :=
        (v.stitch.2.2.2.2.2.1, ao.1.2.2.2.2.1, ao.2.1.2.2.2.1, ao.2.1.2.2.2.2.1, ao.2.1.2.1,
         ao.2.2.1.2.2.2.1, ao.2.2.1.2.2.2.2.1, ao.2.2.1.2.1, ao.2.2.2.1.2.2.2.1, ao.2.2.2.1.2.1,
         BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
           ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1), ())
      have hStages' : cpuStages (cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 effIn)).1 =
          (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
            ((feedRamsToCpuAclk s.2 effIn).1,
             mkArbCtrl (PipeArb.fourStageArb.eval v.arbIn), v.stgDp, ())).1 :=
        hStages.trans (congrArg (fun ao => (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
          ((feedRamsToCpuAclk s.2 effIn).1, mkArbCtrl ao, v.stgDp, ())).1) v.hArb.1)
      rw [absPc_of_zeroExc s'.1 hHadExc' hExcValids', absPc_of_bareMMode s hInv.bareMMode,
        hCpuEq, hStages', hDecomp, hW.effRst0]
      have hNxt := stageRegs_decomp_next_pc_vals (cpuStages s.1) (cpuDecomp s.1)
        (feedRamsToCpuAclk s.2 effIn).2.1
        (mkArbCtrl (PipeArb.fourStageArb.eval v.arbIn)) v.stgDp v.dIn hStgDpPc
      rw [hNxt.1, hNxt.2.1, hNxt.2.2.1, hNxt.2.2.2.1, hNxt.2.2.2.2.1, hNxt.2.2.2.2.2.1,
        hNxt.2.2.2.2.2.2]
      dsimp only [mkArbCtrl]
      have hA := fourStageArb_eval_props v.arbIn
      have hStageW1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 1#1 := hW1
      simp only [hStageW1, ↓reduceIte]
      rcases bv1_cases v.wbCommit.2.1 with hRedo0 | hRedo1
      · have hStuck1 : v.wbCommit.2.2.2.1 = 1#1 := by
          rcases (wbCommit_eval_props _).2.2.2.2 hW1 (v.hWbCommit.2 ▸ hFire0)
            (v.hWbCommit.2 ▸ hW.wbBusExc0) with hR1 | hS1
          · exact absurd ((v.hWbCommit.2.symm ▸ hR1).symm.trans hRedo0) (by decide)
          · exact v.hWbCommit.2.symm ▸ hS1
        have hWbSt1 : (PipeArb.fourStageArb.eval v.arbIn).2.2.2.1.2.2.2.1 = 1#1 := by
          rw [hA.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.1, hStuck1]; simp [bv1_one_or]
        have hWbRem0 : (PipeArb.fourStageArb.eval v.arbIn).2.2.2.1.2.1 = 0#1 := by
          rw [hA.2.1, hW.arbJmp.2.2.2.1, hRedo0, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide
        rw [hWbSt1, hWbRem0, hW1]
        simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.WbStageRec.ofQ]
      · have hWbFlN1 : v.arbIn.2.2.2.2.1.2.2.2.2.1 = 1#1 := hW.arbJmp.2.2.1.trans hRedo1
        have hWbRem1 : (PipeArb.fourStageArb.eval v.arbIn).2.2.2.1.2.1 = 1#1 := by
          rw [hA.2.1, hW.arbJmp.2.2.2.1, hRedo1]; simp [bv1_one_or]
        have hMemRem1 : (PipeArb.fourStageArb.eval v.arbIn).2.2.1.2.1 = 1#1 := by
          rw [hA.2.2.1, hWbFlN1]; simp [bv1_one_or, bv1_or_one]
        have hExRem1 : (PipeArb.fourStageArb.eval v.arbIn).2.1.2.1 = 1#1 := by
          rw [hA.2.2.2.2.2.1, hWbFlN1]; simp [bv1_one_or, bv1_or_one]
        have hDecRem1 : (PipeArb.fourStageArb.eval v.arbIn).1.2.1 = 1#1 := by
          rw [hA.2.2.2.2.2.2.2.2.1, hWbFlN1]; simp [bv1_one_or, bv1_or_one]
        have hMM0 : (PipeArb.fourStageArb.eval v.arbIn).2.2.1.2.2.2.2.1 = 0#1 := by
          rw [hA.2.2.2.2.1, hMemRem1]; simp
        have hEM0 : (PipeArb.fourStageArb.eval v.arbIn).2.1.2.2.2.2.1 = 0#1 := by
          rw [hA.2.2.2.2.2.2.2.1, hExRem1]; simp
        have hDM0 : (PipeArb.fourStageArb.eval v.arbIn).1.2.2.2.2.1 = 0#1 := by
          rw [hA.2.2.2.2.2.2.2.2.2.1, hDecRem1]; simp
        have hClr : ∀ s0 p m r v0 : BitVec 1, m = 0#1 → r = 1#1 →
            (if (s0 == 0#1) = true then p &&& m else BitVec.ofBool (r == 0#1) &&& v0) = 0#1 := by
          intro s0 p m r v0 hm hr; subst hm; subst hr; rcases bv1_cases s0 with rfl | rfl <;> simp
        have hJp := pipeStep_jumpArb_spec v
        rw [hClr _ _ _ _ _ hMM0 hWbRem1, hClr _ _ _ _ _ hEM0 hMemRem1, hClr _ _ _ _ _ hDM0 hExRem1,
          hDJmpV, hDJmpPc, hDRem, v.hArb.1, show v.jumpOut.1 = 1#1 by
            rw [hJp.1, v.hJmp.2.2.1, hRedo1]; simp [bv1_one_or],
          show v.jumpOut.2.1 = (cpuStages s.1).2.2.1.2.1 by rw [hJp.2, v.hJmp.2.2.1, hRedo1]; simp,
          hDecRem1]
        simp [bv1_or_one, StageRegs.PipeStagesStateRec.ofQ, StageRegs.WbStageRec.ofQ]
  exact ⟨hRegsEq, by rw [hAxiEnv.2.2.2]; simp [hNoWrAccept], hAbsEq⟩

/-! ## 4. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.pipeGhostInv_of_cleanEntry'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeGhostInv_of_cleanEntry

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CoreBusStep.exists_next'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CoreBusStep.exists_next

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.VexCoreBusStep.exists_next'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms VexCoreBusStep.exists_next

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.dbusAxiNext_applyPendingWrites_exact'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dbusAxiNext_applyPendingWrites_exact

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.wbStageComb_load_spec'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wbStageComb_load_spec

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.pipeGhostInv_preserve_bareMMode'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeGhostInv_preserve_bareMMode

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.wb_commit_updates_arch_of_pipeGhostInv'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wb_commit_updates_arch_of_pipeGhostInv

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.wb_stutter_preserves_arch_of_pipeGhostInv'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wb_stutter_preserves_arch_of_pipeGhostInv

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
