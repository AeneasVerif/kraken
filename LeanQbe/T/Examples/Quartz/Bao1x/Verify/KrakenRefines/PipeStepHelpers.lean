/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Pipeline 1-Step Datapath View & Unit Preservation Helpers
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeStepHelpers`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) full datapath view `PipeFullViewAt` on live `Core.stepCpuAclk`,
decoder bypass/control invariants, BTFN branch-prediction correctness, 3-stage `MulDiv` and
32-cycle `Div` step lemmas, 4-tier `resolveOperand` forwarding, `StageRegs` full next-state
projections, and `DataCache` Stage-A→Stage-B transition helpers.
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

public section

/-! ## 1. Full O(N) DAG-Preserving Datapath + Control View (`PipeFullViewAt`) -/

abbrev PipeFullW1 (st : CpuAclkState.interp) (coreO : VexCoreOut.interp)
    (axiOut : DbusAxi.DbusAxiOut.interp) (dcWbValid : BitVec 1)
    (dcComb : DataCache.DCacheWbCombOut.interp) : Prop :=
  axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) ∧
  qget(coreO.dbusAxi) = axiOut ∧
  dcWbValid = (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
    (cpuStages st).2.2.2.1.2.1) ∧
  dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
    (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
    axiOut.2.1.2.1, ())

abbrev PipeFullCsrMmu (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (dcComb : DataCache.DCacheWbCombOut.interp) (csrEIn : CsrTrap.CsrTrapEarlyIn.interp)
    (csrEarly : CsrTrap.CsrTrapEarlyOut.interp) (mmuLIn : Mmu.MmuLookupIn.qtype.interp)
    (mmuComb : Mmu.MmuLookupOut.qtype.interp) : Prop :=
  csrEarly = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
  csrEIn.1 = cpuCsrTrap st ∧
  csrEIn.2.2.2.2.1 = ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
    dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
    (cpuStages st).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
    dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
  mmuComb = Mmu.mmuLookup.eval mmuLIn ∧ mmuLIn.1 = cpuMmu st ∧
  mmuLIn.2.1.1 = csrEarly.2.1.1.1 ∧
  (inp.2.2.2.2.2.2.1.1 = debugCoreCtrlZero → mmuLIn.2.2.2.2.1 = 0#1) ∧
  mmuLIn.2.2.2.2.2.2.2.2.1 = (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 12 20

abbrev PipeFullW2 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (dcComb : DataCache.DCacheWbCombOut.interp) (icRes : ICache.ICacheLookupOut.interp)
    (ibusCls : Fetch.IbusRspOut.interp) (stitch : Fetch.RvcStitchOut.interp)
    (dec : Decode.Rv32Decoded.interp) (icFlush : BitVec 1)
    (wbOut : RegFile.WbStageOut.interp) : Prop :=
  icRes.2.2.2.1 = BitVec.ofBool ((cpuICache st).1.2.2.1 == 0#1) ∧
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

abbrev PipeFullDp2 (st : CpuAclkState.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
    (srcOut : AluBranchShift.SrcOut.qtype.interp) (exAluOut : BitVec 32)
    (exBrOut : AluBranchShift.BranchOut.qtype.interp) (exShift1 exStoreData memRfComb : BitVec 32) :
    Prop :=
  let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
  let mem := StageRegs.MemStageRec.ofQ (cpuStages st).2.1
  srcOut = evalQFns AluBranchShift.srcPluginFn (ex.isRvc, ex.rs1, ex.rs2, ex.pc,
    ex.inst.extractLsb' 7 25, ex.ctrl.src1Ctrl, ex.ctrl.src2Ctrl,
    ex.ctrl.src2ForceZero, ex.ctrl.srcLessUns, ex.ctrl.srcUseSubLess, ()) ∧
  exAluOut = evalQFns AluBranchShift.intAluFn (ex.ctrl.aluCtrl, ex.ctrl.aluBwCtrl, srcOut, ()) ∧
  exBrOut = evalQFns AluBranchShift.branchUnitFn (ex.ctrl.branchCtrl,
    ex.ctrl.predBranched, ex.isRvc, ex.rs1, ex.pc.extractLsb' 1 31,
    ex.inst.extractLsb' 7 25, srcOut, ()) ∧
  exShift1 = evalQFns AluBranchShift.shiftStage1Fn
    (ex.ctrl.mem.shiftCtrl, srcOut.1, srcOut.2.1.extractLsb' 0 5, ()) ∧
  exStoreData = Lsu.lsuStoreAlignMod.eval (ex.inst.extractLsb' 12 2, ex.rs2, ()) ∧
  memRfComb = evalQFns AluBranchShift.memResultMuxFn (mem.valid, mem.ctrl.shiftCtrl,
    mem.ctrl.isDiv, mem.ctrl.isCsr, mem.shiftRight, mem.rfData,
    (cpuMulDiv st).1.2.2.1, csrEarly.2.2.2.2.1, ())

abbrev PipeFullResOp (st : CpuAclkState.interp) (stitch : Fetch.RvcStitchOut.interp)
    (dec : Decode.Rv32Decoded.interp) (exAluOut memRfComb : BitVec 32)
    (wbOut : RegFile.WbStageOut.interp) (rs1Res rs2Res : RegFile.ResolveOperandOut.interp) : Prop :=
  let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
  let mem := StageRegs.MemStageRec.ofQ (cpuStages st).2.1
  let wb := StageRegs.WbStageRec.ofQ (cpuStages st).2.2.1
  let exT : RegFile.BypassTap.interp :=
    (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, exAluOut, ())
  let memT : RegFile.BypassTap.interp :=
    (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, memRfComb, ())
  let wbT : RegFile.WbTap.interp := (wb.valid, wb.ctrl.rfWe, wb.inst.rd, wbOut.1, ())
  rs1Res = RegFile.resolveOperand.eval (cpuRegFile st, dec.2.1,
    stitch.2.2.2.2.2.2.2.1.extractLsb' 15 5, exT, memT, wbT, ()) ∧
  rs2Res = RegFile.resolveOperand.eval (cpuRegFile st, dec.2.2.1,
    stitch.2.2.2.2.2.2.2.1.extractLsb' 20 5, exT, memT, wbT, ())

abbrev PipeFullWbCommit (st : CpuAclkState.interp)
    (dcComb : DataCache.DCacheWbCombOut.interp) (wbCommit : PipeArb.WbCommit.interp) : Prop :=
  wbCommit = coreWbCommit st ∧
  wbCommit = PipeArb.wbCommitEval.eval ((cpuStages st).2.2.1.1,
    (cpuStages st).2.2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
    (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
    dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
    dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ())

abbrev PipeFullArb (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (dcComb : DataCache.DCacheWbCombOut.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
    (ibusCls : Fetch.IbusRspOut.interp) (stitch : Fetch.RvcStitchOut.interp)
    (dec : Decode.Rv32Decoded.interp) (wbCommit : PipeArb.WbCommit.interp)
    (rs1Res rs2Res : RegFile.ResolveOperandOut.interp) (arbIn : PipeArb.FourStageArbIn.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) : Prop :=
  arbOut = PipeArb.fourStageArb.eval arbIn ∧
  (stitch.2.2.2.2.2.1 = 1#1 → (rs1Res.1 = 1#1 ∨ rs2Res.1 = 1#1) → arbIn.2.1.2.1 = 1#1) ∧
  ((cpuStages st).1.1 = 1#1 → dcComb.1.2.1 = 1#1 → arbIn.2.2.1.2.1 = 1#1) ∧
  (let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
   (ex.valid = 0#1 ∨ (ex.ctrl.doEbreak = 0#1 ∧ ex.ctrl.mem.isCsr = 0#1 ∧
     ex.ctrl.isSfenceVma = 0#1 ∧ ex.ctrl.mem.wb.envCtrl = EnvCtrl.none.toQ)) →
   arbIn.2.2.1.2.2.2.1 = 0#1 ∧ arbIn.2.2.1.2.2.2.2.1 = 0#1 ∧ arbIn.2.2.1.2.2.2.2.2.1 = 0#1) ∧
  arbIn.2.2.2.1.2.1 = ((cpuStages st).2.1.1 &&&
    ((cpuStages st).2.1.2.2.2.1.2.2.2.1 &&& BitVec.ofBool ((cpuMulDiv st).1.2.2.2.2.1 == 0#1))) ∧
  arbIn.2.1.1 = stitch.2.2.2.2.2.1 ∧
  arbIn.2.1.2.2.2.1 = inp.2.2.2.2.2.2.1.2.2.1.2.1 ∧
  arbIn.2.1.2.2.2.2.1 = ((stitch.2.2.2.2.2.1 &&&
    dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) |||
    ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1)) ∧
  arbIn.2.1.2.2.2.2.2.1 =
    ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1) ∧
  arbIn.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.1.2.2.2.1 = 0#1 ∧
  arbIn.2.2.2.1.2.2.2.2.1 = ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1) ∧
  arbIn.2.2.2.1.2.2.2.2.2.1 = 0#1 ∧ arbIn.2.2.2.2.1.2.1 = wbCommit.2.2.2.1 ∧
  arbIn.2.2.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.2.1.2.2.2.1 = 0#1 ∧
  arbIn.2.2.2.2.1.2.2.2.2.1 = (wbCommit.2.1 ||| (wbCommit.2.2.1 |||
    (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) ∧
  arbIn.2.2.2.2.1.2.2.2.2.2.1 = (wbCommit.2.1 ||| wbCommit.2.2.1)

abbrev PipeFullJmp (st : CpuAclkState.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
    (stitch : Fetch.RvcStitchOut.interp) (dec : Decode.Rv32Decoded.interp)
    (wbCommit : PipeArb.WbCommit.interp) (jumpIn : PipeArb.JumpArbIn.interp)
    (jumpOut : PipeArb.JumpArbOut.interp) : Prop :=
  jumpOut = PipeArb.jumpArb.eval jumpIn ∧
  (((StageRegs.ExStageRec.ofQ (cpuStages st).1).valid = 0#1 ∨
    ((StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.mem.isCsr = 0#1 ∧
     (StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.isSfenceVma = 0#1)) →
   jumpIn.2.2.2.1.1 = 0#1) ∧
  jumpIn.1 = (wbCommit.2.1, (cpuStages st).2.2.1.2.1, ()) ∧
  jumpIn.2.1.1 = (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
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

abbrev PipeFullDecomp (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (stitch : Fetch.RvcStitchOut.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) (jumpOut : PipeArb.JumpArbOut.interp)
    (dIn : Fetch.DecompStepIn.interp) : Prop :=
  cpuDecomp cpuN = (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1 ∧
  dIn.2.1 = arbOut.1.2.2.2.1 ∧ dIn.2.2.1 = arbOut.1.2.1 ∧
  dIn.2.2.2.2.1 = arbOut.1.2.2.2.2.2.1 ∧
  dIn.2.2.2.2.2.1 = jumpOut.1 ∧ dIn.2.2.2.2.2.2.1 = jumpOut.2.1 ∧
  dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.1 ∧
  dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.2.2.1

abbrev PipeFullStages (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (mmuComb : Mmu.MmuLookupOut.qtype.interp)
    (stitch : Fetch.RvcStitchOut.interp) (dec : Decode.Rv32Decoded.interp)
    (exAluOut : BitVec 32) (exBrOut : AluBranchShift.BranchOut.qtype.interp)
    (exShift1 exStoreData memRfComb : BitVec 32) (wbCommit : PipeArb.WbCommit.interp)
    (rs1Res rs2Res : RegFile.ResolveOperandOut.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) (stgDp : StageRegs.StageDatapathIn.interp) : Prop :=
  cpuStages cpuN = (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1,
    (stitch.2.2.2.2.2.1, arbOut.1.2.2.2.2.1, arbOut.2.1.2.2.2.1,
     arbOut.2.1.2.2.2.2.1, arbOut.2.1.2.1, arbOut.2.2.1.2.2.2.1,
     arbOut.2.2.1.2.2.2.2.1, arbOut.2.2.1.2.1, arbOut.2.2.2.1.2.2.2.1,
     arbOut.2.2.2.1.2.1, (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
       ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)), ()),
    stgDp, ())).1 ∧
  stgDp.1 = (cpuDecomp st).1 ∧ stgDp.2.1 = stitch.2.2.2.2.2.2.2.1 ∧
  stgDp.2.2.1 = stitch.2.2.2.2.2.2.1 ∧
  (inp.2.2.2.2.2.2.1.1 = debugCoreCtrlZero →
    stgDp.2.2.2.1 = (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn)
      (.const dec.2.2.2.1) (.const 0#1)).interp) ∧
  stgDp.2.2.2.2.1 = rs1Res.2.1 ∧ stgDp.2.2.2.2.2.1 = rs2Res.2.1 ∧
  stgDp.2.2.2.2.2.2.1 = exAluOut ∧ stgDp.2.2.2.2.2.2.2.1 = exBrOut.1 ∧
  stgDp.2.2.2.2.2.2.2.2.1 = exBrOut.2.1 ∧ stgDp.2.2.2.2.2.2.2.2.2.1 = exShift1 ∧
  stgDp.2.2.2.2.2.2.2.2.2.2.1 = exStoreData ∧ stgDp.2.2.2.2.2.2.2.2.2.2.2.1 = memRfComb ∧
  (mmuComb.2.2.2.1 = 0#1 → stgDp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)

abbrev PipeFullRfMd (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (wbOut : RegFile.WbStageOut.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) : Prop :=
  cpuRegFile cpuN = (RegFile.qRegFileNext.stepFn (cpuRegFile st)
    (inp.1, (cpuStages st).2.2.1.2.2.1.2.2.1, wbOut.1, wbOut.2.2.2.2.1, ())).1 ∧
  cpuMulDiv cpuN = (MulDiv.qMulDiv.stepFn (cpuMulDiv st)
    ((inp.1, arbOut.2.2.2.1.2.2.2.1, (cpuStages st).2.1.1,
      (cpuStages st).2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.1.2.2.1.2.2.2.1.extractLsb' 1 1,
      (cpuStages st).1.2.2.2.2.1.1.2.2.2.1, (cpuStages st).1.2.2.1.extractLsb' 13 1,
      (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.1,
      (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1,
      (cpuStages st).1.2.2.2.2.2.1, (cpuStages st).1.2.2.2.2.2.2.1, ()),
     arbOut.2.2.1.2.2.2.1, (cpuStages st).1.2.2.1.extractLsb' 12 2,
     (cpuStages st).2.2.1.2.2.1.2.1.extractLsb' 0 2, ())).1

abbrev PipeFullDc (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) (dcWbValid : BitVec 1)
    (dcComb : DataCache.DCacheWbCombOut.interp) (mmuComb : Mmu.MmuLookupOut.qtype.interp)
    (srcOut : AluBranchShift.SrcOut.qtype.interp) (wbCommit : PipeArb.WbCommit.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) (dcIn : DataCache.DCacheNextIn.interp) : Prop :=
  cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1 ∧
  qget(coreO.sramCmd.dcache) = (DataCache.dcacheNextMod.eval dcIn).2.1 ∧
  dcIn.1 = inp.1 ∧ dcIn.2.1 = cpuDCache st ∧ dcIn.2.2.1 = dcComb.2.2.1 ∧
  (mmuComb.2.2.2.1 = 0#1 →
    dcIn.2.2.2.1 = (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.1.1.2.2.2.1),
      srcOut.2.2.1.extractLsb' 0 12,
      ((cpuStages st).1.2.2.2.2.1.1.1.2.2.2.2.2.1, (cpuStages st).1.2.2.1.extractLsb' 12 2,
       (cpuStages st).1.2.2.2.2.1.1.1.2.2.2.2.1,
       (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (cpuStages st).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
       (cpuStages st).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ()), ())) ∧
  dcIn.2.2.2.2.1 =
    ((((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.1.1.2.2.2.1) |||
      (cpuStages st).2.2.2.1.1),
     arbOut.2.2.1.2.2.2.1, (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
     (BitVec.cast (by decide : 20 + 12 = 32) (mmuComb.2.1.2.2.2.2.2.2.1 ++
        (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
      mmuComb.2.1.1, mmuComb.2.1.2.1, mmuComb.2.1.2.2.2.1,
      mmuComb.2.1.2.2.1, mmuComb.2.1.2.2.2.2.1, mmuComb.2.1.2.2.2.2.2.1, ()), ()) ∧
  dcIn.2.2.2.2.2.1 = (dcWbValid, arbOut.2.2.2.1.2.2.2.1, wbCommit.1,
    (cpuStages st).2.2.1.2.2.2.2.2.1, ()) ∧
  dcIn.2.2.2.2.2.2.2.1 = inp.2.2.2.2.2.1.2.2.1

set_option genSizeOf false in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Extended O(N) DAG-preserving Wave 1–4 witness on live `Core.stepCpuAclk (st, inp)` exposing
full `StageDatapathIn`, `resolveOperand` taps/results, `MulDiv` next-state, and `DataCache`
Stage-A/Stage-B inputs & SRAM commands. -/
structure PipeFullViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  axiOut      : DbusAxi.DbusAxiOut.interp
  dcWbValid   : BitVec 1
  dcComb      : DataCache.DCacheWbCombOut.interp
  hW1         : PipeFullW1 st coreO axiOut dcWbValid dcComb
  csrEIn      : CsrTrap.CsrTrapEarlyIn.interp
  csrEarly    : CsrTrap.CsrTrapEarlyOut.interp
  mmuLIn      : Mmu.MmuLookupIn.qtype.interp
  mmuComb     : Mmu.MmuLookupOut.qtype.interp
  hCsrMmu     : PipeFullCsrMmu st inp dcComb csrEIn csrEarly mmuLIn mmuComb
  icRes       : ICache.ICacheLookupOut.interp
  ibusCls     : Fetch.IbusRspOut.interp
  stitch      : Fetch.RvcStitchOut.interp
  dec         : Decode.Rv32Decoded.interp
  icFlush     : BitVec 1
  srcOut      : AluBranchShift.SrcOut.qtype.interp
  exAluOut    : BitVec 32
  exBrOut     : AluBranchShift.BranchOut.qtype.interp
  exShift1    : BitVec 32
  exStoreData : BitVec 32
  memRfComb   : BitVec 32
  wbOut       : RegFile.WbStageOut.interp
  hW2         : PipeFullW2 st inp dcComb icRes ibusCls stitch dec icFlush wbOut
  hDp2        : PipeFullDp2 st csrEarly srcOut exAluOut exBrOut exShift1 exStoreData memRfComb
  wbCommit    : PipeArb.WbCommit.interp
  rs1Res      : RegFile.ResolveOperandOut.interp
  rs2Res      : RegFile.ResolveOperandOut.interp
  arbIn       : PipeArb.FourStageArbIn.interp
  arbOut      : PipeArb.FourStageArbOut.interp
  jumpIn      : PipeArb.JumpArbIn.interp
  jumpOut     : PipeArb.JumpArbOut.interp
  hResOp      : PipeFullResOp st stitch dec exAluOut memRfComb wbOut rs1Res rs2Res
  hWbCommit   : PipeFullWbCommit st dcComb wbCommit
  hArb        : PipeFullArb st inp dcComb csrEarly ibusCls stitch dec wbCommit rs1Res rs2Res
                  arbIn arbOut
  hJmp        : PipeFullJmp st csrEarly stitch dec wbCommit jumpIn jumpOut
  dIn         : Fetch.DecompStepIn.interp
  stgDp       : StageRegs.StageDatapathIn.interp
  dcIn        : DataCache.DCacheNextIn.interp
  hDecomp     : PipeFullDecomp st inp cpuN stitch arbOut jumpOut dIn
  hStages     : PipeFullStages st inp cpuN mmuComb stitch dec exAluOut exBrOut exShift1
                  exStoreData memRfComb wbCommit rs1Res rs2Res arbOut stgDp
  hRfMd       : PipeFullRfMd st inp cpuN wbOut arbOut
  hDc         : PipeFullDc st inp cpuN coreO dcWbValid dcComb mmuComb srcOut wbCommit arbOut dcIn

abbrev PipeFullView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  PipeFullViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2

private theorem icacheLookup_fullView_projs {ic : ICache.ICacheState.interp}
    {fl : BitVec 1} {pc : BitVec 32} {mmu : ICache.ICacheMmuLatch.interp}
    {rd : QVec (BitVec 64) 4} {td : QVec (BitVec 22) 4} {res : ICache.ICacheLookupOut.interp}
    (h : res = evalQFns ICache.icacheLookupFn (ic, fl, pc, mmu, rd, td, ())) :
    let f := (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
      (.var ic.1.2.1.1.2.1) (.var ic.1.2.1.1.2.2.1) (.var ic.1.2.1.1.2.2.2.1)
      (.var ic.1.2.1.1.2.2.2.2.1) (.var ic.1.2.2.2.1)).interp
    res.2.2.1 = ic.1.1 ∧
    res.2.2.2.1 = BitVec.ofBool (ic.1.2.2.1 == 0#1) ∧
    res.2.2.2.2.2.1 = ic.1.2.1.1.2.2.2.2.1 ∧
    res.2.2.2.2.1 = f.2.1 ∧ res.2.2.2.2.2.2.1 = f.2.2.1 := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Full O(N) DAG-Preserving `Core.stepCpuAclk` Datapath + Control View
(`stepCpuAclk_fullView`):** Projected directly from the canonical shared
`CoreCpuStepView.stepCpuAclk_canonView`. -/
theorem stepCpuAclk_fullView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (PipeFullView st inp) := by
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView st inp
  rcases v.hW1 with ⟨hAxiOut, hDcWbValid, hDcComb, hCsrEarly, hCsrEIn, hMmuComb, hMmuLIn⟩
  rcases v.hW2 with ⟨_, hIcRes, hIbusCls, hStitch, hDec, hIcFlush, hWbOut⟩
  rcases v.hDp2 with ⟨hSrcOut, hExAlu, hExBr, hExSh1, hExStD, _, hMemRf⟩
  rcases v.hW3 with ⟨hWbComEv, hRs1, hRs2, hDecFl, hArbOut, hJmpOut, _, _, _, _,
    hForceDp, hPtwSh, _⟩
  rcases v.hJmpDet with ⟨hJ1, hJ21, _, hJ221, hJ2221, hJ22221⟩
  rcases v.hW4Front with ⟨_, hDecNext, _, _, hDIn, _⟩
  rcases v.hW4Pipe with ⟨hStgNext, hStgArb, hStgDp, hRfNext, hMdNext, _⟩
  rcases v.hW4PrivMem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hDcNext, hDc1, hDc21, hDc221, _, _, hDcExec0, hDc22221, hDc222221, _, hDc22222221, _, _⟩
  rcases v.hCoreOut with ⟨_, _, _, _, _, _, hCoreAxi, _, _, hCoreDcSram⟩
  have hWbCommitEq : v.wbCommit = coreWbCommit st := by
    rw [hWbComEv]; dsimp only [coreWbCommit, QPath.get, QType.structGetAt]
    rw [hDcComb, hDcWbValid, hAxiOut]; rfl
  have hResch0 : ((StageRegs.ExStageRec.ofQ (cpuStages st).1).valid = 0#1 ∨
      ((StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.mem.isCsr = 0#1 ∧
       (StageRegs.ExStageRec.ofQ (cpuStages st).1).ctrl.isSfenceVma = 0#1)) →
      CoreCpuStepView.canonReschedNxt st v.csrEarly.1 = 0#1 := fun hOk => by
    dsimp only [CoreCpuStepView.canonReschedNxt, CoreCpuStepView.canonCsrWriteSatp]
    rcases hOk with hV0 | ⟨hC0, hS0⟩
    · change (((cpuStages st).1.1 &&& _) ||| (_ &&& ((cpuStages st).1.1 &&& _))) = 0#1
      rw [show (cpuStages st).1.1 = 0#1 from hV0]; simp
    · change (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
        (_ &&& ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&& _)))) = 0#1
      rw [show (cpuStages st).1.2.2.2.2.1.1.2.2.1 = 0#1 from hC0,
          show (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 = 0#1 from hS0]; simp
  have hIcP := icacheLookup_fullView_projs hIcRes
  refine ⟨{
    axiOut := v.axiOut, dcWbValid := v.dcWbValid, dcComb := v.dcComb
    hW1 := ⟨hAxiOut, hCoreAxi, hDcWbValid, hDcComb⟩
    csrEIn := v.csrEIn, csrEarly := v.csrEarly, mmuLIn := v.mmuLIn, mmuComb := v.mmuComb
    hCsrMmu := by
      refine ⟨hCsrEarly, ?_, ?_, hMmuComb, ?_⟩
      · rw [hCsrEIn]
      · rw [hCsrEIn]
      · rw [hMmuLIn]
        exact ⟨rfl, rfl, fun h => by change inp.2.2.2.2.2.2.1.1.2.2.1 = 0#1; rw [h], rfl⟩
    icRes := v.icRes, ibusCls := v.ibusCls, stitch := v.stitch, dec := v.dec, icFlush := v.icFlush
    srcOut := v.srcOut, exAluOut := v.exAluOut, exBrOut := v.exBrOut, exShift1 := v.exShift1
    exStoreData := v.exStoreData, memRfComb := v.memRfComb, wbOut := v.wbOut
    hW2 := ⟨hIcP.2.1, hIcP.2.2.1, ⟨hIcP.2.2.2.1, hIcP.2.2.2.2⟩,
      hIbusCls, by rw [hStitch, hIcP.1], hDec, hIcFlush, hWbOut⟩
    hDp2 := ⟨hSrcOut, hExAlu, hExBr, hExSh1, hExStD, hMemRf⟩
    wbCommit := v.wbCommit, rs1Res := v.rs1Res, rs2Res := v.rs2Res
    arbIn := v.arbIn, arbOut := v.arbOut, jumpIn := v.jumpIn, jumpOut := v.jumpOut
    hResOp := ⟨hRs1, hRs2⟩
    hWbCommit := ⟨hWbCommitEq, hWbComEv⟩
    hArb := by
      refine ⟨hArbOut, ?_⟩
      rw [v.hArbDet]
      refine ⟨fun hDV1 hHz => ?_, fun hEx1 hRef1 => ?_, fun hExOk => ?_,
        rfl, rfl, rfl, hDecFl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · change (_ ||| (_ ||| (_ |||
          ((v.stitch.2.2.2.2.2.1 &&& (v.rs1Res.1 ||| v.rs2Res.1)) ||| _)))) = 1#1
        rcases hHz with h1 | h2
        · rw [hDV1, h1]; simp [bv1_one_or, bv1_or_one]
        · rw [hDV1, h2]; simp [bv1_one_or, bv1_or_one]
      · change (_ ||| ((cpuStages st).1.1 &&& (v.dcComb.1.2.1 ||| _))) = 1#1
        rw [hEx1, hRef1]; simp [bv1_one_or, bv1_or_one]
      · change ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&& _)) = 0#1 ∧
          (CoreCpuStepView.canonReschedNxt st v.csrEarly.1 |||
            CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1) = 0#1 ∧
          CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1 = 0#1
        rcases hExOk with hV0 | ⟨hEb0, hCsr0, hSf0, hEnv0⟩
        · have hV' : (cpuStages st).1.1 = 0#1 := hV0
          have hSelf : CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1 = 0#1 := by
            dsimp only [CoreCpuStepView.canonCsrSelfExc]
            change ((cpuStages st).1.1 &&& _) = 0#1; rw [hV']; simp
          rw [hV', hSelf, hResch0 (Or.inl hV0)]; simp
        · have hEb' : (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 := hEb0
          have hCsr' : (cpuStages st).1.2.2.2.2.1.1.2.2.1 = 0#1 := hCsr0
          have hEnv' : (cpuStages st).1.2.2.2.2.1.1.1.1 = EnvCtrl.none.toQ := hEnv0
          have hSelf : CoreCpuStepView.canonCsrSelfExc st inp v.csrEarly.1 = 0#1 := by
            dsimp only [CoreCpuStepView.canonCsrSelfExc]
            change ((cpuStages st).1.1 &&& (((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&& _) |||
              ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ) &&& _) |||
               (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ecall.toQ) |||
                (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ebreak.toQ) &&&
                  _))))) = 0#1
            rw [hCsr', hEnv']; simp [EnvCtrl.toQ]
          rw [hEb', hSelf, hResch0 (Or.inr ⟨hCsr0, hSf0⟩)]; simp
    hJmp := by
      refine ⟨hJmpOut, ?_, hJ1, hJ21, hJ221, ?_⟩
      · rw [hJ2221]; exact hResch0
      · rw [hJ2221, hJ22221]; exact ⟨rfl, rfl, rfl⟩
    dIn := v.dIn, stgDp := v.stgDp, dcIn := v.dcIn
    hDecomp := by
      refine ⟨hDecNext, ?_⟩; rw [hDIn]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hStages := by
      refine ⟨by rw [← hStgArb]; exact hStgNext, ?_⟩
      rw [hStgDp]
      refine ⟨rfl, rfl, rfl, fun hDbg0 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun hPtw0 => ?_⟩
      · change (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn) (.const v.dec.2.2.2.1)
          (.const (_ &&& (_ &&& (inp.2.2.2.2.2.2.1.1.1 &&& _))))).interp = _
        have hDu0 : inp.2.2.2.2.2.2.1.1.1 = 0#1 := by rw [hDbg0]
        rw [hDu0]; simp
      · change v.forceDp = 0#1; rw [hForceDp, hPtw0]; simp
    hRfMd := ⟨hRfNext, hMdNext⟩
    hDc := ⟨hDcNext, hCoreDcSram, hDc1, hDc21, hDc221,
      fun hPtw0 => by
        have hF0 : v.forceDp = 0#1 := by rw [hForceDp, hPtw0]; simp
        have hPs0 : v.ptwShare = 0#1 := by rw [hPtwSh, hF0]; simp
        exact hDcExec0 hF0 hPs0,
      hDc22221, hDc222221, hDc22222221⟩ }⟩

/-! ## 3. Decoder Bypass/Control Invariants & BTFN Branch Prediction Correctness -/

theorem fin4_cases (w : Fin 4) :
    w = ⟨0, by decide⟩ ∨ w = ⟨1, by decide⟩ ∨ w = ⟨2, by decide⟩ ∨ w = ⟨3, by decide⟩ := by
  rcases w with ⟨n, hn⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem bv32_f3_lo2 (inst : BitVec 32) :
    (inst.extractLsb' 12 3).extractLsb' 0 2 = inst.extractLsb' 12 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]

theorem bv32_lo12_lo2 (addr : BitVec 32) :
    (addr.extractLsb' 0 12).extractLsb' 0 2 = addr.extractLsb' 0 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bv32_lo12_hi10 (addr : BitVec 32) :
    (addr.extractLsb' 0 12).extractLsb' 2 10 = addr.extractLsb' 2 10 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bv32_wordAlign_extract (x : BitVec 32) (lo len : Nat) (hlo : 2 ≤ lo)
    (hhi : lo + len ≤ 32) : (wordAlign32 x).extractLsb' lo len = x.extractLsb' lo len := by
  unfold wordAlign32; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
  have hM : (4294967292#32 : BitVec 32).getLsbD (lo + i) = true := by
    have hEq : (4294967292#32 : BitVec 32) = ~~~3#32 := by decide
    simp only [hEq, BitVec.getLsbD_not, show lo + i < 32 by omega, decide_true, Bool.true_and]
    have h3 : (3#32 : BitVec 32).getLsbD (lo + i) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have : 2 ^ 2 ≤ 2 ^ (lo + i) := Nat.pow_le_pow_right (by omega) (by omega); omega)
    rw [h3]; rfl
  rw [hM, Bool.and_true]

theorem inM2Addr_wordAlign32 (a : BitVec 32) (hM2 : InM2Addr a) :
    InM2Addr (wordAlign32 a) := by
  unfold InM2Addr at hM2 ⊢; rw [wordAlign32_toNat]; omega

theorem mkDecExCtrl_zero_projs (d : Decode.DecodedCtrlRec.qtype.interp) :
    let e := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
      (fn := QType.interpFn) (.const d) (.const 0#1)).interp
    let c := Decode.DecodedCtrlRec.ofQ d
    e.doEbreak = 0#1 ∧
    (c.envCtrl = .none → e.mem.wb.envCtrl = EnvCtrl.none.toQ) ∧
    e.src1Ctrl = c.src1Ctrl.toQ ∧ e.src2Ctrl = c.src2Ctrl.toQ ∧
    e.src2ForceZero = c.src2ForceZero ∧ e.srcLessUns = c.srcLessUns ∧
    e.srcUseSubLess = c.srcUseSubLess ∧ e.aluCtrl = c.aluCtrl.toQ ∧
    e.aluBwCtrl = c.aluBwCtrl.toQ ∧ e.branchCtrl = c.branchCtrl.toQ ∧
    e.predBranched = c.predBranched ∧ e.mem.shiftCtrl = c.shiftCtrl.toQ := by
  rcases d with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, ⟨⟩⟩
  dsimp only [StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    Decode.DecodedCtrlRec.ofQ]
  refine ⟨rfl, fun h => ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · rcases bv3_cases d8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  · rcases bv2_cases d26 with rfl | rfl | rfl | rfl <;> rfl
  · rcases bv2_cases d27 with rfl | rfl | rfl | rfl <;> rfl
  · rcases bv2_cases d1 with rfl | rfl | rfl | rfl <;> rfl
  · rcases bv2_cases d0 with rfl | rfl | rfl | rfl <;> rfl
  · rcases bv2_cases d2 with rfl | rfl | rfl | rfl <;> rfl
  · rcases bv2_cases d25 with rfl | rfl | rfl | rfl <;> rfl

end

private theorem rv32LegalEval_of_decode_legal (ins : BitVec 32)
    (h : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval ins)).legal = 1#1) :
    rv32LegalEval ins = 1#1 := by
  rcases bv1_cases (rv32LegalEval ins) with h0 | h1
  · exfalso
    have h' : (DecodeSpecs.rv32DecodeEval ins).1 = 1#1 := h
    have hL : (DecodeSpecs.rv32DecodeEval ins).1 =
        (if (rv32LegalEval ins != 0#1) = true then
          ctrlOfEval ins (rv32ClassifyEval ins)
        else (Decode.illegalFill (var := QType.interp) (fn := QType.interpFn)
          (.var ins)).interp).1 := rfl
    rw [hL, h0] at h'
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at h'
    have h0' : (Decode.illegalFill (var := QType.interp) (fn := QType.interpFn)
      (.var ins)).interp.1 = 0#1 := rfl
    rw [h0'] at h'; exact absurd h' (by decide)
  · exact h1

private noncomputable def bareCls (tag : Fin 11) (iFnc iFncD : BitVec 1) :
    Decode.Rv32Class.interp :=
  let b (k : Nat) : BitVec 1 := BitVec.ofBool (tag.val == k)
  (b 1, b 2, b 3, b 4, b 5, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
   b 6, b 7, b 8, b 9, b 10, 0#1, 0#1, 0#1, 0#1, iFnc, iFncD, ())

private noncomputable def fastCtrlOfBits (f3 : BitVec 3)
    (b25 b27 b28 b30 b31 bRdNz b12 b13 : BitVec 1)
    (b7_7 : BitVec 7) (b15_5 : BitVec 5) (cls : Decode.Rv32Class.interp) :
    Decode.Rv32Decoded.interp :=
  let (iLd, iSt, iOpi, iOpr, iM, iAes, iLr, iSc, iAmo, iCsr, iSf, iLui, iAui,
       iJal, iJlr, iBr, iEcl, iEbk, iXrt, iWfi, iFnc, iFncD, _) := cls
  let lrsc := iLr ||| iSc; let isU := iLui ||| iAui; let isJ := iJal ||| iJlr
  let isAlu := iOpi ||| iOpr
  let isSh := isAlu &&& (BitVec.ofBool (f3 == 1#3) ||| BitVec.ofBool (f3 == 5#3))
  let isMul := iM &&& BitVec.ofBool (f3.extractLsb' 2 1 == 0#1)
  let isDiv := iM &&& f3.extractLsb' 2 1
  let isSys := iCsr ||| (iSf ||| (iEcl ||| (iEbk ||| (iXrt ||| iWfi))))
  let isMm := iFnc ||| iFncD
  let aluBwExact : BitVec 2 := if (f3.extractLsb' 0 1 != 0#1) = true then AluBitwiseCtrl.andOp.toQ
    else if (f3.extractLsb' 1 1 != 0#1) = true then AluBitwiseCtrl.orOp.toQ
    else AluBitwiseCtrl.xorOp.toQ
  let aluCtrl : BitVec 2 := if (((isAlu ||| (iM ||| iCsr)) &&& f3.extractLsb' 2 1) != 0#1) = true
    then AluCtrl.bitwise.toQ
    else if (((isAlu ||| (iM ||| iCsr)) &&& f3.extractLsb' 1 1) != 0#1) = true
    then AluCtrl.sltSltu.toQ else AluCtrl.addSub.toQ
  let brCtrl : BitVec 2 := if (iJlr != 0#1) = true then BranchCtrl.jalr.toQ
    else if (iJal != 0#1) = true then BranchCtrl.jal.toQ
    else if (iBr != 0#1) = true then BranchCtrl.b.toQ else BranchCtrl.inc.toQ
  let shCtrl : BitVec 2 :=
    if (BitVec.ofBool (isAlu == 0#1) != 0#1) = true then ShiftCtrl.disable.toQ
    else if (BitVec.ofBool (f3 == 1#3) != 0#1) = true then ShiftCtrl.sll.toQ
    else if (BitVec.ofBool (f3 == 5#3) != 0#1) = true then
      (if (b30 != 0#1) = true then ShiftCtrl.sra.toQ else ShiftCtrl.srl.toQ)
    else ShiftCtrl.disable.toQ
  let s1Ctrl : BitVec 2 := if ((iCsr &&& f3.extractLsb' 2 1) != 0#1) = true then Src1Ctrl.urs1.toQ
    else if ((isJ ||| (isMm ||| ((lrsc ||| iAmo) &&& BitVec.ofBool (f3.extractLsb' 1 1 == 0#1))))
      != 0#1) = true then Src1Ctrl.pcInc.toQ
    else if (isU != 0#1) = true then Src1Ctrl.imu.toQ else Src1Ctrl.rs1.toQ
  let s2Ctrl : BitVec 2 := if ((isU ||| (isJ ||| (lrsc ||| (iAmo ||| isMm)))) != 0#1) = true
    then Src2Ctrl.pc.toQ else if (iSt != 0#1) = true then Src2Ctrl.ims.toQ
    else if ((iLd ||| iOpi) != 0#1) = true then Src2Ctrl.imi.toQ else Src2Ctrl.rs2.toQ
  let envCtrl : BitVec 3 := if (iEbk != 0#1) = true then EnvCtrl.ebreak.toQ
    else if (iEcl != 0#1) = true then EnvCtrl.ecall.toQ
    else if (iWfi != 0#1) = true then EnvCtrl.wfi.toQ
    else if (iXrt != 0#1) = true then EnvCtrl.xret.toQ else EnvCtrl.none.toQ
  let wrRf := isU ||| (isJ ||| (iLd ||| (isAlu ||| (iM ||| (iAes ||| (lrsc ||| (iAmo ||| iCsr)))))))
  let memEn := iLd ||| (iSt ||| (lrsc ||| iAmo))
  let memLrsc := lrsc ||| ((isMm ||| iJal) &&& b28)
  let memAmo := iAmo ||| ((isMm ||| iJal) &&& BitVec.ofBool (b28 == 0#1))
  let memWr := iSt ||| (iSc ||| (iAmo ||| (iOpr ||| (iM ||| (iAes ||| (iLui ||| (iBr |||
    (iJlr ||| (isSys ||| (iJal &&& (BitVec.ofBool (b28 == 0#1) ||| b27)))))))))))
  let bypEx := isU ||| (iJlr ||| ((isAlu &&& BitVec.ofBool (isSh == 0#1)) |||
    ((iSt ||| (iBr ||| (isSys ||| (iJal ||| (lrsc ||| (iAmo ||| iLui)))))) &&&
      (BitVec.ofBool (b25 == 0#1) &&&
        (BitVec.ofBool (f3.extractLsb' 0 2 == 0#2) ||| (iSt &&& f3.extractLsb' 1 1))))))
  let bypMem := isU ||| (isJ ||| (isAlu ||| (iCsr ||| (isDiv ||| (iBr ||| (isSys |||
    ((iSt &&& f3.extractLsb' 2 1) ||| ((iLui &&& 1#1) |||
      (((iSt ||| (lrsc ||| iAmo)) &&& 0#1) |||
        ((iM &&& BitVec.ofBool (b25 == 0#1)) ||| (iAes &&& BitVec.ofBool (b25 == 0#1))))))))))))
  let subLess := iBr ||| (isSys |||
    (((iOpr ||| (iM ||| iAes)) &&& b30) ||| ((isAlu ||| iM) &&& f3.extractLsb' 1 1)))
  let lessUns := (BitVec.ofBool (f3.extractLsb' 2 1 == 0#1) &&& f3.extractLsb' 0 1) |||
    (f3.extractLsb' 1 1 &&& BitVec.ofBool
      ((iOpi ||| (iOpr ||| (iM ||| (iAes ||| (isSys ||| isU))))) == 0#1))
  let s2Zero := (iLui ||| (lrsc ||| iAmo)) &&& BitVec.ofBool (subLess == 0#1)
  let rs1Use := iLd ||| (iSt ||| (isAlu ||| (iM ||| (iAes ||| (lrsc ||| (iAmo ||| (iBr |||
    (iJlr ||| (iFncD ||| (iCsr &&& BitVec.ofBool (f3.extractLsb' 2 1 == 0#1)))))))))))
  let rs2Use := iSt ||| (iOpr ||| (iM ||| (iAes ||| (iSc ||| (iAmo ||| iBr)))))
  (1#1, rs1Use, rs2Use,
   (aluBwExact, aluCtrl, brCtrl, bypEx, bypMem,
    BitVec.ofBool (BitVec.ofBool (b7_7 == 32#7) == 0#1),
    BitVec.ofBool ((b13 &&& BitVec.ofBool (b15_5 == 0#5)) == 0#1),
    0#1, envCtrl, iAes, iCsr, isDiv, isMul,
    BitVec.ofBool (b12 == 0#1), BitVec.ofBool (b12 == 0#1),
    iSf, iSf, memAmo, memEn, b25 &&& (memLrsc ||| memAmo), memLrsc, iFncD, memWr,
    BitVec.ofBool (brCtrl == BranchCtrl.jal.toQ) |||
      (BitVec.ofBool (brCtrl == BranchCtrl.b.toQ) &&& b31),
    wrRf &&& bRdNz, shCtrl, s1Ctrl, s2Ctrl, s2Zero, lessUns, subLess, ()), ())

private theorem ctrlOfEval_eq_fast (ins : BitVec 32) (cls : Decode.Rv32Class.interp) :
    ctrlOfEval ins cls = fastCtrlOfBits (ins.extractLsb' 12 3) (ins.extractLsb' 25 1)
      (ins.extractLsb' 27 1) (ins.extractLsb' 28 1) (ins.extractLsb' 30 1) (ins.extractLsb' 31 1)
      (BitVec.ofBool (BitVec.ofBool (ins.extractLsb' 7 5 == 0#5) == 0#1))
      (ins.extractLsb' 12 1) (ins.extractLsb' 13 1) (ins.extractLsb' 7 7) (ins.extractLsb' 15 5)
      cls := by
  rcases cls with ⟨iLd, iSt, iOpi, iOpr, iM, iAes, iLr, iSc, iAmo, iCsr, iSf, iLui, iAui,
    iJal, iJlr, iBr, iEcl, iEbk, iXrt, iWfi, iFnc, iFncD, ⟨⟩⟩
  rfl

private theorem rv32ClassifyEval_op_facts (inst : BitVec 32) :
    let c := Decode.Rv32ClassRec.ofQ (rv32ClassifyEval inst)
    (c.isLui = 1#1 → inst.extractLsb' 0 7 = Decode.opLui) ∧
    (c.isAuipc = 1#1 → inst.extractLsb' 0 7 = Decode.opAuipc) ∧
    (c.isJal = 1#1 → inst.extractLsb' 0 7 = Decode.opJal) ∧
    (c.isJalr = 1#1 → inst.extractLsb' 0 7 = Decode.opJalr) ∧
    (c.isBr = 1#1 → inst.extractLsb' 0 7 = Decode.opBranch) ∧
    (c.isLoad = 1#1 → inst.extractLsb' 0 7 = Decode.opLoad) ∧
    (c.isStore = 1#1 → inst.extractLsb' 0 7 = Decode.opStore) ∧
    (c.isOpi = 1#1 → inst.extractLsb' 0 7 = Decode.opImm) ∧
    (c.isOpr = 1#1 → inst.extractLsb' 0 7 = Decode.opReg ∧ inst.getLsbD 25 = false) ∧
    (c.isM = 1#1 → inst.extractLsb' 0 7 = Decode.opReg ∧ inst.getLsbD 25 = true) := by
  have hOpOf : ∀ (op0 : BitVec 7),
      BitVec.ofBool (inst.extractLsb' 0 7 == op0) = 1#1 → inst.extractLsb' 0 7 = op0 := by
    intro op0 h; rw [bv1_ofBool_eq_one_iff] at h; exact beq_iff_eq.mp h
  have hOpAnd : ∀ (q : BitVec 1) (op0 : BitVec 7),
      (BitVec.ofBool (inst.extractLsb' 0 7 == op0) &&& q) = 1#1 → inst.extractLsb' 0 7 = op0 :=
    fun _ op0 h => hOpOf op0 ((bv1_and_eq_one_iff _ _).mp h).1
  dsimp only [rv32ClassifyEval, Decode.rv32Classify, Decode.Rv32ClassRec.ofQ,
    Decode.rvOpcode, Decode.rvRd, Decode.rvFunct3, Decode.rvRs2, Decode.rvFunct7, Decode.rvFunct5,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Decode.Rv32ClassRec.qtype, QExpr.btrue, QExpr.bfalse]
  refine ⟨fun h => hOpOf _ h, fun h => hOpOf _ h, fun h => hOpOf _ h,
    fun h => hOpAnd _ _ h, fun h => hOpOf _ (((bv1_and_eq_one_iff _ _).mp h).1),
    fun h => hOpAnd _ _ h, fun h => hOpAnd _ _ h, fun h => hOpAnd _ _ h, ?_, ?_⟩
  · intro h
    obtain ⟨hOp, hF⟩ := (bv1_and_eq_one_iff _ _).mp h
    refine ⟨hOpOf _ hOp, ?_⟩
    have hF7 : inst.extractLsb' 25 7 = 0#7 ∨ inst.extractLsb' 25 7 = 32#7 := by
      rcases bv1_cases (BitVec.ofBool (inst.extractLsb' 25 7 == 0#7)) with h0 | h1'
      · rw [h0, bv1_zero_or] at hF
        have h32 := ((bv1_and_eq_one_iff _ _).mp hF).1
        rw [bv1_ofBool_eq_one_iff] at h32; exact Or.inr (beq_iff_eq.mp h32)
      · rw [bv1_ofBool_eq_one_iff] at h1'; exact Or.inl (beq_iff_eq.mp h1')
    rcases hF7 with h0 | h32
    · simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun x : BitVec 7 => x.getLsbD 0) h0
    · simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun x : BitVec 7 => x.getLsbD 0) h32
  · intro h
    obtain ⟨hOp, hF⟩ := (bv1_and_eq_one_iff _ _).mp h
    rw [bv1_ofBool_eq_one_iff] at hF
    refine ⟨hOpOf _ hOp, ?_⟩
    simpa [BitVec.getLsbD_extractLsb'] using
      congrArg (fun x : BitVec 7 => x.getLsbD 0) (beq_iff_eq.mp hF)

private theorem bare_lrsc_amo_zero (iLd iSt iLr iSc iAmo iFnc iFncD iJal b28 : BitVec 1)
    (h : (iLd ||| (iSt ||| ((iLr ||| iSc) ||| iAmo))) = 1#1 →
      ((iLr ||| iSc) ||| (((iFnc ||| iFncD) ||| iJal) &&& b28)) = 0#1 ∧
      (iAmo ||| (((iFnc ||| iFncD) ||| iJal) &&& BitVec.ofBool (b28 == 0#1))) = 0#1) :
    iLr = 0#1 ∧ iSc = 0#1 ∧ iAmo = 0#1 := by
  refine ⟨?_, ?_, ?_⟩
  · rcases bv1_cases iLr with h0 | h1; exact h0
    have h1' := (h (by rw [h1]; simp [bv1_one_or, bv1_or_one])).1; rw [h1] at h1'; simp at h1'
  · rcases bv1_cases iSc with h0 | h1; exact h0
    have h1' := (h (by rw [h1]; simp [bv1_one_or, bv1_or_one])).1; rw [h1] at h1'; simp at h1'
  · rcases bv1_cases iAmo with h0 | h1; exact h0
    have h1' := (h (by rw [h1]; simp [bv1_or_one])).2; rw [h1] at h1'; simp at h1'

private theorem bare_env_zero : ∀ iEbk iEcl iWfi iXrt : BitVec 1,
    EnvCtrl.ofQ (if (iEbk != 0#1) = true then EnvCtrl.ebreak.toQ
      else if (iEcl != 0#1) = true then EnvCtrl.ecall.toQ
      else if (iWfi != 0#1) = true then EnvCtrl.wfi.toQ
      else if (iXrt != 0#1) = true then EnvCtrl.xret.toQ
      else EnvCtrl.none.toQ) = .none →
    iEcl = 0#1 ∧ iEbk = 0#1 ∧ iXrt = 0#1 ∧ iWfi = 0#1 := by decide +kernel

private theorem atMostOne10 {op : BitVec 7} {b25 : Bool}
    {iLd iSt iOpi iOpr iM iLui iAui iJal iJlr iBr iFnc iFncD : BitVec 1}
    (hLui : iLui = 1#1 → op = Decode.opLui) (hAui : iAui = 1#1 → op = Decode.opAuipc)
    (hJal : iJal = 1#1 → op = Decode.opJal) (hJlr : iJlr = 1#1 → op = Decode.opJalr)
    (hBr : iBr = 1#1 → op = Decode.opBranch) (hLd : iLd = 1#1 → op = Decode.opLoad)
    (hSt : iSt = 1#1 → op = Decode.opStore) (hOpi : iOpi = 1#1 → op = Decode.opImm)
    (hOpr : iOpr = 1#1 → op = Decode.opReg ∧ b25 = false)
    (hM : iM = 1#1 → op = Decode.opReg ∧ b25 = true) :
    ∃ tag : Fin 11, (tag = ⟨5, by decide⟩ → b25 = true) ∧
      (tag = ⟨0, by decide⟩ → iLd = 0#1 ∧ iSt = 0#1 ∧ iOpi = 0#1 ∧ iOpr = 0#1 ∧ iM = 0#1 ∧
        iLui = 0#1 ∧ iAui = 0#1 ∧ iJal = 0#1 ∧ iJlr = 0#1 ∧ iBr = 0#1) ∧
      (iLd, iSt, iOpi, iOpr, iM, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, iLui, iAui,
       iJal, iJlr, iBr, 0#1, 0#1, 0#1, 0#1, iFnc, iFncD, ()) = bareCls tag iFnc iFncD := by
  have hd : ∀ {a b : BitVec 1} {o1 o2 : BitVec 7},
      (a = 1#1 → op = o1) → (b = 1#1 → op = o2) → o1 ≠ o2 → a = 1#1 → b = 0#1 := fun ha hb hne h1 =>
    (bv1_cases _).elim id fun h2 => absurd ((ha h1).symm.trans (hb h2)) hne
  have hrm : iOpr = 1#1 → iM = 0#1 := fun h1 =>
    (bv1_cases _).elim id fun h2 => absurd ((hOpr h1).2.symm.trans (hM h2).2) (by decide)
  have hoR : iOpr = 1#1 → op = Decode.opReg := fun h => (hOpr h).1
  have hoM : iM = 1#1 → op = Decode.opReg := fun h => (hM h).1
  rcases bv1_cases iLd with rfl | rfl
  · rcases bv1_cases iSt with rfl | rfl
    · rcases bv1_cases iOpi with rfl | rfl
      · rcases bv1_cases iOpr with rfl | rfl
        · rcases bv1_cases iM with rfl | rfl
          · rcases bv1_cases iLui with rfl | rfl
            · rcases bv1_cases iAui with rfl | rfl
              · rcases bv1_cases iJal with rfl | rfl
                · rcases bv1_cases iJlr with rfl | rfl
                  · rcases bv1_cases iBr with rfl | rfl
                    · exact ⟨⟨0, by decide⟩, (fun h => absurd h (by decide)),
                        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                    · exact ⟨⟨10, by decide⟩, (fun h => absurd h (by decide)),
                        (fun h => absurd h (by decide)), rfl⟩
                  · exact ⟨⟨9, by decide⟩, (fun h => absurd h (by decide)),
                      (fun h => absurd h (by decide)), by rw [hd hJlr hBr (by decide) rfl]; rfl⟩
                · exact ⟨⟨8, by decide⟩, (fun h => absurd h (by decide)),
                    (fun h => absurd h (by decide)), by
                    rw [hd hJal hJlr (by decide) rfl, hd hJal hBr (by decide) rfl]; rfl⟩
              · exact ⟨⟨7, by decide⟩, (fun h => absurd h (by decide)),
                  (fun h => absurd h (by decide)), by
                  rw [hd hAui hJal (by decide) rfl, hd hAui hJlr (by decide) rfl,
                    hd hAui hBr (by decide) rfl]; rfl⟩
            · exact ⟨⟨6, by decide⟩, (fun h => absurd h (by decide)),
                (fun h => absurd h (by decide)), by
                rw [hd hLui hAui (by decide) rfl, hd hLui hJal (by decide) rfl,
                  hd hLui hJlr (by decide) rfl, hd hLui hBr (by decide) rfl]; rfl⟩
          · exact ⟨⟨5, by decide⟩, fun _ => (hM rfl).2, (fun h => absurd h (by decide)), by
              rw [hd hoM hLui (by decide) rfl, hd hoM hAui (by decide) rfl,
                hd hoM hJal (by decide) rfl, hd hoM hJlr (by decide) rfl,
                hd hoM hBr (by decide) rfl]; rfl⟩
        · exact ⟨⟨4, by decide⟩, (fun h => absurd h (by decide)),
            (fun h => absurd h (by decide)), by
            rw [hrm rfl, hd hoR hLui (by decide) rfl, hd hoR hAui (by decide) rfl,
              hd hoR hJal (by decide) rfl, hd hoR hJlr (by decide) rfl,
              hd hoR hBr (by decide) rfl]; rfl⟩
      · exact ⟨⟨3, by decide⟩, (fun h => absurd h (by decide)),
          (fun h => absurd h (by decide)), by
          rw [hd hOpi hoR (by decide) rfl, hd hOpi hoM (by decide) rfl,
            hd hOpi hLui (by decide) rfl, hd hOpi hAui (by decide) rfl,
            hd hOpi hJal (by decide) rfl, hd hOpi hJlr (by decide) rfl,
            hd hOpi hBr (by decide) rfl]; rfl⟩
    · exact ⟨⟨2, by decide⟩, (fun h => absurd h (by decide)),
        (fun h => absurd h (by decide)), by
        rw [hd hSt hOpi (by decide) rfl, hd hSt hoR (by decide) rfl, hd hSt hoM (by decide) rfl,
          hd hSt hLui (by decide) rfl, hd hSt hAui (by decide) rfl, hd hSt hJal (by decide) rfl,
          hd hSt hJlr (by decide) rfl, hd hSt hBr (by decide) rfl]; rfl⟩
  · exact ⟨⟨1, by decide⟩, (fun h => absurd h (by decide)),
      (fun h => absurd h (by decide)), by
      rw [hd hLd hSt (by decide) rfl, hd hLd hOpi (by decide) rfl, hd hLd hoR (by decide) rfl,
        hd hLd hoM (by decide) rfl, hd hLd hLui (by decide) rfl, hd hLd hAui (by decide) rfl,
        hd hLd hJal (by decide) rfl, hd hLd hJlr (by decide) rfl, hd hLd hBr (by decide) rfl]; rfl⟩

private theorem rv32ClassifyEval_bare_tag (inst : BitVec 32)
    (hBare : IsBareMModeRv32imInst inst) :
    ∃ (tag : Fin 11) (iFnc iFncD : BitVec 1),
      (tag = ⟨5, by decide⟩ → inst.extractLsb' 25 1 = 1#1) ∧
      (tag = ⟨0, by decide⟩ → (iFnc ||| iFncD) = 1#1) ∧
      rv32ClassifyEval inst = bareCls tag iFnc iFncD := by
  have hLeg : rv32LegalOfClassEval (rv32ClassifyEval inst) = 1#1 :=
    rv32LegalEval_of_decode_legal inst hBare.2.1
  have hEq := (rv32Decode_legal_eq_ctrlOf_full inst hLeg).trans (ctrlOfEval_eq_fast inst _)
  have hOps := rv32ClassifyEval_op_facts inst
  unfold IsBareMModeRv32imInst at hBare
  rw [hEq] at hBare
  generalize hCls : rv32ClassifyEval inst = cls at hLeg hOps hBare
  rcases cls with ⟨iLd, iSt, iOpi, iOpr, iM, iAes, iLr, iSc, iAmo, iCsr, iSf, iLui, iAui,
    iJal, iJlr, iBr, iEcl, iEbk, iXrt, iWfi, iFnc, iFncD, ⟨⟩⟩
  have hCsr0 : iCsr = 0#1 := hBare.2.2.1
  have hAes0 : iAes = 0#1 := hBare.2.2.2.1
  have hSf0 : iSf = 0#1 := hBare.2.2.2.2.2.2.1
  obtain ⟨hLr0, hSc0, hAmo0⟩ := bare_lrsc_amo_zero _ _ _ _ _ _ _ _ _ hBare.2.2.2.2.1
  obtain ⟨hEcl0, hEbk0, hXrt0, hWfi0⟩ := bare_env_zero iEbk iEcl iWfi iXrt hBare.2.2.2.2.2.2.2.2.1
  have hLegEq : rv32LegalOfClassEval
      (iLd, iSt, iOpi, iOpr, iM, iAes, iLr, iSc, iAmo, iCsr, iSf, iLui, iAui,
       iJal, iJlr, iBr, iEcl, iEbk, iXrt, iWfi, iFnc, iFncD, ()) =
      ((iLd ||| (iSt ||| (iOpi ||| (iOpr ||| (iM ||| (iAes ||| (iLr ||| (iSc ||| (iAmo |||
        (iCsr ||| (iSf ||| (iLui ||| (iAui ||| (iJal ||| (iJlr ||| (iBr ||| (iEcl ||| (iEbk |||
        (iXrt ||| iWfi))))))))))))))))))) ||| (iFnc ||| iFncD)) := rfl
  rw [hLegEq, hAes0, hLr0, hSc0, hAmo0, hCsr0, hSf0, hEcl0, hEbk0, hXrt0, hWfi0] at hLeg
  dsimp only [Decode.Rv32ClassRec.ofQ] at hOps
  obtain ⟨hOp_Lui, hOp_Aui, hOp_Jal, hOp_Jlr, hOp_Br, hOp_Ld, hOp_St, hOp_Opi,
    hOp_Opr, hOp_M⟩ := hOps
  obtain ⟨tag, hM25, hZero, hClsEq⟩ :=
    atMostOne10 (iFnc := iFnc) (iFncD := iFncD)
      hOp_Lui hOp_Aui hOp_Jal hOp_Jlr hOp_Br hOp_Ld hOp_St hOp_Opi hOp_Opr hOp_M
  refine ⟨tag, iFnc, iFncD,
    fun hm => by rw [bv1_extract_eq_ofBool, hM25 hm]; decide, ?_, ?_⟩
  · intro ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hZero ht
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hLeg
    simp only [bv1_zero_or, bv1_or_zero] at hLeg; exact hLeg
  · rw [hAes0, hLr0, hSc0, hAmo0, hCsr0, hSf0, hEcl0, hEbk0, hXrt0, hWfi0]; exact hClsEq

private theorem bareMMode_props_of_tag (tag : Fin 11) (f3 : BitVec 3)
    (b25 b27 b28 b30 b31 bRdNz b12 b13 : BitVec 1) (b7_7 : BitVec 7) (b15_5 : BitVec 5)
    (iFnc iFncD : BitVec 1) (hM25 : tag = ⟨5, by decide⟩ → b25 = 1#1) :
    let c := (Decode.Rv32DecodedRec.ofQ
      (fastCtrlOfBits f3 b25 b27 b28 b30 b31 bRdNz b12 b13 b7_7 b15_5
        (bareCls tag iFnc iFncD))).ctrl
    (c.rfWe = 1#1 → c.bypEx = 1#1 →
      c.memEn = 0#1 ∧ c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.shiftCtrl = .disable) ∧
    (c.rfWe = 1#1 → c.bypMem = 1#1 → c.memEn = 0#1 ∧ c.isMul = 0#1) ∧
    (c.memEn = 1#1 → c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.branchCtrl = .inc ∧
      c.aluCtrl = .addSub ∧ c.shiftCtrl = .disable ∧ (c.memWr = 1#1 → c.rfWe = 0#1)) ∧
    (c.isMul = 1#1 → c.memEn = 0#1 ∧ c.isDiv = 0#1) ∧
    (c.isDiv = 1#1 → c.memEn = 0#1 ∧ c.isMul = 0#1 ∧ c.isRs2Signed = c.isRs1Signed) ∧
    (c.predBranched = 1#1 → c.memEn = 0#1 ∧ (c.branchCtrl = .jal ∨ c.branchCtrl = .b)) := by
  dsimp only [Decode.Rv32DecodedRec.ofQ, Decode.DecodedCtrlRec.ofQ, fastCtrlOfBits, bareCls]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · revert tag f3 b25 b30 bRdNz hM25; decide +kernel
  · revert tag f3 b25 bRdNz hM25; decide +kernel
  · clear hM25; revert tag f3 b27 b28 b30 bRdNz; decide +kernel
  · clear hM25; revert tag f3; decide +kernel
  · intro hDiv; refine ⟨?_, ?_, rfl⟩
    · clear hM25; revert tag f3 hDiv; decide +kernel
    · clear hM25; revert tag f3 hDiv; decide +kernel
  · clear hM25; revert tag b31; decide +kernel

private theorem rsUse_of_tag (tag : Fin 11) (f3 : BitVec 3)
    (b25 b27 b28 b30 b31 bRdNz b12 b13 : BitVec 1) (b7_7 : BitVec 7) (b15_5 : BitVec 5)
    (iFnc iFncD : BitVec 1) (hOther : tag = ⟨0, by decide⟩ → (iFnc ||| iFncD) = 1#1) :
    let d := Decode.Rv32DecodedRec.ofQ
      (fastCtrlOfBits f3 b25 b27 b28 b30 b31 bRdNz b12 b13 b7_7 b15_5 (bareCls tag iFnc iFncD))
    let c := d.ctrl
    (c.src1Ctrl = .rs1 → d.rs1Use = 1#1) ∧ (c.src2Ctrl = .rs2 → d.rs2Use = 1#1) ∧
    (c.branchCtrl = .jalr → d.rs1Use = 1#1) ∧
    (c.isMul = 1#1 → d.rs1Use = 1#1 ∧ d.rs2Use = 1#1) ∧
    (c.isDiv = 1#1 → d.rs1Use = 1#1 ∧ d.rs2Use = 1#1) ∧
    (c.memEn = 1#1 → c.memWr = 1#1 → d.rs2Use = 1#1) := by
  dsimp only [Decode.Rv32DecodedRec.ofQ, Decode.DecodedCtrlRec.ofQ, fastCtrlOfBits, bareCls]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · revert tag f3 iFnc iFncD hOther; decide +kernel
  · revert tag iFnc iFncD hOther; decide +kernel
  · clear hOther; revert tag f3 iFncD; decide +kernel
  · clear hOther; revert tag f3 iFncD; decide +kernel
  · clear hOther; revert tag f3 iFncD; decide +kernel
  · clear hOther; revert tag b28 b27; decide +kernel

public section

/-- Exact bare-M-mode RV32IM control-signal invariants on live `DecodeSpecs.rv32DecodeEval`. -/
theorem rv32Decode_bareMMode_props (inst : BitVec 32) (hBare : IsBareMModeRv32imInst inst) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    (c.rfWe = 1#1 → inst.extractLsb' 7 5 ≠ 0#5) ∧
    (c.rfWe = 1#1 → c.bypEx = 1#1 →
      c.memEn = 0#1 ∧ c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.shiftCtrl = .disable) ∧
    (c.rfWe = 1#1 → c.bypMem = 1#1 → c.memEn = 0#1 ∧ c.isMul = 0#1) ∧
    (c.memEn = 1#1 → c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.branchCtrl = .inc ∧
      c.aluCtrl = .addSub ∧ c.shiftCtrl = .disable ∧ (c.memWr = 1#1 → c.rfWe = 0#1)) ∧
    (c.isMul = 1#1 → c.memEn = 0#1 ∧ c.isDiv = 0#1) ∧
    (c.isDiv = 1#1 → c.memEn = 0#1 ∧ c.isMul = 0#1 ∧ c.isRs2Signed = c.isRs1Signed) ∧
    (c.predBranched = 1#1 → c.memEn = 0#1 ∧ (c.branchCtrl = .jal ∨ c.branchCtrl = .b)) := by
  have hLeg : rv32LegalEval inst = 1#1 := rv32LegalEval_of_decode_legal inst hBare.2.1
  refine ⟨(rv32Decode_ctrl_invariants inst hLeg).1, ?_⟩
  obtain ⟨tag, iFnc, iFncD, hM25, _, hCls⟩ := rv32ClassifyEval_bare_tag inst hBare
  rw [rv32Decode_legal_eq_ctrlOf_full inst hLeg, hCls, ctrlOfEval_eq_fast]
  exact bareMMode_props_of_tag tag _ _ _ _ _ _ _ _ _ _ _ iFnc iFncD hM25

/-- Bare-M-mode RV32IM operand-usage soundness: every datapath consumer of `rs1`/`rs2`
implies `rs1Use = 1#1` / `rs2Use = 1#1`. -/
theorem rv32Decode_bareMMode_rsUse (inst : BitVec 32) (hBare : IsBareMModeRv32imInst inst) :
    let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
    let c := d.ctrl
    (c.src1Ctrl = .rs1 → d.rs1Use = 1#1) ∧
    (c.src2Ctrl = .rs2 → d.rs2Use = 1#1) ∧
    (c.branchCtrl = .jalr → d.rs1Use = 1#1) ∧
    (c.isMul = 1#1 → d.rs1Use = 1#1 ∧ d.rs2Use = 1#1) ∧
    (c.isDiv = 1#1 → d.rs1Use = 1#1 ∧ d.rs2Use = 1#1) ∧
    (c.memEn = 1#1 → c.memWr = 1#1 → d.rs2Use = 1#1) := by
  have hLeg : rv32LegalEval inst = 1#1 := rv32LegalEval_of_decode_legal inst hBare.2.1
  obtain ⟨tag, iFnc, iFncD, _, hOther, hCls⟩ := rv32ClassifyEval_bare_tag inst hBare
  dsimp only
  rw [rv32Decode_legal_eq_ctrlOf_full inst hLeg, hCls, ctrlOfEval_eq_fast]
  exact rsUse_of_tag tag _ _ _ _ _ _ _ _ _ _ _ iFnc iFncD hOther

private noncomputable def srcPluginTail (s1 s2 : BitVec 32) (fz lu us : BitVec 1) :
    AluBranchShift.SrcOut.qtype.interp :=
  let s2Eff := if (fz != 0#1) = true then 0#32 else s2
  let addSub := if (us != 0#1) = true then s1 - s2Eff else s1 + s2Eff
  let less := if (BitVec.ofBool (s1.extractLsb' 31 1 == s2.extractLsb' 31 1) != 0#1) = true
    then addSub.extractLsb' 31 1
    else if (lu != 0#1) = true then s2.extractLsb' 31 1 else s1.extractLsb' 31 1
  (s1, s2, addSub, less, ())

private theorem srcPluginFn_eq (isRvc : BitVec 1) (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (s1c : Src1Ctrl.qtype.interp) (s2c : Src2Ctrl.qtype.interp) (fz lu us : BitVec 1) :
    evalQFns AluBranchShift.srcPluginFn (isRvc, rs1, rs2, pc, instHi, s1c, s2c, fz, lu, us, ()) =
    srcPluginTail
      (if (BitVec.ofBool (asBv2 s1c == Src1Ctrl.rs1.toQ) != 0#1) = true then rs1
       else if (BitVec.ofBool (asBv2 s1c == Src1Ctrl.imu.toQ) != 0#1) = true then
         (AluBranchShift.immU (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
       else if (BitVec.ofBool (asBv2 s1c == Src1Ctrl.pcInc.toQ) != 0#1) = true then
         (if (isRvc != 0#1) = true then 2#32 else 4#32)
       else BitVec.zeroExtend 32 (instHi.extractLsb' 8 5))
      (if (BitVec.ofBool (asBv2 s2c == Src2Ctrl.rs2.toQ) != 0#1) = true then rs2
       else if (BitVec.ofBool (asBv2 s2c == Src2Ctrl.imi.toQ) != 0#1) = true then
         (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
       else if (BitVec.ofBool (asBv2 s2c == Src2Ctrl.ims.toQ) != 0#1) = true then
         (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
       else pc)
      fz lu us := rfl

private theorem srcPluginFn_rs1_indep (pc rs1 rs1' rs2 : BitVec 32) (instHi : BitVec 25)
    (s1c : Src1Ctrl) (s2c : Src2Ctrl.qtype.interp) (fz lu us : BitVec 1) (hNe : s1c ≠ .rs1) :
    evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, instHi, s1c.toQ, s2c, fz, lu, us, ()) =
    evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1', rs2, pc, instHi, s1c.toQ, s2c, fz, lu, us, ()) := by
  rw [srcPluginFn_eq, srcPluginFn_eq]; congr 1
  cases s1c with | rs1 => exact absurd rfl hNe | imu | pcInc | urs1 => rfl

private theorem srcPluginFn_rs2_indep (pc rs1 rs2 rs2' : BitVec 32) (instHi : BitVec 25)
    (s1c : Src1Ctrl.qtype.interp) (s2c : Src2Ctrl) (fz lu us : BitVec 1) (hNe : s2c ≠ .rs2) :
    evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, instHi, s1c, s2c.toQ, fz, lu, us, ()) =
    evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2', pc, instHi, s1c, s2c.toQ, fz, lu, us, ()) := by
  rw [srcPluginFn_eq, srcPluginFn_eq]; congr 1
  cases s2c with | rs2 => exact absurd rfl hNe | imi | ims | pc => rfl

/-- `AluBranchShift.srcPluginFn` is invariant under unused `rs1`/`rs2` for bare M-mode RV32IM. -/
theorem srcPluginFn_eq_of_rsUse (inst pc rs1 rs1' rs2 rs2' : BitVec 32)
    (hBare : IsBareMModeRv32imInst inst)
    (h1 : (DecodeSpecs.rv32DecodeEval inst).2.1 = 1#1 → rs1 = rs1')
    (h2 : (DecodeSpecs.rv32DecodeEval inst).2.2.1 = 1#1 → rs2 = rs2') :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ()) =
    evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1', rs2', pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ()) := by
  have hUse := rv32Decode_bareMMode_rsUse inst hBare
  dsimp only
  have hS2Step : ∀ r : BitVec 32,
      evalQFns AluBranchShift.srcPluginFn (0#1, r, rs2, pc, inst.extractLsb' 7 25,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess, ()) =
      evalQFns AluBranchShift.srcPluginFn (0#1, r, rs2', pc, inst.extractLsb' 7 25,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess, ()) := by
    intro r
    by_cases hS2 :
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl = .rs2
    · rw [h2 (hUse.2.1 hS2)]
    · exact srcPluginFn_rs2_indep _ _ _ _ _ _ _ _ _ _ hS2
  by_cases hS1 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl = .rs1
  · rw [h1 (hUse.1 hS1)]; exact hS2Step rs1'
  · exact (srcPluginFn_rs1_indep _ _ _ _ _ _ _ _ _ _ hS1).trans (hS2Step rs1')

private theorem branchUnitFn_rs1_indep (pcHi : BitVec 31) (rs1 rs1' : BitVec 32)
    (instHi : BitVec 25) (bc : BranchCtrl) (pr : BitVec 1)
    (src : AluBranchShift.SrcOut.qtype.interp) (hNe : bc ≠ .jalr) :
    evalQFns AluBranchShift.branchUnitFn (bc.toQ, pr, 0#1, rs1, pcHi, instHi, src, ()) =
    evalQFns AluBranchShift.branchUnitFn (bc.toQ, pr, 0#1, rs1', pcHi, instHi, src, ()) := by
  cases bc with | jalr => exact absurd rfl hNe | inc | b | jal => rfl

/-- `AluBranchShift.branchUnitFn` is invariant under unused `rs1` for bare M-mode RV32IM. -/
theorem branchUnitFn_eq_of_rs1Use (inst : BitVec 32) (pcHi : BitVec 31)
    (rs1 rs1' : BitVec 32) (src : AluBranchShift.SrcOut.qtype.interp)
    (hBare : IsBareMModeRv32imInst inst)
    (h1 : (DecodeSpecs.rv32DecodeEval inst).2.1 = 1#1 → rs1 = rs1') :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, c.predBranched, 0#1, rs1, pcHi, inst.extractLsb' 7 25, src, ()) =
    evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, c.predBranched, 0#1, rs1', pcHi, inst.extractLsb' 7 25, src, ()) := by
  have hUse := rv32Decode_bareMMode_rsUse inst hBare
  dsimp only
  by_cases hB :
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl = .jalr
  · rw [h1 (hUse.2.2.1 hB)]
  · exact branchUnitFn_rs1_indep _ _ _ _ _ _ _ hB

end

private theorem bv32_lo1_zero_of_even (x : BitVec 32) (h : x.getLsbD 0 = false) :
    BitVec.cast (by decide : 31 + 1 = 32) (x.extractLsb' 1 31 ++ 0#1) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i = 0
  · subst h0; simpa [BitVec.getLsbD_eq_getElem] using h.symm
  · simp [h0, show i - 1 < 31 by omega, show 1 + (i - 1) = i by omega]

private theorem immJ_lsb0 (instHi : BitVec 25) :
    ((AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp).getLsbD 0 = false := by
  dsimp only [AluBranchShift.immJ, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [BitVec.getLsbD_signExtend]
  simp only [show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
    show (0 : Nat) < 1 + (8 + (1 + (10 + 1))) by decide, ↓reduceIte,
    BitVec.getLsbD_cast, BitVec.getLsbD_append]
  rfl

private theorem immB_lsb0 (instHi : BitVec 25) :
    ((AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp).getLsbD 0 = false := by
  dsimp only [AluBranchShift.immB, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [BitVec.getLsbD_signExtend]
  simp only [show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
    show (0 : Nat) < 1 + (1 + (6 + (4 + 1))) by decide, ↓reduceIte,
    BitVec.getLsbD_cast, BitVec.getLsbD_append]
  rfl

public section

/-- **BTFN Branch Prediction Exactness (`branchUnit_pred_spec`):**
Links `branchUnitFn` with `pred := c.predBranched` to `InstExecMatchesDatapath`'s `nextPc`
(which evaluates `branchUnitFn` with `pred := 0#1`) and `btfnPredNextPc`. -/
theorem branchUnit_pred_spec (pc inst rs1 : BitVec 32)
    (srcOut : AluBranchShift.SrcOut.qtype.interp)
    (hBare : IsBareMModeRv32imInst inst) (hPcAl : pc.extractLsb' 0 2 = 0#2) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let instHi := inst.extractLsb' 7 25
    let brPred := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, c.predBranched, 0#1, rs1, pc.extractLsb' 1 31, instHi, srcOut, ()))
    let brUnpred := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, instHi, srcOut, ()))
    let nextPc := if c.memEn = 1#1 then pc + 4#32
      else if brUnpred.branchDo = 1#1 then (brUnpred.targetPcHi ++ 0#1).cast (by decide)
      else pc + 4#32
    (brPred.branchDo = 1#1 →
      BitVec.cast (by decide : 31 + 1 = 32) (brPred.targetPcHi ++ 0#1) = nextPc) ∧
    (brPred.branchDo = 0#1 → btfnPredNextPc pc inst = nextPc) := by
  have hProps := rv32Decode_bareMMode_props inst hBare
  have hPcLsb0 : pc.getLsbD 0 = false := by
    simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun v : BitVec 2 => v.getLsbD 0) hPcAl
  have hPcRe : BitVec.cast (by decide : 31 + 1 = 32) (pc.extractLsb' 1 31 ++ 0#1) = pc :=
    bv32_lo1_zero_of_even pc hPcLsb0
  have hPc4Lsb0 : (pc + 4#32).getLsbD 0 = false := bv32_add_even pc 4#32 hPcLsb0 (by decide)
  dsimp only
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  let instHi := inst.extractLsb' 7 25
  let br (bc : BranchCtrl) (p : BitVec 1) := AluBranchShift.BranchOut.ofQ
    (evalQFns AluBranchShift.branchUnitFn
      (bc.toQ, p, 0#1, rs1, pc.extractLsb' 1 31, instHi, srcOut, ()))
  rcases bv1_cases c.predBranched with hP0 | hP1
  · have hBtfn : btfnPredNextPc pc inst = pc + 4#32 := by
      unfold btfnPredNextPc; change (if c.predBranched = 1#1 then _ else _) = _; simp [hP0]
    rcases bv1_cases c.memEn with hM0 | hM1
    · change ((br c.branchCtrl c.predBranched).branchDo = 1#1 → _) ∧ _
      rw [hP0, hBtfn, ite_eq_right (by rw [hM0]; decide)]
      exact ⟨fun h1 => by rw [ite_eq_left h1], fun h0 => by rw [ite_eq_right (by rw [h0]; decide)]⟩
    · have hBrInc : c.branchCtrl = .inc := (hProps.2.2.2.1 hM1).2.2.1
      have hDo0 : (br .inc 0#1).branchDo = 0#1 := by change (0#1 ^^^ 0#1) = 0#1; decide
      change ((br c.branchCtrl c.predBranched).branchDo = 1#1 → _) ∧ _
      rw [hP0, hBtfn, ite_eq_left hM1, hBrInc, hDo0]
      exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  · obtain ⟨hM0, hBrJB⟩ := hProps.2.2.2.2.2.2 hP1
    have hBtfn : btfnPredNextPc pc inst = pc +
        (if c.branchCtrl = .jal then
          (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
         else (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
           (.var instHi)).interp) := by
      unfold btfnPredNextPc; change (if c.predBranched = 1#1 then _ else _) = _
      simp only [hP1, ↓reduceIte]; rfl
    change ((br c.branchCtrl c.predBranched).branchDo = 1#1 → _) ∧ _
    rw [hP1, hBtfn, ite_eq_right (by rw [hM0]; decide)]
    rcases hBrJB with hJ | hB
    · rw [hJ]
      have hPred0 : (br .jal 1#1).branchDo = 0#1 := by change (1#1 ^^^ 1#1) = 0#1; decide
      have hUn1 : (br .jal 0#1).branchDo = 1#1 := by change (1#1 ^^^ 0#1) = 1#1; decide
      have hTgt : (br .jal 0#1).targetPcHi =
          (pc + (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
            (.var instHi)).interp).extractLsb' 1 31 := by
        change ((BitVec.cast (by decide : 31 + 1 = 32) (pc.extractLsb' 1 31 ++ 0#1)) +
          (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
            (.var instHi)).interp).extractLsb' 1 31 = _; rw [hPcRe]
      rw [hPred0, hUn1, hTgt, ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨fun h => absurd h (by decide), fun _ =>
        (bv32_lo1_zero_of_even _ (bv32_add_even pc _ hPcLsb0 (immJ_lsb0 instHi))).symm⟩
    · rw [hB]
      let condB := (br .b 0#1).branchDo
      have hPredEq : (br .b 1#1).branchDo = condB ^^^ 1#1 :=
        (by decide : ∀ x : BitVec 1, x ^^^ 1#1 = (x ^^^ 0#1) ^^^ 1#1) _
      have hTgtPred : (br .b 1#1).targetPcHi = (pc + 4#32).extractLsb' 1 31 := by
        change ((BitVec.cast (by decide : 31 + 1 = 32) (pc.extractLsb' 1 31 ++ 0#1)) +
          4#32).extractLsb' 1 31 = _; rw [hPcRe]
      have hTgtUn : (br .b 0#1).targetPcHi =
          (pc + (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
            (.var instHi)).interp).extractLsb' 1 31 := by
        change ((BitVec.cast (by decide : 31 + 1 = 32) (pc.extractLsb' 1 31 ++ 0#1)) +
          (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
            (.var instHi)).interp).extractLsb' 1 31 = _; rw [hPcRe]
      rw [hPredEq, hTgtPred, hTgtUn, ite_eq_right (by decide : BranchCtrl.b ≠ BranchCtrl.jal)]
      change (condB ^^^ 1#1 = 1#1 → _ = if condB = 1#1 then _ else _) ∧
        (condB ^^^ 1#1 = 0#1 → _ = if condB = 1#1 then _ else _)
      rcases bv1_cases condB with hC0 | hC1
      · rw [hC0, ite_eq_right (by decide : (0#1 : BitVec 1) ≠ 1#1)]
        exact ⟨fun _ => bv32_lo1_zero_of_even _ hPc4Lsb0, fun h => absurd h (by decide)⟩
      · rw [hC1, ite_eq_left rfl]
        exact ⟨fun h => absurd h (by decide),
          fun _ => (bv32_lo1_zero_of_even _ (bv32_add_even pc _ hPcLsb0 (immB_lsb0 instHi))).symm⟩

/-! ## 4. `MulDiv` Stage-1→2→WB & 32-Cycle `Div` Step Lemmas -/

/-- Exact 3-stage `MulDiv` completion: advancing `mulStage1` through `mulStage2Next` (`wbStuck = 0`)
and `mulWbResultFn` yields `mul3StageEval`. -/
theorem mul_stage1_stage2_wb_spec (op : BitVec 2) (a b : BitVec 32)
    (s1Init : MulDiv.MulStage1State.qtype.interp) (wbInit : MulDiv.MulWbState.qtype.interp) :
    let s1 := (MulDiv.mulStage1Next (var := QType.interp) (fn := QType.interpFn)
      (.const 0#1) (.const op) (.const a) (.const b) (.const s1Init)).interp
    let s2 := (MulDiv.mulStage2Next (var := QType.interp) (fn := QType.interpFn)
      (.const 0#1) (.const s1) (.const wbInit)).interp
    evalQFns MulDiv.mulWbResultFn (op, s2.1, s2.2.1, ()) =
      Rv32DatapathRef.mul3StageEval (MulOp.ofQ op) a b := by
  rcases bv2_cases op with rfl | rfl | rfl | rfl <;> rfl

/-- Right-append step for `DatapathIsaSpecs.divIter`. -/
theorem divIter_succ_right (rs2 : BitVec 32) :
    ∀ (k : Nat) (acc rs1 : BitVec 32),
      DatapathIsaSpecs.divIter rs2 (k + 1) acc rs1 =
        let (acc', rs1') := DatapathIsaSpecs.divIter rs2 k acc rs1
        let (acc'', qBit) := (MulDiv.divStep (var := QType.interp) (fn := QType.interpFn)
          (.const rs2) (.const acc') (.const (rs1'.extractLsb' 31 1))).interp
        (acc'', BitVec.append (rs1'.extractLsb' 0 31) qBit)
  | 0, acc, rs1 => rfl
  | k + 1, acc, rs1 => by
    dsimp only [DatapathIsaSpecs.divIter]
    exact divIter_succ_right rs2 k _ _

/-- Projections of `MulDiv.qMulDiv.stepFn` on `mulStage1`, `mulWb`, and `div`. -/
theorem qMulDiv_step_projs (md : MulDiv.MulDivState.qtype.interp)
    (dIn : MulDiv.DivRegsIn.qtype.interp) (memStuck : BitVec 1) (exOp wbOp : BitVec 2) :
    let md' := (MulDiv.qMulDiv.stepFn md (dIn, memStuck, exOp, wbOp, ())).1
    md'.1 = (MulDiv.stepDivRegs (var := QType.interp) (fn := QType.interpFn)
      (.var md.1) (.var dIn)).interp.1 ∧
    md'.2.1 = (MulDiv.mulStage1Next (var := QType.interp) (fn := QType.interpFn)
      (.var memStuck) (.var exOp) (.var dIn.2.2.2.2.2.2.2.2.2.1)
      (.var dIn.2.2.2.2.2.2.2.2.2.2.1) (.var md.2.1)).interp ∧
    md'.2.2.1 = (MulDiv.mulStage2Next (var := QType.interp) (fn := QType.interpFn)
      (.var dIn.2.1) (.var md.2.1) (.var md.2.2.1)).interp :=
  ⟨rfl, rfl, rfl⟩

/-- `MulDiv.mulStage2Next` holds when `wbStuck = 1#1`. -/
theorem mulStage2Next_hold (s1 : MulDiv.MulStage1State.qtype.interp)
    (cur : MulDiv.MulWbState.qtype.interp) :
    (MulDiv.mulStage2Next (var := QType.interp) (fn := QType.interpFn)
      (.const 1#1) (.const s1) (.const cur)).interp = cur := rfl

/-- Exact `stepDivRegs` transition cases (`launch`, `iterate < 32`, `complete at 32`,
`done hold`). -/
theorem stepDivRegs_cases (d : MulDiv.DivRegsState.qtype.interp)
    (inp : MulDiv.DivRegsIn.qtype.interp) (hRst0 : inp.1 = 0#1) :
    let d' := MulDiv.DivRegsState.ofQ
      (MulDiv.stepDivRegs (var := QType.interp) (fn := QType.interpFn) (.var d) (.var inp)).interp.1
    let dr := MulDiv.DivRegsState.ofQ d
    let sg := (MulDiv.divSigns (var := QType.interp) (fn := QType.interpFn) (.var inp)).interp
    -- (1) Launch: wbStuck = 0 and not iterating
    (inp.2.1 = 0#1 → (inp.2.2.1 &&& (inp.2.2.2.1 &&& BitVec.ofBool (dr.divDone == 0#1))) = 0#1 →
      d'.divDone = 0#1 ∧ d'.counter = 0#6 ∧ d'.rs2 = sg.2.1 ∧ d'.rs1 = sg.1 ∧
      d'.needRevert = sg.2.2.1 ∧ d'.accumulator = 0#32) ∧
    -- (2) Iterate (counter < 32): memValid = 1, memIsDiv = 1, divDone = 0
    (inp.2.2.1 = 1#1 → inp.2.2.2.1 = 1#1 → dr.divDone = 0#1 → dr.counter.toNat < 32 →
      let (acc', qBit) := (MulDiv.divStep (var := QType.interp) (fn := QType.interpFn)
        (.const dr.rs2) (.const dr.accumulator) (.const (dr.rs1.extractLsb' 31 1))).interp
      d'.divDone = 0#1 ∧ d'.counter.toNat = dr.counter.toNat + 1 ∧
      d'.rs2 = dr.rs2 ∧ d'.needRevert = dr.needRevert ∧
      d'.accumulator = acc' ∧ d'.rs1 = BitVec.append (dr.rs1.extractLsb' 0 31) qBit) ∧
    -- (3) Complete (counter = 32): memValid = 1, memIsDiv = 1, divDone = 0
    (inp.2.2.1 = 1#1 → inp.2.2.2.1 = 1#1 → dr.divDone = 0#1 → dr.counter = 32#6 →
      d'.divDone = 1#1 ∧ d'.counter = 33#6 ∧
      d'.divResult = (MulDiv.divPost (var := QType.interp) (fn := QType.interpFn)
        (.const dr.needRevert) (.const inp.2.2.2.2.1)
        (.const dr.accumulator) (.const dr.rs1)).interp) ∧
    -- (4) Done hold: wbStuck = 1, divDone = 1, counter = 33
    (inp.2.1 = 1#1 → dr.divDone = 1#1 → dr.counter = 33#6 →
      d'.divDone = 1#1 ∧ d'.counter = 33#6 ∧ d'.divResult = dr.divResult) := by
  rcases d with ⟨rs2, rs1, divRes, needRev, divDone, cnt, acc, ⟨⟩⟩
  rcases inp with ⟨rst, wbS, memV, memDiv, memI13, exDiv, exI13, exS1, exS2, exR1, exR2, ⟨⟩⟩
  dsimp only at hRst0; subst hRst0
  dsimp only [MulDiv.DivRegsState.ofQ, MulDiv.stepDivRegs, MulDiv.divPhase,
    MulDiv.DivRegsState.qtype, MulDiv.DivRegsIn.qtype, MulDiv.DivPhaseOut.qtype,
    MulDiv.DivSignsOut.qtype, MulDiv.DivRegsOut.qtype, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hWb0 hIt0; subst hWb0
    rw [bv1_zero_or, hIt0]
    simp only [show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, bv1_zero_or,
      show (1#1 != 0#1) = true by decide, ↓reduceIte]
    exact ⟨by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial,
      by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial⟩
  · intro hMV1 hMD1 hDD0 hLt; subst hMV1; subst hMD1; subst hDD0
    have hNe32 : (cnt == 32#6) = false :=
      beq_false_of_ne (fun h => by subst h; exact absurd hLt (by decide))
    have hNe33 : (cnt == 33#6) = false :=
      beq_false_of_ne (fun h => by subst h; exact absurd hLt (by decide))
    have hL0 : BitVec.ofBool ((wbS ||| 1#1) == 0#1) = 0#1 := by rw [bv1_or_one]; decide
    simp only [show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, bv1_one_and, hL0, hNe32, hNe33,
      bv1_zero_or, show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      show BitVec.ofBool false = 0#1 by decide, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by first | rfl | trivial, ?_, by first | rfl | trivial, by first | rfl | trivial,
      by first | rfl | trivial, by first | rfl | trivial⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro hMV1 hMD1 hDD0 hC32; subst hMV1; subst hMD1; subst hDD0; subst hC32
    have hL0 : BitVec.ofBool ((wbS ||| 1#1) == 0#1) = 0#1 := by rw [bv1_or_one]; decide
    simp only [show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, bv1_one_and, hL0, bv1_zero_or,
      show (32#6 == 32#6) = true by decide, show (32#6 == 33#6) = false by decide,
      show BitVec.ofBool true = 1#1 by decide, show BitVec.ofBool false = 0#1 by decide,
      show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by first | rfl | trivial, by decide, by first | rfl | trivial⟩
  · intro hWb1 hDD1 hC33; subst hWb1; subst hDD1; subst hC33
    have hZ0 : (memV &&& (memDiv &&& 0#1)) = 0#1 := by simp
    simp only [show BitVec.ofBool (1#1 == 0#1) = 0#1 by decide, hZ0, bv1_or_zero,
      show (33#6 == 32#6) = false by decide, show BitVec.ofBool false = 0#1 by decide,
      show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial⟩

/-! ## 5. `RegFile` `wbBuf` Coherence & 4-Tier `resolveOperand` Bypass Lemma -/

end

private theorem qvecGet_eq_getD {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (i : Fin n), qvecGet v i = v.getD d i.val
  | _ + 1, .cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, .cons _ tl, ⟨i + 1, h⟩ => qvecGet_eq_getD d tl ⟨i, Nat.lt_of_succ_lt_succ h⟩

public section

/-- Coherence invariant for `RegFile`'s 1-cycle WriteBack bypass buffer (`wbBuf`). -/
@[expose] def WbBufCoherent (rf : RegFile.RegFileState.interp) : Prop :=
  let r := RegFile.RegFileStateRec.ofQ rf
  r.wbBuf.valid = 1#1 →
    qvecGet r.regFile ⟨r.wbBuf.address.toNat, r.wbBuf.address.isLt⟩ = r.wbBuf.data

/-- `qRegFileNext` preserves `WbBufCoherent` whenever `rst = 0#1` and `bootX0Clr = 0#1`. -/
theorem regFileNext_wbBuf_preserve (rf : RegFile.RegFileState.interp)
    (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1)
    (hClr0 : (RegFile.RegFileStateRec.ofQ rf).bootX0Clr = 0#1) :
    WbBufCoherent (RegFile.qRegFileNext.stepFn rf (0#1, wbRd, wbFinal, wbFire, ())).1 := by
  rcases rf with ⟨clr, buf, regs, ⟨⟩⟩
  dsimp only [RegFile.RegFileStateRec.ofQ] at hClr0; subst hClr0
  intro hV'
  dsimp only [RegFile.RegFileStateRec.ofQ, RegFile.WbBypassBufRec.ofQ, QSeqModule.stepFn,
    RegFile.qRegFileNext, mkSeq, RegFile.regFileNext, RegFile.RegFileState,
    RegFile.RegFileStateRec.qtype, RegFile.WbBypassBuf, RegFile.WbBypassBufRec.qtype,
    RegFile.RegFileNextIn, RegFile.RegFileNextInRec.qtype, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt,
    QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp] at hV' ⊢
  rcases bv1_cases wbFire with rfl | rfl
  · exact absurd hV' (by decide)
  · simp only [bv1_zero_or, show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    change qvecGet (QVec.modify regs wbRd.toNat (fun _ => wbFinal))
      ⟨wbRd.toNat, wbRd.isLt⟩ = wbFinal
    rw [qvecGet_eq_getD 0#32, QVec.getD_modify_eq 0#32 regs (fun _ => wbFinal) wbRd.isLt]

private theorem resolveOperand_mux4 (eV eW eB mV mW mB wV wW : BitVec 1)
    (eRd mRd wRd addr : BitVec 5) (eD mD wD bufV rfV : BitVec 32)
    (hBuf : bufV = rfV)
    (hNoE : ¬(eV = 1#1 ∧ eW = 1#1 ∧ eB = 0#1 ∧ eRd = addr))
    (hNoM : ¬(mV = 1#1 ∧ mW = 1#1 ∧ mB = 0#1 ∧ mRd = addr)) :
    (if (((eV &&& eW) &&& (eB &&& BitVec.ofBool (eRd == addr))) != 0#1) = true then eD
     else if (((mV &&& mW) &&& (mB &&& BitVec.ofBool (mRd == addr))) != 0#1) = true then mD
     else if ((wV &&& (wW &&& BitVec.ofBool (wRd == addr))) != 0#1) = true then wD
     else bufV) =
    (if eV = 1#1 ∧ eW = 1#1 ∧ eRd = addr then eD
     else if mV = 1#1 ∧ mW = 1#1 ∧ mRd = addr then mD
     else if wV = 1#1 ∧ wW = 1#1 ∧ wRd = addr then wD else rfV) := by
  have hZ : ∀ (v w b : BitVec 1) (rd : BitVec 5), ¬(v = 1#1 ∧ w = 1#1 ∧ rd = addr) →
      ((v &&& w) &&& (b &&& BitVec.ofBool (rd == addr))) = 0#1 := fun v w b rd h => by
    rcases bv1_cases v with rfl | rfl; · simp
    rcases bv1_cases w with rfl | rfl; · simp
    simp [beq_false_of_ne (fun he => h ⟨rfl, rfl, he⟩)]
  by_cases hE : eV = 1#1 ∧ eW = 1#1 ∧ eRd = addr
  · obtain ⟨rfl, rfl, rfl⟩ := hE
    rcases bv1_cases eB with h0 | rfl; · exact absurd ⟨rfl, rfl, h0, rfl⟩ hNoE
    simp
  · rw [hZ eV eW eB eRd hE]
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, hE, ↓reduceIte]
    by_cases hM : mV = 1#1 ∧ mW = 1#1 ∧ mRd = addr
    · obtain ⟨rfl, rfl, rfl⟩ := hM
      rcases bv1_cases mB with h0 | rfl; · exact absurd ⟨rfl, rfl, h0, rfl⟩ hNoM
      simp
    · rw [hZ mV mW mB mRd hM]
      simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, hM, ↓reduceIte]
      by_cases hW : wV = 1#1 ∧ wW = 1#1 ∧ wRd = addr
      · obtain ⟨rfl, rfl, rfl⟩ := hW; simp
      · have hW0 : (wV &&& (wW &&& BitVec.ofBool (wRd == addr))) = 0#1 := by
          rcases bv1_cases wV with rfl | rfl; · simp
          rcases bv1_cases wW with rfl | rfl; · simp
          simp [beq_false_of_ne (fun he => hW ⟨rfl, rfl, he⟩)]
        rw [hW0]
        simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, hW, ↓reduceIte]
        exact hBuf

/-- Under `WbBufCoherent`, `resolveOperand` returns the exact 4-tier age-ordered forwarded value
(`Ex > Mem > WB > RegFile`), provided neither `ex` nor `mem` has an unbypassable write to `addr`. -/
theorem resolveOperand_value_exact (rf : RegFile.RegFileState.interp)
    (rsUse : BitVec 1) (addr : BitVec 5)
    (exT memT : RegFile.BypassTap.interp) (wbT : RegFile.WbTap.interp)
    (hBuf : WbBufCoherent rf)
    (hNoExUnbyp : ¬(exT.1 = 1#1 ∧ exT.2.1 = 1#1 ∧ exT.2.2.1 = 0#1 ∧ exT.2.2.2.1 = addr))
    (hNoMemUnbyp : ¬(memT.1 = 1#1 ∧ memT.2.1 = 1#1 ∧ memT.2.2.1 = 0#1 ∧ memT.2.2.2.1 = addr)) :
    (RegFile.resolveOperand.eval (rf, rsUse, addr, exT, memT, wbT, ())).2.1 =
      if exT.1 = 1#1 ∧ exT.2.1 = 1#1 ∧ exT.2.2.2.1 = addr then exT.2.2.2.2.1
      else if memT.1 = 1#1 ∧ memT.2.1 = 1#1 ∧ memT.2.2.2.1 = addr then memT.2.2.2.2.1
      else if wbT.1 = 1#1 ∧ wbT.2.1 = 1#1 ∧ wbT.2.2.1 = addr then wbT.2.2.2.1
      else qvecGet rf.2.2.1 ⟨addr.toNat, addr.isLt⟩ := by
  rcases rf with ⟨clr, ⟨bV, bA, bD, ⟨⟩⟩, regs, ⟨⟩⟩
  rcases exT with ⟨eV, eW, eB, eRd, eD, ⟨⟩⟩
  rcases memT with ⟨mV, mW, mB, mRd, mD, ⟨⟩⟩
  rcases wbT with ⟨wV, wW, wRd, wD, ⟨⟩⟩
  dsimp only at hNoExUnbyp hNoMemUnbyp ⊢
  change (if (((eV &&& eW) &&& (eB &&& BitVec.ofBool (eRd == addr))) != 0#1) = true then eD
    else if (((mV &&& mW) &&& (mB &&& BitVec.ofBool (mRd == addr))) != 0#1) = true then mD
    else if ((wV &&& (wW &&& BitVec.ofBool (wRd == addr))) != 0#1) = true then wD
    else if ((bV &&& BitVec.ofBool (bA == addr)) != 0#1) = true then bD
    else regs.getD 0#32 addr.toNat) = _
  rw [← qvecGet_eq_getD 0#32 regs ⟨addr.toNat, addr.isLt⟩]
  refine resolveOperand_mux4 eV eW eB mV mW mB wV wW eRd mRd wRd addr eD mD wD _ _ ?_
    hNoExUnbyp hNoMemUnbyp
  rcases bv1_cases bV with rfl | rfl; · simp
  by_cases hEq : bA = addr
  · subst hEq; simp only [beq_self_eq_true, bv1_ofBool_true, bv1_one_and,
      show (1#1 != 0#1) = true by decide, ↓reduceIte]; exact (hBuf rfl).symm
  · simp [beq_false_of_ne hEq]

/-- When `rsUse = 1#1` and `resolveOperand.hazard = 0#1`, neither `ex` nor `mem` has an
unbypassable write to `addr`. -/
theorem resolveOperand_noUnbyp_of_noHazard (rf : RegFile.RegFileState.interp)
    (addr : BitVec 5) (exT memT : RegFile.BypassTap.interp) (wbT : RegFile.WbTap.interp)
    (hHz0 : (RegFile.resolveOperand.eval (rf, 1#1, addr, exT, memT, wbT, ())).1 = 0#1) :
    ¬(exT.1 = 1#1 ∧ exT.2.1 = 1#1 ∧ exT.2.2.1 = 0#1 ∧ exT.2.2.2.1 = addr) ∧
    ¬(memT.1 = 1#1 ∧ memT.2.1 = 1#1 ∧ memT.2.2.1 = 0#1 ∧ memT.2.2.2.1 = addr) := by
  rcases exT with ⟨eV, eW, eB, eRd, eD, ⟨⟩⟩
  rcases memT with ⟨mV, mW, mB, mRd, mD, ⟨⟩⟩
  change (1#1 &&& (((eV &&& eW) &&& (BitVec.ofBool (eB == 0#1) &&& BitVec.ofBool (eRd == addr))) |||
    ((mV &&& mW) &&& (BitVec.ofBool (mB == 0#1) &&& BitVec.ofBool (mRd == addr))))) = 0#1 at hHz0
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp [bv1_one_or] at hHz0
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp [bv1_or_one] at hHz0

/-! ## 6. `StageRegs` Full Next-State Projections & `DataCache` Stage-A→Stage-B Helpers -/

private theorem stageRegsNext_ex_vals (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp) :
    let st' := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let cur := StageRegs.PipeStagesStateRec.ofQ st
    let ar := StageRegs.StageArbCtrlRec.ofQ arb
    let dr := StageRegs.StageDatapathInRec.ofQ dp
    st'.ex.valid = (if ar.exStuck = 0#1 then ar.decValid &&& ar.decMoving
                    else BitVec.ofBool (ar.exRemoveIt == 0#1) &&& cur.ex.valid) ∧
    (ar.exStuck = 0#1 →
      st'.ex.pc = dr.decodePc ∧ st'.ex.inst = dr.decodeInst ∧ st'.ex.isRvc = dr.decodeIsRvc ∧
      st'.ex.ctrl = dr.decodeCtrl ∧ st'.ex.rs1 = dr.decodeRs1 ∧ st'.ex.rs2 = dr.decodeRs2) ∧
    (ar.exStuck = 1#1 →
      st'.ex.pc = cur.ex.pc ∧ st'.ex.inst = cur.ex.inst ∧ st'.ex.isRvc = cur.ex.isRvc ∧
      st'.ex.ctrl = cur.ex.ctrl ∧ st'.ex.rs1 = cur.ex.rs1 ∧ st'.ex.rs2 = cur.ex.rs2) := by
  rcases st with ⟨ex, mem, wb, ptw, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases bv1_cases exS with rfl | rfl <;> rfl
  · intro h; dsimp only [StageRegs.StageArbCtrlRec.ofQ] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; dsimp only [StageRegs.StageArbCtrlRec.ofQ] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stageRegsNext_mem_vals (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hForce0 : dp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let st' := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let cur := StageRegs.PipeStagesStateRec.ofQ st
    let ar := StageRegs.StageArbCtrlRec.ofQ arb
    let dr := StageRegs.StageDatapathInRec.ofQ dp
    st'.mem.valid = (if ar.memStuck = 0#1 then cur.ex.valid &&& ar.exMoving
                     else BitVec.ofBool (ar.memRemoveIt == 0#1) &&& cur.mem.valid) ∧
    (ar.memStuck = 0#1 →
      st'.mem.pc = cur.ex.pc ∧
      st'.mem.inst.funct3 = cur.ex.inst.extractLsb' 12 3 ∧
      st'.mem.inst.rd = cur.ex.inst.extractLsb' 7 5 ∧
      st'.mem.ctrl = cur.ex.ctrl.mem ∧
      st'.mem.rs1 = cur.ex.rs1 ∧ st'.mem.branchDo = dr.exBranchDo ∧
      st'.mem.rfData = dr.exAluOut ∧ st'.mem.storeData = dr.exStoreData ∧
      st'.mem.shiftRight = dr.exShiftRight ∧ st'.mem.branchCalcHi31 = dr.exBranchCalcHi31) ∧
    (ar.memStuck = 1#1 →
      st'.mem.pc = cur.mem.pc ∧ st'.mem.inst = cur.mem.inst ∧ st'.mem.ctrl = cur.mem.ctrl ∧
      st'.mem.rs1 = cur.mem.rs1 ∧ st'.mem.branchDo = cur.mem.branchDo ∧
      st'.mem.rfData = cur.mem.rfData ∧ st'.mem.storeData = cur.mem.storeData ∧
      st'.mem.shiftRight = cur.mem.shiftRight ∧
      st'.mem.branchCalcHi31 = cur.mem.branchCalcHi31) := by
  rcases st with ⟨ex, mem, wb, ptw, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dPc, dI, dRvc, dC, dR1, dR2, aO, bD, bH, shR, stD, mRfW, fDp,
    pAdr, dcRef, mCl, ⟨⟩⟩
  dsimp only at hForce0; subst hForce0
  refine ⟨?_, ?_, ?_⟩
  · rcases bv1_cases mS with rfl | rfl <;> rfl
  · intro h; dsimp only [StageRegs.StageArbCtrlRec.ofQ] at h; subst h
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases ex with ⟨exV, exPc, exI, exRvc, ⟨⟨⟨ecEnv, ecAes, ecMul, ecMe, ecLr, ecMw, ecRf, ⟨⟩⟩,
      ecBm, ecCsr, ecDiv, ecSh, ⟨⟩⟩, ecRest⟩, exR1, exR2, ⟨⟩⟩
    have hLr : (BitVec.ofBool (0#1 == 0#1) &&& ecLr) = ecLr := by simp [bv1_one_and]
    change StageRegs.MemCtrlRec.ofQ
      ((ecEnv, ecAes, ecMul, ecMe, BitVec.ofBool (0#1 == 0#1) &&& ecLr, ecMw, ecRf, ()),
       ecBm, ecCsr, ecDiv, ecSh, ()) = _
    rw [hLr]; rfl
  · intro h; dsimp only [StageRegs.StageArbCtrlRec.ofQ] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ite_wb_pc {wS wE : BitVec 1} {a b : BitVec 32} (hE : wE = 0#1) :
    (wS = 0#1 → (if ((BitVec.ofBool (wS == 0#1) &&& BitVec.ofBool (wE == 0#1)) != 0#1) = true
      then a else b) = a) ∧
    (wS = 1#1 → (if ((BitVec.ofBool (wS == 0#1) &&& BitVec.ofBool (wE == 0#1)) != 0#1) = true
      then a else b) = b) := by
  subst hE; exact ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩

private theorem stageRegsNext_wb_vals (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hWbExc0 : arb.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let st' := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let cur := StageRegs.PipeStagesStateRec.ofQ st
    let ar := StageRegs.StageArbCtrlRec.ofQ arb
    let dr := StageRegs.StageDatapathInRec.ofQ dp
    st'.wb.valid = (if ar.wbStuck = 0#1 then cur.mem.valid &&& ar.memMoving
                    else BitVec.ofBool (ar.wbRemoveIt == 0#1) &&& cur.wb.valid) ∧
    (ar.wbStuck = 0#1 →
      st'.wb.pc = cur.mem.pc ∧
      st'.wb.inst.funct3 = cur.mem.inst.funct3 ∧
      st'.wb.inst.rd = cur.mem.inst.rd ∧
      st'.wb.ctrl = cur.mem.ctrl.wb ∧
      st'.wb.rfData = dr.memRfWriteData ∧ st'.wb.storeData = cur.mem.storeData) ∧
    (ar.wbStuck = 1#1 →
      st'.wb.pc = cur.wb.pc ∧ st'.wb.inst = cur.wb.inst ∧ st'.wb.ctrl = cur.wb.ctrl ∧
      st'.wb.rfData = cur.wb.rfData ∧ st'.wb.storeData = cur.wb.storeData) := by
  rcases st with ⟨ex, ⟨mV, mPc, mRest⟩, ⟨wV, wPc, wRest⟩, ptw, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  have hWbPc : (StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn (ex, (mV, mPc, mRest), (wV, wPc, wRest), ptw, ())
        (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()), dp, ())).1).wb.pc =
      if ((BitVec.ofBool (wS == 0#1) &&& BitVec.ofBool (wE == 0#1)) != 0#1) = true
      then mPc else wPc := rfl
  have hWbExc' : wE = 0#1 := hWbExc0
  refine ⟨?_, ?_, ?_⟩
  · rcases bv1_cases wS with rfl | rfl <;> rfl
  · intro h; have hWS : wS = 0#1 := h
    have hPc := hWbPc.trans ((ite_wb_pc hWbExc').1 hWS)
    subst hWS; exact ⟨hPc, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; have hWS : wS = 1#1 := h
    have hPc := hWbPc.trans ((ite_wb_pc hWbExc').2 hWS)
    subst hWS; exact ⟨hPc, rfl, rfl, rfl, rfl⟩

/-- Full per-stage next-state projection of `StageRegs.qStageRegsStep` under `rst = 0#1` and
`forceDp = 0#1`, `wbExcValid = 0#1`. -/
theorem stageRegsNext_full_vals (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hWbExc0 : arb.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hForce0 : dp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let st' := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let cur := StageRegs.PipeStagesStateRec.ofQ st
    let ar := StageRegs.StageArbCtrlRec.ofQ arb
    let dr := StageRegs.StageDatapathInRec.ofQ dp
    -- ExStage
    st'.ex.valid = (if ar.exStuck = 0#1 then ar.decValid &&& ar.decMoving
                    else BitVec.ofBool (ar.exRemoveIt == 0#1) &&& cur.ex.valid) ∧
    (ar.exStuck = 0#1 →
      st'.ex.pc = dr.decodePc ∧ st'.ex.inst = dr.decodeInst ∧ st'.ex.isRvc = dr.decodeIsRvc ∧
      st'.ex.ctrl = dr.decodeCtrl ∧ st'.ex.rs1 = dr.decodeRs1 ∧ st'.ex.rs2 = dr.decodeRs2) ∧
    (ar.exStuck = 1#1 →
      st'.ex.pc = cur.ex.pc ∧ st'.ex.inst = cur.ex.inst ∧ st'.ex.isRvc = cur.ex.isRvc ∧
      st'.ex.ctrl = cur.ex.ctrl ∧ st'.ex.rs1 = cur.ex.rs1 ∧ st'.ex.rs2 = cur.ex.rs2) ∧
    -- MemStage
    st'.mem.valid = (if ar.memStuck = 0#1 then cur.ex.valid &&& ar.exMoving
                     else BitVec.ofBool (ar.memRemoveIt == 0#1) &&& cur.mem.valid) ∧
    (ar.memStuck = 0#1 →
      st'.mem.pc = cur.ex.pc ∧
      st'.mem.inst.funct3 = cur.ex.inst.extractLsb' 12 3 ∧
      st'.mem.inst.rd = cur.ex.inst.extractLsb' 7 5 ∧
      st'.mem.ctrl = cur.ex.ctrl.mem ∧
      st'.mem.rs1 = cur.ex.rs1 ∧ st'.mem.branchDo = dr.exBranchDo ∧
      st'.mem.rfData = dr.exAluOut ∧ st'.mem.storeData = dr.exStoreData ∧
      st'.mem.shiftRight = dr.exShiftRight ∧ st'.mem.branchCalcHi31 = dr.exBranchCalcHi31) ∧
    (ar.memStuck = 1#1 →
      st'.mem.pc = cur.mem.pc ∧ st'.mem.inst = cur.mem.inst ∧ st'.mem.ctrl = cur.mem.ctrl ∧
      st'.mem.rs1 = cur.mem.rs1 ∧ st'.mem.branchDo = cur.mem.branchDo ∧
      st'.mem.rfData = cur.mem.rfData ∧ st'.mem.storeData = cur.mem.storeData ∧
      st'.mem.shiftRight = cur.mem.shiftRight ∧
      st'.mem.branchCalcHi31 = cur.mem.branchCalcHi31) ∧
    -- WbStage
    st'.wb.valid = (if ar.wbStuck = 0#1 then cur.mem.valid &&& ar.memMoving
                    else BitVec.ofBool (ar.wbRemoveIt == 0#1) &&& cur.wb.valid) ∧
    (ar.wbStuck = 0#1 →
      st'.wb.pc = cur.mem.pc ∧
      st'.wb.inst.funct3 = cur.mem.inst.funct3 ∧
      st'.wb.inst.rd = cur.mem.inst.rd ∧
      st'.wb.ctrl = cur.mem.ctrl.wb ∧
      st'.wb.rfData = dr.memRfWriteData ∧ st'.wb.storeData = cur.mem.storeData) ∧
    (ar.wbStuck = 1#1 →
      st'.wb.pc = cur.wb.pc ∧ st'.wb.inst = cur.wb.inst ∧ st'.wb.ctrl = cur.wb.ctrl ∧
      st'.wb.rfData = cur.wb.rfData ∧ st'.wb.storeData = cur.wb.storeData) := by
  obtain ⟨hE1, hE2, hE3⟩ := stageRegsNext_ex_vals st arb dp
  obtain ⟨hM1, hM2, hM3⟩ := stageRegsNext_mem_vals st arb dp hForce0
  obtain ⟨hW1, hW2, hW3⟩ := stageRegsNext_wb_vals st arb dp hWbExc0
  exact ⟨hE1, hE2, hE3, hM1, hM2, hM3, hW1, hW2, hW3⟩

private theorem dcacheNext_loader_tagWr (inp : DataCache.DCacheNextIn.interp)
    (hRst0 : inp.1 = 0#1)
    (hFlDone : (dcCtrlFlusherCounter (dcCtrl inp.2.1)).extractLsb' 7 1 = 1#1) :
    let out := DataCache.dcacheNextMod.eval inp
    let st' := DataCache.DataCacheStateRec.ofQ out.1
    let st  := DataCache.DataCacheStateRec.ofQ inp.2.1
    let p2  := inp.2.2.1
    st'.ctrl.loaderValidPrev = st.ctrl.loaderValid ∧
    (st.ctrl.loaderValid = 0#1 → p2.2.2.1 = 0#1 → st'.ctrl.loaderValid = 0#1) ∧
    (st'.ctrl.loaderValid = 1#1 → p2.2.2.1 = 1#1 ∨ st.ctrl.loaderValid = 1#1) ∧
    (st.ctrl.loaderValid = 0#1 →
      ∀ w : Fin 4, qget((qvecGet out.2.1.2.1 w) .wr.wr_en) = 0#1) := by
  let c := inp.2.1.2.2.2.1
  let lV := c.2.2.2.2.2.2.2.1
  let lC := c.2.2.2.2.2.2.2.2.1
  let flC := c.2.2.2.1
  let fmRV := inp.2.2.2.2.2.2.1.2.2.2.2.1
  let p2Ldr := inp.2.2.1.2.2.1
  have hFlAct0 : BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) = 0#1 := by
    rw [show flC.extractLsb' 7 1 = 1#1 from hFlDone]; decide
  have hLV : (DataCache.DataCacheStateRec.ofQ
      (DataCache.dcacheNextMod.eval inp).1).ctrl.loaderValid =
      (BitVec.ofBool ((inp.1 ||| ((lV &&& fmRV) &&& BitVec.ofBool (lC == 7#3))) == 0#1) &&&
        (p2Ldr ||| lV)) := rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro hL0 hP0; rw [hLV, hRst0, show lV = 0#1 from hL0, show p2Ldr = 0#1 from hP0]; simp
  · intro hL'; rw [hLV] at hL'
    rcases bv1_cases p2Ldr with hP0 | hP1
    · rcases bv1_cases lV with hL0 | hL1
      · rw [hP0, hL0] at hL'; simp at hL'
      · exact Or.inr hL1
    · exact Or.inl hP1
  · intro hL0 w
    have hTW0 : (((lV &&& fmRV) &&& BitVec.ofBool (lC == 7#3)) |||
        (BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) &&&
          BitVec.ofBool ((inp.2.2.2.2.2.1.1 &&& inp.2.2.1.2.1) == 0#1))) = 0#1 := by
      rw [show lV = 0#1 from hL0, hFlAct0]; simp
    have hTagEn : ∀ w : Fin 4, ∃ mask : BitVec 1,
        qget((qvecGet (DataCache.dcacheNextMod.eval inp).2.1.2.1 w) .wr.wr_en) =
          ((((lV &&& fmRV) &&& BitVec.ofBool (lC == 7#3)) |||
            (BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) &&&
              BitVec.ofBool ((inp.2.2.2.2.2.1.1 &&& inp.2.2.1.2.1) == 0#1))) &&& mask) := by
      intro w'; rcases fin4_cases w' with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨mask, hEq⟩ := hTagEn w; rw [hEq, hTW0, bv1_zero_and]

private theorem dcacheNext_stageA_part (inp : DataCache.DCacheNextIn.interp) :
    let out := DataCache.dcacheNextMod.eval inp
    let st' := DataCache.DataCacheStateRec.ofQ out.1
    let st  := DataCache.DataCacheStateRec.ofQ inp.2.1
    let ex  := inp.2.2.2.1; let ms := inp.2.2.2.2.1
    (ms.2.1 = 1#1 → st'.stageA = st.stageA) ∧
    (ms.2.1 = 0#1 →
      st'.stageA.req = Lsu.LsuDcReqRec.ofQ ex.2.2.1 ∧
      st'.stageA.mask = Lsu.lsuByteMaskMod.eval (ex.2.1.extractLsb' 0 2, ex.2.2.1.2.1, ())) := by
  rcases inp with ⟨rst, ⟨sA, sBMmu, sB, ctrl, ⟨⟩⟩, p2,
    ⟨exV, exA, ⟨eWr, eSz, eLr, eAm, eSw, eAl, ⟨⟩⟩, ⟨⟩⟩, ⟨msV, msS, msA, msMmu, ⟨⟩⟩,
    wb, fm, rd, ⟨⟩⟩
  refine ⟨fun hMS1 => by dsimp only at hMS1; subst hMS1; rfl,
    fun hMS0 => by dsimp only at hMS0; subst hMS0; exact ⟨rfl, rfl⟩⟩

private theorem ite_stageB_mmu {wbS p2Ldr lV : BitVec 1}
    {a b : DataCache.DCacheMmuRspRec.qtype.interp} :
    (wbS = 1#1 → DataCache.DCacheMmuRspRec.ofQ (if ((BitVec.ofBool (wbS == 0#1) &&&
        BitVec.ofBool ((p2Ldr ||| lV) == 0#1)) != 0#1) = true then a else b) =
      DataCache.DCacheMmuRspRec.ofQ b) ∧
    (wbS = 0#1 → lV = 0#1 → p2Ldr = 0#1 → DataCache.DCacheMmuRspRec.ofQ
        (if ((BitVec.ofBool (wbS == 0#1) &&&
          BitVec.ofBool ((p2Ldr ||| lV) == 0#1)) != 0#1) = true then a else b) =
      DataCache.DCacheMmuRspRec.ofQ a) :=
  ⟨fun h => by subst h; simp, fun h1 h2 h3 => by subst h1 h2 h3; simp⟩

private theorem dcacheNext_stageB_part (inp : DataCache.DCacheNextIn.interp) :
    let out := DataCache.dcacheNextMod.eval inp
    let st' := DataCache.DataCacheStateRec.ofQ out.1
    let st  := DataCache.DataCacheStateRec.ofQ inp.2.1
    let p2  := inp.2.2.1; let ms := inp.2.2.2.2.1; let wb := inp.2.2.2.2.2.1
    (wb.2.1 = 1#1 → st'.stageB = st.stageB ∧ st'.stageBMmu = st.stageBMmu) ∧
    (wb.2.1 = 0#1 →
      st'.stageB.ways = inp.2.2.2.2.2.2.2.1.1 ∧
      st'.stageB.req = st.stageA.req ∧
      st'.stageB.mask = st.stageA.mask ∧
      st'.stageB.unaligned = Lsu.lsuIsMisalignedMod.eval
        (ms.2.2.1.extractLsb' 0 2, st.stageA.req.size, ()) ∧
      st'.stageB.tagErrs = (CacheCommon.wayTagErrors4 (var := QType.interp) (fn := QType.interpFn)
        (.const inp.2.2.2.2.2.2.2.1.2.1)).interp ∧
      st'.stageB.waysHits = (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
        (.const inp.2.2.2.2.2.2.2.1.2.1) (.const (ms.2.2.2.1.1.extractLsb' 12 20))).interp ∧
      (st.ctrl.loaderValid = 0#1 → p2.2.2.1 = 0#1 →
        st'.stageBMmu = DataCache.DCacheMmuRspRec.ofQ ms.2.2.2.1)) := by
  rcases inp with ⟨rst, st, p2, ex, ms, ⟨wbV, wbS, wbF, wbStD, ⟨⟩⟩, fm, rd, ⟨⟩⟩
  have hMmu : (DataCache.DataCacheStateRec.ofQ (DataCache.dcacheNextMod.eval
      (rst, st, p2, ex, ms, (wbV, wbS, wbF, wbStD, ()), fm, rd, ())).1).stageBMmu =
      DataCache.DCacheMmuRspRec.ofQ (if ((BitVec.ofBool (wbS == 0#1) &&&
          BitVec.ofBool ((p2.2.2.1 ||| st.2.2.2.1.2.2.2.2.2.2.2.1) == 0#1)) != 0#1) = true
        then ms.2.2.2.1 else st.2.1) := rfl
  refine ⟨?_, ?_⟩
  · intro hWS1; have hW1 : wbS = 1#1 := hWS1
    have hM := hMmu.trans (ite_stageB_mmu.1 hW1)
    subst hW1; exact ⟨rfl, hM⟩
  · intro hWS0; have hW0 : wbS = 0#1 := hWS0
    have hM : st.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 → p2.2.2.1 = 0#1 → _ :=
      fun hL hP => hMmu.trans (ite_stageB_mmu.2 hW0 hL hP)
    subst hW0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hL0 hP0 => hM hL0 hP0⟩

private theorem ramCmd_rd_projs {aW dW mW : Nat} {c : (Ram1w1rsCmd aW dW mW).interp}
    {en : BitVec 1} {addr : BitVec aW} (h : qget(c .rd) = (en, addr, ())) :
    qget(c .rd.rd_en) = en ∧ qget(c .rd.rd_addr) = addr :=
  ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩

private theorem dcacheNext_sramRd_part (inp : DataCache.DCacheNextIn.interp) (w : Fin 4) :
    let out := DataCache.dcacheNextMod.eval inp
    let ex  := inp.2.2.2.1; let ms := inp.2.2.2.2.1
    qget((qvecGet out.2.1.1 w) .rd.rd_en) = (ex.1 &&& BitVec.ofBool (ms.2.1 == 0#1)) ∧
    qget((qvecGet out.2.1.1 w) .rd.rd_addr) = ex.2.1.extractLsb' 2 10 ∧
    qget((qvecGet out.2.1.2.1 w) .rd.rd_en) = (ex.1 &&& BitVec.ofBool (ms.2.1 == 0#1)) ∧
    qget((qvecGet out.2.1.2.1 w) .rd.rd_addr) = ex.2.1.extractLsb' 5 7 := by
  have hD := ramCmd_rd_projs (show qget((qvecGet (DataCache.dcacheNextMod.eval inp).2.1.1 w) .rd) =
    (inp.2.2.2.1.1 &&& BitVec.ofBool (inp.2.2.2.2.1.2.1 == 0#1),
     inp.2.2.2.1.2.1.extractLsb' 2 10, ()) by
      rcases fin4_cases w with rfl | rfl | rfl | rfl <;> rfl)
  have hT := ramCmd_rd_projs (show
    qget((qvecGet (DataCache.dcacheNextMod.eval inp).2.1.2.1 w) .rd) =
    (inp.2.2.2.1.1 &&& BitVec.ofBool (inp.2.2.2.2.1.2.1 == 0#1),
     inp.2.2.2.1.2.1.extractLsb' 5 7, ()) by
      rcases fin4_cases w with rfl | rfl | rfl | rfl <;> rfl)
  exact ⟨hD.1, hD.2, hT.1, hT.2⟩

/-- `DataCache.dcacheNextMod` Stage-A, Stage-B, Stage-B MMU, loaderValid, and SRAM read-enable
projections under `rst = 0#1` and `dcFlushDone = 1#1`. -/
theorem dcacheNext_stageAB_projs (inp : DataCache.DCacheNextIn.interp)
    (hRst0 : inp.1 = 0#1)
    (hFlDone : (dcCtrlFlusherCounter (dcCtrl inp.2.1)).extractLsb' 7 1 = 1#1) :
    let out := DataCache.dcacheNextMod.eval inp
    let st' := DataCache.DataCacheStateRec.ofQ out.1
    let st  := DataCache.DataCacheStateRec.ofQ inp.2.1
    let p2  := inp.2.2.1
    let ex  := inp.2.2.2.1
    let ms  := inp.2.2.2.2.1
    let wb  := inp.2.2.2.2.2.1
    -- LoaderValid & LoaderValidPrev
    st'.ctrl.loaderValidPrev = st.ctrl.loaderValid ∧
    (st.ctrl.loaderValid = 0#1 → p2.2.2.1 = 0#1 → st'.ctrl.loaderValid = 0#1) ∧
    (st'.ctrl.loaderValid = 1#1 → p2.2.2.1 = 1#1 ∨ st.ctrl.loaderValid = 1#1) ∧
    -- Stage-A
    (ms.2.1 = 1#1 → st'.stageA = st.stageA) ∧
    (ms.2.1 = 0#1 →
      st'.stageA.req = Lsu.LsuDcReqRec.ofQ ex.2.2.1 ∧
      st'.stageA.mask = Lsu.lsuByteMaskMod.eval (ex.2.1.extractLsb' 0 2, ex.2.2.1.2.1, ())) ∧
    -- Stage-B & Stage-B MMU
    (wb.2.1 = 1#1 → st'.stageB = st.stageB ∧ st'.stageBMmu = st.stageBMmu) ∧
    (wb.2.1 = 0#1 →
      st'.stageB.ways = inp.2.2.2.2.2.2.2.1.1 ∧
      st'.stageB.req = st.stageA.req ∧
      st'.stageB.mask = st.stageA.mask ∧
      st'.stageB.unaligned = Lsu.lsuIsMisalignedMod.eval
        (ms.2.2.1.extractLsb' 0 2, st.stageA.req.size, ()) ∧
      st'.stageB.tagErrs = (CacheCommon.wayTagErrors4 (var := QType.interp) (fn := QType.interpFn)
        (.const inp.2.2.2.2.2.2.2.1.2.1)).interp ∧
      st'.stageB.waysHits = (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
        (.const inp.2.2.2.2.2.2.2.1.2.1) (.const (ms.2.2.2.1.1.extractLsb' 12 20))).interp ∧
      (st.ctrl.loaderValid = 0#1 → p2.2.2.1 = 0#1 →
        st'.stageBMmu = DataCache.DCacheMmuRspRec.ofQ ms.2.2.2.1)) ∧
    -- SRAM tag write disabled when loaderValid = 0 (since flActive = 0)
    (st.ctrl.loaderValid = 0#1 →
      ∀ w : Fin 4, qget((qvecGet out.2.1.2.1 w) .wr.wr_en) = 0#1) ∧
    -- SRAM read-enable and read-addresses
    (∀ w : Fin 4,
      qget((qvecGet out.2.1.1 w) .rd.rd_en) = (ex.1 &&& BitVec.ofBool (ms.2.1 == 0#1)) ∧
      qget((qvecGet out.2.1.1 w) .rd.rd_addr) = ex.2.1.extractLsb' 2 10 ∧
      qget((qvecGet out.2.1.2.1 w) .rd.rd_en) = (ex.1 &&& BitVec.ofBool (ms.2.1 == 0#1)) ∧
      qget((qvecGet out.2.1.2.1 w) .rd.rd_addr) = ex.2.1.extractLsb' 5 7) := by
  obtain ⟨hL1, hL2, hL3, hTW⟩ := dcacheNext_loader_tagWr inp hRst0 hFlDone
  obtain ⟨hA1, hA2⟩ := dcacheNext_stageA_part inp
  obtain ⟨hB1, hB2⟩ := dcacheNext_stageB_part inp
  exact ⟨hL1, hL2, hL3, hA1, hA2, hB1, hB2, hTW, dcacheNext_sramRd_part inp⟩

end

private theorem bv4_concat1_extract : ∀ b3 b2 b1 b0 : BitVec 1,
    let v := BitVec.cast (by decide : 1 + (1 + (1 + 1)) = 4)
      (b3 ++ BitVec.cast (by decide : 1 + (1 + 1) = 3)
        (b2 ++ BitVec.cast (by decide : 1 + 1 = 2) (b1 ++ b0)))
    v.extractLsb' 0 1 = b0 ∧ v.extractLsb' 1 1 = b1 ∧
    v.extractLsb' 2 1 = b2 ∧ v.extractLsb' 3 1 = b3 := by decide +kernel

public section

/-- `wayHits4` bit-level characterization: bit `w` of `wayHits4 tags tag` is `1#1` iff
`tagWordValid (tags w) = 1#1 ∧ tagWordAddr (tags w) = tag`. -/
theorem wayHits4_bit_iff (tags : QVec (BitVec 22) 4) (tag : BitVec 20) (w : Fin 4) :
    ((CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
      (.const tags) (.const tag)).interp).extractLsb' w.val 1 = 1#1 ↔
    tagWordValid (qvecGet tags w) = 1#1 ∧ tagWordAddr (qvecGet tags w) = tag := by
  dsimp only [CacheCommon.wayHits4, CacheCommon.tagHit, tagWordValid, tagWordAddr,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.plug, QType.default]
  rcases fin4_cases w with rfl | rfl | rfl | rfl
  · rw [(bv4_concat1_extract _ _ _ _).1, show (0#2).toNat = 0 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨0, by decide⟩, bv1_and_eq_one_iff]; simp [bv1_ofBool_eq_one_iff]
  · rw [(bv4_concat1_extract _ _ _ _).2.1, show (1#2).toNat = 1 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨1, by decide⟩, bv1_and_eq_one_iff]; simp [bv1_ofBool_eq_one_iff]
  · rw [(bv4_concat1_extract _ _ _ _).2.2.1, show (2#2).toNat = 2 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨2, by decide⟩, bv1_and_eq_one_iff]; simp [bv1_ofBool_eq_one_iff]
  · rw [(bv4_concat1_extract _ _ _ _).2.2.2, show (3#2).toNat = 3 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨3, by decide⟩, bv1_and_eq_one_iff]; simp [bv1_ofBool_eq_one_iff]

/-- `wayTagErrors4` bit-level characterization: bit `w` is `tagWordError (tags w)`. -/
theorem wayTagErrors4_bit_eq (tags : QVec (BitVec 22) 4) (w : Fin 4) :
    ((CacheCommon.wayTagErrors4 (var := QType.interp) (fn := QType.interpFn)
      (.const tags)).interp).extractLsb' w.val 1 = tagWordError (qvecGet tags w) := by
  dsimp only [CacheCommon.wayTagErrors4, tagWordError,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.plug, QType.default]
  rcases fin4_cases w with rfl | rfl | rfl | rfl
  · rw [(bv4_concat1_extract _ _ _ _).1, show (0#2).toNat = 0 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨0, by decide⟩]
  · rw [(bv4_concat1_extract _ _ _ _).2.1, show (1#2).toNat = 1 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨1, by decide⟩]
  · rw [(bv4_concat1_extract _ _ _ _).2.2.1, show (2#2).toNat = 2 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨2, by decide⟩]
  · rw [(bv4_concat1_extract _ _ _ _).2.2.2, show (3#2).toNat = 3 by decide,
      ← qvecGet_eq_getD 0#22 tags ⟨3, by decide⟩]

/-- `oneHotSelect4` on a 1-hot 4-bit mask returns the unique selected way's data. -/
theorem oneHotSelect4_eq_of_unique (hits : BitVec 4) (ways : QVec (BitVec 32) 4) (w : Fin 4)
    (hHit : hits.extractLsb' w.val 1 = 1#1)
    (hUniq : ∀ w' : Fin 4, hits.extractLsb' w'.val 1 = 1#1 → w' = w) :
    (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn) (t := .bits 32)
      (.const hits) (.const ways)).interp = qvecGet ways w := by
  rcases ways with ⟨d0, ⟨d1, ⟨d2, ⟨d3, ⟨⟩⟩⟩⟩⟩
  have hOther : ∀ w' : Fin 4, w' ≠ w → hits.extractLsb' w'.val 1 = 0#1 := fun w' hne => by
    rcases bv1_cases (hits.extractLsb' w'.val 1) with h0 | h1; exact h0
    exact absurd (hUniq w' h1) hne
  dsimp only [CacheCommon.oneHotSelect4, qvecGet, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.default]
  rcases fin4_cases w with rfl | rfl | rfl | rfl
  · simp only [hOther ⟨1, by decide⟩ (by decide), hOther ⟨2, by decide⟩ (by decide),
      hOther ⟨3, by decide⟩ (by decide)]; rfl
  · simp only [hHit, hOther ⟨2, by decide⟩ (by decide), hOther ⟨3, by decide⟩ (by decide)]
    exact (qvecGet_eq_getD _ _ ⟨1, by decide⟩).symm
  · simp only [hHit, hOther ⟨1, by decide⟩ (by decide), hOther ⟨3, by decide⟩ (by decide)]
    exact (qvecGet_eq_getD _ _ ⟨2, by decide⟩).symm
  · simp only [hHit, hOther ⟨1, by decide⟩ (by decide), hOther ⟨2, by decide⟩ (by decide)]
    exact (qvecGet_eq_getD _ _ ⟨3, by decide⟩).symm

end

private theorem col_of_refill0 {refillWr cpuWr : BitVec 1} {a1 a2 a3 : BitVec 10}
    {m0 m1 m2 : BitVec 4} {w1 w2 : BitVec 4} (h : refillWr = 0#1) :
    (if ((Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
      (.const (refillWr ||| cpuWr))
      (.const (if (refillWr != 0#1) = true then a1 else a2))
      (.const a3) (.const m0)
      (.const (if (refillWr != 0#1) = true then m1 else m2))).interp != 0#1) = true
     then (if (refillWr != 0#1) = true then w1 else w2) else 0#4) =
    (if ((Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
      (.const cpuWr) (.const a2) (.const a3) (.const m0) (.const m2)).interp != 0#1) = true
     then w2 else 0#4) := by
  subst h
  simp only [bv1_zero_or, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]

public section

theorem dcacheNext_collisions_and_loader_projs (inp : DataCache.DCacheNextIn.interp)
    (hRst0 : inp.1 = 0#1)
    (hLdr0 : (DataCache.DataCacheStateRec.ofQ inp.2.1).ctrl.loaderValid = 0#1) :
    let out := DataCache.dcacheNextMod.eval inp
    let st := DataCache.DataCacheStateRec.ofQ inp.2.1
    let st' := DataCache.DataCacheStateRec.ofQ out.1
    let p2 := inp.2.2.1
    let ex := inp.2.2.2.1
    let ms := inp.2.2.2.2.1
    let wb := inp.2.2.2.2.2.1
    let cpuCacheWr : BitVec 1 :=
      wb.1 &&& (BitVec.ofBool (st.stageBMmu.isIoAccess == 0#1) &&&
        (st.stageB.req.wr &&& (BitVec.ofBool (BitVec.ofBool (st.stageB.waysHits == 0#4) == 0#1) &&&
          (BitVec.ofBool (p2.2.2.2.1 == 0#1) &&& (BitVec.ofBool (p2.2.2.2.2.1 == 0#1) &&&
            BitVec.ofBool (p2.2.1 == 0#1))))))
    let s0Mask := Lsu.lsuByteMaskMod.eval (ex.2.1.extractLsb' 0 2, ex.2.2.1.2.1, ())
    let col0Hit := (Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
      (.const cpuCacheWr) (.const (st.stageBMmu.physicalAddress.extractLsb' 2 10))
      (.const (ex.2.1.extractLsb' 2 10)) (.const s0Mask) (.const st.stageB.mask)).interp
    let colAHit := (Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
      (.const cpuCacheWr) (.const (st.stageBMmu.physicalAddress.extractLsb' 2 10))
      (.const (ms.2.2.1.extractLsb' 2 10)) (.const st.stageA.mask) (.const st.stageB.mask)).interp
    (ms.2.1 = 0#1 →
      st'.stageA.collisions = if (col0Hit != 0#1) = true then st.stageB.waysHits else 0#4) ∧
    (wb.2.1 = 0#1 →
      st'.stageB.collisions =
        st.stageA.collisions ||| (if (colAHit != 0#1) = true then st.stageB.waysHits else 0#4)) ∧
    (st'.ctrl.loaderValid = p2.2.2.1) := by
  rcases inp with ⟨rst, st, p2, ex, ⟨msV, msS, msA, msMmu, ⟨⟩⟩, ⟨wbV, wbS, wbF, wbStD, ⟨⟩⟩,
    fm, rd, ⟨⟩⟩
  have hL0 : st.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 := hLdr0
  have hRef0 : (st.2.2.2.1.2.2.2.2.2.2.2.1 &&& fm.2.2.2.2.1) = 0#1 := by rw [hL0, bv1_zero_and]
  let sA := st.1; let sBMmu := st.2.1; let sB := st.2.2.1; let ctrl := st.2.2.2.1
  let cpuWr : BitVec 1 :=
    wbV &&& (BitVec.ofBool (sBMmu.2.1 == 0#1) &&&
      (sB.2.1.1 &&& (BitVec.ofBool (BitVec.ofBool (sB.2.2.2.2.2.1 == 0#4) == 0#1) &&&
        (BitVec.ofBool (p2.2.2.2.1 == 0#1) &&& (BitVec.ofBool (p2.2.2.2.2.1 == 0#1) &&&
          BitVec.ofBool (p2.2.1 == 0#1))))))
  let a1 : BitVec 10 := QBinop.app.interp ctrl.2.2.2.2.2.2.2.2.1 (sBMmu.1.extractLsb' 5 7)
  let a2 : BitVec 10 := sBMmu.1.extractLsb' 2 10
  let w1 : BitVec 4 := ctrl.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun hMS0 => ?_, fun hWS0 => ?_, ?_⟩
  · dsimp only at hMS0; subst hMS0
    exact col_of_refill0 (cpuWr := cpuWr) (a1 := a1) (a2 := a2) (a3 := ex.2.1.extractLsb' 2 10)
      (m0 := Lsu.lsuByteMaskMod.eval (ex.2.1.extractLsb' 0 2, ex.2.2.1.2.1, ()))
      (m1 := 15#4) (m2 := sB.2.2.2.2.2.2.1) (w1 := w1) (w2 := sB.2.2.2.2.2.1) hRef0
  · dsimp only at hWS0; subst hWS0
    exact congrArg (sA.2.2.1 ||| ·)
      (col_of_refill0 (cpuWr := cpuWr) (a1 := a1) (a2 := a2) (a3 := msA.extractLsb' 2 10)
        (m0 := sA.2.1) (m1 := 15#4) (m2 := sB.2.2.2.2.2.2.1) (w1 := w1) (w2 := sB.2.2.2.2.2.1)
        hRef0)
  · change (BitVec.ofBool ((rst ||| ((st.2.2.2.1.2.2.2.2.2.2.2.1 &&& fm.2.2.2.2.1) &&&
      BitVec.ofBool (ctrl.2.2.2.2.2.2.2.2.1 == 7#3))) == 0#1) &&&
      (p2.2.2.1 ||| st.2.2.2.1.2.2.2.2.2.2.2.1)) = p2.2.2.1
    rw [show rst = 0#1 from hRst0, hL0]; simp [bv1_one_and]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
