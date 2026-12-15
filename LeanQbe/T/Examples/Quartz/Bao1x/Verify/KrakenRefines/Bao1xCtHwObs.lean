/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Hardware Timing-Observation & Live-RTL Data-Independence Lockstep
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs`)

**100% Kraken-free** (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` warnings) live-RTL 1-cycle data-independence lockstep
theorems on Baochip-1x (`Core.stepCpuAclk`, `CoreBusStep`, `VexCoreBusStep`):

1. **`CtStepViewAt` / `stepCpuAclk_ctView`:** O(N) DAG-preserving Wave 1–4 witness on live
   `Core.stepCpuAclk (st, inp)` exposing all 11 microarchitectural units' inputs, outputs, and
   SRAM/bus commands.
2. **`coreBusStep_pubStateEq_lockstep`:** Given two live `CoreBusStep` transitions from
   `CorePubStateEq`-equivalent bare-M-mode states agreeing on public inputs, deterministic public
   SRAM RDW resolution, and single-cycle ISA leakage on the in-flight `ex` stage (effective memory
   address when `ex` is a memory op; branch decision & target when `ex` is a branch/jump), proves:
   - `CorePubStateEq s₁' env₁' s₂' env₂'` (next-cycle public microarchitectural state agrees
     bit-for-bit across `Fetch`, `Decomp`, `ICache` + 8 SRAMs, `DataCache` control/tags + 4 tag
     SRAMs, `DbusAxi` handshakes, `MulDiv.{counter,divDone}`, `StageRegs` control/PC/valid,
     `RegFile.{bootX0Clr,wbBuf.{valid,rd}}`, `CsrTrap`, `Mmu`, and `Bao1xBusEnvState` bus FSM!)
   - `coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂` (bit-for-bit identical
     external bus, address, and retirement timing observation on this cycle!)
3. **`vexCoreBusStep_pubStateEq_lockstep`:** Lifts `coreBusStep_pubStateEq_lockstep` to the full
   3-clock-domain `VexCoreBusStep` (`qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnvState`) under
   `DebugAclkIdle`.
4. **Strict Axiom Audit (`<= std3`):** `#guard_msgs in #print axioms` on every exported theorem.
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

/-! ## 1. Bit-Vector Comparison Abbreviations -/

abbrev bvEq {n : Nat} (a b : BitVec n) : BitVec 1 := BitVec.ofBool (a == b)
abbrev bvNe {n : Nat} (a b : BitVec n) : BitVec 1 :=
  BitVec.ofBool (BitVec.ofBool (a == b) == 0#1)
abbrev bvLt {n : Nat} (a b : BitVec n) : BitVec 1 := BitVec.ofBool (a.ult b)

/-! ## 2. Complete O(N) DAG-Preserving CT Step View (`CtStepViewAt`) -/

abbrev CtViewW1 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (coreO : VexCoreOut.interp) (axiOut : DbusAxi.DbusAxiOut.interp) (dcWbValid : BitVec 1)
    (dcComb : DataCache.DCacheWbCombOut.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
    (mmuComb : Mmu.MmuLookupOut.qtype.interp) : Prop :=
  axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) ∧
  qget(coreO.dbusAxi) = axiOut ∧
  dcWbValid = (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
    (cpuStages st).2.2.2.1.2.1) ∧
  dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
    (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
    axiOut.2.1.2.1, ()) ∧
  csrEarly = CsrTrap.csrTrapEarlyMod.eval (cpuCsrTrap st,
    (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1, inp.2.2.2.2.2.2.1.1.2.2.1,
     inp.2.2.2.2.2.2.1.1.2.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()),
    (cpuStages st).1.1, (cpuStages st).1.2.2.2.2.1.1.1.1,
    ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
     dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
     (cpuStages st).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
     dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()), ()) ∧
  mmuComb = Mmu.mmuLookup.eval (cpuMmu st,
    (csrEarly.2.1.1.1, csrEarly.2.1.1.2.2.1.extractLsb' 0 20, csrEarly.2.1.2.1,
     csrEarly.2.1.2.2.1, csrEarly.2.1.2.2.2.1, ()),
    (cpuCsrTrap st).1.1, (cpuCsrTrap st).1.2.1.1, inp.2.2.2.2.2.2.1.1.2.2.1,
    (cpuFetch st).2.2.1.extractLsb' 12 20, (cpuStages st).2.2.2.1.1,
    (cpuDCache st).1.1.1, (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ())

abbrev CtViewW2 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (coreO : VexCoreOut.interp) (dcComb : DataCache.DCacheWbCombOut.interp)
    (mmuComb : Mmu.MmuLookupOut.qtype.interp) (icMmu : ICache.ICacheMmuLatch.interp)
    (icRes : ICache.ICacheLookupOut.interp) (ibusCls : Fetch.IbusRspOut.interp)
    (stitch : Fetch.RvcStitchOut.interp) (dec : Decode.Rv32Decoded.interp)
    (icFlush : BitVec 1) (wbOut : RegFile.WbStageOut.interp) : Prop :=
  icMmu = ((mmuComb.1.2.2.2.2.1, mmuComb.1.2.1, mmuComb.1.1, mmuComb.1.2.2.1,
            mmuComb.1.2.2.2.1, ()), (cpuFetch st).2.2.1.extractLsb' 0 12, ()) ∧
  icRes = evalQFns ICache.icacheLookupFn (cpuICache st, 0#1, (cpuFetch st).2.2.1, icMmu,
    inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) ∧
  qget(coreO.ibusCmd) = (qget(icRes.memCmdValid), qget(icRes.memCmdAddr),
    qget(icRes.memCmdSize), ()) ∧
  ibusCls = (Fetch.ibusRspClass (var := QType.interp) (fn := QType.interpFn)
    (.var (cpuFetch st).2.2.2.2.1) (.var icRes.2.2.2.2.2.1)
    (.var icRes.2.2.2.2.2.2.1) (.var icRes.2.2.2.1)
    (.var icRes.2.2.2.2.1)).interp ∧
  stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
    (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp st))
    (.var ((cpuFetch st).2.2.2.2.2.1.extractLsb' 1 1)) (.var ibusCls.2.2.2.1)
    (.var icRes.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.1)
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

abbrev CtViewDp2 (st : CpuAclkState.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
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

abbrev CtViewW3 (st : CpuAclkState.interp) (dcComb : DataCache.DCacheWbCombOut.interp)
    (ibusCls : Fetch.IbusRspOut.interp) (stitch : Fetch.RvcStitchOut.interp)
    (dec : Decode.Rv32Decoded.interp) (exAluOut memRfComb : BitVec 32)
    (wbOut : RegFile.WbStageOut.interp) (wbCommit : PipeArb.WbCommit.interp)
    (rs1Res rs2Res : RegFile.ResolveOperandOut.interp)
    (arbIn : PipeArb.FourStageArbIn.interp) (arbOut : PipeArb.FourStageArbOut.interp)
    (jumpIn : PipeArb.JumpArbIn.interp) (jumpOut : PipeArb.JumpArbOut.interp)
    (pcSel : BitVec 32) : Prop :=
  let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
  let mem := StageRegs.MemStageRec.ofQ (cpuStages st).2.1
  let wb := StageRegs.WbStageRec.ofQ (cpuStages st).2.2.1
  wbCommit = PipeArb.wbCommitEval.eval (wb.valid, wb.ctrl.memEn, (cpuStages st).2.2.2.1.2.1,
    wb.ctrl.rfWe, wb.ctrl.envCtrl, dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1,
    dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
  rs1Res = RegFile.resolveOperand.eval (cpuRegFile st, dec.2.1,
    stitch.2.2.2.2.2.2.2.1.extractLsb' 15 5,
    (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, exAluOut, ()),
    (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, memRfComb, ()),
    (wb.valid, wb.ctrl.rfWe, wb.inst.rd, wbOut.1, ()), ()) ∧
  rs2Res = RegFile.resolveOperand.eval (cpuRegFile st, dec.2.2.1,
    stitch.2.2.2.2.2.2.2.1.extractLsb' 20 5,
    (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, exAluOut, ()),
    (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, memRfComb, ()),
    (wb.valid, wb.ctrl.rfWe, wb.inst.rd, wbOut.1, ()), ()) ∧
  arbOut = PipeArb.fourStageArb.eval arbIn ∧
  jumpOut = PipeArb.jumpArb.eval jumpIn ∧
  pcSel = evalQFns Fetch.nextPcFn ((cpuFetch st).2.2.1, (cpuFetch st).2.1,
    (cpuFetch st).2.2.2.2.2.1, (cpuDecomp st).2.2.2.2.2.1, ibusCls.2.1,
    jumpOut.1, jumpOut.2.1, ())

abbrev CtViewArbDet (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (dcComb : DataCache.DCacheWbCombOut.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
    (mmuComb : Mmu.MmuLookupOut.qtype.interp) (ibusCls : Fetch.IbusRspOut.interp)
    (stitch : Fetch.RvcStitchOut.interp) (dec : Decode.Rv32Decoded.interp)
    (wbCommit : PipeArb.WbCommit.interp) (rs1Res rs2Res : RegFile.ResolveOperandOut.interp)
    (arbIn : PipeArb.FourStageArbIn.interp) : Prop :=
  arbIn = (inp.1,
    (stitch.2.2.2.2.2.1,
     ((bvNe (cpuMmu st).2.2.1.1 0#3 &&&
       ((cpuMmu st).2.2.1.2.1.extractLsb' 1 1 &&& (stitch.2.2.2.2.2.1 &&&
         dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) |||
      (bvEq inp.2.2.2.2.2.2.1.2.2.1.1 2#3 |||
       (mmuComb.2.2.2.1 |||
        ((stitch.2.2.2.2.2.1 &&& (rs1Res.1 ||| rs2Res.1)) |||
         ((((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
           ((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
              (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
            ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
             ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
              BitVec.ofBool (bvLt csrEarly.1
                ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1)))))) |||
          (((cpuCsrTrap st).2.1.1.1 &&&
            (BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.2.2.2.1 |||
              inp.2.2.2.2.2.2.1.1.2.2.2.2.1) == 0#1) &&& stitch.2.2.2.2.2.1)) |||
           (wbCommit.2.2.2.2.1 |||
            (((cpuStages st).2.1.1 &&&
              BitVec.ofBool ((cpuStages st).2.1.2.2.2.1.1.1 == EnvCtrl.xret.toQ)) |||
             ((cpuStages st).1.1 &&&
              BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ)))))))))),
     0#1, inp.2.2.2.2.2.2.1.2.2.1.2.1,
     ((stitch.2.2.2.2.2.1 &&&
       dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) |||
      ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1)),
     ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1), ()),
    ((cpuStages st).1.1,
     (dcComb.1.1 ||| ((cpuStages st).1.1 &&&
       (dcComb.1.2.1 ||| ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.1 |||
        (((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 &&&
          BitVec.ofBool (dcComb.1.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1)) |||
         ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.wfi.toQ) &&&
           BitVec.ofBool ((cpuCsrTrap st).2.1.2.1 == 0#1)) |||
          (((cpuStages st).1.2.2.2.2.1.1.2.2.1 |||
            (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) &&&
           ((cpuStages st).2.1.1 ||| (cpuStages st).2.2.1.1)))))))),
     0#1,
     ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&&
       (BitVec.ofBool ((cpuStages st).2.1.1 == 0#1) &&&
        BitVec.ofBool ((cpuStages st).2.2.1.1 == 0#1)))),
     ((((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
       ((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
          (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
        ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
         ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
          BitVec.ofBool (bvLt csrEarly.1
            ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1)))))) |||
      ((cpuStages st).1.1 &&&
       (((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
         (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) |||
          BitVec.ofBool (((CsrTrap.csrAnyRwHit (var := QType.interp) (fn := QType.interpFn)
            (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp |||
            ((CsrTrap.csrAnyRoHit (var := QType.interp) (fn := QType.interpFn)
              (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp &&&
             (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1)) == 0#1))) |||
        ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ) &&&
          bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2)) |||
         (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ecall.toQ) |||
          (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ebreak.toQ) &&&
           BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.1 &&&
             BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)) == 0#1))))))),
     ((cpuStages st).1.1 &&&
      (((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
        (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) |||
         BitVec.ofBool (((CsrTrap.csrAnyRwHit (var := QType.interp) (fn := QType.interpFn)
           (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp |||
           ((CsrTrap.csrAnyRoHit (var := QType.interp) (fn := QType.interpFn)
             (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp &&&
            (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1)) == 0#1))) |||
       ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ) &&&
         bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2)) |||
        (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ecall.toQ) |||
         (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ebreak.toQ) &&&
          BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.1 &&&
            BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)) == 0#1)))))), ()),
    ((cpuStages st).2.1.1,
     ((cpuStages st).2.1.1 &&& ((cpuStages st).2.1.2.2.2.1.2.2.2.1 &&&
       BitVec.ofBool ((cpuMulDiv st).1.2.2.2.2.1 == 0#1))),
     0#1, 0#1, ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1), 0#1, ()),
    ((cpuStages st).2.2.1.1, wbCommit.2.2.2.1, 0#1, 0#1,
     (wbCommit.2.1 ||| (wbCommit.2.2.1 |||
       (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))),
     (wbCommit.2.1 ||| wbCommit.2.2.1), ()), ())

abbrev CtViewJmpDet (st : CpuAclkState.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
    (stitch : Fetch.RvcStitchOut.interp) (dec : Decode.Rv32Decoded.interp)
    (wbCommit : PipeArb.WbCommit.interp) (jumpIn : PipeArb.JumpArbIn.interp) : Prop :=
  jumpIn.1 = (wbCommit.2.1, (cpuStages st).2.2.1.2.1, ()) ∧
  jumpIn.2.1.1 = (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
  jumpIn.2.1.2.1 = (if (csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 != 0#1) = true then
      (cpuCsrTrap st).1.2.2.2.2.1.2.2.1
    else if (csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 != 0#1) = true then
      (cpuCsrTrap st).1.2.2.2.2.2.1.2.2.1
    else BitVec.cast (by decide : 30 + 2 = 32)
      ((if ((if ((cpuCsrTrap st).2.1.2.2.1.2.2.2.1 != 0#1) = true then
          (BitVec.ofBool ((csrEarly.1 : BitVec 2).extractLsb' 1 1 == 0#1) &&&
           (CsrTrap.medelegHit (var := QType.interp) (fn := QType.interpFn)
             (.var (cpuCsrTrap st).1.2.2.2.1) (.var (cpuCsrTrap st).2.1.2.2.1.2.1)).interp)
        else BitVec.ofBool ((cpuCsrTrap st).2.1.1.2.1 == 0#1)) != 0#1) = true
       then (cpuCsrTrap st).1.2.2.2.2.2.1.1 else (cpuCsrTrap st).1.2.2.2.2.1.1) ++ 0#2)) ∧
  jumpIn.2.2.1 = (((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1),
    BitVec.cast (by decide : 31 + 1 = 32)
      ((cpuStages st).2.1.2.2.2.2.2.2.2.2.2.1 ++ 0#1), ()) ∧
  jumpIn.2.2.2.1 = ((((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
    ((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
       (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
     ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
      ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
       BitVec.ofBool (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1)))))),
    (cpuDecomp st).1, ()) ∧
  jumpIn.2.2.2.2.1 =
    ((stitch.2.2.2.2.2.1 &&& dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
     (cpuDecomp st).1 +
       (if (bvEq dec.2.2.2.1.2.2.1 BranchCtrl.jal.toQ != 0#1) = true
        then (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
                (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp
        else (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
                (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp), ())

abbrev CtViewW4Front (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp)
    (csrEarly : CsrTrap.CsrTrapEarlyOut.interp) (icMmu : ICache.ICacheMmuLatch.interp)
    (icRes : ICache.ICacheLookupOut.interp) (ibusCls : Fetch.IbusRspOut.interp)
    (stitch : Fetch.RvcStitchOut.interp) (icFlush : BitVec 1)
    (wbCommit : PipeArb.WbCommit.interp) (arbIn : PipeArb.FourStageArbIn.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) (jumpOut : PipeArb.JumpArbOut.interp)
    (pcSel : BitVec 32) (fIn : Fetch.FetchStepIn.interp) (dIn : Fetch.DecompStepIn.interp)
    (icNextIn : ICache.ICacheNextModIn.interp) : Prop :=
  cpuFetch cpuN = (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1 ∧
  cpuDecomp cpuN = (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1 ∧
  cpuICache cpuN = (evalQFns ICache.icacheNextFn icNextIn).1 ∧
  qget(coreO.sramCmd.icacheBanks) = (evalQFns ICache.icacheNextFn icNextIn).2.1 ∧
  qget(coreO.sramCmd.icacheTags) = (evalQFns ICache.icacheNextFn icNextIn).2.2 ∧
  fIn = ((icRes.1 ||| icFlush), (cpuDecomp st).2.2.2.2.2.1, arbOut.1.2.2.2.1,
    arbIn.2.1.2.2.2.2.1, stitch.2.2.2.1, ibusCls.1,
    (bvNe (cpuMmu st).2.2.1.1 0#3 &&& (cpuMmu st).2.2.1.2.1.extractLsb' 0 1),
    ((((BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
         ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)) |||
       ((BitVec.ofBool ((wbCommit.2.1 ||| (wbCommit.2.2.1 |||
           (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) == 0#1) &&&
         (cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 2 1) |||
        ((BitVec.ofBool (arbOut.2.1.1 == 0#1) &&&
          ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 1 1 ||| arbIn.2.2.1.2.2.2.2.2.1)) |||
         (BitVec.ofBool (arbOut.1.1 == 0#1) &&&
          ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 0 1 ||| arbIn.2.1.2.2.2.2.2.1))))) |||
      ((csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) |||
       (arbIn.2.2.1.2.2.2.1 ||| (inp.2.2.2.2.2.2.1.1.2.2.2.1 |||
        (inp.2.2.2.2.2.2.1.1.2.2.2.2.1 &&&
         ((cpuFetch st).2.2.2.1 ||| (cpuFetch st).2.2.2.2.1))))))),
    (arbOut.1.2.1 ||| ((arbIn.2.1.2.2.2.2.1 &&& BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1)) |||
      ibusCls.2.1)),
    ibusCls.2.1, jumpOut.1, jumpOut.2.1, ()) ∧
  dIn = (icRes.2.2.1, arbOut.1.2.2.2.1, arbOut.1.2.1, arbIn.2.1.2.2.2.2.1,
    arbOut.1.2.2.2.2.2.1, jumpOut.1, jumpOut.2.1, ibusCls.2.2.2.1, stitch.1,
    stitch.2.1, stitch.2.2.1, stitch.2.2.2.1, stitch.2.2.2.2.1, stitch.2.2.2.2.2.2.1, ()) ∧
  icNextIn = (inp.1, cpuICache st, icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
    (icFlush, BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1),
     (cpuFetch st).2.2.2.1,
     BitVec.ofBool (((BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1) &&&
       ((BitVec.ofBool ((cpuFetch st).2.2.2.2.1 == 0#1) |||
         (arbIn.2.1.2.2.2.2.1 ||| BitVec.ofBool (stitch.2.2.2.1 == 0#1))) &&&
        BitVec.ofBool (ibusCls.1 == 0#1))) &&&
       BitVec.ofBool ((bvNe (cpuMmu st).2.2.1.1 0#3 &&&
         (cpuMmu st).2.2.1.2.1.extractLsb' 0 1) == 0#1)) == 0#1),
     BitVec.ofBool (((BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1) &&&
       ((BitVec.ofBool ((cpuFetch st).2.2.2.2.1 == 0#1) |||
         (arbIn.2.1.2.2.2.2.1 ||| BitVec.ofBool (stitch.2.2.2.1 == 0#1))) &&&
        BitVec.ofBool (ibusCls.1 == 0#1))) == 0#1)),
     ((cpuFetch st).2.2.2.2.1 &&& (icRes.2.2.2.1 &&&
       (BitVec.ofBool (icRes.2.2.2.2.2.1 == 0#1) &&&
        BitVec.ofBool (icRes.2.2.2.2.2.2.1 == 0#1)))),
     inp.2.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
     bvNe inp.2.2.2.1.2.2.2.1 AxiResp.okay.toQ, ()), ())

abbrev CtViewW4Pipe (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (dcComb : DataCache.DCacheWbCombOut.interp)
    (mmuComb : Mmu.MmuLookupOut.qtype.interp) (stitch : Fetch.RvcStitchOut.interp)
    (dec : Decode.Rv32Decoded.interp) (exAluOut : BitVec 32)
    (exBrOut : AluBranchShift.BranchOut.qtype.interp) (exShift1 exStoreData memRfComb : BitVec 32)
    (wbOut : RegFile.WbStageOut.interp) (wbCommit : PipeArb.WbCommit.interp)
    (rs1Res rs2Res : RegFile.ResolveOperandOut.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) (forceDp ptwShare mmuClr : BitVec 1)
    (stgArb : StageRegs.StageArbCtrl.interp) (stgDp : StageRegs.StageDatapathIn.interp) : Prop :=
  cpuStages cpuN = (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1, stgArb, stgDp, ())).1 ∧
  stgArb = (stitch.2.2.2.2.2.1, arbOut.1.2.2.2.2.1, arbOut.2.1.2.2.2.1, arbOut.2.1.2.2.2.2.1,
    arbOut.2.1.2.1, arbOut.2.2.1.2.2.2.1, arbOut.2.2.1.2.2.2.2.1, arbOut.2.2.1.2.1,
    arbOut.2.2.2.1.2.2.2.1, arbOut.2.2.2.1.2.1,
    (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)), ()) ∧
  stgDp = ((cpuDecomp st).1, stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.2.1,
    (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn) (.const dec.2.2.2.1)
      (.const (BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.2.2.1 == 0#1) &&&
        ((bvEq qget(dec.ctrl.envCtrl) EnvCtrl.ebreak.toQ |||
          (Debug.anyBpHit (var := QType.interp) (fn := QType.interpFn)
            (.var inp.2.2.2.2.2.2.1.2.1) (.var (cpuDecomp st).1)).interp) &&&
         (inp.2.2.2.2.2.2.1.1.1 &&& BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)))))).interp,
    rs1Res.2.1, rs2Res.2.1, exAluOut, exBrOut.1, exBrOut.2.1, exShift1, exStoreData,
    memRfComb, forceDp, BitVec.cast (by decide : 30 + 2 = 32) (mmuComb.2.2.1 ++ 0#2),
    dcComb.1.2.1, mmuClr, ()) ∧
  (mmuComb.2.2.2.1 = 0#1 → forceDp = 0#1 ∧ ptwShare = 0#1) ∧
  ((cpuStages st).2.2.2.1.2.1 = 0#1 → mmuClr = 0#1) ∧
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

abbrev CtViewW4PrivMem (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp)
    (axiOut : DbusAxi.DbusAxiOut.interp) (dcWbValid : BitVec 1)
    (dcComb : DataCache.DCacheWbCombOut.interp) (csrEarly : CsrTrap.CsrTrapEarlyOut.interp)
    (mmuComb : Mmu.MmuLookupOut.qtype.interp) (icRes : ICache.ICacheLookupOut.interp)
    (stitch : Fetch.RvcStitchOut.interp) (dec : Decode.Rv32Decoded.interp)
    (srcOut : AluBranchShift.SrcOut.qtype.interp) (csrRmw : CsrTrap.CsrRmwOut.interp)
    (wbCommit : PipeArb.WbCommit.interp) (arbIn : PipeArb.FourStageArbIn.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) (forceDp ptwShare : BitVec 1)
    (csrNextIn : CsrTrap.CsrTrapNextIn.interp) (mmuLateIn : Mmu.MmuLateIn.qtype.interp)
    (dcIn : DataCache.DCacheNextIn.interp) (axiNextIn : DbusAxi.DbusAxiIn.interp) : Prop :=
  cpuCsrTrap cpuN = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
  csrNextIn = (inp.1, cpuCsrTrap st, csrEarly, csrRmw,
    (arbOut.1.2.2.2.1, arbOut.1.1, arbOut.2.1.2.2.2.1, arbOut.2.2.1.2.2.2.1,
     arbOut.2.2.2.1.2.2.2.1, ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1),
     arbIn.2.2.1.2.2.2.1, ()),
    inp.2.2.1,
    (stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.1,
     (BitVec.ofBool (stitch.2.2.2.2.2.1 == 0#1) ||| dec.1),
     (cpuFetch st).2.2.2.2.1, icRes.2.2.2.1, icRes.2.2.2.2.2.1, icRes.2.2.2.2.2.2.1,
     icRes.2.2.2.2.1, (cpuFetch st).2.2.2.2.2.1.extractLsb' 2 30, ()),
    ((cpuStages st).1.1, (cpuStages st).1.2.2.2.2.1.1.2.2.1,
     (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1, (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1,
     (cpuStages st).1.2.2.2.2.1.1.1.1, (cpuStages st).1.2.2.1, ()),
    ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.1, (cpuStages st).2.2.1.2.1,
     (cpuStages st).2.2.1.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()),
    (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1, inp.2.2.2.2.2.2.1.1.2.2.1,
     inp.2.2.2.2.2.2.1.1.2.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()), ()) ∧
  cpuMmu cpuN = Mmu.mmuNext.eval (inp.1, (cpuMmu st, (mmuComb, mmuLateIn))) ∧
  mmuLateIn.1 = (((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 &&&
    ((cpuStages st).1.1 &&& (BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1) &&&
     BitVec.ofBool (arbOut.2.1.2.1 == 0#1)))) |||
    (((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
        (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
      ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
       ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
        BitVec.ofBool (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1))))) &&&
     BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1))) ∧
  mmuLateIn.2.1 = (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
  mmuLateIn.2.2.1 = BitVec.ofBool (((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 |||
    ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 2 1 |||
     (cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 1 1)) == 0#1) ∧
  mmuLateIn.2.2.2.1 = BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1) ∧
  mmuLateIn.2.2.2.2.1 = (cpuStages st).1.1 ∧
  mmuLateIn.2.2.2.2.2.1 = (cpuStages st).2.1.1 ∧
  mmuLateIn.2.2.2.2.2.2.1 = (cpuStages st).2.1.2.2.2.1.1.2.2.2.1 ∧
  mmuLateIn.2.2.2.2.2.2.2.1 = (cpuStages st).2.2.1.1 ∧
  mmuLateIn.2.2.2.2.2.2.2.2.1 = dcComb.1.2.1 ∧
  mmuLateIn.2.2.2.2.2.2.2.2.2.1 = (cpuFetch st).2.2.2.1 ∧
  mmuLateIn.2.2.2.2.2.2.2.2.2.2.1 = (cpuFetch st).2.2.1.extractLsb' 12 20 ∧
  ((cpuStages st).2.2.2.1.2.1 = 0#1 → mmuLateIn.2.2.2.2.2.2.2.2.2.2.2.2.1.1 = 0#1) ∧
  cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1 ∧
  qget(coreO.sramCmd.dcache) = (DataCache.dcacheNextMod.eval dcIn).2.1 ∧
  dcIn.1 = inp.1 ∧ dcIn.2.1 = cpuDCache st ∧ dcIn.2.2.1 = dcComb.2.2.1 ∧
  (forceDp = 0#1 → ptwShare = 0#1 →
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
  dcIn.2.2.2.2.2.2.1 =
    (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
     bvNe ((cpuStages st).1.2.2.1.extractLsb' 15 5) 0#5,
     (cpuStages st).1.2.2.2.2.2.1.extractLsb' 5 7, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
     axiOut.2.1.2.1, ()) ∧
  dcIn.2.2.2.2.2.2.2.1 = inp.2.2.2.2.2.1.2.2.1 ∧
  cpuDbusAxi cpuN = DbusAxi.dbusAxiNext.eval (inp.1, (cpuDbusAxi st, axiNextIn)) ∧
  axiNextIn = (dcComb.2.1.1,
    (dcComb.2.1.2.1, dcComb.2.1.2.2.2.1, dcComb.2.1.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.1,
     dcComb.2.1.2.2.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.2.2.1, ()),
    inp.2.2.2.2.1.1, inp.2.2.2.2.1.2.1, inp.2.2.2.2.1.2.2.1.2.2.2.1, inp.2.2.2.2.1.2.2.2.1,
    inp.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1, inp.2.2.2.2.1.2.2.2.2.1.2.2.1,
    inp.2.2.2.2.1.2.2.2.2.1.2.1, ())

set_option genSizeOf false in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Complete O(N) DAG-preserving Wave 1–4 witness on live `Core.stepCpuAclk (st, inp)` exposing
all 11 microarchitectural units' combinational inputs/outputs, next-state updates, SRAM commands,
and external bus commands. -/
structure CtStepViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  axiOut      : DbusAxi.DbusAxiOut.interp
  dcWbValid   : BitVec 1
  dcComb      : DataCache.DCacheWbCombOut.interp
  csrEarly    : CsrTrap.CsrTrapEarlyOut.interp
  mmuComb     : Mmu.MmuLookupOut.qtype.interp
  icMmu       : ICache.ICacheMmuLatch.interp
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
  csrRmw      : CsrTrap.CsrRmwOut.interp
  memRfComb   : BitVec 32
  wbOut       : RegFile.WbStageOut.interp
  wbCommit    : PipeArb.WbCommit.interp
  rs1Res      : RegFile.ResolveOperandOut.interp
  rs2Res      : RegFile.ResolveOperandOut.interp
  arbIn       : PipeArb.FourStageArbIn.interp
  arbOut      : PipeArb.FourStageArbOut.interp
  jumpIn      : PipeArb.JumpArbIn.interp
  jumpOut     : PipeArb.JumpArbOut.interp
  pcSel       : BitVec 32
  forceDp     : BitVec 1
  ptwShare    : BitVec 1
  mmuClr      : BitVec 1
  fIn         : Fetch.FetchStepIn.interp
  dIn         : Fetch.DecompStepIn.interp
  stgArb      : StageRegs.StageArbCtrl.interp
  stgDp       : StageRegs.StageDatapathIn.interp
  csrNextIn   : CsrTrap.CsrTrapNextIn.interp
  mmuLateIn   : Mmu.MmuLateIn.qtype.interp
  icNextIn    : ICache.ICacheNextModIn.interp
  dcIn        : DataCache.DCacheNextIn.interp
  axiNextIn   : DbusAxi.DbusAxiIn.interp
  hW1         : CtViewW1 st inp coreO axiOut dcWbValid dcComb csrEarly mmuComb
  hW2         : CtViewW2 st inp coreO dcComb mmuComb icMmu icRes ibusCls stitch dec icFlush wbOut
  hDp2        : CtViewDp2 st csrEarly srcOut exAluOut exBrOut exShift1 exStoreData memRfComb
  hW3         : CtViewW3 st dcComb ibusCls stitch dec exAluOut memRfComb wbOut wbCommit rs1Res
                  rs2Res arbIn arbOut jumpIn jumpOut pcSel
  hArbDet     : CtViewArbDet st inp dcComb csrEarly mmuComb ibusCls stitch dec wbCommit rs1Res
                  rs2Res arbIn
  hJmpDet     : CtViewJmpDet st csrEarly stitch dec wbCommit jumpIn
  hW4Front    : CtViewW4Front st inp cpuN coreO csrEarly icMmu icRes ibusCls stitch icFlush
                  wbCommit arbIn arbOut jumpOut pcSel fIn dIn icNextIn
  hW4Pipe     : CtViewW4Pipe st inp cpuN dcComb mmuComb stitch dec exAluOut exBrOut exShift1
                  exStoreData memRfComb wbOut wbCommit rs1Res rs2Res arbOut forceDp ptwShare mmuClr
                  stgArb stgDp
  hW4PrivMem  : CtViewW4PrivMem st inp cpuN coreO axiOut dcWbValid dcComb csrEarly mmuComb icRes
                  stitch dec srcOut csrRmw wbCommit arbIn arbOut forceDp ptwShare csrNextIn
                  mmuLateIn dcIn axiNextIn

abbrev CtStepView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  CtStepViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2

/-- **Complete O(N) DAG-Preserving `Core.stepCpuAclk` CT View (`stepCpuAclk_ctView`):**
Extracts all 11 microarchitectural unit transitions and outputs by projecting the canonical
`CoreCpuStepView.stepCpuAclk_canonView` witness. -/
theorem stepCpuAclk_ctView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (CtStepView st inp) := by
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView st inp
  have hDecFlArb : v.decFlushNext = v.arbIn.2.1.2.2.2.2.1 :=
    (congrArg (fun x : PipeArb.FourStageArbIn.interp => x.2.1.2.2.2.2.1) v.hArbDet).symm
  refine ⟨{
    axiOut := v.axiOut, dcWbValid := v.dcWbValid, dcComb := v.dcComb, csrEarly := v.csrEarly
    mmuComb := v.mmuComb, icMmu := v.icMmu, icRes := v.icRes, ibusCls := v.ibusCls
    stitch := v.stitch, dec := v.dec, icFlush := v.icFlush, srcOut := v.srcOut
    exAluOut := v.exAluOut, exBrOut := v.exBrOut, exShift1 := v.exShift1
    exStoreData := v.exStoreData, csrRmw := v.csrRmw, memRfComb := v.memRfComb
    wbOut := v.wbOut, wbCommit := v.wbCommit, rs1Res := v.rs1Res, rs2Res := v.rs2Res
    arbIn := v.arbIn, arbOut := v.arbOut, jumpIn := v.jumpIn, jumpOut := v.jumpOut
    pcSel := v.pcSel, forceDp := v.forceDp, ptwShare := v.ptwShare, mmuClr := v.mmuClr
    fIn := v.fIn, dIn := v.dIn, stgArb := v.stgArb, stgDp := v.stgDp
    csrNextIn := v.csrNextIn, mmuLateIn := v.mmuLateIn, icNextIn := v.icNextIn
    dcIn := v.dcIn, axiNextIn := v.axiNextIn
    hW1 := ⟨v.hW1.1, v.hCoreOut.2.2.2.2.2.2.1, v.hW1.2.1, v.hW1.2.2.1,
      v.hW1.2.2.2.1.trans (congrArg CsrTrap.csrTrapEarlyMod.eval v.hW1.2.2.2.2.1),
      v.hW1.2.2.2.2.2.1.trans (congrArg Mmu.mmuLookup.eval v.hW1.2.2.2.2.2.2)⟩
    hW2 := ⟨v.hW2.1, v.hW2.2.1, v.hCoreOut.2.2.2.2.2.1, v.hW2.2.2.1, v.hW2.2.2.2.1,
      v.hW2.2.2.2.2.1, v.hW2.2.2.2.2.2.1, v.hW2.2.2.2.2.2.2⟩
    hDp2 := ⟨v.hDp2.1, v.hDp2.2.1, v.hDp2.2.2.1, v.hDp2.2.2.2.1, v.hDp2.2.2.2.2.1,
      v.hDp2.2.2.2.2.2.2⟩
    hW3 := ⟨v.hW3.1, v.hW3.2.1, v.hW3.2.2.1, v.hW3.2.2.2.2.1, v.hW3.2.2.2.2.2.1,
      v.hW3.2.2.2.2.2.2.1⟩
    hArbDet := by have h := v.hArbDet; rw [v.hW3.2.2.2.1] at h; exact h
    hJmpDet := v.hJmpDet
    hW4Front := ⟨v.hW4Front.1, v.hW4Front.2.1, v.hW4Front.2.2.1,
      v.hCoreOut.2.2.2.2.2.2.2.1, v.hCoreOut.2.2.2.2.2.2.2.2.1,
      by rw [v.hW4Front.2.2.2.1, v.hW3.2.2.2.2.2.2.2.1, hDecFlArb],
      by rw [v.hW4Front.2.2.2.2.1, hDecFlArb],
      by rw [v.hW4Front.2.2.2.2.2, v.hW3.2.2.2.2.2.2.2.2.2.1, v.hW3.2.2.2.2.2.2.2.2.1, hDecFlArb]⟩
    hW4Pipe := ⟨v.hW4Pipe.1, v.hW4Pipe.2.1, v.hW4Pipe.2.2.1,
      fun hP0 => by
        have hF : v.forceDp = 0#1 := by rw [v.hW3.2.2.2.2.2.2.2.2.2.2.1, hP0]; exact bv1_zero_and _
        exact ⟨hF, by rw [v.hW3.2.2.2.2.2.2.2.2.2.2.2.1, hF]; exact bv1_and_zero _⟩,
      fun hW0 => by rw [v.hW3.2.2.2.2.2.2.2.2.2.2.2.2, hW0]; exact bv1_zero_and _,
      v.hW4Pipe.2.2.2.1, v.hW4Pipe.2.2.2.2.1⟩
    hW4PrivMem := ⟨v.hW4PrivMem.1, v.hW4PrivMem.2.1, v.hW4PrivMem.2.2.1,
      v.hW4PrivMem.2.2.2.1, v.hW4PrivMem.2.2.2.2.1, v.hW4PrivMem.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.1, v.hW4PrivMem.2.2.2.2.2.2.2.1, v.hW4PrivMem.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.1, v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.1, v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun hW0 => by rw [v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hW0]; exact bv1_zero_and _,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, v.hCoreOut.2.2.2.2.2.2.2.2.2,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  }⟩

/-! ## 3. Live RTL 1-Cycle Data-Independence Lockstep (`coreBusStep_pubStateEq_lockstep`) -/

/-- Helper: `CoreBareMModeInv` implies `mmuComb.2.2.2.1 = 0#1` (no PTW command) and
`itlb.refilling = 0#1 ∧ dtlb.refilling = 0#1`. -/
private theorem bareMMode_mmuLookup_idle
    {s : CoreBridge.CoreWithRams} {inp : CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s)
    (hGod0 : inp.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (v : CtStepView s.1 inp) :
    v.mmuComb.2.2.2.1 = 0#1 ∧ v.mmuComb.1.2.2.2.1 = 0#1 ∧
    v.mmuComb.2.1.2.2.2.2.2.1 = 0#1 := by
  have hSatp0 : qget((cpuCsrTrap s.1) .file.satp.mode) = 0#1 := hBare.satpBare
  have hPtw0 : qget((cpuMmu s.1) .ptw.state) = 0#3 := hBare.ptwIdle
  have hMmu := v.hW1.2.2.2.2.2
  have hCsrE := v.hW1.2.2.2.2.1
  have hSatpE : v.csrEarly.2.1.1.1 = 0#1 := by
    rw [hCsrE]
    dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn, QFns.interp,
      CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn, CsrTrap.CsrTrapEarlyInRec.qtype,
      CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
      CsrTrap.CsrTrapStateRec.qtype, CsrTrap.CsrFile, CsrTrap.CsrFileRec.qtype,
      CsrTrap.SatpState, CsrTrap.SatpStateRec.qtype, MmuCsrView, MmuCsrViewRec.qtype,
      MmuSatp, MmuSatpRec.qtype, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    exact hSatp0
  rw [hMmu, hSatpE, hGod0]
  rcases hM : cpuMmu s.1 with ⟨it, dt, ⟨ps, po, v1, v0, p1, p0, rsp, ⟨⟩⟩, ⟨⟩⟩
  have hPs0 : ps = 0#3 := by rw [hM] at hPtw0; exact hPtw0
  subst hPs0
  dsimp only [QCombModule.eval, Mmu.mmuLookup, Mmu.mmuLookupBody, mkCombE,
    Mmu.MmuLookupIn.qtype, Mmu.MmuLookupOut.qtype, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
    Mmu.MmuCsrCtrl.qtype, Mmu.itlbRsp, Mmu.ItlbOut.qtype, Mmu.dtlbRsp, Mmu.DtlbOut.qtype,
    Mmu.sv32Translate, Mmu.Sv32TransRes.qtype, PtwState.toQ, PrivMode.toQ, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  exact ⟨by decide, by simp, by simp⟩

/-- `PipeArb.wbCommitEval` data-independence: when `wbValid && wbMemEn = 0#1`, `dcWbAccErr`,
`dcWbMmuExc`, and `dcWbUnalign` are completely masked out. -/
theorem wbCommitEval_pubEq
    (wbV wbMen ptwW rfWe : BitVec 1) (envC : BitVec 3) (dcRedo dcHalt : BitVec 1)
    (a1 a2 m1 m2 u1 u2 : BitVec 1)
    (hFault : (wbV &&& wbMen) = 1#1 → a1 = a2 ∧ m1 = m2 ∧ u1 = u2) :
    PipeArb.wbCommitEval.eval (wbV, wbMen, ptwW, rfWe, envC, dcRedo, dcHalt, a1, m1, u1, ()) =
    PipeArb.wbCommitEval.eval (wbV, wbMen, ptwW, rfWe, envC, dcRedo, dcHalt, a2, m2, u2, ()) := by
  dsimp only [QCombModule.eval, PipeArb.wbCommitEval, mkCombE, PipeArb.wbCommitBody,
    PipeArb.WbCommitIn, PipeArb.WbCommitInRec.qtype, PipeArb.WbCommit, PipeArb.WbCommitRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  rcases bv1_cases (wbV &&& wbMen) with h0 | h1
  · rcases bv1_cases wbV with rfl | rfl <;> rcases bv1_cases wbMen with rfl | rfl
    · simp; rfl
    · simp; rfl
    · simp; rfl
    · exact absurd h0 (by decide)
  · obtain ⟨h1', h2', h3'⟩ := hFault h1
    subst h1'; subst h2'; subst h3'; rfl

/-- Helper: `v.wbCommit = coreWbCommit st` directly from `v.hW1` and `v.hW3`. -/
theorem ctView_wbCommit_eq_coreWbCommit
    {st : CpuAclkState.interp} {inp : CpuAclkIn.interp} (v : CtStepView st inp) :
    v.wbCommit = coreWbCommit st := by
  rw [v.hW3.1]
  dsimp only [coreWbCommit, StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    QPath.get, QType.structGetAt]
  have hDc : v.dcComb = DataCache.dcacheWbCombMod.eval
      (cpuDCache st, ((st.2.2.1.2.2.1.1 &&& st.2.2.1.2.2.1.2.2.2.1.2.2.2.1) |||
        st.2.2.1.2.2.2.1.2.1), st.2.2.1.2.2.1.2.2.2.2.2.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.2.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.1, ()) := by
    rw [v.hW1.2.2.2.1, v.hW1.2.2.1, v.hW1.1]; rfl
  rw [hDc]; rfl

/-- Helper: `coreTimingObsOfCoreOut` agrees bit-for-bit whenever `icRes`, public `axiOut`,
`wbCommit`, and `wb.pc` agree! -/
private theorem coreTimingObs_eq_of_ctView
    {st₁ st₂ : CpuAclkState.interp} {inp₁ inp₂ : CpuAclkIn.interp}
    (v₁ : CtStepView st₁ inp₁) (v₂ : CtStepView st₂ inp₂)
    (hIb : v₁.icRes = v₂.icRes)
    (hAwV : qget(v₁.axiOut.axiAw.valid) = qget(v₂.axiOut.axiAw.valid))
    (hAwP : qget(v₁.axiOut.axiAw.valid) = 1#1 →
      qget(v₁.axiOut.axiAw.addr) = qget(v₂.axiOut.axiAw.addr) ∧
      qget(v₁.axiOut.axiAw.len) = qget(v₂.axiOut.axiAw.len) ∧
      qget(v₁.axiOut.axiAw.size) = qget(v₂.axiOut.axiAw.size))
    (hWV : qget(v₁.axiOut.axiW.valid) = qget(v₂.axiOut.axiW.valid))
    (hWP : qget(v₁.axiOut.axiW.valid) = 1#1 →
      qget(v₁.axiOut.axiW.payload.strb) = qget(v₂.axiOut.axiW.payload.strb) ∧
      qget(v₁.axiOut.axiW.payload.last) = qget(v₂.axiOut.axiW.payload.last))
    (hBr : qget(v₁.axiOut.axiBReady) = qget(v₂.axiOut.axiBReady))
    (hArV : qget(v₁.axiOut.axiAr.valid) = qget(v₂.axiOut.axiAr.valid))
    (hArP : qget(v₁.axiOut.axiAr.valid) = 1#1 →
      qget(v₁.axiOut.axiAr.addr) = qget(v₂.axiOut.axiAr.addr) ∧
      qget(v₁.axiOut.axiAr.len) = qget(v₂.axiOut.axiAr.len) ∧
      qget(v₁.axiOut.axiAr.size) = qget(v₂.axiOut.axiAr.size))
    (hRr : qget(v₁.axiOut.axiRReady) = qget(v₂.axiOut.axiRReady))
    (hWbCom : v₁.wbCommit = v₂.wbCommit)
    (hWbPc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages st₁)).wb.pc =
             (StageRegs.PipeStagesStateRec.ofQ (cpuStages st₂)).wb.pc) :
    coreTimingObsOfCoreOut st₁ (cpuAclkStepFn st₁ inp₁).2 =
    coreTimingObsOfCoreOut st₂ (cpuAclkStepFn st₂ inp₂).2 := by
  have hIbCmd : qget((cpuAclkStepFn st₁ inp₁).2 .ibusCmd) =
                qget((cpuAclkStepFn st₂ inp₂).2 .ibusCmd) := by
    rw [v₁.hW2.2.2.1, v₂.hW2.2.2.1, hIb]
  have hAxi1 := v₁.hW1.2.1; have hAxi2 := v₂.hW1.2.1
  have hCom1 := ctView_wbCommit_eq_coreWbCommit v₁
  have hCom2 := ctView_wbCommit_eq_coreWbCommit v₂
  have hAwEq :
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.addr) else 0#32) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.addr) else 0#32) ∧
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.len) else 0#8) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.len) else 0#8) ∧
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.size) else 0#3) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.size) else 0#3) := by
    rw [← hAwV]
    rcases bv1_cases qget(v₁.axiOut.axiAw.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hA, hL, hS⟩ := hAwP h1; simp [h1, hA, hL, hS]
  have hWEq :
      (if qget(v₁.axiOut.axiW.valid) == 1#1 then qget(v₁.axiOut.axiW.payload.strb) else 0#4) =
      (if qget(v₂.axiOut.axiW.valid) == 1#1 then qget(v₂.axiOut.axiW.payload.strb) else 0#4) ∧
      (if qget(v₁.axiOut.axiW.valid) == 1#1 then qget(v₁.axiOut.axiW.payload.last) else 0#1) =
      (if qget(v₂.axiOut.axiW.valid) == 1#1 then qget(v₂.axiOut.axiW.payload.last) else 0#1) := by
    rw [← hWV]
    rcases bv1_cases qget(v₁.axiOut.axiW.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hSt, hLa⟩ := hWP h1; simp [h1, hSt, hLa]
  have hArEq :
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.addr) else 0#32) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.addr) else 0#32) ∧
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.len) else 0#8) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.len) else 0#8) ∧
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.size) else 0#3) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.size) else 0#3) := by
    rw [← hArV]
    rcases bv1_cases qget(v₁.axiOut.axiAr.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hA, hL, hS⟩ := hArP h1; simp [h1, hA, hL, hS]
  have hObsEqOf : ∀ (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) (v : CtStepView st inp),
      coreTimingObsOfCoreOut st (cpuAclkStepFn st inp).2 =
        { ibusCmdValid := qget((cpuAclkStepFn st inp).2 .ibusCmd).1
        , ibusCmdAddr  := qget((cpuAclkStepFn st inp).2 .ibusCmd).2.1
        , ibusCmdSize  := qget((cpuAclkStepFn st inp).2 .ibusCmd).2.2.1
        , dbusAwValid  := qget(v.axiOut.axiAw.valid)
        , dbusAwAddr   :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.addr) else 0#32
        , dbusAwLen    :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.len) else 0#8
        , dbusAwSize   :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.size) else 0#3
        , dbusWValid   := qget(v.axiOut.axiW.valid)
        , dbusWStrb    :=
            if qget(v.axiOut.axiW.valid) == 1#1 then qget(v.axiOut.axiW.payload.strb) else 0#4
        , dbusWLast    :=
            if qget(v.axiOut.axiW.valid) == 1#1 then qget(v.axiOut.axiW.payload.last) else 0#1
        , dbusArValid  := qget(v.axiOut.axiAr.valid)
        , dbusArAddr   :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.addr) else 0#32
        , dbusArLen    :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.len) else 0#8
        , dbusArSize   :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.size) else 0#3
        , dbusRReady   := qget(v.axiOut.axiRReady)
        , dbusBReady   := qget(v.axiOut.axiBReady)
        , wbFire       := v.wbCommit.1
        , wbPc         := (StageRegs.PipeStagesStateRec.ofQ (cpuStages st)).wb.pc } :=
    fun st inp v => by
    rw [← v.hW1.2.1, ctView_wbCommit_eq_coreWbCommit v]; rfl
  rw [hObsEqOf st₁ inp₁ v₁, hObsEqOf st₂ inp₂ v₂, hIbCmd,
      hAwEq.1, hAwEq.2.1, hAwEq.2.2, hAwV, hWEq.1, hWEq.2, hWV,
      hArEq.1, hArEq.2.1, hArEq.2.2, hArV, hRr, hBr, hWbCom, hWbPc]

private theorem dcacheWbComb_valid_of_cmd (dc : DataCache.DataCacheState.interp)
    (dcWbValid memCmdReady memRspValid memRspError : BitVec 1) (stD rspD : BitVec 32) :
    let o := DataCache.dcacheWbCombMod.eval
      (dc, dcWbValid, stD, memCmdReady, memRspValid, rspD, memRspError, ())
    (o.2.1.1 = 1#1 → dcWbValid = 1#1) ∧ (o.2.2.1.2.2.1 = 1#1 → dcWbValid = 1#1) := by
  rcases bv1_cases dcWbValid with rfl | rfl
  · rcases dc with ⟨sA, sM, ⟨w, rq, te, cl, un, wh, mk, ⟨⟩⟩,
                    ⟨ar, av, fw, fc, fs, lr, ms, lv, lc, lw, le, lp, ⟨⟩⟩, ⟨⟩⟩
    dsimp only [DataCache.dcacheWbCombMod, QCombModule.eval, DataCache.dcacheWbCombFn, QFns.interp]
    generalize (fun y => (Lsu.amoAluBody (var := QType.interp) (fn := QType.interpFn)
      (QExpr.var y)).interp) = fAmo
    dsimp only [DataCache.dcacheWbCombBody, Mmu.dtlbFault, DataCache.DataCacheState,
      DataCache.DataCacheStateRec.qtype, DataCache.DCacheWbCombIn,
      DataCache.DCacheWbCombInRec.qtype, DataCache.DCacheWbCombOut,
      DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheStageB,
      DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
      DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype,
      DataCache.DCacheCpuOut, DataCache.DCacheCpuOutRec.qtype,
      DataCache.DCacheMemCmdOut, DataCache.DCacheMemCmdOutRec.qtype,
      DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype,
      Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Lsu.AmoAluIn, Lsu.AmoAluInRec.qtype,
      Mmu.DtlbFaultOut.qtype, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem jumpArb_pubEq
    (j₁ j₂ : PipeArb.JumpArbIn.interp)
    (h1 : j₁.1 = j₂.1) (h2 : j₁.2.1 = j₂.2.1)
    (h3v : j₁.2.2.1.1 = j₂.2.2.1.1)
    (h3p : j₁.2.2.1.1 = 1#1 → j₁.2.2.1.2.1 = j₂.2.2.1.2.1)
    (h4 : j₁.2.2.2.1 = j₂.2.2.2.1) (h5 : j₁.2.2.2.2.1 = j₂.2.2.2.2.1) :
    PipeArb.jumpArb.eval j₁ = PipeArb.jumpArb.eval j₂ := by
  rcases j₁ with ⟨a1, b1, ⟨c1v, c1p, ⟨⟩⟩, d1, e1, ⟨⟩⟩
  rcases j₂ with ⟨a2, b2, ⟨c2v, c2p, ⟨⟩⟩, d2, e2, ⟨⟩⟩
  dsimp only at h1 h2 h3v h3p h4 h5
  subst h1; subst h2; subst h3v; subst h4; subst h5
  rcases bv1_cases c1v with rfl | rfl
  · dsimp only [PipeArb.jumpArb, QCombModule.eval, mkCombE, PipeArb.jumpArbBody,
      PipeArb.qPriorityFlow, PipeArb.JumpArbIn, PipeArb.JumpArbInRec.qtype,
      PipeArb.JumpArbOut, PipeArb.JumpArbOutRec.qtype, PipeArb.JumpSource,
      PipeArb.JumpSourceRec.qtype, QPath.get, QType.structGetAt, QFns.interp,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    rfl
  · rw [h3p rfl]

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Speculative-Shadow-Safe Core Public Microarchitectural Equivalence (`CorePubStateEqNS`):**
Identical to `CorePubStateEq`, except `dcacheTags` separates `.mem` (always equal across both runs)
from `.rdReg` (required equal ONLY when `mem.valid = 1#1 ∧ mem.ctrl.wb.memEn = 1#1`). -/
structure CorePubStateEqNS (s₁ : CoreBridge.CoreWithRams) (env₁ : Bao1xBusEnvState)
    (s₂ : CoreBridge.CoreWithRams) (env₂ : Bao1xBusEnvState) : Prop where
  fetchEq         : cpuFetch s₁.1 = cpuFetch s₂.1
  decompEq        : cpuDecomp s₁.1 = cpuDecomp s₂.1
  stagesEq        : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1)
  regFileEq       : RegFilePubEq (cpuRegFile s₁.1) (cpuRegFile s₂.1)
  mulDivEq        : MulDivPubEq (cpuMulDiv s₁.1) (cpuMulDiv s₂.1)
  csrTrapEq       : cpuCsrTrap s₁.1 = cpuCsrTrap s₂.1
  mmuEq           : MmuPubEq (cpuMmu s₁.1) (cpuMmu s₂.1)
  icacheEq        : cpuICache s₁.1 = cpuICache s₂.1
  dcacheEq        :
    DataCachePubEq (cpuStages s₁.1) (cpuStages s₂.1) (cpuDCache s₁.1) (cpuDCache s₂.1)
  dbusAxiEq       : DbusAxiPubEq (cpuDbusAxi s₁.1) (cpuDbusAxi s₂.1)
  icacheBanksEq   : s₁.2.icacheBanks = s₂.2.icacheBanks
  icacheTagsEq    : s₁.2.icacheTags = s₂.2.icacheTags
  dcacheTagsMemEq : ∀ w : Fin 4, (s₁.2.dcacheTags w).mem = (s₂.2.dcacheTags w).mem
  dcacheTagsRdEq  :
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
    ∀ w : Fin 4, (s₁.2.dcacheTags w).rdReg = (s₂.2.dcacheTags w).rdReg
  busEnvEq        : BusEnvPubEq env₁ env₂

/-- Every `CorePubStateEq` immediately implies `CorePubStateEqNS`. -/
theorem CorePubStateEq.toNS {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (h : CorePubStateEq s₁ env₁ s₂ env₂) : CorePubStateEqNS s₁ env₁ s₂ env₂ where
  fetchEq         := h.fetchEq
  decompEq        := h.decompEq
  stagesEq        := h.stagesEq
  regFileEq       := h.regFileEq
  mulDivEq        := h.mulDivEq
  csrTrapEq       := h.csrTrapEq
  mmuEq           := h.mmuEq
  icacheEq        := h.icacheEq
  dcacheEq        := h.dcacheEq
  dbusAxiEq       := h.dbusAxiEq
  icacheBanksEq   := h.icacheBanksEq
  icacheTagsEq    := h.icacheTagsEq
  dcacheTagsMemEq := fun w => by rw [h.dcacheTagsEq]
  dcacheTagsRdEq  := fun _ _ w => by rw [h.dcacheTagsEq]
  busEnvEq        := h.busEnvEq

private theorem dcacheNext_pubEq_transport {in₁ in₂ in₁' in₂' : DataCache.DCacheNextIn.interp}
    (h1 : in₁ = in₁') (h2 : in₂ = in₂')
    {P : DataCache.DCacheNextOut.interp → DataCache.DCacheNextOut.interp → Prop}
    (h : P (DataCache.dcacheNextMod.eval in₁) (DataCache.dcacheNextMod.eval in₂)) :
    P (DataCache.dcacheNextMod.eval in₁') (DataCache.dcacheNextMod.eval in₂') := by
  subst h1; subst h2; exact h

end

/-- Under `Mmu.mmuNext`, whenever `dBusRsp.valid = 0#1`, next `ptw.rsp.valid = 0#1`. -/
private theorem mmuNext_ptwRspValid_zero
    (rst : BitVec 1) (m : Mmu.MmuState.qtype.interp)
    (comb : Mmu.MmuLookupOut.qtype.interp) (late : Mmu.MmuLateIn.qtype.interp)
    (hDb0 : late.2.2.2.2.2.2.2.2.2.2.2.2.1.1 = 0#1) :
    qget((Mmu.mmuNext.eval (rst, (m, (comb, late)))) .ptw.rsp.valid) = 0#1 := by
  rcases late with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, ⟨dv, de, dr, dp, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hDb0; subst hDb0
  dsimp only [QCombModule.eval, Mmu.mmuNext, Mmu.mmuNextFns, QFns.interp]
  generalize (fun a => (Mmu.updateBankBody (var := QType.interp) (fn := QType.interpFn)
    (fun b => (Mmu.updWayBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var b)).interp)
    (QExpr.var a)).interp) = fBank
  dsimp only [Mmu.stepPtwBody, Mmu.sv32PtwArb, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
    Mmu.StepPtwIn.qtype, Mmu.StepPtwOut.qtype, Mmu.MmuLateIn.qtype, Mmu.PtwRsp.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  exact bv1_and_zero _

private theorem qvec4OfFn_congr {α : Type} {f g : Fin 4 → α} (h : ∀ w : Fin 4, f w = g w) :
    qvec4OfFn f = qvec4OfFn g := by
  unfold qvec4OfFn; rw [h 0, h 1, h 2, h 3]

private theorem fourStageArb_memFlushNext_zero_exMove
    (inp : PipeArb.FourStageArbIn.interp)
    (hFl : inp.2.2.2.1.2.2.2.2.1 = 1#1) :
    let o := PipeArb.fourStageArb.eval inp
    o.2.1.2.2.2.2.1 = 0#1 ∧ o.1.2.2.2.2.1 = 0#1 := by
  rcases inp with ⟨rst, ⟨d1, d2, d3, d4, d5, d6, ⟨⟩⟩, ⟨e1, e2, e3, e4, e5, e6, ⟨⟩⟩,
                   ⟨m1, m2, m3, m4, mFl, m6, ⟨⟩⟩, ⟨w1, w2, w3, w4, w5, w6, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hFl; subst hFl
  dsimp only [QCombModule.eval, PipeArb.fourStageArb, mkCombE, PipeArb.fourStageArbBody,
    PipeArb.FourStageArbIn, PipeArb.FourStageArbInRec.qtype, PipeArb.FourStageArbOut,
    PipeArb.FourStageArbOutRec.qtype, PipeArb.StageArbReq, PipeArb.StageArbReqRec.qtype,
    PipeArb.StageControl, PipeArb.StageControlRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct]
  exact ⟨by simp [bv1_one_or, bv1_or_one], by simp [bv1_one_or, bv1_or_one]⟩

private theorem stageRegsNext_memEn_origin_ns
    (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp) :
    let st' := (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    ((StageRegs.PipeStagesStateRec.ofQ st').mem.valid = 1#1 →
     (StageRegs.PipeStagesStateRec.ofQ st').mem.ctrl.wb.memEn = 1#1 →
     (arb.2.2.2.2.2.1 = 0#1 ∧ arb.2.2.2.1 = 1#1 ∧
      (st.1.1 &&& st.1.2.2.2.2.1.1.1.2.2.2.1) = 1#1) ∨
     (arb.2.2.2.2.2.1 = 1#1 ∧ (st.2.1.1 &&& st.2.1.2.2.2.1.1.2.2.2.1) = 1#1)) ∧
    ((StageRegs.PipeStagesStateRec.ofQ st').wb.valid = 1#1 →
     (StageRegs.PipeStagesStateRec.ofQ st').wb.ctrl.memEn = 1#1 →
     (arb.2.2.2.2.2.2.2.2.1 = 0#1 ∧ (st.2.1.1 &&& st.2.1.2.2.2.1.1.2.2.2.1) = 1#1) ∨
     (arb.2.2.2.2.2.2.2.2.1 = 1#1 ∧ (st.2.2.1.1 &&& st.2.2.1.2.2.2.1.2.2.2.1) = 1#1)) := by
  rcases st with ⟨⟨ev, ep, ei, er,
                     ⟨⟨⟨e1, e2, e3, e4, e5, e6, e7, ⟨⟩⟩, e8, e9, e10, e11, ⟨⟩⟩, erest⟩,
                   ers1, ers2, ⟨⟩⟩,
                  ⟨mv, mp, mi, ⟨⟨m1, m2, m3, m4, m5, m6, m7, ⟨⟩⟩, m8, m9, m10, m11, ⟨⟩⟩,
                   mrs1, mbd, mrf, msd, msh, mbh, ⟨⟩⟩,
                  ⟨wv, wp, wi, ⟨w1, w2, w3, w4, w5, w6, w7, ⟨⟩⟩, wrf, wsd, ⟨⟩⟩, psh, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
                  dp13, dp14, dp15, dp16, ⟨⟩⟩
  let ec : StageRegs.ExCtrlRec.qtype.interp :=
    (((e1, e2, e3, e4, e5, e6, e7, ()), e8, e9, e10, e11, ()), erest)
  let mc : StageRegs.MemCtrlRec.qtype.interp :=
    ((m1, m2, m3, m4, m5, m6, m7, ()), m8, m9, m10, m11, ())
  let wc : StageRegs.WbCtrlRec.qtype.interp := (w1, w2, w3, w4, w5, w6, w7, ())
  have hM :
      ((StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).mem.valid,
       (StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).mem.ctrl.wb.memEn) =
      (if (mS != 0#1) = true then (BitVec.ofBool (mR == 0#1) &&& mv, m4)
       else (ev &&& exM, e4)) := by
    rcases bv1_cases mS with rfl | rfl <;> rfl
  have hW :
      ((StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).wb.valid,
       (StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).wb.ctrl.memEn) =
      (if (wS != 0#1) = true then (BitVec.ofBool (wR == 0#1) &&& wv, w4)
       else (mv &&& mM, m4)) := by
    rcases bv1_cases wS with rfl | rfl <;> rfl
  constructor
  · intro hMv hMm
    have h1 := congrArg Prod.fst hM; have h2 := congrArg Prod.snd hM
    dsimp only at h1 h2; rw [hMv] at h1; rw [hMm] at h2
    rcases bv1_cases mS with rfl | rfl
    · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at h1 h2
      obtain ⟨hEv, hExM⟩ := (bv1_and_eq_one_iff _ _).mp h1.symm
      exact Or.inl ⟨rfl, hExM, (bv1_and_eq_one_iff _ _).mpr ⟨hEv, h2.symm⟩⟩
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at h1 h2
      exact Or.inr ⟨rfl,
        (bv1_and_eq_one_iff _ _).mpr ⟨((bv1_and_eq_one_iff _ _).mp h1.symm).2, h2.symm⟩⟩
  · intro hWv hWm
    have h1 := congrArg Prod.fst hW; have h2 := congrArg Prod.snd hW
    dsimp only at h1 h2; rw [hWv] at h1; rw [hWm] at h2
    rcases bv1_cases wS with rfl | rfl
    · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact Or.inl ⟨rfl,
        (bv1_and_eq_one_iff _ _).mpr ⟨((bv1_and_eq_one_iff _ _).mp h1.symm).1, h2.symm⟩⟩
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at h1 h2
      exact Or.inr ⟨rfl,
        (bv1_and_eq_one_iff _ _).mpr ⟨((bv1_and_eq_one_iff _ _).mp h1.symm).2, h2.symm⟩⟩

private theorem projCmds_dcacheTags_eq (o : VexCoreOut.interp) (w : Fin 4) :
    (CoreBridge.projCmdsFromCoreOut o).dcacheTags w = qvec4Get qget(o.sramCmd.dcache).2.1 w := rfl

private theorem dcacheNext_tagRdEn_eq (inp : DataCache.DCacheNextIn.interp) (w : Fin 4) :
    ramRdEn (ramCmdRd (qvec4Get (DataCache.dcacheNextMod.eval inp).2.1.2.1 w)) =
      (inp.2.2.2.1.1 &&& BitVec.ofBool (inp.2.2.2.2.1.2.1 == 0#1)) := by
  rcases inp with ⟨rst, st, p2, ⟨exV, exA, exR, ⟨⟩⟩, ⟨mV, mS, mA, mM, ⟨⟩⟩, wb, fm, rd, ⟨⟩⟩
  rcases fin4_cases w with rfl | rfl | rfl | rfl <;> rfl

private theorem busCmdOfCoreOut_axi_eq {o : VexCoreOut.interp} {ax : DbusAxi.DbusAxiOut.interp}
    (h : qget(o.dbusAxi) = ax) :
    let c := busCmdOfCoreOut o
    c.awValid = qget(ax.axiAw.valid) ∧ c.awAddr = qget(ax.axiAw.addr) ∧
    c.awId = qget(ax.axiAw.id) ∧ c.wValid = qget(ax.axiW.valid) ∧
    c.bReady = qget(ax.axiBReady) ∧ c.arValid = qget(ax.axiAr.valid) ∧
    c.arAddr = qget(ax.axiAr.addr) ∧ c.arLen = qget(ax.axiAr.len) ∧
    c.arId = qget(ax.axiAr.id) ∧ c.rReady = qget(ax.axiRReady) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem coreBusStep_mmuNext_ns
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hCpu₁ : s₁'.1 = (cpuAclkStepFn s₁.1 eff₁).1)
    (hCpu₂ : s₂'.1 = (cpuAclkStepFn s₂.1 eff₂).1)
    (hEffRst : eff₁.1 = eff₂.1)
    (hMmuEq : MmuPubEq (cpuMmu s₁.1) (cpuMmu s₂.1))
    (hPtwIdle : qget((cpuMmu s₁.1) .ptw.state) = 0#3)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hFetchEq : cpuFetch s₁.1 = cpuFetch s₂.1)
    (hCsrEq : cpuCsrTrap s₁.1 = cpuCsrTrap s₂.1)
    (hCsrE : v₁.csrEarly = v₂.csrEarly)
    (hArbOut : v₁.arbOut = v₂.arbOut)
    (hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1)
    (hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1)
    (hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1)
    (hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1)
    (hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1)
    (hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1)
    (hDcExRef : v₁.dcComb.1.2.1 = v₂.dcComb.1.2.1)
    (hPtwShW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1)
    (hPtwShW0₂ : (cpuStages s₂.1).2.2.2.1.2.1 = 0#1)
    (hMmuIdle₁ : v₁.mmuComb.2.2.2.1 = 0#1 ∧ v₁.mmuComb.1.2.2.2.1 = 0#1 ∧
      v₁.mmuComb.2.1.2.2.2.2.2.1 = 0#1)
    (hMmuIdle₂ : v₂.mmuComb.2.2.2.1 = 0#1 ∧ v₂.mmuComb.1.2.2.2.1 = 0#1 ∧
      v₂.mmuComb.2.1.2.2.2.2.2.1 = 0#1) :
    MmuPubEq (cpuMmu s₁'.1) (cpuMmu s₂'.1) ∧
    qget((cpuMmu s₁'.1) .ptw.rsp.valid) = 0#1 := by
  have hM1 := v₁.hW4PrivMem.2.2.2; have hM2 := v₂.hW4PrivMem.2.2.2
  rcases h1 : v₁.mmuLateIn with ⟨a1, b1, c1, d1, e1, f1, g1, h1', i1, j1, k1, l1,
    ⟨m1, n1, o1, p1, ⟨⟩⟩, ⟨⟩⟩
  rcases h2 : v₂.mmuLateIn with ⟨a2, b2, c2, d2, e2, f2, g2, h2', i2, j2, k2, l2,
    ⟨m2, n2, o2, p2, ⟨⟩⟩, ⟨⟩⟩
  rw [h1] at hM1; rw [h2] at hM2; dsimp only at hM1 hM2
  have hA : a1 = a2 := by rw [hM1.1, hM2.1, hExCtrlQ, hExV, hArbOut, hCsrEq, hCsrE, hExInst]
  have hB : b1 = b2 := by rw [hM1.2.1, hM2.2.1, hCsrE]
  have hC : c1 = c2 := by rw [hM1.2.2.1, hM2.2.2.1, hCsrEq]
  have hD : d1 = d2 := by rw [hM1.2.2.2.1, hM2.2.2.2.1, hArbOut]
  have hE : e1 = e2 := by rw [hM1.2.2.2.2.1, hM2.2.2.2.2.1, hExV]
  have hF : f1 = f2 := by rw [hM1.2.2.2.2.2.1, hM2.2.2.2.2.2.1, hMemV]
  have hG : g1 = g2 := by rw [hM1.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.1, hMemCtrlQ]
  have hH : h1' = h2' := by rw [hM1.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.1, hWbV]
  have hI : i1 = i2 := by rw [hM1.2.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2.1, hDcExRef]
  have hJ : j1 = j2 := by rw [hM1.2.2.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2.2.1, hFetchEq]
  have hK : k1 = k2 := by rw [hM1.2.2.2.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2.2.2.1, hFetchEq]
  have hm1 : m1 = 0#1 := hM1.2.2.2.2.2.2.2.2.2.2.2.1 hPtwShW0
  have hm2 : m2 = 0#1 := hM2.2.2.2.2.2.2.2.2.2.2.2.1 hPtwShW0₂
  subst hA; subst hB; subst hC; subst hD; subst hE; subst hF
  subst hG; subst hH; subst hI; subst hJ; subst hK; subst hm1; subst hm2
  refine ⟨?_, ?_⟩
  · rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.2.2.1, v₂.hW4PrivMem.2.2.1, hEffRst, h1, h2]
    exact mmuNext_pubEq hMmuEq hPtwIdle hPtwRsp0 _ v₁.mmuComb v₂.mmuComb
      ⟨hMmuIdle₁.2.1, hMmuIdle₁.2.2, hMmuIdle₂.2.1, hMmuIdle₂.2.2⟩
      a1 b1 c1 d1 e1 f1 g1 h1' i1 j1 k1 l1 l2 n1 n2 o1 o2 p1 p2
  · rw [hCpu₁, v₁.hW4PrivMem.2.2.1]
    exact mmuNext_ptwRspValid_zero _ _ _ _ (by rw [h1])

private theorem coreBusStep_dcacheTags_srams_ns
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hRams₁ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2) s₁.2 s₁'.2)
    (hRams₂ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2) s₂.2 s₂'.2)
    (hRdw :
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2))
    (hDcTagsMem : ∀ w : Fin 4, (s₁.2.dcacheTags w).mem = (s₂.2.dcacheTags w).mem)
    (hDcTagsRd :
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
      ∀ w : Fin 4, (s₁.2.dcacheTags w).rdReg = (s₂.2.dcacheTags w).rdReg)
    (hStgN1 : cpuStages s₁'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s₁.1)
      (0#1, v₁.stgArb, v₁.stgDp, ())).1)
    (hDcTagWrN : ∀ w : Fin 4,
      RamCmdWrEq (qvec4Get (DataCache.dcacheNextMod.eval v₁.dcIn).2.1.2.1 w)
                 (qvec4Get (DataCache.dcacheNextMod.eval v₂.dcIn).2.1.2.1 w))
    (hDcTagPubN :
      (((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1) = 1#1 →
        v₁.srcOut.2.2.1.extractLsb' 0 12 = v₂.srcOut.2.2.1.extractLsb' 0 12) →
      ∀ w : Fin 4,
        RamCmdPubEq (qvec4Get (DataCache.dcacheNextMod.eval v₁.dcIn).2.1.2.1 w)
                    (qvec4Get (DataCache.dcacheNextMod.eval v₂.dcIn).2.1.2.1 w))
    (hDcIn1_ev : v₁.dcIn.2.2.2.1.1 =
      ((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1))
    (hDcIn1_ms : v₁.dcIn.2.2.2.2.1.2.1 = v₁.arbOut.2.2.1.2.2.2.1)
    (hDcIn2_ms : v₂.dcIn.2.2.2.2.1.2.1 = v₁.arbOut.2.2.1.2.2.2.1)
    (hExAddrNS : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).1.1 = 1#1 → (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1 = 1#1 →
      v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1) :
    (∀ w : Fin 4, (s₁'.2.dcacheTags w).mem = (s₂'.2.dcacheTags w).mem) ∧
    ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).mem.valid = 1#1 →
     (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).mem.ctrl.wb.memEn = 1#1 →
     ∀ w : Fin 4, (s₁'.2.dcacheTags w).rdReg = (s₂'.2.dcacheTags w).rdReg) ∧
    (s₁.2.dcacheTags = s₂.2.dcacheTags →
     ((cpuStages s₁.1).1.1 = 1#1 → (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1 = 1#1 →
      v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1) →
     s₁'.2.dcacheTags = s₂'.2.dcacheTags) := by
  have hDcTagCmdEq1 : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.dcache) =
      (DataCache.dcacheNextMod.eval v₁.dcIn).2.1 := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDcTagCmdEq2 : qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.dcache) =
      (DataCache.dcacheNextMod.eval v₂.dcIn).2.1 := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact syncRamStep_mem_eq_of_wrEq (hDcTagsMem w)
      (by
        change RamCmdWrEq (qvec4Get qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.dcache).2.1 w)
                          (qvec4Get qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.dcache).2.1 w)
        rw [hDcTagCmdEq1, hDcTagCmdEq2]; exact hDcTagWrN w)
      (hRams₁.2.2.1 w) (hRams₂.2.2.1 w)
  · intro hMv' hMm' w
    rw [hStgN1] at hMv' hMm'
    have hO := (stageRegsNext_memEn_origin_ns (cpuStages s₁.1) v₁.stgArb v₁.stgDp).1 hMv' hMm'
    rw [v₁.hW4Pipe.2.1] at hO
    rcases hO with ⟨hMs0, hExM1, hEx1⟩ | ⟨hMs1, hM1⟩
    · have hCmdPub : RamCmdPubEq
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).dcacheTags w)
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).dcacheTags w) := by
        rw [projCmds_dcacheTags_eq, projCmds_dcacheTags_eq, hDcTagCmdEq1, hDcTagCmdEq2]
        refine hDcTagPubN (fun hEx1' => ?_) w
        obtain ⟨hEv1, hEm1⟩ := (bv1_and_eq_one_iff _ _).mp hEx1'
        rw [hExAddrNS hExM1 hEv1 hEm1]
      have hRdEn1 : ramRdEn (ramCmdRd
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).dcacheTags w)) = 1#1 := by
        rw [projCmds_dcacheTags_eq, hDcTagCmdEq1, dcacheNext_tagRdEn_eq v₁.dcIn w,
          hDcIn1_ev, hDcIn1_ms, hMs0, hEx1]; decide
      exact syncRamStep_rdReg_eq_of_cmdPubEq (hDcTagsMem w)
        (fun hRd0 => by exfalso; rw [hRdEn1] at hRd0; cases hRd0)
        hCmdPub (hRams₁.2.2.1 w) (hRams₂.2.2.1 w) (hRdw.2.2 w)
    · obtain ⟨hMv1, hMm1⟩ := (bv1_and_eq_one_iff _ _).mp hM1
      have hRd0₁ : ramRdEn (ramCmdRd
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).dcacheTags w)) = 0#1 := by
        rw [projCmds_dcacheTags_eq, hDcTagCmdEq1, dcacheNext_tagRdEn_eq v₁.dcIn w,
          hDcIn1_ms, hMs1]
        exact bv1_and_zero _
      have hRd0₂ : ramRdEn (ramCmdRd
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).dcacheTags w)) = 0#1 := by
        rw [projCmds_dcacheTags_eq, hDcTagCmdEq2, dcacheNext_tagRdEn_eq v₂.dcIn w,
          hDcIn2_ms, hMs1]
        exact bv1_and_zero _
      exact ((hRams₁.2.2.1 w).2.1 hRd0₁).trans
        ((hDcTagsRd hMv1 hMm1 w).trans ((hRams₂.2.2.1 w).2.1 hRd0₂).symm)
  · intro hTagsEq hExAll
    funext w
    have hCmdPub : RamCmdPubEq
        ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).dcacheTags w)
        ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).dcacheTags w) := by
      rw [projCmds_dcacheTags_eq, projCmds_dcacheTags_eq, hDcTagCmdEq1, hDcTagCmdEq2]
      refine hDcTagPubN (fun hEx1' => ?_) w
      obtain ⟨hEv1, hEm1⟩ := (bv1_and_eq_one_iff _ _).mp hEx1'
      rw [hExAll hEv1 hEm1]
    have hR2 := hRams₂.2.2.1 w; rw [← hTagsEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq hCmdPub (hRams₁.2.2.1 w) hR2 (hRdw.2.2 w)

private theorem coreBusStep_dcacheAndSrams_ns
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hCpu₁ : s₁'.1 = (cpuAclkStepFn s₁.1 eff₁).1)
    (hCpu₂ : s₂'.1 = (cpuAclkStepFn s₂.1 eff₂).1)
    (hRams₁ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2) s₁.2 s₁'.2)
    (hRams₂ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2) s₂.2 s₂'.2)
    (hRdw :
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2))
    (hEffRst₁ : eff₁.1 = 0#1) (hEffRst₂ : eff₂.1 = 0#1)
    (hSramDc1 : eff₁.2.2.2.2.2.1.2.2.1.2.1 = qvec4OfFn (fun w => (s₁.2.dcacheTags w).rdReg))
    (hSramDc2 : eff₂.2.2.2.2.2.1.2.2.1.2.1 = qvec4OfFn (fun w => (s₂.2.dcacheTags w).rdReg))
    (hDcEq : DataCachePubEq (cpuStages s₁.1) (cpuStages s₂.1) (cpuDCache s₁.1) (cpuDCache s₂.1))
    (hDcTagsMem : ∀ w : Fin 4, (s₁.2.dcacheTags w).mem = (s₂.2.dcacheTags w).mem)
    (hDcTagsRd :
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
      ∀ w : Fin 4, (s₁.2.dcacheTags w).rdReg = (s₂.2.dcacheTags w).rdReg)
    (hFlDone :
      (DataCache.DataCacheStateRec.ofQ (cpuDCache s₁.1)).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1)
    (hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1)
    (hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1)
    (hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1)
    (hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1)
    (hMemRf : (cpuStages s₁.1).2.1.1 = 1#1 → (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.1)
    (hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1)
    (hPtwShM0 : (cpuStages s₁.1).2.2.2.1.1 = 0#1)
    (hAxiRdy : v₁.axiOut.1 = v₂.axiOut.1)
    (hAxiRspV : v₁.axiOut.2.1.1 = v₂.axiOut.2.1.1)
    (hAxiRspE : v₁.axiOut.2.1.2.1 = v₂.axiOut.2.1.2.1)
    (hDcWbV : v₁.dcWbValid = v₂.dcWbValid)
    (hDcWbEq : v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&& (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1))
    (hDcSlv : v₁.dcComb.2.2.1.2.2.1 = v₂.dcComb.2.2.1.2.2.1)
    (hDcMcv : v₁.dcComb.2.2.1.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.1)
    (hDcCrd : v₁.dcComb.2.2.1.2.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.2.1)
    (hDcWbC : v₁.dcWbValid = 1#1 →
      v₁.dcComb.2.2.1.2.1 = v₂.dcComb.2.2.1.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.1)
    (hDtlb : (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20 =
      (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20 → v₁.mmuComb.2.1 = v₂.mmuComb.2.1)
    (hWbCom : v₁.wbCommit = v₂.wbCommit)
    (hArbOut : v₁.arbOut = v₂.arbOut)
    (hForceDp₁ : v₁.forceDp = 0#1 ∧ v₁.ptwShare = 0#1)
    (hForceDp₂ : v₂.forceDp = 0#1 ∧ v₂.ptwShare = 0#1)
    (hExMgmt0 : (cpuStages s₁.1).1.1 = 1#1 →
      (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hExAddrNS : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).1.1 = 1#1 → (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1 = 1#1 →
      v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1) :
    DataCachePubEq (cpuStages s₁'.1) (cpuStages s₂'.1) (cpuDCache s₁'.1) (cpuDCache s₂'.1) ∧
    (∀ w : Fin 4, (s₁'.2.dcacheTags w).mem = (s₂'.2.dcacheTags w).mem) ∧
    ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).mem.valid = 1#1 →
     (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).mem.ctrl.wb.memEn = 1#1 →
     ∀ w : Fin 4, (s₁'.2.dcacheTags w).rdReg = (s₂'.2.dcacheTags w).rdReg) ∧
    (s₁.2.dcacheTags = s₂.2.dcacheTags →
     ((cpuStages s₁.1).1.1 = 1#1 → (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1 = 1#1 →
      v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1) →
     s₁'.2.dcacheTags = s₂'.2.dcacheTags) := by
  have hFm0 : ((cpuStages s₁.1).1.1 &&&
      (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) = 0#1 := by
    rcases bv1_cases (cpuStages s₁.1).1.1 with h0 | h1
    · rw [h0]; simp
    · rw [h1, hExMgmt0 h1]; decide
  have hDcIn1 : v₁.dcIn = (0#1, cpuDCache s₁.1, v₁.dcComb.2.2.1,
      (((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1),
        v₁.srcOut.2.2.1.extractLsb' 0 12,
        ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
         (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ()), ()),
      ((((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
          (cpuStages s₁.1).2.2.2.1.1),
        v₁.arbOut.2.2.1.2.2.2.1, (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
        (BitVec.cast (by decide : 20 + 12 = 32)
          (v₁.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
         v₁.mmuComb.2.1.1, v₁.mmuComb.2.1.2.1, v₁.mmuComb.2.1.2.2.2.1, v₁.mmuComb.2.1.2.2.1,
         v₁.mmuComb.2.1.2.2.2.2.1, v₁.mmuComb.2.1.2.2.2.2.2.1, ()), ()),
      (v₁.dcWbValid, v₁.arbOut.2.2.2.1.2.2.2.1, v₁.wbCommit.1,
        (cpuStages s₁.1).2.2.1.2.2.2.2.2.1, ()),
      (0#1, bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5,
        (cpuStages s₁.1).1.2.2.2.2.2.1.extractLsb' 5 7, v₁.axiOut.1, v₁.axiOut.2.1.1,
        v₁.axiOut.2.1.2.2.1, v₁.axiOut.2.1.2.1, ()),
      (eff₁.2.2.2.2.2.1.2.2.1.1, eff₁.2.2.2.2.2.1.2.2.1.2.1, ()), ()) := by
    have hD1 := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hDi : v₁.dcIn with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩
    rw [hDi] at hD1
    rcases hD1 with ⟨_, _, ha, hb, hc, hd, he, hf, hg, hh, _⟩
    dsimp only at ha hb hc hd he hf hg hh
    rw [ha, hEffRst₁, hb, hc, hd hForceDp₁.1 hForceDp₁.2, he, hf, hg, hFm0, hh]
    rcases eff₁.2.2.2.2.2.1.2.2.1 with ⟨dw, tw, ⟨⟩⟩; rfl
  have hDcIn2 : v₂.dcIn = (0#1, cpuDCache s₂.1, v₂.dcComb.2.2.1,
      (((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1),
        v₂.srcOut.2.2.1.extractLsb' 0 12,
        ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
         (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ()), ()),
      ((((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
          (cpuStages s₁.1).2.2.2.1.1),
        v₁.arbOut.2.2.1.2.2.2.1, (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
        (BitVec.cast (by decide : 20 + 12 = 32)
          (v₂.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
         v₂.mmuComb.2.1.1, v₂.mmuComb.2.1.2.1, v₂.mmuComb.2.1.2.2.2.1, v₂.mmuComb.2.1.2.2.1,
         v₂.mmuComb.2.1.2.2.2.2.1, v₂.mmuComb.2.1.2.2.2.2.2.1, ()), ()),
      (v₁.dcWbValid, v₁.arbOut.2.2.2.1.2.2.2.1, v₁.wbCommit.1,
        (cpuStages s₂.1).2.2.1.2.2.2.2.2.1, ()),
      (0#1, bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5,
        (cpuStages s₂.1).1.2.2.2.2.2.1.extractLsb' 5 7, v₁.axiOut.1, v₁.axiOut.2.1.1,
        v₂.axiOut.2.1.2.2.1, v₁.axiOut.2.1.2.1, ()),
      (eff₂.2.2.2.2.2.1.2.2.1.1, eff₂.2.2.2.2.2.1.2.2.1.2.1, ()), ()) := by
    have hD2 := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hDi : v₂.dcIn with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩
    rw [hDi] at hD2
    rcases hD2 with ⟨_, _, ha, hb, hc, hd, he, hf, hg, hh, _⟩
    dsimp only at ha hb hc hd he hf hg hh
    rw [ha, hEffRst₂, hb, hc, hd hForceDp₂.1 hForceDp₂.2, he, hf, hg, hh,
        ← hExV, ← hExCtrlQ, ← hExInst, ← hMemV, ← hMemCtrlQ, ← hPtwShQ, ← hArbOut,
        ← hDcWbV, ← hWbCom, ← hAxiRdy, ← hAxiRspV, ← hAxiRspE, hFm0]
    rcases eff₂.2.2.2.2.2.1.2.2.1 with ⟨dw, tw, ⟨⟩⟩; rfl
  let mMmu1 : DataCache.DCacheMmuRsp.interp :=
    (BitVec.cast (by decide : 20 + 12 = 32)
      (v₁.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
     v₁.mmuComb.2.1.1, v₁.mmuComb.2.1.2.1, v₁.mmuComb.2.1.2.2.2.1, v₁.mmuComb.2.1.2.2.1,
     v₁.mmuComb.2.1.2.2.2.2.1, v₁.mmuComb.2.1.2.2.2.2.2.1, ())
  let mMmu2 : DataCache.DCacheMmuRsp.interp :=
    (BitVec.cast (by decide : 20 + 12 = 32)
      (v₂.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
     v₂.mmuComb.2.1.1, v₂.mmuComb.2.1.2.1, v₂.mmuComb.2.1.2.2.2.1, v₂.mmuComb.2.1.2.2.1,
     v₂.mmuComb.2.1.2.2.2.2.1, v₂.mmuComb.2.1.2.2.2.2.2.1, ())
  have hDcRes := dcacheNext_pubEq_ns hDcEq.1 hFlDone 0#1
    ((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1)
    (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
      (cpuStages s₁.1).2.2.2.1.1)
    v₁.arbOut.2.2.1.2.2.2.1 v₁.dcWbValid v₁.arbOut.2.2.2.1.2.2.2.1 v₁.wbCommit.1
    v₁.axiOut.1 v₁.axiOut.2.1.1 v₁.axiOut.2.1.2.1
    ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1,
     (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
     (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
     (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
     (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ())
    (v₁.srcOut.2.2.1.extractLsb' 0 12) (v₂.srcOut.2.2.1.extractLsb' 0 12)
    ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12)
    ((cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12)
    mMmu1 mMmu2 (cpuStages s₁.1).2.2.1.2.2.2.2.2.1 (cpuStages s₂.1).2.2.1.2.2.2.2.2.1
    v₁.axiOut.2.1.2.2.1 v₂.axiOut.2.1.2.2.1 v₁.dcComb.2.2.1 v₂.dcComb.2.2.1
    eff₁.2.2.2.2.2.1.2.2.1.1 eff₂.2.2.2.2.2.1.2.2.1.1
    eff₁.2.2.2.2.2.1.2.2.1.2.1 eff₂.2.2.2.2.2.1.2.2.1.2.1
    (fun hMv => by
      rw [hPtwShM0, bv1_or_zero] at hMv
      obtain ⟨h1, h2⟩ := (bv1_and_eq_one_iff _ _).mp hMv
      rw [hSramDc1, hSramDc2]; exact qvec4OfFn_congr (hDcTagsRd h1 h2))
    ⟨hDcSlv, hDcMcv, hDcCrd,
      fun hSl => by
        rw [v₁.hW1.2.2.2.1] at hSl; exact (dcacheWbComb_valid_of_cmd _ _ _ _ _ _ _).2 hSl,
      hDcWbC⟩
    (fun hMv => by
      rw [hPtwShM0, bv1_or_zero] at hMv
      obtain ⟨h1, h2⟩ := (bv1_and_eq_one_iff _ _).mp hMv
      have hR := hMemRf h1 h2; have hD := hDtlb (by rw [hR])
      exact ⟨hDcEq.2.1 h1 h2, by rw [hR], by dsimp only [mMmu1, mMmu2]; rw [hD, hR]⟩)
    (fun hOr => hDcEq.2.2.1 (by
      rcases hOr with hV | hL
      · rw [hDcWbEq] at hV; exact Or.inl ((bv1_and_eq_one_iff _ _).mp hV)
      · exact Or.inr hL))
    (fun hV => by
      rw [hDcWbEq] at hV
      obtain ⟨h1, h2⟩ := (bv1_and_eq_one_iff _ _).mp hV
      exact hDcEq.2.2.2 h1 h2)
    ((cpuStages s₁.1).1.2.2.2.2.2.1.extractLsb' 5 7)
    ((cpuStages s₂.1).1.2.2.2.2.2.1.extractLsb' 5 7)
    (bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5)
  have hDcRes' := dcacheNext_pubEq_transport
    (P := fun r₁ r₂ =>
      DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl
                      (DataCache.DataCacheStateRec.ofQ r₂.1).ctrl ∧
      (∀ w : Fin 4, RamCmdWrEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
      ((((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1) = 1#1 →
        v₁.srcOut.2.2.1.extractLsb' 0 12 = v₂.srcOut.2.2.1.extractLsb' 0 12) →
        ∀ w : Fin 4, RamCmdPubEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
      (((v₁.arbOut.2.2.1.2.2.2.1 = 0#1 ∧
         ((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1) = 1#1 ∧
         v₁.srcOut.2.2.1.extractLsb' 0 12 = v₂.srcOut.2.2.1.extractLsb' 0 12) ∨
        (v₁.arbOut.2.2.1.2.2.2.1 = 1#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1)) →
        (DataCache.DataCacheStateRec.ofQ r₁.1).stageA =
          (DataCache.DataCacheStateRec.ofQ r₂.1).stageA) ∧
      (((v₁.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1) ∨
        (v₁.arbOut.2.2.2.1.2.2.2.1 = 1#1 ∧ v₁.dcWbValid = 1#1) ∨
        (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl.loaderValid = 1#1) →
        (DataCache.DataCacheStateRec.ofQ r₁.1).stageBMmu =
          (DataCache.DataCacheStateRec.ofQ r₂.1).stageBMmu) ∧
      (((v₁.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1) ∨
        (v₁.arbOut.2.2.2.1.2.2.2.1 = 1#1 ∧ v₁.dcWbValid = 1#1)) →
        DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).stageB
                          (DataCache.DataCacheStateRec.ofQ r₂.1).stageB))
    hDcIn1.symm hDcIn2.symm hDcRes
  obtain ⟨hDcCtrlN, hDcTagWrN, hDcTagPubN, hDcStAN, hDcMmuN, hDcStBN⟩ := hDcRes'
  have hOrig := stageRegsNext_memEn_origin_ns (cpuStages s₁.1) v₁.stgArb v₁.stgDp
  have hStgN1 : cpuStages s₁'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s₁.1)
      (0#1, v₁.stgArb, v₁.stgDp, ())).1 := by rw [hCpu₁, v₁.hW4Pipe.1, hEffRst₁]
  have hDcSt1 : cpuDCache s₁'.1 = (DataCache.dcacheNextMod.eval v₁.dcIn).1 := by
    rw [hCpu₁, v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hDcSt2 : cpuDCache s₂'.1 = (DataCache.dcacheNextMod.eval v₂.dcIn).1 := by
    rw [hCpu₂, v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  refine ⟨?_, coreBusStep_dcacheTags_srams_ns v₁ v₂ hRams₁ hRams₂ hRdw hDcTagsMem hDcTagsRd hStgN1
    hDcTagWrN hDcTagPubN
    (congrArg (fun d : DataCache.DCacheNextIn.interp => d.2.2.2.1.1) hDcIn1)
    (congrArg (fun d : DataCache.DCacheNextIn.interp => d.2.2.2.2.1.2.1) hDcIn1)
    (congrArg (fun d : DataCache.DCacheNextIn.interp => d.2.2.2.2.1.2.1) hDcIn2)
    hExAddrNS⟩
  rw [hDcSt1, hDcSt2]
  refine ⟨hDcCtrlN, ?_, ?_, ?_⟩
  · intro hMv hMm
    rw [hStgN1] at hMv hMm
    have hO := hOrig.1 hMv hMm; rw [v₁.hW4Pipe.2.1] at hO
    apply hDcStAN
    rcases hO with ⟨hMs0, hExM1, hEx1⟩ | ⟨hMs1, hM1⟩
    · obtain ⟨hEv1, hEm1⟩ := (bv1_and_eq_one_iff _ _).mp hEx1
      exact Or.inl ⟨hMs0, hEx1, by rw [hExAddrNS hExM1 hEv1 hEm1]⟩
    · exact Or.inr ⟨hMs1, by rw [hPtwShM0, bv1_or_zero]; exact hM1⟩
  · intro hOr
    apply hDcMmuN
    rcases hOr with ⟨hWv, hWm⟩ | hL
    · rw [hStgN1] at hWv hWm
      have hO := hOrig.2 hWv hWm; rw [v₁.hW4Pipe.2.1] at hO
      rcases hO with ⟨hS, hM⟩ | ⟨hS, hW⟩
      · exact Or.inl ⟨hS, by rw [hPtwShM0, bv1_or_zero]; exact hM⟩
      · exact Or.inr (Or.inl ⟨hS, by rw [hDcWbEq]; exact hW⟩)
    · exact Or.inr (Or.inr hL)
  · intro hWv hWm
    rw [hStgN1] at hWv hWm
    have hO := hOrig.2 hWv hWm; rw [v₁.hW4Pipe.2.1] at hO
    apply hDcStBN
    rcases hO with ⟨hS, hM⟩ | ⟨hS, hW⟩
    · exact Or.inl ⟨hS, by rw [hPtwShM0, bv1_or_zero]; exact hM⟩
    · exact Or.inr ⟨hS, by rw [hDcWbEq]; exact hW⟩

private theorem coreBusStep_icacheRamsAndBusEnv_ns
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hIcBanksEq : s₁.2.icacheBanks = s₂.2.icacheBanks)
    (hIcTagsEq : s₁.2.icacheTags = s₂.2.icacheTags)
    (hBusEnvEq : BusEnvPubEq env₁ env₂)
    (hRams₁ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2) s₁.2 s₁'.2)
    (hRams₂ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2) s₂.2 s₂'.2)
    (hRdw :
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2))
    (hEnv₁ : Bao1xBusEnvStep (busCmdOfCoreOut (cpuAclkStepFn s₁.1 eff₁).2) env₁ env₁')
    (hEnv₂ : Bao1xBusEnvStep (busCmdOfCoreOut (cpuAclkStepFn s₂.1 eff₂).2) env₂ env₂')
    (hIcRes : v₁.icRes = v₂.icRes)
    (hIcBankCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheBanks) =
                  qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheBanks))
    (hIcTagCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheTags) =
                 qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheTags))
    (hAwV : qget(v₁.axiOut.axiAw.valid) = qget(v₂.axiOut.axiAw.valid))
    (hAwP : qget(v₁.axiOut.axiAw.valid) = 1#1 →
      qget(v₁.axiOut.axiAw.addr) = qget(v₂.axiOut.axiAw.addr) ∧
      qget(v₁.axiOut.axiAw.len) = qget(v₂.axiOut.axiAw.len) ∧
      qget(v₁.axiOut.axiAw.size) = qget(v₂.axiOut.axiAw.size) ∧
      qget(v₁.axiOut.axiAw.id) = qget(v₂.axiOut.axiAw.id))
    (hWV : qget(v₁.axiOut.axiW.valid) = qget(v₂.axiOut.axiW.valid))
    (hBr : qget(v₁.axiOut.axiBReady) = qget(v₂.axiOut.axiBReady))
    (hArV : qget(v₁.axiOut.axiAr.valid) = qget(v₂.axiOut.axiAr.valid))
    (hArP : qget(v₁.axiOut.axiAr.valid) = 1#1 →
      qget(v₁.axiOut.axiAr.addr) = qget(v₂.axiOut.axiAr.addr) ∧
      qget(v₁.axiOut.axiAr.len) = qget(v₂.axiOut.axiAr.len) ∧
      qget(v₁.axiOut.axiAr.size) = qget(v₂.axiOut.axiAr.size) ∧
      qget(v₁.axiOut.axiAr.id) = qget(v₂.axiOut.axiAr.id))
    (hRr : qget(v₁.axiOut.axiRReady) = qget(v₂.axiOut.axiRReady)) :
    s₁'.2.icacheBanks = s₂'.2.icacheBanks ∧ s₁'.2.icacheTags = s₂'.2.icacheTags ∧
    BusEnvPubEq env₁' env₂' := by
  refine ⟨?_, ?_, ?_⟩
  · funext w
    have hEqC : (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).icacheBanks w =
                (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).icacheBanks w := by
      change qvec4Get qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheBanks) w =
             qvec4Get qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheBanks) w
      rw [hIcBankCmd]
    have hR2 := hRams₂.1 w; rw [← hIcBanksEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq (by rw [hEqC]; exact ramCmdPubEq_refl _)
      (hRams₁.1 w) hR2 (hRdw.1 w)
  · funext w
    have hEqC : (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).icacheTags w =
                (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).icacheTags w := by
      change qvec4Get qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheTags) w =
             qvec4Get qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheTags) w
      rw [hIcTagCmd]
    have hR2 := hRams₂.2.1 w; rw [← hIcTagsEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq (by rw [hEqC]; exact ramCmdPubEq_refl _)
      (hRams₁.2.1 w) hR2 (hRdw.2.1 w)
  · rw [hEnv₁, hEnv₂]
    have hB1 := busCmdOfCoreOut_axi_eq v₁.hW1.2.1
    have hB2 := busCmdOfCoreOut_axi_eq v₂.hW1.2.1
    refine busEnvStep_pubEq hBusEnvEq ?_ ?_ ?_ ?_ ?_ ?_
    · have hIb : qget((cpuAclkStepFn s₁.1 eff₁).2 .ibusCmd) =
                 qget((cpuAclkStepFn s₂.1 eff₂).2 .ibusCmd) := by
        rw [v₁.hW2.2.2.1, v₂.hW2.2.2.1, hIcRes]
      exact ⟨congrArg Prod.fst hIb, fun _ => congrArg (fun x => x.2.1) hIb⟩
    · refine ⟨hB1.1.trans (hAwV.trans hB2.1.symm), fun hV => ?_⟩
      obtain ⟨hA, _, _, hI⟩ := hAwP (hB1.1.symm.trans hV)
      exact ⟨hB1.2.1.trans (hA.trans hB2.2.1.symm), hB1.2.2.1.trans (hI.trans hB2.2.2.1.symm)⟩
    · exact hB1.2.2.2.1.trans (hWV.trans hB2.2.2.2.1.symm)
    · exact hB1.2.2.2.2.1.trans (hBr.trans hB2.2.2.2.2.1.symm)
    · refine ⟨hB1.2.2.2.2.2.1.trans (hArV.trans hB2.2.2.2.2.2.1.symm), fun hV => ?_⟩
      obtain ⟨hA, hL, _, hI⟩ := hArP (hB1.2.2.2.2.2.1.symm.trans hV)
      exact ⟨hB1.2.2.2.2.2.2.1.trans (hA.trans hB2.2.2.2.2.2.2.1.symm),
             hB1.2.2.2.2.2.2.2.1.trans (hL.trans hB2.2.2.2.2.2.2.2.1.symm),
             hB1.2.2.2.2.2.2.2.2.1.trans (hI.trans hB2.2.2.2.2.2.2.2.2.1.symm)⟩
    · exact hB1.2.2.2.2.2.2.2.2.2.trans (hRr.trans hB2.2.2.2.2.2.2.2.2.2.symm)

private theorem coreBusStep_lockstep_wave123
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp}
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂)
    (hBare₁ : CoreBareMModeInv s₁) (hBare₂ : CoreBareMModeInv s₂)
    (hRst₁ : inp₁.1 = 0#1) (hRst₂ : inp₂.1 = 0#1)
    (hDbg : inp₁.2.2.2.2.2.2.1 = inp₂.2.2.2.2.2.2.1)
    (hGod0 : inp₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (v₁ : CtStepView s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁)))
    (v₂ : CtStepView s₂.1 (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂))) :
    v₁.axiOut.1 = v₂.axiOut.1 ∧ v₁.axiOut.2.1.1 = v₂.axiOut.2.1.1 ∧
    v₁.axiOut.2.1.2.1 = v₂.axiOut.2.1.2.1 ∧
    qget(v₁.axiOut.axiAw.valid) = qget(v₂.axiOut.axiAw.valid) ∧
    (qget(v₁.axiOut.axiAw.valid) = 1#1 →
      qget(v₁.axiOut.axiAw.addr) = qget(v₂.axiOut.axiAw.addr) ∧
      qget(v₁.axiOut.axiAw.len) = qget(v₂.axiOut.axiAw.len) ∧
      qget(v₁.axiOut.axiAw.size) = qget(v₂.axiOut.axiAw.size) ∧
      qget(v₁.axiOut.axiAw.id) = qget(v₂.axiOut.axiAw.id)) ∧
    qget(v₁.axiOut.axiW.valid) = qget(v₂.axiOut.axiW.valid) ∧
    (qget(v₁.axiOut.axiW.valid) = 1#1 →
      qget(v₁.axiOut.axiW.payload.strb) = qget(v₂.axiOut.axiW.payload.strb) ∧
      qget(v₁.axiOut.axiW.payload.last) = qget(v₂.axiOut.axiW.payload.last)) ∧
    qget(v₁.axiOut.axiBReady) = qget(v₂.axiOut.axiBReady) ∧
    qget(v₁.axiOut.axiAr.valid) = qget(v₂.axiOut.axiAr.valid) ∧
    (qget(v₁.axiOut.axiAr.valid) = 1#1 →
      qget(v₁.axiOut.axiAr.addr) = qget(v₂.axiOut.axiAr.addr) ∧
      qget(v₁.axiOut.axiAr.len) = qget(v₂.axiOut.axiAr.len) ∧
      qget(v₁.axiOut.axiAr.size) = qget(v₂.axiOut.axiAr.size) ∧
      qget(v₁.axiOut.axiAr.id) = qget(v₂.axiOut.axiAr.id)) ∧
    qget(v₁.axiOut.axiRReady) = qget(v₂.axiOut.axiRReady) ∧
    v₁.dcWbValid = v₂.dcWbValid ∧
    v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&& (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1) ∧
    v₁.dcComb.1.2.1 = v₂.dcComb.1.2.1 ∧
    v₁.dcComb.2.1.1 = v₂.dcComb.2.1.1 ∧
    v₁.dcComb.2.2.1.2.2.1 = v₂.dcComb.2.2.1.2.2.1 ∧
    v₁.dcComb.2.2.1.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.1 ∧
    v₁.dcComb.2.2.1.2.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.2.1 ∧
    (v₁.dcWbValid = 1#1 →
      v₁.dcComb.1.2.2.2.2.1 = v₂.dcComb.1.2.2.2.2.1 ∧
      v₁.dcComb.1.2.2.2.2.2.2.1 = v₂.dcComb.1.2.2.2.2.2.2.1 ∧
      v₁.dcComb.1.2.2.2.2.2.2.2.1 = v₂.dcComb.1.2.2.2.2.2.2.2.1 ∧
      v₁.dcComb.1.2.2.2.2.2.2.2.2.1 = v₂.dcComb.1.2.2.2.2.2.2.2.2.1 ∧
      v₁.dcComb.2.1.2.1 = v₂.dcComb.2.1.2.1 ∧
      v₁.dcComb.2.1.2.2.1 = v₂.dcComb.2.1.2.2.1 ∧
      v₁.dcComb.2.1.2.2.2.1 = v₂.dcComb.2.1.2.2.2.1 ∧
      v₁.dcComb.2.1.2.2.2.2.2.1 = v₂.dcComb.2.1.2.2.2.2.2.1 ∧
      v₁.dcComb.2.1.2.2.2.2.2.2.1 = v₂.dcComb.2.1.2.2.2.2.2.2.1 ∧
      v₁.dcComb.2.1.2.2.2.2.2.2.2.1 = v₂.dcComb.2.1.2.2.2.2.2.2.2.1 ∧
      v₁.dcComb.2.2.1.2.1 = v₂.dcComb.2.2.1.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.1) ∧
    v₁.csrEarly = v₂.csrEarly ∧
    v₁.mmuComb.2.2.1 = v₂.mmuComb.2.2.1 ∧
    ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20 =
      (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20 → v₁.mmuComb.2.1 = v₂.mmuComb.2.1) ∧
    (v₁.mmuComb.2.2.2.1 = 0#1 ∧ v₁.mmuComb.1.2.2.2.1 = 0#1 ∧
      v₁.mmuComb.2.1.2.2.2.2.2.1 = 0#1) ∧
    (v₂.mmuComb.2.2.2.1 = 0#1 ∧ v₂.mmuComb.1.2.2.2.1 = 0#1 ∧
      v₂.mmuComb.2.1.2.2.2.2.2.1 = 0#1) ∧
    v₁.icMmu = v₂.icMmu ∧ v₁.icRes = v₂.icRes ∧ v₁.ibusCls = v₂.ibusCls ∧
    v₁.stitch = v₂.stitch ∧ v₁.dec = v₂.dec ∧ v₁.icFlush = v₂.icFlush ∧
    v₁.wbOut.2.2.2.2.1 = v₂.wbOut.2.2.2.2.1 ∧
    ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
      v₁.memRfComb = v₂.memRfComb) ∧
    v₁.wbCommit = v₂.wbCommit ∧
    ((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.2.2.1) =
      ((cpuStages s₂.1).2.1.1 &&& (cpuStages s₂.1).2.1.2.2.2.2.2.1) ∧
    v₁.arbIn = v₂.arbIn ∧ v₁.arbOut = v₂.arbOut ∧
    v₁.jumpOut = v₂.jumpOut ∧ v₁.pcSel = v₂.pcSel := by
  let eff₁ := feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁)
  let eff₂ := feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂)
  have hEffRst : eff₁.1 = eff₂.1 := hRst₁.trans hRst₂.symm
  have hEffDbg : eff₁.2.2.2.2.2.2.1 = eff₂.2.2.2.2.2.2.1 := hDbg
  have hEffGod0₁ : eff₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1 := hGod0
  have hEffGod0₂ : eff₂.2.2.2.2.2.2.1.1.2.2.1 = 0#1 := by rw [← hEffDbg]; exact hGod0
  have hEffSramIb : eff₁.2.2.2.2.2.1.1 = eff₂.2.2.2.2.2.1.1 := by
    change qvec4OfFn (fun w => (s₁.2.icacheBanks w).rdReg) =
           qvec4OfFn (fun w => (s₂.2.icacheBanks w).rdReg); rw [hPub.icacheBanksEq]
  have hEffSramIt : eff₁.2.2.2.2.2.1.2.1 = eff₂.2.2.2.2.2.1.2.1 := by
    change qvec4OfFn (fun w => (s₁.2.icacheTags w).rdReg) =
           qvec4OfFn (fun w => (s₂.2.icacheTags w).rdReg); rw [hPub.icacheTagsEq]
  have hStg := hPub.stagesEq
  have hExVR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).valid =
               (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).valid := hStg.1.1
  have hExInstR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).inst =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).inst := hStg.1.2.2.1
  have hExCtrlR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).ctrl := hStg.1.2.2.2.2
  have hMemVR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).valid =
                (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).valid := hStg.2.1.1
  have hMemInstR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).inst =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).inst := hStg.2.1.2.2.1
  have hMemCtrlR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).ctrl =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).ctrl := hStg.2.1.2.2.2.1
  have hWbVR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).valid =
               (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).valid := hStg.2.2.1.1
  have hWbInstR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).inst =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).inst := hStg.2.2.1.2.2.1
  have hWbCtrlR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).ctrl =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).ctrl := hStg.2.2.1.2.2.2.1
  have hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1 := hStg.1.1
  have hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1 := hStg.1.2.2.1
  have hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1 := by
    have := congrArg StageRegs.ExCtrlRec.toQ hExCtrlR
    simpa [StageRegs.ExStageRec.ofQ, StageRegs.ExCtrlRec.toQ_ofQ] using this
  have hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1 := hStg.2.1.1
  have hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1 := by
    have := congrArg StageRegs.MemCtrlRec.toQ hMemCtrlR
    simpa [StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.toQ_ofQ] using this
  have hMemBr : (cpuStages s₁.1).2.1.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.1 ∧
      ((cpuStages s₁.1).2.1.2.2.2.2.2.1 = 1#1 →
        (cpuStages s₁.1).2.1.2.2.2.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.2.2.2.1) :=
    hStg.2.1.2.2.2.2.1
  have hMemRf := hStg.2.1.2.2.2.2.2
  have hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1 := hStg.2.2.1.1
  have hWbPc : (cpuStages s₁.1).2.2.1.2.1 = (cpuStages s₂.1).2.2.1.2.1 := hStg.2.2.1.2.1
  have hWbInstQ : (cpuStages s₁.1).2.2.1.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.1 := by
    have := congrArg StageRegs.WbInstFieldsRec.toQ hWbInstR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbInstFieldsRec.toQ_ofQ] using this
  have hWbCtrlQ : (cpuStages s₁.1).2.2.1.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.1 := by
    have := congrArg StageRegs.WbCtrlRec.toQ hWbCtrlR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.toQ_ofQ] using this
  have hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1 :=
    Prod.ext (congrArg StageRegs.PtwDbusShareRec.mem hStg.2.2.2)
      (Prod.ext (congrArg StageRegs.PtwDbusShareRec.wb hStg.2.2.2) rfl)
  have hPtwShW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1 := hBare₁.ptwShareZero.2
  have hAxiO := dbusAxiFullOut_pubEq hPub.dbusAxiEq
  rw [← v₁.hW1.1, ← v₂.hW1.1] at hAxiO
  obtain ⟨hAxiRdy, hAxiRspV, hAxiRspE, hAwV, hAwP, hWV, hWP, hBr, hArV, hArP, hRr⟩ := hAxiO
  have hDcWbV : v₁.dcWbValid = v₂.dcWbValid := by
    rw [v₁.hW1.2.2.1, v₂.hW1.2.2.1, hWbV, hWbCtrlQ, hPtwShQ]
  have hDcWbEq : v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&&
      (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1) := by
    rw [v₁.hW1.2.2.1, hPtwShW0, bv1_or_zero]
  have hDcC := dcacheWbComb_pubEq hPub.dcacheEq.1 v₁.dcWbValid v₁.axiOut.1 v₁.axiOut.2.1.1
    v₁.axiOut.2.1.2.1
    (fun hV => by
      have hWb1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.valid = 1#1 ∧
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.ctrl.memEn = 1#1 := by
        rw [hDcWbEq] at hV; exact (bv1_and_eq_one_iff _ _).mp hV
      exact ⟨hPub.dcacheEq.2.2.1 (Or.inl hWb1), hPub.dcacheEq.2.2.2 hWb1.1 hWb1.2⟩)
    (cpuStages s₁.1).2.2.1.2.2.2.2.2.1 (cpuStages s₂.1).2.2.1.2.2.2.2.2.1
    v₁.axiOut.2.1.2.2.1 v₂.axiOut.2.1.2.2.1
  rw [← v₁.hW1.2.2.2.1, hDcWbV, hAxiRdy, hAxiRspV, hAxiRspE, ← v₂.hW1.2.2.2.1] at hDcC
  obtain ⟨hDcExHalt, hDcExRef, hDcWbHalt, hDcWbExcl, hDcRedo, hDcFlRdy,
    hDcMemV, hDcSlv, hDcMcv, hDcCrd, hDcWbP⟩ := hDcC
  rw [← hDcWbV] at hDcWbP
  have hCsrE : v₁.csrEarly = v₂.csrEarly := by
    rw [v₁.hW1.2.2.2.2.1, v₂.hW1.2.2.2.2.1, hPub.csrTrapEq, hEffDbg, hExV, hExCtrlQ,
        hWbV, hWbCtrlQ, hDcRedo, hWbInstQ]
    exact csrTrapEarly_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.1, hP.2.2.2.1, hP.2.2.1⟩)
  have hSatp0 : v₁.csrEarly.2.1.1.1 = 0#1 := by
    rw [v₁.hW1.2.2.2.2.1]; exact hBare₁.satpBare
  have hMmuL := mmuLookup_pubEq hPub.mmuEq (v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20)
    v₁.csrEarly.2.1.2.1 v₁.csrEarly.2.1.2.2.1 v₁.csrEarly.2.1.2.2.2.1
    (cpuCsrTrap s₁.1).1.1 (cpuCsrTrap s₁.1).1.2.1.1
    ((cpuFetch s₁.1).2.2.1.extractLsb' 12 20) (cpuStages s₁.1).2.2.2.1.1
    (cpuDCache s₁.1).1.1.1 (cpuDCache s₂.1).1.1.1
    ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20)
    ((cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20)
  have hMmuL1 : v₁.mmuComb = Mmu.mmuLookup.eval (cpuMmu s₁.1,
      (0#1, v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20, v₁.csrEarly.2.1.2.1,
       v₁.csrEarly.2.1.2.2.1, v₁.csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap s₁.1).1.1, (cpuCsrTrap s₁.1).1.2.1.1, 0#1,
      (cpuFetch s₁.1).2.2.1.extractLsb' 12 20, (cpuStages s₁.1).2.2.2.1.1,
      (cpuDCache s₁.1).1.1.1, (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) := by
    rw [v₁.hW1.2.2.2.2.2, hSatp0, hEffGod0₁]
  have hMmuL2 : v₂.mmuComb = Mmu.mmuLookup.eval (cpuMmu s₂.1,
      (0#1, v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20, v₁.csrEarly.2.1.2.1,
       v₁.csrEarly.2.1.2.2.1, v₁.csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap s₁.1).1.1, (cpuCsrTrap s₁.1).1.2.1.1, 0#1,
      (cpuFetch s₁.1).2.2.1.extractLsb' 12 20, (cpuStages s₁.1).2.2.2.1.1,
      (cpuDCache s₂.1).1.1.1, (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) := by
    rw [v₂.hW1.2.2.2.2.2, ← hCsrE, hSatp0, hEffGod0₂, hPub.csrTrapEq, hPub.fetchEq, hPtwShQ]
  rw [← hMmuL1, ← hMmuL2] at hMmuL
  obtain ⟨hItlb, hPtwAddr, hPtwV, hDtlb⟩ := hMmuL
  have hMmuIdle₁ := bareMMode_mmuLookup_idle hBare₁ hEffGod0₁ v₁
  have hMmuIdle₂ := bareMMode_mmuLookup_idle hBare₂ hEffGod0₂ v₂
  have hIcMmu : v₁.icMmu = v₂.icMmu := by rw [v₁.hW2.1, v₂.hW2.1, hItlb, hPub.fetchEq]
  have hIcRes : v₁.icRes = v₂.icRes := by
    rw [v₁.hW2.2.1, v₂.hW2.2.1, hPub.icacheEq, hPub.fetchEq, hIcMmu, hEffSramIb, hEffSramIt]
  have hIbCls : v₁.ibusCls = v₂.ibusCls := by
    rw [v₁.hW2.2.2.2.1, v₂.hW2.2.2.2.1, hPub.fetchEq, hIcRes]
  have hStitch : v₁.stitch = v₂.stitch := by
    rw [v₁.hW2.2.2.2.2.1, v₂.hW2.2.2.2.2.1, hPub.decompEq, hPub.fetchEq, hIbCls, hIcRes, hEffDbg]
  have hDec : v₁.dec = v₂.dec := by rw [v₁.hW2.2.2.2.2.2.1, v₂.hW2.2.2.2.2.2.1, hStitch]
  have hIcFl : v₁.icFlush = v₂.icFlush := by
    rw [v₁.hW2.2.2.2.2.2.2.1, v₂.hW2.2.2.2.2.2.2.1, hStitch]
  have hWbFire : v₁.wbOut.2.2.2.2.1 = v₂.wbOut.2.2.2.2.1 := by
    rw [v₁.hW2.2.2.2.2.2.2.2, v₂.hW2.2.2.2.2.2.2.2, hWbV, hWbInstQ, hWbCtrlQ,
        hDcWbExcl, hDcRedo, hPtwShQ, hDcWbHalt]
    exact (wbStageComb_ctrl_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun h1 => by
        have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
        have hP := hDcWbP hV
        exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)).2.2.2
  have hMemRfEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
      v₁.memRfComb = v₂.memRfComb := fun hV hM => by
    obtain ⟨hC0, hD0, hS0⟩ := hMemBare hV hM
    dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hC0 hD0 hS0
    rw [v₁.hDp2.2.2.2.2.2, v₂.hDp2.2.2.2.2.2, ← hMemVR, ← hMemCtrlR, hS0, hD0, hC0,
        memResultMuxFn_memEn_eq, memResultMuxFn_memEn_eq]
    exact hMemRf hV hM
  have hWbCom : v₁.wbCommit = v₂.wbCommit := by
    rw [v₁.hW3.1, v₂.hW3.1, hWbVR, hWbCtrlR, hPtwShQ, hDcRedo, hDcWbHalt]
    exact wbCommitEval_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)
  have hRs1Hz : v₁.rs1Res.1 = v₂.rs1Res.1 := by
    rw [v₁.hW3.2.1, v₂.hW3.2.1, hDec, hStitch, hExVR, hExCtrlR, hExInstR,
        hMemVR, hMemCtrlR, hMemInstR, hWbVR, hWbCtrlR, hWbInstR]
    exact resolveOperand_hazard_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hRs2Hz : v₁.rs2Res.1 = v₂.rs2Res.1 := by
    rw [v₁.hW3.2.2.1, v₂.hW3.2.2.1, hDec, hStitch, hExVR, hExCtrlR, hExInstR,
        hMemVR, hMemCtrlR, hMemInstR, hWbVR, hWbCtrlR, hWbInstR]
    exact resolveOperand_hazard_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hMmuPs : (cpuMmu s₁.1).2.2.1.1 = (cpuMmu s₂.1).2.2.1.1 := hPub.mmuEq.2.2.1
  have hMmuPo : (cpuMmu s₁.1).2.2.1.2.1 = (cpuMmu s₂.1).2.2.1.2.1 := hPub.mmuEq.2.2.2.1
  have hDivDone : (cpuMulDiv s₁.1).1.2.2.2.2.1 = (cpuMulDiv s₂.1).1.2.2.2.2.1 := hPub.mulDivEq.1
  have hMemBrDo : ((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.2.2.1) =
                  ((cpuStages s₂.1).2.1.1 &&& (cpuStages s₂.1).2.1.2.2.2.2.2.1) := by
    rcases bv1_cases (cpuStages s₁.1).2.1.1 with h0 | h1
    · rw [h0, hMemV.symm.trans h0]; simp
    · rw [h1, hMemV.symm.trans h1, (hMemBr h1).1]
  have hArbIn : v₁.arbIn = v₂.arbIn := by
    rw [v₁.hArbDet, v₂.hArbDet, hEffRst, hStitch, hMmuPs, hMmuPo, hDec, hEffDbg, hPtwV,
        hRs1Hz, hRs2Hz, hExV, hExCtrlQ, hPub.csrTrapEq, hCsrE, hExInst, hWbCom, hMemBrDo, hMemV,
        hMemCtrlQ, hDcExHalt, hDcExRef, hDcFlRdy, hWbV, hIbCls, hDivDone]
  have hArbOut : v₁.arbOut = v₂.arbOut := by rw [v₁.hW3.2.2.2.1, v₂.hW3.2.2.2.1, hArbIn]
  have hJmpOut : v₁.jumpOut = v₂.jumpOut := by
    rw [v₁.hW3.2.2.2.2.1, v₂.hW3.2.2.2.2.1]
    refine jumpArb_pubEq v₁.jumpIn v₂.jumpIn ?_ ?_ ?_ ?_ ?_ ?_
    · rw [v₁.hJmpDet.1, v₂.hJmpDet.1, hWbCom, hWbPc]
    · rcases h1 : v₁.jumpIn.2.1 with ⟨a1, b1, ⟨⟩⟩
      rcases h2 : v₂.jumpIn.2.1 with ⟨a2, b2, ⟨⟩⟩
      have hA1 := v₁.hJmpDet.2.1; have hA2 := v₂.hJmpDet.2.1
      have hB1 := v₁.hJmpDet.2.2.1; have hB2 := v₂.hJmpDet.2.2.1
      rw [h1] at hA1 hB1; rw [h2] at hA2 hB2; dsimp only at hA1 hA2 hB1 hB2
      rw [hA1, hA2, hB1, hB2, hCsrE, hPub.csrTrapEq]
    · rw [v₁.hJmpDet.2.2.2.1, v₂.hJmpDet.2.2.2.1]; exact hMemBrDo
    · intro hBrV
      rw [v₁.hJmpDet.2.2.2.1] at hBrV
      obtain ⟨hMv1, hBd1⟩ := (bv1_and_eq_one_iff _ _).mp hBrV
      rw [v₁.hJmpDet.2.2.2.1, v₂.hJmpDet.2.2.2.1]
      dsimp only; rw [(hMemBr hMv1).2 hBd1]
    · rw [v₁.hJmpDet.2.2.2.2.1, v₂.hJmpDet.2.2.2.2.1, hExV, hExCtrlQ, hPub.csrTrapEq,
          hCsrE, hExInst, hPub.decompEq]
    · rw [v₁.hJmpDet.2.2.2.2.2, v₂.hJmpDet.2.2.2.2.2, hStitch, hDec, hPub.decompEq]
  have hPcSel : v₁.pcSel = v₂.pcSel := by
    rw [v₁.hW3.2.2.2.2.2, v₂.hW3.2.2.2.2.2, hPub.fetchEq, hPub.decompEq, hIbCls, hJmpOut]
  exact ⟨hAxiRdy, hAxiRspV, hAxiRspE, hAwV, hAwP, hWV, hWP, hBr, hArV, hArP, hRr,
    hDcWbV, hDcWbEq, hDcExRef, hDcMemV, hDcSlv, hDcMcv, hDcCrd, hDcWbP, hCsrE, hPtwAddr, hDtlb,
    hMmuIdle₁, hMmuIdle₂, hIcMmu, hIcRes, hIbCls, hStitch, hDec, hIcFl, hWbFire, hMemRfEq,
    hWbCom, hMemBrDo, hArbIn, hArbOut, hJmpOut, hPcSel⟩

private theorem coreBusStep_lockstep_core
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp}
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂)
    (hBare₁ : CoreBareMModeInv s₁) (hBare₂ : CoreBareMModeInv s₂)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hRst₁ : inp₁.1 = 0#1) (hRst₂ : inp₂.1 = 0#1)
    (hRv : inp₁.2.1 = inp₂.2.1)
    (hIrq : inp₁.2.2.1 = inp₂.2.2.1)
    (hDbg : inp₁.2.2.2.2.2.2.1 = inp₂.2.2.2.2.2.2.1)
    (hGod0 : inp₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (hRdw :
      let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS :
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
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : CoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : CoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
    let out₂ := (cpuAclkStepFn s₂.1 (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂))).2
    CorePubStateEqNS s₁' env₁' s₂' env₂' ∧
    qget((cpuMmu s₁'.1) .ptw.rsp.valid) = 0#1 ∧
    coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂ ∧
    (s₁.2.dcacheTags = s₂.2.dcacheTags →
     (let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
      let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex
      let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
        ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
        ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
      let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
        ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
        ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
      ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) →
     s₁'.2.dcacheTags = s₂'.2.dcacheTags) := by
  rcases hStep₁ with ⟨⟨hCpu₁, hRams₁⟩, hEnv₁⟩
  rcases hStep₂ with ⟨⟨hCpu₂, hRams₂⟩, hEnv₂⟩
  let eff₁ := feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁)
  let eff₂ := feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂)
  obtain ⟨v₁⟩ := stepCpuAclk_ctView s₁.1 eff₁
  obtain ⟨v₂⟩ := stepCpuAclk_ctView s₂.1 eff₂
  obtain ⟨hAxiRdy, hAxiRspV, hAxiRspE, hAwV, hAwP, hWV, hWP, hBr, hArV, hArP, hRr,
    hDcWbV, hDcWbEq, hDcExRef, hDcMemV, hDcSlv, hDcMcv, hDcCrd, hDcWbP, hCsrE, hPtwAddr, hDtlb,
    hMmuIdle₁, hMmuIdle₂, hIcMmu, hIcRes, hIbCls, hStitch, hDec, hIcFl, hWbFire, hMemRfEq,
    hWbCom, hMemBrDo, hArbIn, hArbOut, hJmpOut, hPcSel⟩ :=
    coreBusStep_lockstep_wave123 hPub hBare₁ hBare₂ hRst₁ hRst₂ hDbg hGod0 hMemBare v₁ v₂
  have hEffRst : eff₁.1 = eff₂.1 := hRst₁.trans hRst₂.symm
  have hEffRv : eff₁.2.1 = eff₂.2.1 := hRv
  have hEffIrq : eff₁.2.2.1 = eff₂.2.2.1 := hIrq
  have hEffIbRsp : eff₁.2.2.2.1 = eff₂.2.2.2.1 := busEnv_ibusRsp_eq hPub.busEnvEq
  have hEffDbg : eff₁.2.2.2.2.2.2.1 = eff₂.2.2.2.2.2.2.1 := hDbg
  have hEffBV : eff₁.2.2.2.2.1.2.2.1.2.2.2.1 = eff₂.2.2.2.2.1.2.2.1.2.2.2.1 :=
    hPub.busEnvEq.2.2.2.2.2.2.2.1
  have hEffRV : eff₁.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 = eff₂.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 :=
    hPub.busEnvEq.2.2.2.2.2.1
  have hStg := hPub.stagesEq
  have hExPcR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).pc =
                (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).pc := hStg.1.2.1
  have hExInstR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).inst =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).inst := hStg.1.2.2.1
  have hExRvcR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).isRvc =
                 (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).isRvc := hStg.1.2.2.2.1
  have hExCtrlR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).ctrl := hStg.1.2.2.2.2
  have hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1 := hStg.1.1
  have hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1 := hStg.1.2.2.1
  have hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1 := by
    have := congrArg StageRegs.ExCtrlRec.toQ hExCtrlR
    simpa [StageRegs.ExStageRec.ofQ, StageRegs.ExCtrlRec.toQ_ofQ] using this
  have hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1 := hStg.2.1.1
  have hMemInstR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).inst =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).inst := hStg.2.1.2.2.1
  have hMemCtrlR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).ctrl =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).ctrl := hStg.2.1.2.2.2.1
  have hMemInstQ : (cpuStages s₁.1).2.1.2.2.1 = (cpuStages s₂.1).2.1.2.2.1 := by
    have := congrArg StageRegs.MemInstFieldsRec.toQ hMemInstR
    simpa [StageRegs.MemStageRec.ofQ, StageRegs.MemInstFieldsRec.toQ_ofQ] using this
  have hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1 := by
    have := congrArg StageRegs.MemCtrlRec.toQ hMemCtrlR
    simpa [StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.toQ_ofQ] using this
  have hMemRf : (cpuStages s₁.1).2.1.1 = 1#1 → (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.1 :=
    hStg.2.1.2.2.2.2.2
  have hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1 := hStg.2.2.1.1
  have hWbPc : (cpuStages s₁.1).2.2.1.2.1 = (cpuStages s₂.1).2.2.1.2.1 := hStg.2.2.1.2.1
  have hWbInstR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).inst =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).inst := hStg.2.2.1.2.2.1
  have hWbCtrlR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).ctrl =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).ctrl := hStg.2.2.1.2.2.2.1
  have hWbInstQ : (cpuStages s₁.1).2.2.1.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.1 := by
    have := congrArg StageRegs.WbInstFieldsRec.toQ hWbInstR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbInstFieldsRec.toQ_ofQ] using this
  have hWbCtrlQ : (cpuStages s₁.1).2.2.1.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.1 := by
    have := congrArg StageRegs.WbCtrlRec.toQ hWbCtrlR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.toQ_ofQ] using this
  have hWbRf : (cpuStages s₁.1).2.2.1.1 = 1#1 → (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.2.1.2.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.2.1 := hStg.2.2.1.2.2.2.2
  have hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1 :=
    Prod.ext (congrArg StageRegs.PtwDbusShareRec.mem hStg.2.2.2)
      (Prod.ext (congrArg StageRegs.PtwDbusShareRec.wb hStg.2.2.2) rfl)
  have hPtwShM0 : (cpuStages s₁.1).2.2.2.1.1 = 0#1 := hBare₁.ptwShareZero.1
  have hPtwShW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1 := hBare₁.ptwShareZero.2
  have hPtwShW0₂ : (cpuStages s₂.1).2.2.2.1.2.1 = 0#1 := hBare₂.ptwShareZero.2
  have hMmuPs : (cpuMmu s₁.1).2.2.1.1 = (cpuMmu s₂.1).2.2.1.1 := hPub.mmuEq.2.2.1
  have hMmuPo : (cpuMmu s₁.1).2.2.1.2.1 = (cpuMmu s₂.1).2.2.1.2.1 := hPub.mmuEq.2.2.2.1
  have hExMovNS : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 →
      ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.branchDo = 1#1) := by
    intro hMov ⟨hMv1, hMb1⟩
    have hFl1 : v₁.arbIn.2.2.2.1.2.2.2.2.1 = 1#1 := by
      rw [v₁.hArbDet]; exact (bv1_and_eq_one_iff _ _).mpr ⟨hMv1, hMb1⟩
    have hZ := (fourStageArb_memFlushNext_zero_exMove v₁.arbIn hFl1).1
    rw [← v₁.hW3.2.2.2.1] at hZ
    exact absurd (hZ.symm.trans hMov) (by decide)
  have hExAluEqNS : v₁.stgArb.2.2.2.1 = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.ctrl.mem.wb.memEn = 1#1 →
      v₁.exAluOut = v₂.exAluOut := fun hM hV hMe => by
    have hMov : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 := by rw [v₁.hW4Pipe.2.1] at hM; exact hM
    have hAdd : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl.aluCtrl =
        AluCtrl.addSub.toQ := (hExBare hV).2.2 hMe
    have hSrc : v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1 := by
      rw [v₁.hDp2.1, v₂.hDp2.1]; exact (hExLeakNS (hExMovNS hMov)).1 hV hMe
    rw [v₁.hDp2.2.1, v₂.hDp2.2.1, ← hExCtrlR, hAdd, intAluFn_addSub_eq, intAluFn_addSub_eq]
    exact hSrc
  have hExBrEqNS : v₁.stgArb.2.2.2.1 = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      v₁.exBrOut.1 = v₂.exBrOut.1 ∧ (v₁.exBrOut.1 = 1#1 → v₁.exBrOut.2.1 = v₂.exBrOut.2.1) := by
    intro hM hV
    have hMov : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 := by rw [v₁.hW4Pipe.2.1] at hM; exact hM
    by_cases hInc : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl.branchCtrl =
        BranchCtrl.inc.toQ
    · rw [v₁.hDp2.2.2.1, v₂.hDp2.2.2.1, ← hExCtrlR, ← hExRvcR, ← hExPcR, ← hExInstR, hInc]
      rw [branchUnitFn_inc_indep _ _ _ _ _ _ v₁.srcOut v₂.srcOut]
      exact ⟨rfl, fun _ => rfl⟩
    · rw [v₁.hDp2.2.2.1, v₂.hDp2.2.2.1, v₁.hDp2.1, v₂.hDp2.1]
      exact (hExLeakNS (hExMovNS hMov)).2 hV hInc
  have hFetchN : cpuFetch s₁'.1 = cpuFetch s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.1, v₂.hW4Front.1, v₁.hW4Front.2.2.2.2.2.1,
        v₂.hW4Front.2.2.2.2.2.1, hPub.fetchEq, hEffRst, hEffRv, hIcRes, hIcFl, hPub.decompEq,
        hArbOut, hStitch, hIbCls, hMmuPs, hMmuPo, hWbCom, hPub.csrTrapEq, hCsrE,
        hArbIn, hEffDbg, hJmpOut]
  have hDecompN : cpuDecomp s₁'.1 = cpuDecomp s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.2.1, v₂.hW4Front.2.1, hPub.decompEq, hEffRst, hEffRv,
        v₁.hW4Front.2.2.2.2.2.2.1, v₂.hW4Front.2.2.2.2.2.2.1, hIcRes, hArbOut, hArbIn,
        hJmpOut, hIbCls, hStitch]
  have hIcNextIn : v₁.icNextIn = v₂.icNextIn := by
    rw [v₁.hW4Front.2.2.2.2.2.2.2, v₂.hW4Front.2.2.2.2.2.2.2, hEffRst, hPub.icacheEq,
        hIcRes, hIcMmu, hIcFl, hPcSel, hPub.fetchEq, hArbOut, hArbIn, hStitch, hIbCls,
        hMmuPs, hMmuPo, hEffIbRsp]
  have hICacheN : cpuICache s₁'.1 = cpuICache s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.2.2.1, v₂.hW4Front.2.2.1, hIcNextIn]
  have hIcBankCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheBanks) =
                    qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheBanks) := by
    rw [v₁.hW4Front.2.2.2.1, v₂.hW4Front.2.2.2.1, hIcNextIn]
  have hIcTagCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheTags) =
                   qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheTags) := by
    rw [v₁.hW4Front.2.2.2.2.1, v₂.hW4Front.2.2.2.2.1, hIcNextIn]
  have hForceDp₁ : v₁.forceDp = 0#1 ∧ v₁.ptwShare = 0#1 := v₁.hW4Pipe.2.2.2.1 hMmuIdle₁.1
  have hForceDp₂ : v₂.forceDp = 0#1 ∧ v₂.ptwShare = 0#1 := v₂.hW4Pipe.2.2.2.1 hMmuIdle₂.1
  have hMmuClr₁ : v₁.mmuClr = 0#1 := v₁.hW4Pipe.2.2.2.2.1 hPtwShW0
  have hMmuClr₂ : v₂.mmuClr = 0#1 := v₂.hW4Pipe.2.2.2.2.1 hPtwShW0₂
  have hStgArb : v₁.stgArb = v₂.stgArb := by
    rw [v₁.hW4Pipe.2.1, v₂.hW4Pipe.2.1, hStitch, hArbOut, hWbCom, hPub.csrTrapEq]
  have hStagesN : StageRegsPubEq (cpuStages s₁'.1) (cpuStages s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.1, v₂.hW4Pipe.1, hEffRst, hStgArb,
        v₁.hW4Pipe.2.2.1, v₂.hW4Pipe.2.2.1, hPub.decompEq, hStitch, hDec, hEffDbg,
        hForceDp₁.1, hForceDp₂.1, hPtwAddr, hDcExRef, hMmuClr₁, hMmuClr₂]
    exact stageRegsNext_pubEq_ns hPub.stagesEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [← hStgArb]; exact hExBrEqNS) (by rw [← hStgArb]; exact hExAluEqNS) hMemRfEq
  have hRegFileN : RegFilePubEq (cpuRegFile s₁'.1) (cpuRegFile s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.2.2.2.2.2.1, v₂.hW4Pipe.2.2.2.2.2.1,
        hEffRst, hWbInstQ, hWbFire]
    exact regFileNext_pubEq hPub.regFileEq _ _ _ _ _
  have hMulDivN : MulDivPubEq (cpuMulDiv s₁'.1) (cpuMulDiv s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.2.2.2.2.2.2, v₂.hW4Pipe.2.2.2.2.2.2,
        hEffRst, hArbOut, hMemV, hMemCtrlQ, hMemInstQ, hExCtrlQ, hExInst, hWbInstQ]
    exact mulDiv_pubEq hPub.mulDivEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hCsrNextN : cpuCsrTrap s₁'.1 = cpuCsrTrap s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.1, v₂.hW4PrivMem.1,
        v₁.hW4PrivMem.2.1, v₂.hW4PrivMem.2.1, hEffRst, hPub.csrTrapEq, hCsrE,
        hArbOut, hMemBrDo, hArbIn, hEffIrq, hStitch, hDec, hIcRes,
        hPub.fetchEq, hExV, hExCtrlQ, hExInst, hWbV, hWbCtrlQ, hWbPc, hEffDbg]
    exact csrTrapNext_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun hV => by rw [← hExCtrlQ]; exact (hExBare (hExV.trans hV)).1)
      (fun hWbDcExc => by
        have hWb1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.ctrl.memEn = 1#1 := by
          rw [← hCsrE, v₁.hW1.2.2.2.2.1] at hWbDcExc
          dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn,
            QFns.interp, CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn,
            CsrTrap.CsrTrapEarlyInRec.qtype, CsrTrap.CsrTrapEarlyOut,
            CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
            CsrTrap.CsrTrapStateRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
            QBinop.interp, QPath.get, QType.structGetAt] at hWbDcExc
          have hA := (bv1_and_eq_one_iff _ _).mp hWbDcExc
          exact ⟨hA.1, ((bv1_and_eq_one_iff _ _).mp hA.2).1⟩
        have hV : v₁.dcWbValid = 1#1 := by
          rw [hDcWbEq]; exact (bv1_and_eq_one_iff _ _).mpr hWb1
        have hP := hDcWbP hV
        exact ⟨hWbRf hWb1.1 hWb1.2, hP.2.1, hP.2.2.1⟩)
  obtain ⟨hMmuN, hPtwRsp0'⟩ := coreBusStep_mmuNext_ns v₁ v₂ hCpu₁ hCpu₂ hEffRst hPub.mmuEq
    hBare₁.ptwIdle hPtwRsp0 hPub.fetchEq hPub.csrTrapEq hCsrE hArbOut hExV hExInst hExCtrlQ
    hMemV hMemCtrlQ hWbV hDcExRef hPtwShW0 hPtwShW0₂ hMmuIdle₁ hMmuIdle₂
  obtain ⟨hDCacheN, hDcTagsMemN, hDcTagsRdN, hDcTagsFullN⟩ :=
    coreBusStep_dcacheAndSrams_ns v₁ v₂ hCpu₁ hCpu₂
      hRams₁ hRams₂ hRdw hRst₁ hRst₂ rfl rfl hPub.dcacheEq hPub.dcacheTagsMemEq
      hPub.dcacheTagsRdEq hBare₁.dcFlushDone hExV hExInst hExCtrlQ hMemV hMemCtrlQ hMemRf
      hPtwShQ hPtwShM0 hAxiRdy hAxiRspV hAxiRspE hDcWbV hDcWbEq hDcSlv hDcMcv hDcCrd
      (fun hV => let hP := hDcWbP hV; ⟨hP.2.2.2.2.2.2.2.2.2.2.1,
        hP.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      hDtlb hWbCom hArbOut hForceDp₁ hForceDp₂ (fun hV => (hExBare hV).2.1)
      (fun hM hV hMe => by rw [v₁.hDp2.1, v₂.hDp2.1]; exact (hExLeakNS (hExMovNS hM)).1 hV hMe)
  have hDbusAxiN : DbusAxiPubEq (cpuDbusAxi s₁'.1) (cpuDbusAxi s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hEffRst, hDcMemV, hEffBV, hEffRV]
    exact dbusAxiNext_pubEq hPub.dbusAxiEq _ _ _ _ _ _ _
      (fun hV => by
        rw [← hDcMemV, v₁.hW1.2.2.2.1] at hV
        have hW1 := (dcacheWbComb_valid_of_cmd _ _ _ _ _ _ _).1 hV
        have hP := hDcWbP hW1
        exact ⟨hP.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
               hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1⟩) _ _
  obtain ⟨hIcBanksN, hIcTagsN, hBusEnvN⟩ := coreBusStep_icacheRamsAndBusEnv_ns v₁ v₂
    hPub.icacheBanksEq hPub.icacheTagsEq hPub.busEnvEq hRams₁ hRams₂ hRdw hEnv₁ hEnv₂
    hIcRes hIcBankCmd hIcTagCmd hAwV hAwP hWV hBr hArV hArP hRr
  have hObsEq : coreTimingObsOfCoreOut s₁.1 (cpuAclkStepFn s₁.1 eff₁).2 =
                coreTimingObsOfCoreOut s₂.1 (cpuAclkStepFn s₂.1 eff₂).2 :=
    coreTimingObs_eq_of_ctView v₁ v₂ hIcRes hAwV
      (fun h => let p := hAwP h; ⟨p.1, p.2.1, p.2.2.1⟩)
      hWV hWP hBr hArV (fun h => let p := hArP h; ⟨p.1, p.2.1, p.2.2.1⟩)
      hRr hWbCom hWbPc
  exact ⟨⟨hFetchN, hDecompN, hStagesN, hRegFileN, hMulDivN, hCsrNextN, hMmuN,
          hICacheN, hDCacheN, hDbusAxiN, hIcBanksN, hIcTagsN, hDcTagsMemN, hDcTagsRdN, hBusEnvN⟩,
         hPtwRsp0', hObsEq,
         fun hTagsEq hAll => hDcTagsFullN hTagsEq (fun hV hM => by
           rw [v₁.hDp2.1, v₂.hDp2.1]; exact hAll hV hM)⟩

public section

/-- **Speculative-Shadow-Safe 1-Cycle Core Data-Independence Lockstep
(`coreBusStep_pubStateEqNS_lockstep`):**
Preserves `CorePubStateEqNS` and `ptw.rsp.valid = 0#1`, requiring `hExLeakNS` **ONLY on
non-speculative `ex` instructions** (`¬(mem.valid = 1#1 ∧ mem.branchDo = 1#1)`), while guaranteeing
bit-exact `coreTimingObsOfCoreOut`! -/
theorem coreBusStep_pubStateEqNS_lockstep
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp}
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂)
    (hBare₁ : CoreBareMModeInv s₁) (hBare₂ : CoreBareMModeInv s₂)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hRst₁ : inp₁.1 = 0#1) (hRst₂ : inp₂.1 = 0#1)
    (hRv : inp₁.2.1 = inp₂.2.1)
    (hIrq : inp₁.2.2.1 = inp₂.2.2.1)
    (hDbg : inp₁.2.2.2.2.2.2.1 = inp₂.2.2.2.2.2.2.1)
    (hGod0 : inp₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (hRdw :
      let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS :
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
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : CoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : CoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
    let out₂ := (cpuAclkStepFn s₂.1 (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂))).2
    CorePubStateEqNS s₁' env₁' s₂' env₂' ∧
    qget((cpuMmu s₁'.1) .ptw.rsp.valid) = 0#1 ∧
    coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂ := by
  have h := coreBusStep_lockstep_core hPub hBare₁ hBare₂ hPtwRsp0 hRst₁ hRst₂ hRv hIrq hDbg
    hGod0 hRdw hExBare hMemBare hExLeakNS hStep₁ hStep₂
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Live Bao1x RTL 1-Cycle Data-Independence & Bit-Exact Timing-Observation Lockstep Theorem
(`coreBusStep_pubStateEq_lockstep`):** -/
theorem coreBusStep_pubStateEq_lockstep
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp}
    (hPub : CorePubStateEq s₁ env₁ s₂ env₂)
    (hBare₁ : CoreBareMModeInv s₁) (hBare₂ : CoreBareMModeInv s₂)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hRst₁ : inp₁.1 = 0#1) (hRst₂ : inp₂.1 = 0#1)
    (hRv : inp₁.2.1 = inp₂.2.1)
    (hIrq : inp₁.2.2.1 = inp₂.2.2.1)
    (hDbg : inp₁.2.2.2.2.2.2.1 = inp₂.2.2.2.2.2.2.1)
    (hGod0 : inp₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (hRdw :
      let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeak :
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
      (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
      (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : CoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : CoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
    let out₂ := (cpuAclkStepFn s₂.1 (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂))).2
    CorePubStateEq s₁' env₁' s₂' env₂' ∧
    coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂ := by
  obtain ⟨hNS, _, hObs, hTags⟩ := coreBusStep_lockstep_core hPub.toNS hBare₁ hBare₂ hPtwRsp0
    hRst₁ hRst₂ hRv hIrq hDbg hGod0 hRdw hExBare hMemBare (fun _ => hExLeak) hStep₁ hStep₂
  exact ⟨⟨hNS.fetchEq, hNS.decompEq, hNS.stagesEq, hNS.regFileEq, hNS.mulDivEq, hNS.csrTrapEq,
    hNS.mmuEq, hNS.icacheEq, hNS.dcacheEq, hNS.dbusAxiEq, hNS.icacheBanksEq, hNS.icacheTagsEq,
    hTags hPub.dcacheTagsEq hExLeak.1, hNS.busEnvEq⟩, hObs⟩

/-- **3-Clock-Domain `VexCoreBusStep` 1-Cycle Data-Independence & Bit-Exact Timing-Observation
Lockstep Theorem (`vexCoreBusStep_pubStateEq_lockstep`):**
Lifts `coreBusStep_pubStateEq_lockstep` to `Core.qVexRiscvCore ⊗ CacheRams16` under `DebugAclkIdle`,
preserving `CorePubStateEq` and bit-exact `coreTimingObsOfCoreOut` across secret registers,
`dcacheData`, and `extMem` data bytes. -/
theorem vexCoreBusStep_pubStateEq_lockstep
    {s₁ s₁' s₂ s₂' : CoreInv.CoreWithRams Core.VexCoreState.interp}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hPub : VexPubStateEq s₁ env₁ s₂ env₂)
    (hIdle₁ : DebugAclkIdle qget(s₁.1 .debugAclk))
    (hBare₁ : CoreBareMModeInv (qget(s₁.1 .cpuAclk), s₁.2))
    (hBare₂ : CoreBareMModeInv (qget(s₂.1 .cpuAclk), s₂.2))
    (hPtwRsp0 : qget((cpuMmu qget(s₁.1 .cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hTick₂ : qget(inp₂.ticks.tickAclkPos) = 1#1)
    (hFcc₁ :
      qget(s₁.1 .jtagTckPos.flowCcSrc.target) = qget(s₁.1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEb₁ :
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)
      let effIn := feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁)
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(s₁.1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget(s₁.1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hNoEb₂ :
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk)
      let effIn := feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂)
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(s₂.1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget(s₂.1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hRv : qget(inp₁.externalResetVector) = qget(inp₂.externalResetVector))
    (hIrq : qget(inp₁.extIrq) = qget(inp₂.extIrq))
    (hRdw :
      let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
        (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeak :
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
      (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
      (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : VexCoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : VexCoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
      (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
    let out₂ := (Core.qVexRiscvCore.stepFn s₂.1
      (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂))).2
    CorePubStateEq (qget(s₁'.1 .cpuAclk), s₁'.2) env₁' (qget(s₂'.1 .cpuAclk), s₂'.2) env₂' ∧
    DebugAclkIdle qget(s₁'.1 .debugAclk) ∧ DebugAclkIdle qget(s₂'.1 .debugAclk) ∧
    coreTimingObsOfCoreOut qget(s₁.1 .cpuAclk) out₁ =
    coreTimingObsOfCoreOut qget(s₂.1 .cpuAclk) out₂ := by
  have hIdle₂ : DebugAclkIdle qget(s₂.1 .debugAclk) := hPub.debugAclkEq ▸ hIdle₁
  have hFcc₂ :
      qget(s₂.1 .jtagTckPos.flowCcSrc.target) = qget(s₂.1 .debugAclk.jtagAclk.flowCcDst.buf0) := by
    have hT := congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) hPub.jtagTckPosEq
    have hD := congrArg (fun x : Debug.DebugAclkState.interp => x.2.2.1.1.1) hPub.debugAclkEq
    exact hT.symm.trans (hFcc₁.trans hD)
  have hDec₁ := vexCoreBusStep_to_coreBusStep_of_debugIdle s₁ s₁' env₁ env₁' inp₁
    hIdle₁ hTick₁ hFcc₁ hNoEb₁ hStep₁
  have hDec₂ := vexCoreBusStep_to_coreBusStep_of_debugIdle s₂ s₂' env₂ env₂' inp₂
    hIdle₂ hTick₂ hFcc₂ hNoEb₂ hStep₂
  rcases inp₁ with ⟨t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ⟨⟩⟩
  rcases inp₂ with ⟨t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ⟨⟩⟩
  have hOutEq₁ :
      (Core.qVexRiscvCore.stepFn s₁.1
        (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁
          (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())))).2 =
      (cpuAclkStepFn qget(s₁.1 .cpuAclk)
        (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁
          (r1, rv1, irq1, ib1, db1, sr1,
           Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk),
           qget(s₁.1 .jtagTckNeg.tdoReg), ())))).2 :=
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu s₁.1
      (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁
        (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())))
      hIdle₁ hTick₁ hFcc₁ hNoEb₁).2.2.1
  have hOutEq₂ :
      (Core.qVexRiscvCore.stepFn s₂.1
        (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂
          (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ())))).2 =
      (cpuAclkStepFn qget(s₂.1 .cpuAclk)
        (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂
          (r2, rv2, irq2, ib2, db2, sr2,
           Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk),
           qget(s₂.1 .jtagTckNeg.tdoReg), ())))).2 :=
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu s₂.1
      (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂
        (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ())))
      hIdle₂ hTick₂ hFcc₂ hNoEb₂).2.2.1
  have hDbgEq : Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk) =
                Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk) := by
    rw [hPub.debugAclkEq]
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1.2.2.1 = 0#1 := by
    have hZ := hDec₁.2.1.1
    change (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1 =
      (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ
    rw [hZ]
  have hCore := coreBusStep_pubStateEq_lockstep hPub.corePub hBare₁ hBare₂ hPtwRsp0
    hRst₁ hRst₂ hRv hIrq hDbgEq hGod0
    (by rw [← hOutEq₁]; exact hRdw)
    hExBare hMemBare hExLeak hDec₁.2.2 hDec₂.2.2
  refine ⟨hCore.1, hDec₁.1, hDec₂.1, ?_⟩
  rw [hOutEq₁, hOutEq₂]
  exact hCore.2

/-! ## Axiom Hygiene Audit (`<= std3`, ZERO `Kraken.*`, ZERO `sorry`, ZERO `native_decide`) -/

end

section AxiomAudit

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.chipTimingObsOfSiliconOut_projSiliconOut'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chipTimingObsOfSiliconOut_projSiliconOut

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconChipTimingTrace_eq_quartz'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siliconChipTimingTrace_eq_quartz

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconChipTimingTrace_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siliconChipTimingTrace_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.corePubStateEq_of_cleanEntry'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms corePubStateEq_of_cleanEntry

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.stepCpuAclk_ctView'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCpuAclk_ctView

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.coreBusStep_pubStateEq_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coreBusStep_pubStateEq_lockstep

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.vexCoreBusStep_pubStateEq_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vexCoreBusStep_pubStateEq_lockstep

end AxiomAudit

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
