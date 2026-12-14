/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeAuxPreserve
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Fetch-PC Lockstep & Speculative-Decode Bounds
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xFetchLockstep`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) program-independent fetch-stage lockstep and speculative-decode
shadow invariants over live `CoreBusStep`:

1. **`FetchStageViewAt` & `stepCpuAclk_fetchStageView`:**
   O(N) DAG-preserving view of `Core.stepCpuAclk` exposing exact `Fetch`, `Decomp`, `ICache`,
   `StageRegs`, `WbCommit`, `FourStageArb`, and `JumpArb` equations simultaneously.
2. **`FetchPcLockstepInv` & `fetchPcLockstepInv_preserve`:**
   Tracks exact hardware lockstep between `(pcReg, inc, s1InValid, s2Valid, s2Pc,
   icDecode.mmu.{ppn,pageOff}, decodePc)` and discharges `icDecode.fetchData =
   env.codeMem.readWord32 decodePc` (`decodeWord_eq_codeMem_of_fetchLockstep`).
3. **`SpecDecodeBoundInv` & `specDecodeBoundInv_and_stagePcs_preserve`:**
   Tracks exact 1- or 2-step BTFN fallthrough PCs under mispredicting `mem.branchDo = 1`, exact
   stage-PC provenance across `wb`/`mem`/`ex`, and branch-flush draining (`ex' = none`, `s2' = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
  DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

/-! ## 1. O(N) Fetch/Decomp/ICache/Stages View (`FetchStageViewAt`) -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- O(N) DAG-preserving view of `stepCpuAclk` exposing exact `Fetch`, `Decomp`, `ICache`,
`StageRegs`, `WbCommit`, `FourStageArb`, and `JumpArb` equations simultaneously. -/
structure FetchStageViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) where
  dcWbValid    : BitVec 1
  dcComb       : DataCache.DCacheWbCombOut.interp
  csrEIn       : CsrTrap.CsrTrapEarlyIn.interp
  csrEarly     : CsrTrap.CsrTrapEarlyOut.interp
  mmuLIn       : Mmu.MmuLookupIn.qtype.interp
  mmuRes       : Mmu.MmuLookupOut.qtype.interp
  icMmu        : ICache.ICacheMmuLatch.interp
  icRes        : ICache.ICacheLookupOut.interp
  ibusCls      : Fetch.IbusRspOut.interp
  stitch       : Fetch.RvcStitchOut.interp
  dec          : Decode.Rv32Decoded.interp
  wbCommit     : PipeArb.WbCommit.interp
  decFlushNext : BitVec 1
  arbIn        : PipeArb.FourStageArbIn.interp
  arbOut       : PipeArb.FourStageArbOut.interp
  jumpIn       : PipeArb.JumpArbIn.interp
  jumpOut      : PipeArb.JumpArbOut.interp
  pcSel        : BitVec 32
  ibusFlush    : BitVec 1
  s1OutRdy     : BitVec 1
  s1InRdy      : BitVec 1
  fIn          : Fetch.FetchStepIn.interp
  dIn          : Fetch.DecompStepIn.interp
  stgDp        : StageRegs.StageDatapathIn.interp
  icIn         : ICache.ICacheNextModIn.interp
  hCsrMmu      : dcWbValid = (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
                   (cpuStages st).2.2.2.1.2.1) ∧
                 dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
                   (cpuStages st).2.2.1.2.2.2.2.2.1,
                   (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).1,
                   (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.1,
                   (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.2.1,
                   (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.1, ()) ∧
                 csrEarly = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
                 csrEIn.1 = cpuCsrTrap st ∧
                 csrEIn.2.2.2.2.1 = ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
                   (cpuStages st).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
                 mmuRes = Mmu.mmuLookup.eval mmuLIn ∧
                 mmuLIn.2.1.1 = csrEarly.2.1.1.1 ∧
                 mmuLIn.2.2.2.2.2.1 = (cpuFetch st).2.2.1.extractLsb' 12 20 ∧
                 icMmu = ((mmuRes.1.2.2.2.2.1, mmuRes.1.2.1, mmuRes.1.1, mmuRes.1.2.2.1,
                   mmuRes.1.2.2.2.1, ()), (cpuFetch st).2.2.1.extractLsb' 0 12, ())
  hLookup      : icRes = evalQFns ICache.icacheLookupFn (cpuICache st, 0#1, (cpuFetch st).2.2.1,
                   icMmu, inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) ∧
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
                 wbCommit = coreWbCommit st ∧
                 wbCommit = PipeArb.wbCommitEval.eval ((cpuStages st).2.2.1.1,
                   (cpuStages st).2.2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
                   (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
                   dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
                   dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ())
  hArbJmp      : arbOut = PipeArb.fourStageArb.eval arbIn ∧
                 jumpOut = PipeArb.jumpArb.eval jumpIn ∧
                 decFlushNext = ((stitch.2.2.2.2.2.1 &&&
                   dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) |||
                   ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1)) ∧
                 arbIn.2.1.1 = stitch.2.2.2.2.2.1 ∧
                 arbIn.2.1.2.2.2.1 = inp.2.2.2.2.2.2.1.2.2.1.2.1 ∧
                 arbIn.2.1.2.2.2.2.1 = decFlushNext ∧
                 arbIn.2.1.2.2.2.2.2.1 =
                   ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1) ∧
                 (let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
                  (ex.valid = 0#1 ∨ (ex.ctrl.doEbreak = 0#1 ∧ ex.ctrl.mem.isCsr = 0#1 ∧
                    ex.ctrl.isSfenceVma = 0#1 ∧ ex.ctrl.mem.wb.envCtrl = EnvCtrl.none.toQ)) →
                  arbIn.2.2.1.2.2.2.1 = 0#1 ∧ arbIn.2.2.1.2.2.2.2.1 = 0#1 ∧
                  arbIn.2.2.1.2.2.2.2.2.1 = 0#1 ∧ jumpIn.2.2.2.1.1 = 0#1) ∧
                 arbIn.2.2.1.2.2.1 = 0#1 ∧
                 arbIn.2.2.2.1.2.1 = ((cpuStages st).2.1.1 &&&
                   ((cpuStages st).2.1.2.2.2.1.2.2.2.1 &&&
                     BitVec.ofBool ((cpuMulDiv st).1.2.2.2.2.1 == 0#1))) ∧
                 arbIn.2.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.1.2.2.2.1 = 0#1 ∧
                 arbIn.2.2.2.1.2.2.2.2.1 =
                   ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1) ∧
                 arbIn.2.2.2.1.2.2.2.2.2.1 = 0#1 ∧
                 arbIn.2.2.2.2.1.2.1 = wbCommit.2.2.2.1 ∧
                 arbIn.2.2.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.2.1.2.2.2.1 = 0#1 ∧
                 arbIn.2.2.2.2.1.2.2.2.2.1 = (wbCommit.2.1 ||| (wbCommit.2.2.1 |||
                   (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) ∧
                 arbIn.2.2.2.2.1.2.2.2.2.2.1 = (wbCommit.2.1 ||| wbCommit.2.2.1) ∧
                 jumpIn.1 = (wbCommit.2.1, (cpuStages st).2.2.1.2.1, ()) ∧
                 jumpIn.2.1.1 =
                   (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
                 jumpIn.2.2.1 = (((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1),
                   BitVec.cast (by decide : 31 + 1 = 32)
                     ((cpuStages st).2.1.2.2.2.2.2.2.2.2.2.1 ++ 0#1), ()) ∧
                 jumpIn.2.2.2.2.1.1 = (stitch.2.2.2.2.2.1 &&&
                   dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
                 jumpIn.2.2.2.2.1.2.1 = (cpuDecomp st).1 +
                   (if (BitVec.ofBool (asBv2 dec.2.2.2.1.2.2.1 == BranchCtrl.jal.toQ) != 0#1) = true
                    then (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
                            (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp
                    else (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
                            (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp)
  hFetchDecomp : cpuFetch cpuN =
                   (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1 ∧
                 fIn.2.1 = (cpuDecomp st).2.2.2.2.2.1 ∧
                 fIn.2.2.1 = arbOut.1.2.2.2.1 ∧ fIn.2.2.2.1 = decFlushNext ∧
                 fIn.2.2.2.2.1 = stitch.2.2.2.1 ∧ fIn.2.2.2.2.2.1 = ibusCls.1 ∧
                 fIn.2.2.2.2.2.2.1 =
                   (BitVec.ofBool (BitVec.ofBool (asPtwBv3 (cpuMmu st).2.2.1.1 == 0#3) == 0#1) &&&
                   (cpuMmu st).2.2.1.2.1.extractLsb' 0 1) ∧
                 fIn.2.2.2.2.2.2.2.2.1 = ibusFlush ∧ fIn.2.2.2.2.2.2.2.2.2.1 = ibusCls.2.1 ∧
                 fIn.2.2.2.2.2.2.2.2.2.2.1 = jumpOut.1 ∧
                 fIn.2.2.2.2.2.2.2.2.2.2.2.1 = jumpOut.2.1 ∧
                 s1OutRdy = (BitVec.ofBool (fIn.2.2.1 == 0#1) &&&
                   ((BitVec.ofBool ((cpuFetch st).2.2.2.2.1 == 0#1) |||
                     (fIn.2.2.2.1 ||| BitVec.ofBool (fIn.2.2.2.2.1 == 0#1))) &&&
                    BitVec.ofBool (fIn.2.2.2.2.2.1 == 0#1))) ∧
                 s1InRdy = (s1OutRdy &&& BitVec.ofBool (fIn.2.2.2.2.2.2.1 == 0#1)) ∧
                 ibusFlush = (arbOut.1.2.1 |||
                   ((decFlushNext &&& BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1)) ||| ibusCls.2.1)) ∧
                 pcSel = evalQFns Fetch.nextPcFn ((cpuFetch st).2.2.1, (cpuFetch st).2.1,
                   (cpuFetch st).2.2.2.2.2.1, fIn.2.1, ibusCls.2.1, jumpOut.1, jumpOut.2.1, ()) ∧
                 cpuDecomp cpuN =
                   (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1 ∧
                 dIn.2.1 = arbOut.1.2.2.2.1 ∧ dIn.2.2.1 = arbOut.1.2.1 ∧
                 dIn.2.2.2.2.1 = arbOut.1.2.2.2.2.2.1 ∧
                 dIn.2.2.2.2.2.1 = jumpOut.1 ∧ dIn.2.2.2.2.2.2.1 = jumpOut.2.1 ∧
                 dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.1 ∧
                 dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.2.2.1
  hStgIc       : cpuStages cpuN = (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1,
                   (stitch.2.2.2.2.2.1, arbOut.1.2.2.2.2.1, arbOut.2.1.2.2.2.1,
                    arbOut.2.1.2.2.2.2.1, arbOut.2.1.2.1, arbOut.2.2.1.2.2.2.1,
                    arbOut.2.2.1.2.2.2.2.1, arbOut.2.2.1.2.1, arbOut.2.2.2.1.2.2.2.1,
                    arbOut.2.2.2.1.2.1, (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
                      ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)), ()),
                   stgDp, ())).1 ∧
                 stgDp.1 = (cpuDecomp st).1 ∧
                 cpuICache cpuN = (evalQFns ICache.icacheNextFn icIn).1 ∧
                 icIn.1 = inp.1 ∧ icIn.2.1 = cpuICache st ∧ icIn.2.2.2.1 = icMmu ∧
                 icIn.2.2.2.2.1.2.2.2.2.1 = BitVec.ofBool (s1OutRdy == 0#1) ∧
                 icIn.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 = BitVec.ofBool (BitVec.ofBool
                   (asBv2 inp.2.2.2.1.2.2.2.1 == AxiResp.okay.toQ) == 0#1)

abbrev FetchStageView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  FetchStageViewAt st inp (cpuAclkStepFn st inp).1

private theorem coreWbCommit_eq_eval (st : CpuAclkState.interp) :
    let dcWbV := ((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
      (cpuStages st).2.2.2.1.2.1
    let axiO := DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)
    let dcC := DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbV,
      (cpuStages st).2.2.1.2.2.2.2.2.1, axiO.1, axiO.2.1.1, axiO.2.1.2.2.1, axiO.2.1.2.1, ())
    coreWbCommit st = PipeArb.wbCommitEval.eval ((cpuStages st).2.2.1.1,
      (cpuStages st).2.2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
      (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
      dcC.1.2.2.2.2.2.2.2.2.2.2.1, dcC.1.2.2.2.1, dcC.1.2.2.2.2.2.2.2.2.1,
      dcC.1.2.2.2.2.2.2.1, dcC.1.2.2.2.2.2.2.2.1, ()) := by
  rcases st with ⟨ft, dec, ⟨ex, mem, ⟨w1, w2, w3, ⟨c1, c2, c3, c4, c5, c6, c7, ⟨⟩⟩, w5, w6, ⟨⟩⟩,
    ⟨p1, p2, ⟨⟩⟩, ⟨⟩⟩, rf, md, aes, csr, mmu, ic, dc, axi, ⟨⟩⟩
  unfold coreWbCommit
  dsimp only [QPath.get, QType.structGetAt, cpuStages, cpuDCache, cpuDbusAxi]
  apply congrArg PipeArb.wbCommitEval.eval
  generalize DbusAxi.dbusAxiFullOut.eval axi = ao
  rcases ao with ⟨ao1, ⟨ao21, ao221, ao2221, ao22221, ⟨⟩⟩, _⟩
  dsimp only [QType.structGetAt]
  generalize DataCache.dcacheWbCombMod.eval
    (dc, (w1 &&& c4) ||| p2, w6, ao1, ao21, ao2221, ao221, ()) = dcC
  rcases dcC with ⟨⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, ⟨⟩⟩, _⟩; rfl

theorem stepCpuAclk_fetchStageView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (FetchStageView st inp) := by
  obtain ⟨c⟩ := CoreCpuStepView.stepCpuAclk_canonView st inp
  rcases c.hW1 with ⟨hAxiOut, hDcWbV, hDcComb, hCsrEarly, hCsrEIn, hMmuComb, hMmuLIn⟩
  rcases c.hW2 with ⟨hIcMmu, hIcRes, hIbusCls, hStitch, hDec, _, _⟩
  rcases c.hW3 with ⟨hWbCommit, _, _, hDecFln, hArbOut, hJmpOut, hPcSel, hIbusFlush,
    hS1Out, hS1In, _, _, _⟩
  have hArbDet := c.hArbDet
  rcases c.hJmpDet with ⟨hJ1, hJ211, _, hJ221, hJ2221, hJ22221⟩
  rcases c.hW4Front with ⟨hFtN, hDecN, hIcN, hFIn, hDIn, hIcIn⟩
  rcases c.hW4Pipe with ⟨hStgN, hStgArb, hStgDp, _, _, _⟩
  have hExQuiet : (let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
      (ex.valid = 0#1 ∨ (ex.ctrl.doEbreak = 0#1 ∧ ex.ctrl.mem.isCsr = 0#1 ∧
        ex.ctrl.isSfenceVma = 0#1 ∧ ex.ctrl.mem.wb.envCtrl = EnvCtrl.none.toQ)) →
      c.arbIn.2.2.1.2.2.2.1 = 0#1 ∧ c.arbIn.2.2.1.2.2.2.2.1 = 0#1 ∧
      c.arbIn.2.2.1.2.2.2.2.2.1 = 0#1 ∧ c.jumpIn.2.2.2.1.1 = 0#1) := by
    dsimp only; intro hQ
    have hEx0Or : qget(st.stages).1.1 = 0#1 ∨
        (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 ∧
         qget(st.stages).1.2.2.2.2.1.1.2.2.1 = 0#1 ∧
         qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
         qget(st.stages).1.2.2.2.2.1.1.1.1 = EnvCtrl.none.toQ) := hQ
    rw [hArbDet, hJ2221]
    change (qget(st.stages).1.1 &&& (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&&
        (BitVec.ofBool (qget(st.stages).2.1.1 == 0#1) &&&
         BitVec.ofBool (qget(st.stages).2.2.1.1 == 0#1)))) = 0#1 ∧
      (CoreCpuStepView.canonReschedNxt st c.csrEarly.1 |||
        CoreCpuStepView.canonCsrSelfExc st inp c.csrEarly.1) = 0#1 ∧
      CoreCpuStepView.canonCsrSelfExc st inp c.csrEarly.1 = 0#1 ∧
      CoreCpuStepView.canonReschedNxt st c.csrEarly.1 = 0#1
    rcases hEx0Or with h0 | ⟨hEb, hCsr0, hSf0, hEnv0⟩
    · have h1 : (qget(st.stages).1.1 &&& (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&&
          (BitVec.ofBool (qget(st.stages).2.1.1 == 0#1) &&&
           BitVec.ofBool (qget(st.stages).2.2.1.1 == 0#1)))) = 0#1 := by rw [h0]; simp
      have h2 : CoreCpuStepView.canonCsrSelfExc st inp c.csrEarly.1 = 0#1 := by
        dsimp only [CoreCpuStepView.canonCsrSelfExc]; rw [h0]; simp
      have h3 : CoreCpuStepView.canonReschedNxt st c.csrEarly.1 = 0#1 := by
        dsimp only [CoreCpuStepView.canonReschedNxt, CoreCpuStepView.canonCsrWriteSatp]
        rw [h0]; simp
      exact ⟨h1, by rw [h3, h2]; rfl, h2, h3⟩
    · have h1 : (qget(st.stages).1.1 &&& (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&&
          (BitVec.ofBool (qget(st.stages).2.1.1 == 0#1) &&&
           BitVec.ofBool (qget(st.stages).2.2.1.1 == 0#1)))) = 0#1 := by rw [hEb]; simp
      have h2 : CoreCpuStepView.canonCsrSelfExc st inp c.csrEarly.1 = 0#1 := by
        dsimp only [CoreCpuStepView.canonCsrSelfExc]
        rw [hCsr0, hEnv0]; simp [EnvCtrl.toQ]
      have h3 : CoreCpuStepView.canonReschedNxt st c.csrEarly.1 = 0#1 := by
        dsimp only [CoreCpuStepView.canonReschedNxt, CoreCpuStepView.canonCsrWriteSatp]
        rw [hSf0, hCsr0]; simp
      exact ⟨h1, by rw [h3, h2]; rfl, h2, h3⟩
  exact ⟨{
    dcWbValid := c.dcWbValid, dcComb := c.dcComb, csrEIn := c.csrEIn, csrEarly := c.csrEarly,
    mmuLIn := c.mmuLIn, mmuRes := c.mmuComb, icMmu := c.icMmu, icRes := c.icRes,
    ibusCls := c.ibusCls, stitch := c.stitch, dec := c.dec, wbCommit := c.wbCommit,
    decFlushNext := c.decFlushNext, arbIn := c.arbIn, arbOut := c.arbOut,
    jumpIn := c.jumpIn, jumpOut := c.jumpOut, pcSel := c.pcSel, ibusFlush := c.ibusFlush,
    s1OutRdy := c.s1OutRdy, s1InRdy := c.s1InRdy, fIn := c.fIn, dIn := c.dIn,
    stgDp := c.stgDp, icIn := c.icNextIn,
    hCsrMmu := ⟨hDcWbV, hAxiOut ▸ hDcComb, hCsrEarly,
      by rw [hCsrEIn], by rw [hCsrEIn], hMmuComb,
      by rw [hMmuLIn], by rw [hMmuLIn], hIcMmu⟩,
    hLookup := ⟨hIcRes, hIbusCls, hStitch, hDec,
      by rw [coreWbCommit_eq_eval st, ← hAxiOut, ← hDcWbV, ← hDcComb]; exact hWbCommit,
      hWbCommit⟩,
    hArbJmp := ⟨hArbOut, hJmpOut, hDecFln,
      by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet],
      hExQuiet, by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet],
      by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet], by rw [hArbDet],
      by rw [hArbDet], by rw [hArbDet], hJ1, hJ211, hJ221,
      by rw [hJ22221], by rw [hJ22221]; rfl⟩,
    hFetchDecomp := ⟨hFtN,
      by rw [hFIn], by rw [hFIn], by rw [hFIn], by rw [hFIn], by rw [hFIn],
      by rw [hFIn]; rfl, by rw [hFIn], by rw [hFIn], by rw [hFIn], by rw [hFIn],
      by rw [hS1Out, hFIn], by rw [hS1In, hFIn], hIbusFlush, by rw [hPcSel, hFIn],
      hDecN, by rw [hDIn], by rw [hDIn], by rw [hDIn], by rw [hDIn], by rw [hDIn],
      by rw [hDIn], by rw [hDIn]⟩,
    hStgIc := ⟨hStgArb ▸ hStgN, by rw [hStgDp], hIcN,
      by rw [hIcIn], by rw [hIcIn], by rw [hIcIn], by rw [hIcIn], by rw [hIcIn]; rfl⟩ }⟩

/-! ## 2. Fetch-PC Lockstep & Speculative-Decode Definitions -/

/-- Decode stage currently holds a valid hit with a BTFN-predicted branch/JAL (`predBranched = 1`).
While active, `s1` can never advance into `s2` (either `dec` is stuck or `ibusFlush = 1`). -/
@[expose] def decPredActive (s : CoreBridge.CoreWithRams) : Prop :=
  (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
  qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 ∧
  (Decode.Rv32DecodedRec.ofQ
    (DecodeSpecs.rv32DecodeEval qget((icDecode (cpuICache s.1)) .fetchData))).ctrl.predBranched =
    1#1

/-- **Fetch-PC Lockstep Invariant (`FetchPcLockstepInv`):**
Tracks exact hardware agreement between `s2Pc`, `icDecode.mmu.{ppn,pageOff}`, `pcReg`/`inc`,
and `decodePc` across all `Fetch`/`Decomp`/`ICache` pipeline transitions. -/
structure FetchPcLockstepInv (s : CoreBridge.CoreWithRams) : Prop where
  s2PcEq :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc =
      (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
  s2MmuEq :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    BitVec.cast (by decide : 20 + 12 = 32)
      (qget((icDecode (cpuICache s.1)) .mmu.tlb.ppn) ++
       qget((icDecode (cpuICache s.1)) .mmu.pageOff)) =
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc
  s1PcEq :
    ¬decPredActive s →
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 1#1 →
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).inc = 1#1 ∧
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg =
      if (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1
      then (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc + 4#32
      else (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
  s1EmptyPcEq :
    ¬decPredActive s →
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 0#1 →
    (if (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).inc = 1#1
     then (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg + 4#32
     else (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg) =
      if (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1
      then (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc + 4#32
      else (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc

theorem fetchPcLockstepInv_of_cleanEntry {img : ByteArray} {baseAddr pc0 : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    (hClean : Bao1xCleanCoreEntry img baseAddr s env pc0)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).inc = 0#1) :
    FetchPcLockstepInv s where
  s2PcEq h := absurd (hClean.fetchPipeEmpty.2.symm.trans h) (by decide)
  s2MmuEq h := absurd (hClean.fetchPipeEmpty.2.symm.trans h) (by decide)
  s1PcEq _ h := absurd (hClean.fetchPipeEmpty.1.symm.trans h) (by decide)
  s1EmptyPcEq _ _ := by
    simp [hInc0, hClean.fetchPipeEmpty.2, hClean.fetchPcEq, hClean.decodePcEq]

/-- **Program-Independent Speculative-Decode Shadow Invariant (`SpecDecodeBoundInv`):**
Whenever `mem` holds a mispredicting branch/JALR (`mem.branchDo = 1`), any in-flight `ex` or
valid `s2` decode instruction lies strictly on the 1- or 2-step BTFN fallthrough of `m`. -/
@[expose] def SpecDecodeBoundInv (s : CoreBridge.CoreWithRams) (g : PipeGhost) : Prop :=
  ∀ m, g.memG = some m →
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 →
    (∀ e, g.exG = some e → e.pc = btfnPredNextPc m.pc m.inst) ∧
    ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      match g.exG with
      | none   => (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = btfnPredNextPc m.pc m.inst
      | some e => (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = btfnPredNextPc e.pc e.inst)

theorem specDecodeBoundInv_of_cleanEntry {s : CoreBridge.CoreWithRams} {g : PipeGhost}
    (hMemNone : g.memG = none) : SpecDecodeBoundInv s g :=
  fun _ h => by simp [hMemNone] at h

/-- Discharges `icDecode.fetchData = env.codeMem.readWord32 decodePc` directly from
`ICacheCodeCoherent` + `FetchPcLockstepInv` whenever `decodePc` lies inside `paddedImg`. -/
theorem decodeWord_eq_codeMem_of_fetchLockstep
    {paddedImg : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv paddedImg baseAddr s env g)
    (hLock : FetchPcLockstepInv s)
    (hM2 : InM2Aperture baseAddr paddedImg.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hSz4 : paddedImg.size % 4 = 0)
    (hS2 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1)
    (hHv : qget((icDecode (cpuICache s.1)) .hitValid) = 1#1)
    (hRange : AddrInRange baseAddr paddedImg.size
      (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc) :
    let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
    pc.extractLsb' 0 2 = 0#2 ∧
    env.codeMem.readWord32 pc = qget((icDecode (cpuICache s.1)) .fetchData) := by
  let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
  have hAl : pc.extractLsb' 0 2 = 0#2 := hFull.pipe.bareMMode.decodePcAligned
  have hMod4 : pc.toNat % 4 = 0 := by
    simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl
  have hAddr : BitVec.cast (by decide : 20 + 12 = 32)
      (qget((icDecode (cpuICache s.1)) .mmu.tlb.ppn) ++
       qget((icDecode (cpuICache s.1)) .mmu.pageOff)) = pc :=
    (hLock.s2MmuEq hS2).trans (hLock.s2PcEq hS2)
  have hIn : ∀ k < 4, ∃ i, ∃ (_ : i < paddedImg.size),
      pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 i := by
    intro k hk
    have hLo : baseAddr.toNat ≤ pc.toNat := hRange.1
    have hHi : pc.toNat < baseAddr.toNat + paddedImg.size := hRange.2
    have hnw : baseAddr.toNat + paddedImg.size < 2 ^ 32 := hM2.no_wrap
    have hB4 : baseAddr.toNat % 4 = 0 := hBase4
    have hS4 : paddedImg.size % 4 = 0 := hSz4
    have hSub4 : (pc.toNat - baseAddr.toNat) % 4 = 0 := by omega
    have hBound : pc.toNat - baseAddr.toNat + 4 ≤ paddedImg.size := by omega
    refine ⟨pc.toNat - baseAddr.toNat + k, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hPcLt : pc.toNat < 2 ^ 32 := pc.isLt
    have hK : k < 2 ^ 32 := by omega
    have hOff : pc.toNat - baseAddr.toNat + k < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt (by omega : pc.toNat + k < 2 ^ 32),
      Nat.mod_eq_of_lt hOff,
      Nat.mod_eq_of_lt (by omega : baseAddr.toNat + (pc.toNat - baseAddr.toNat + k) < 2 ^ 32)]
    omega
  exact ⟨hAl, (icacheCodeCoherent_decodeWord_eq hFull.pipe.icacheCoherent hFull.pipe.codeMemHasImg
    hS2 hHv hAddr hMod4 hIn).symm⟩

/-! ## 3. Shared Wave-1–3 Summary (`FetchStageWave123`) & Next-State Lemmas -/

private theorem bv32_split_12_20 (x : BitVec 32) :
    BitVec.cast (by decide : 20 + 12 = 32) (x.extractLsb' 12 20 ++ x.extractLsb' 0 12) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind

private theorem bv32_lo1_zero_of_extract02 {x : BitVec 32} (h : x.extractLsb' 0 2 = 0#2) :
    BitVec.cast (by decide : 31 + 1 = 32) (x.extractLsb' 1 31 ++ 0#1) = x := by
  have h0 : x.getLsbD 0 = false := by
    simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun v : BitVec 2 => v.getLsbD 0) h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases hi0 : i = 0
  · subst hi0; simpa using h0.symm
  · simp [show ¬(i < 1) by omega, show i - 1 < 31 by omega, show 1 + (i - 1) = i by omega]

private theorem nextPc_bareMMode_eq (pcReg s2Pc jumpPc : BitVec 32)
    (inc redoFetch jumpValid : BitVec 1)
    (hPcAl : pcReg.extractLsb' 0 2 = 0#2) (hS2Al : s2Pc.extractLsb' 0 2 = 0#2) :
    evalQFns Fetch.nextPcFn (pcReg, inc, s2Pc, 0#1, redoFetch, jumpValid, jumpPc, ()) =
      if jumpValid = 1#1 then jumpPc
      else if redoFetch = 1#1 then s2Pc
      else if inc = 1#1 then pcReg + 4#32 else pcReg := by
  have hAdd4Al : (pcReg + 4#32).extractLsb' 0 2 = 0#2 := by
    have hpc : pcReg.toNat % 4 = 0 := by
      simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hPcAl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hB1 : ∀ (x : BitVec 32), x.extractLsb' 0 2 = 0#2 →
      BitVec.cast (by decide : 30 + (1 + 1) = 32)
        (x.extractLsb' 2 30 ++ (0#1 ++ x.extractLsb' 0 1)) = x := fun x hx => by
    have h1 : x.getLsbD 1 = false := by
      simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun v : BitVec 2 => v.getLsbD 1) hx
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1 : i = 1
      · subst hi1; simpa using h1.symm
      · simp [show ¬(i < 2) by omega, show i - 2 < 30 by omega, show 2 + (i - 2) = i by omega]
  have hS2Eq : BitVec.cast (by decide : 30 + (1 + 1) = 32)
      (s2Pc.extractLsb' 2 30 ++ ((s2Pc.extractLsb' 1 1 ||| 0#1) ++ s2Pc.extractLsb' 0 1)) =
      s2Pc := by
    rw [(bv32_extract01_of_extract02 s2Pc hS2Al).2, bv1_or_zero]; exact hB1 s2Pc hS2Al
  rcases bv1_cases jumpValid with rfl | rfl <;> rcases bv1_cases redoFetch with rfl | rfl <;>
  rcases bv1_cases inc with rfl | rfl
  all_goals
    dsimp only [evalQFns, Fetch.nextPcFn, Fetch.nextPc, Fetch.NextPcIn, Fetch.NextPcInRec.qtype,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QExpr.bfalse, QExpr.btrue]
    simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      show (0#1 : BitVec 1) ≠ 1#1 by decide, Bool.false_eq_true, ↓reduceIte]
  · have h0 : BitVec.cast (by decide : 29 + (1 + 2) = 32)
        ((0#29 : BitVec 29) ++ BitVec.cast (by decide : 1 + 2 = 3)
          ((0#1 : BitVec 1) ++ (0#2 : BitVec 2))) = 0#32 := by decide
    rw [h0, BitVec.add_zero]
  · have h4 : BitVec.cast (by decide : 29 + (1 + 2) = 32)
        ((0#29 : BitVec 29) ++ BitVec.cast (by decide : 1 + 2 = 3)
          ((1#1 : BitVec 1) ++ (0#2 : BitVec 2))) = 4#32 := by decide
    have h4Eq : (pcReg + BitVec.cast (by decide : 29 + (1 + 2) = 32)
        ((0#29 : BitVec 29) ++ BitVec.cast (by decide : 1 + 2 = 3)
          ((1#1 : BitVec 1) ++ (0#2 : BitVec 2)))) = pcReg + 4#32 := by
      rw [h4]
    rw [h4Eq]; exact hB1 (pcReg + 4#32) hAdd4Al
  · exact hS2Eq
  · exact hS2Eq

/-- Consolidated Wave-1–3 + next-state Fetch/Decomp/ICache/Stages summary derived once from
`FetchStageView` + `FullCoreInv` + `CoreStepGuard`. -/
structure FetchStageWave123 {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp}
    (v : FetchStageViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1) : Prop where
  effRst0    : (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1 = 0#1
  wbBus0     : v.wbCommit.2.2.1 = 0#1
  ibusEqs    : v.ibusCls.2.2.1 = 0#1 ∧
               v.ibusCls.1 = ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid &&&
                 BitVec.ofBool (qget((icDecode (cpuICache s.1)) .hitValid) == 0#1)) ∧
               v.ibusCls.2.1 = ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid &&&
                 BitVec.ofBool (qget((icDecode (cpuICache s.1)) .hitValid) == 0#1)) ∧
               v.ibusCls.2.2.2.1 = ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid &&&
                 qget((icDecode (cpuICache s.1)) .hitValid))
  stitchEqs  : v.stitch.2.2.2.2.2.1 = ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid &&&
                 qget((icDecode (cpuICache s.1)) .hitValid)) ∧
               v.stitch.2.2.2.2.1 = 0#1 ∧
               (v.stitch.2.2.2.2.2.1 = 1#1 →
                 v.stitch.2.2.2.1 = 0#1 ∧ v.stitch.2.2.2.2.2.2.1 = 0#1 ∧
                 v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData) ∧
                 v.dec.1 = 1#1)
  decFlnEq   : v.decFlushNext = (v.stitch.2.2.2.2.2.1 &&&
                 v.dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  decRemEq   : v.arbOut.1.2.1 =
                 (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1))
  exRemEq    : v.arbOut.2.1.2.1 =
                 (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1))
  memRemEq   : v.arbOut.2.2.1.2.1 = v.wbCommit.2.1
  wbStuckEq  : v.arbOut.2.2.2.1.2.2.2.1 = v.wbCommit.2.2.2.1
  memStuckEq : v.arbOut.2.2.1.2.2.2.1 = (v.arbIn.2.2.2.1.2.1 ||| v.wbCommit.2.2.2.1)
  jumpV      : v.jumpOut.1 = (v.arbOut.1.2.1 ||| v.decFlushNext)
  s1OutEq    : v.s1OutRdy = (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) &&&
                 BitVec.ofBool (v.ibusCls.2.1 == 0#1))
  ftAll      : let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
               let ft' := Fetch.FetchStateRec.ofQ (cpuFetch s'.1)
               ft'.s1InValid = (if (v.s1OutRdy != 0#1) = true then
                 (BitVec.ofBool (v.fIn.2.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (v.fIn.1 == 0#1))
                 else (BitVec.ofBool (v.ibusFlush == 0#1) &&& ft.s1InValid)) ∧
               ft'.s2Valid = (if (v.s1OutRdy != 0#1) = true then
                 (ft.s1InValid &&& BitVec.ofBool (v.ibusFlush == 0#1))
                 else (BitVec.ofBool (v.ibusFlush == 0#1) &&& ft.s2Valid)) ∧
               ft'.s2Pc = (if (v.s1OutRdy != 0#1) = true then ft.pcReg else ft.s2Pc) ∧
               ft'.pcReg = (if ((v.s1OutRdy ||| (v.ibusCls.2.1 ||| v.jumpOut.1)) != 0#1) = true
                 then v.pcSel else ft.pcReg) ∧
               ft'.inc = (if (v.s1OutRdy != 0#1) = true then
                 (if (BitVec.ofBool (v.fIn.1 == 0#1) != 0#1) = true then
                   BitVec.ofBool (v.fIn.2.2.2.2.2.2.2.1 == 0#1) else 0#1)
                 else if ((v.ibusCls.2.1 ||| v.jumpOut.1) != 0#1) = true then 0#1 else ft.inc)
  pcSelVal   : let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
               v.pcSel = if v.jumpOut.1 = 1#1 then v.jumpOut.2.1
                 else if v.ibusCls.2.1 = 1#1 then ft.s2Pc
                 else if ft.inc = 1#1 then ft.pcReg + 4#32 else ft.pcReg
  decPc'     : (Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)).decodePc =
                 if ((v.jumpOut.1 &&& (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) |||
                     v.arbOut.1.2.1)) != 0#1) = true then v.jumpOut.2.1
                 else if (v.arbOut.1.2.2.2.2.2.1 != 0#1) = true then
                   (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc + 4#32
                 else (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
  icDec'     : icDecode (cpuICache s'.1) =
                 if (BitVec.ofBool (v.s1OutRdy == 0#1) != 0#1) = true then icDecode (cpuICache s.1)
                 else (v.icIn.2.2.1.2.2.1, v.icMmu, v.icIn.2.2.1.1, v.icIn.2.2.1.2.1, ())
  icMmuAddr  : BitVec.cast (by decide : 20 + 12 = 32)
                 (qget(v.icMmu.tlb.ppn) ++ qget(v.icMmu.pageOff)) =
                 (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg

private theorem fetchNext_bareMMode_projs (fc : Fetch.FetchState.interp) (rv : BitVec 32)
    (fi : Fetch.FetchStepIn.interp) (hBt : fc.1 = 1#1) (hMb : fi.2.2.2.2.2.2.1 = 0#1) :
    let s1o := BitVec.ofBool (fi.2.2.1 == 0#1) &&&
      ((BitVec.ofBool (fc.2.2.2.2.1 == 0#1) |||
        (fi.2.2.2.1 ||| BitVec.ofBool (fi.2.2.2.2.1 == 0#1))) &&&
       BitVec.ofBool (fi.2.2.2.2.2.1 == 0#1))
    let ps := evalQFns Fetch.nextPcFn (fc.2.2.1, fc.2.1, fc.2.2.2.2.2.1, fi.2.1,
      fi.2.2.2.2.2.2.2.2.2.1, fi.2.2.2.2.2.2.2.2.2.2.1, fi.2.2.2.2.2.2.2.2.2.2.2.1, ())
    let f' := Fetch.FetchStateRec.ofQ (Fetch.qFetchStep.stepFn fc (0#1, rv, fi, ())).1
    f'.s1InValid =
      (if (s1o != 0#1) = true then
        (BitVec.ofBool (fi.2.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (fi.1 == 0#1))
       else (BitVec.ofBool (fi.2.2.2.2.2.2.2.2.1 == 0#1) &&& fc.2.2.2.1)) ∧
    f'.s2Valid =
      (if (s1o != 0#1) = true then
        (fc.2.2.2.1 &&& BitVec.ofBool (fi.2.2.2.2.2.2.2.2.1 == 0#1))
       else (BitVec.ofBool (fi.2.2.2.2.2.2.2.2.1 == 0#1) &&& fc.2.2.2.2.1)) ∧
    f'.s2Pc = (if (s1o != 0#1) = true then fc.2.2.1 else fc.2.2.2.2.2.1) ∧
    f'.pcReg =
      (if ((s1o ||| (fi.2.2.2.2.2.2.2.2.2.1 ||| fi.2.2.2.2.2.2.2.2.2.2.1)) != 0#1) = true
       then BitVec.cast (by decide : 31 + 1 = 32) (ps.extractLsb' 1 31 ++ 0#1)
       else fc.2.2.1) ∧
    f'.inc =
      (if (s1o != 0#1) = true then
        (if (BitVec.ofBool (fi.1 == 0#1) != 0#1) = true then
          BitVec.ofBool (fi.2.2.2.2.2.2.2.1 == 0#1) else 0#1)
       else if ((fi.2.2.2.2.2.2.2.2.2.1 ||| fi.2.2.2.2.2.2.2.2.2.2.1) != 0#1) = true then 0#1
       else fc.2.1) := by
  rcases fc with ⟨bt, inc, pc, s1v, s2v, s2pc, ⟨⟩⟩
  rcases fi with ⟨icH, t2, dS, dF, nT2, s2H, mB, fH, iF, rF, jV, jP, ⟨⟩⟩
  dsimp only at hBt hMb; subst hBt; subst hMb
  dsimp only [QSeqModule.stepFn, Fetch.qFetchStep, mkSeq, Fetch.fetchNext, Fetch.nextPcFn,
    Fetch.nextPc, evalQFns, Fetch.FetchStateRec.ofQ, Fetch.FetchState, Fetch.FetchStateRec.qtype,
    Fetch.FetchModIn, Fetch.FetchModInRec.qtype, Fetch.FetchStepIn, Fetch.FetchStepInRec.qtype,
    Fetch.NextPcIn, Fetch.NextPcInRec.qtype, QExpr.bfalse, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt,
    QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [show (0#1 == 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
    bv1_ofBool_true, bv1_and_one, bv1_one_and, bv1_zero_or, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, rfl, ?_, ?_⟩
  · rcases bv1_cases (BitVec.ofBool (dS == 0#1) &&& ((BitVec.ofBool (s2v == 0#1) |||
        (dF ||| BitVec.ofBool (nT2 == 0#1))) &&& BitVec.ofBool (s2H == 0#1))) with hs | hs <;>
    rcases bv1_cases icH with hi | hi <;> rcases bv1_cases rF with hr | hr <;>
    rcases bv1_cases jV with hj | hj <;> simp [hs, hi, hr, hj]
  · rcases bv1_cases (BitVec.ofBool (dS == 0#1) &&& ((BitVec.ofBool (s2v == 0#1) |||
        (dF ||| BitVec.ofBool (nT2 == 0#1))) &&& BitVec.ofBool (s2H == 0#1))) with hs | hs <;>
    rcases bv1_cases icH with hi | hi <;> rcases bv1_cases fH with hf | hf <;>
    rcases bv1_cases rF with hr | hr <;> rcases bv1_cases jV with hj | hj <;>
    simp [hs, hi, hf, hr, hj]
    all_goals rfl

private theorem rv32Decode_eval_eq (ins : BitVec 32) :
    Decode.rv32Decode.eval ins = DecodeSpecs.rv32DecodeEval ins := by
  dsimp only [QCombModule.eval, Decode.rv32Decode, mkCombE, QFns.interp,
    DecodeSpecs.rv32DecodeEval]

private theorem csrTrapEarly_projs (eIn : CsrTrap.CsrTrapEarlyIn.interp) :
    let out := CsrTrap.csrTrapEarlyMod.eval eIn
    out.2.1.1.1 = eIn.1.1.2.2.1.1 ∧
    (eIn.1.2.1.2.2.1.2.2.2.1 = 0#1 → eIn.1.2.1.1.1 = 0#1 → out.2.2.2.2.2.2.2.1.2.2.1 = 0#1) ∧
    ((eIn.2.2.2.2.1.1 = 0#1 ∨ eIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ) →
      out.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1) := by
  refine ⟨rfl, fun hHad hPi => ?_, fun hWb => ?_⟩
  · change (eIn.1.2.1.2.2.1.2.2.2.1 ||| ((eIn.1.2.1.1.1 &&& _) &&& _)) = 0#1
    rw [hHad, hPi]; simp
  · change (eIn.2.2.2.2.1.1 &&&
      BitVec.ofBool (asBv3 eIn.2.2.2.2.1.2.2.2.1 == EnvCtrl.xret.toQ)) = 0#1
    rcases hWb with h0 | hN
    · rw [h0]; simp
    · have hN' : asBv3 eIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ := hN
      rw [hN']; simp [EnvCtrl.toQ]

private theorem ibusRspClass_miss (err : BitVec 1) :
    let r := (Fetch.ibusRspClass (var := QType.interp) (fn := QType.interpFn)
      (.var 1#1) (.var 0#1) (.var 0#1) (.var 1#1) (.var err)).interp
    r.2.2.1 = 0#1 ∧ r.1 = 1#1 ∧ r.2.1 = 1#1 ∧ r.2.2.2.1 = 0#1 := by
  rcases bv1_cases err with rfl | rfl <;> decide

private theorem envCtrl_eq_none_of_ofQ (x : BitVec 3) (hx : EnvCtrl.ofQ x = .none) :
    x = EnvCtrl.none.toQ := by
  rcases bv3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hx (by decide)

private theorem jumpSel_eq_ofQ (bc : BitVec 2) (a b : BitVec 32) :
    (if (BitVec.ofBool (asBv2 bc == BranchCtrl.jal.toQ) != 0#1) = true then a else b) =
    (if BranchCtrl.ofQ bc = BranchCtrl.jal then a else b) := by
  rcases bv2_cases bc with rfl | rfl | rfl | rfl <;> rfl

private theorem icacheLookup_fault_projs (ic : ICache.ICacheState.interp) (fl : BitVec 1)
    (pc : BitVec 32) (mmu : ICache.ICacheMmuLatch.interp) (rd : QVec (BitVec 64) 4)
    (td : QVec (BitVec 22) 4) :
    let res := evalQFns ICache.icacheLookupFn (ic, fl, pc, mmu, rd, td, ())
    let flt := (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
      (.var qget(ic.decode.mmu.tlb.isPaging)) (.var qget(ic.decode.mmu.tlb.allowExec))
      (.var qget(ic.decode.mmu.tlb.exception)) (.var qget(ic.decode.mmu.tlb.refilling))
      (.var qget(ic.decode.hitError))).interp
    res.2.2.2.2.2.1 = qget(ic.decode.mmu.tlb.refilling) ∧
    res.2.2.2.2.1 = flt.2.1 ∧ res.2.2.2.2.2.2.1 = flt.2.2.1 :=
  ⟨rfl, rfl, rfl⟩

private theorem qDecompStep_decodePc_eq (dc : Fetch.DecompState.interp) (rv : BitVec 32)
    (dIn : Fetch.DecompStepIn.interp) :
    (Fetch.DecompStateRec.ofQ (Fetch.qDecompStep.stepFn dc (0#1, rv, dIn, ())).1).decodePc =
      if ((dIn.2.2.2.2.2.1 &&& (BitVec.ofBool (dIn.2.1 == 0#1) ||| dIn.2.2.1)) != 0#1) = true
      then dIn.2.2.2.2.2.2.1
      else if ((dIn.2.2.2.2.1 &&&
        BitVec.ofBool (dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1)) != 0#1) = true
      then dc.1 + (if (dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 != 0#1) = true then 2#32 else 4#32)
      else dc.1 := rfl

theorem fetchStageView_wave123
    {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g : PipeGhost}
    (hFull : FullCoreInv img baseAddr s env g)
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hDecInImg : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧ IsBareMModeRv32imInst inst)
    (hBtfnAl : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      (btfnPredNextPc (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
        qget((icDecode (cpuICache s.1)) .fetchData)).extractLsb' 0 2 = 0#2)
    (v : FetchStageViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1) :
    FetchStageWave123 v := by
  let effIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  have hRst0 : effIn.1 = 0#1 := by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hNoRst
  have hDbgInj0 : effIn.2.2.2.2.2.2.1.2.2.1.1 = 0#3 ∧ effIn.2.2.2.2.2.2.1.2.2.1.2.1 = 0#1 := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact ⟨hDbgIdle.2.1, hDbgIdle.2.2⟩
  have hIbusOk : BitVec.ofBool (BitVec.ofBool
      (asBv2 effIn.2.2.2.1.2.2.2.1 == AxiResp.okay.toQ) == 0#1) = 0#1 := by
    have hE : effIn.2.2.2.1 = env.ibusRsp := by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
    rw [hE, show env.ibusRsp.2.2.2.1 = AxiResp.okay.toQ from env.ibusRsp_props.2.1]; decide
  let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
  let icD := icDecode (cpuICache s.1)
  let stg := StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)
  have hPtwW0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := hFull.pipe.bareMMode.ptwShareZero.2
  have hWbBus0 : v.wbCommit.2.2.1 = 0#1 := by
    let wbCIn : PipeArb.WbCommitIn.interp :=
      ((cpuStages s.1).2.2.1.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1, (cpuStages s.1).2.2.2.1.2.1,
       (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.1,
       v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1,
       v.dcComb.1.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.1, ())
    cases hWG : g.wbG with
    | none =>
      have hW0 : (cpuStages s.1).2.2.1.1 = 0#1 := by
        rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1; exact h0
        have := hFull.pipe.wbPresence.mpr h1; simp [hWG] at this
      rw [v.hLookup.2.2.2.2.2]; exact ((wbCommit_eval_props wbCIn).2.1 hW0).2.1
    | some w =>
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := hFull.pipe.wbPresence.mp (by simp [hWG])
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hMEq : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = w.ctrl.memEn := hWs.ctrlMatch.2.2.2.1
      rcases bv1_cases w.ctrl.memEn with hM0 | hM1
      · rw [v.hLookup.2.2.2.2.2]; exact ((wbCommit_eval_props wbCIn).2.2.1 (hMEq.trans hM0)).2.1
      · have hMs := hWs.memStageBMatch hM1
        have hDcV1 : v.dcWbValid = 1#1 := by rw [v.hCsrMmu.1, hW1, hMEq, hM1, hPtwW0]; decide
        have hDc := dcacheWbComb_m2_spec
          (cpuDCache s.1, v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1,
           (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).1,
           (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.1,
           (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.2.1,
           (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.1, ())
          hDcV1 hMs.2.2.2.2.1 hMs.2.2.2.2.2.1 hMs.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.1
          hMs.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.1
          hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [v.hLookup.2.2.2.2.2]
        exact ((wbCommit_eval_props wbCIn).2.2.2.1 hW1 (hMEq.trans hM1)
          (by dsimp only [wbCIn]; rw [v.hCsrMmu.2.1]; exact hDc.2.2.1)
          (by dsimp only [wbCIn]; rw [v.hCsrMmu.2.1]; exact hDc.1)
          (by dsimp only [wbCIn]; rw [v.hCsrMmu.2.1]; exact hDc.2.1)).1
  have hCsrTrap0 : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1 ∧
      v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1 := by
    have hWbEnv0 : (cpuStages s.1).2.2.1.1 = 0#1 ∨
        (cpuStages s.1).2.2.1.2.2.2.1.1 = EnvCtrl.none.toQ := by
      cases hWG : g.wbG with
      | none =>
        left; rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1; exact h0
        have := hFull.pipe.wbPresence.mpr h1; simp [hWG] at this
      | some w => right; exact (hFull.pipe.stageSpec.wbSpec w hWG).ctrlMatch.1
    have hP := csrTrapEarly_projs v.csrEIn
    rw [v.hCsrMmu.2.2.1]
    exact ⟨hP.2.1 (by rw [v.hCsrMmu.2.2.2.1]; exact hFull.pipe.bareMMode.hadExcZero)
        (by rw [v.hCsrMmu.2.2.2.1]; exact hFull.pipe.bareMMode.pendingIrqZero),
      hP.2.2 (by rw [v.hCsrMmu.2.2.2.2.1]; exact hWbEnv0)⟩
  have hExFl := v.hArbJmp.2.2.2.2.2.2.2.1 (by
    cases hEG : g.exG with
    | none =>
      left; rcases bv1_cases stg.ex.valid with h0 | h1; exact h0
      have := hFull.pipe.exPresence.mpr h1; simp [hEG] at this
    | some e =>
      right
      have hBare := hFull.aux.exBareMMode e hEG
      have hCtrl := (hFull.pipe.stageSpec.exSpec e hEG).stageMatch.2.2.2.1
      refine ⟨hFull.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2
        (hFull.pipe.exPresence.mp (by simp [hEG])),
        by change stg.ex.ctrl.mem.isCsr = 0#1; rw [hCtrl]; exact hBare.2.2.1,
        by change stg.ex.ctrl.isSfenceVma = 0#1; rw [hCtrl]; exact hBare.2.2.2.2.2.2.1,
        by change stg.ex.ctrl.mem.wb.envCtrl = EnvCtrl.none.toQ; rw [hCtrl]
           have hE : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)).ctrl.envCtrl =
               .none := hBare.2.2.2.2.2.2.2.2.1
           dsimp only [StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
             Decode.Rv32DecodedRec.ofQ, Decode.DecodedCtrlRec.ofQ] at hE ⊢
           exact envCtrl_eq_none_of_ofQ _ hE⟩)
  have hIcMissEq : v.icRes.2.2.2.1 = BitVec.ofBool (qget(icD.hitValid) == 0#1) := by
    rw [v.hLookup.1]; rfl
  have hIcDataEq : v.icRes.2.2.1 = qget(icD.fetchData) := by rw [v.hLookup.1]; rfl
  have hIbusEqs : v.ibusCls.2.2.1 = 0#1 ∧
      v.ibusCls.1 = (ft.s2Valid &&& BitVec.ofBool (qget(icD.hitValid) == 0#1)) ∧
      v.ibusCls.2.1 = (ft.s2Valid &&& BitVec.ofBool (qget(icD.hitValid) == 0#1)) ∧
      v.ibusCls.2.2.2.1 = (ft.s2Valid &&& qget(icD.hitValid)) := by
    rcases bv1_cases ft.s2Valid with hS0 | hS1
    · have hS0' : (cpuFetch s.1).2.2.2.2.1 = 0#1 := hS0
      rw [v.hLookup.2.1, hS0', hS0]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (change (0#1 &&& _) = _; simp)
    · have hS1' : (cpuFetch s.1).2.2.2.2.1 = 1#1 := hS1
      have hTlb := hFull.pipe.bareMMode.icDecTlbBypass hS1
      have hIcF := icacheLookup_fault_projs (cpuICache s.1) 0#1 (cpuFetch s.1).2.2.1 v.icMmu
        effIn.2.2.2.2.2.1.1 effIn.2.2.2.2.2.1.2.1
      rw [← v.hLookup.1] at hIcF
      have hRef0 : v.icRes.2.2.2.2.2.1 = 0#1 := hIcF.1.trans hTlb.2.2.2
      have hFlt1 : v.icRes.2.2.2.2.1 = (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
          (.var 0#1) (.var 1#1) (.var 0#1) (.var 0#1) (.var qget(icD.hitError))).interp.2.1 := by
        rw [hIcF.2.1, hTlb.1, hTlb.2.1, hTlb.2.2.1, hTlb.2.2.2]; rfl
      have hFlt2 : v.icRes.2.2.2.2.2.2.1 = (Mmu.itlbFault (var := QType.interp)
          (fn := QType.interpFn) (.var 0#1) (.var 1#1) (.var 0#1) (.var 0#1)
          (.var qget(icD.hitError))).interp.2.2.1 := by
        rw [hIcF.2.2, hTlb.1, hTlb.2.1, hTlb.2.2.1, hTlb.2.2.2]; rfl
      rcases bv1_cases qget(icD.hitValid) with hH0 | hH1
      · have hM1 : v.icRes.2.2.2.1 = 1#1 := by rw [hIcMissEq, hH0]; decide
        have hExc0 : v.icRes.2.2.2.2.2.2.1 = 0#1 := by rw [hFlt2]; exact (itlbFault_bypass_zero _).1
        rw [v.hLookup.2.1, hS1', hS1, hH0, hRef0, hM1, hExc0]
        exact ibusRspClass_miss v.icRes.2.2.2.2.1
      · have hM0 : v.icRes.2.2.2.1 = 0#1 := by rw [hIcMissEq, hH1]; decide
        have hHe0 : qget(icD.hitError) = 0#1 :=
          (hFull.pipe.icacheCoherent.decodeLatchCoherent hS1 hH1).1
        have hExc0 : v.icRes.2.2.2.2.2.2.1 = 0#1 := by
          rw [hFlt2, hHe0]; exact (itlbFault_bypass_zero 0#1).1
        have hErr0 : v.icRes.2.2.2.2.1 = 0#1 := by
          rw [hFlt1, hHe0]; exact (itlbFault_bypass_zero 0#1).2 rfl
        rw [v.hLookup.2.1, hS1', hS1, hH1, hRef0, hM0, hExc0, hErr0]
        exact ⟨by decide, by decide, by decide, by decide⟩
  have hStitchEqs : v.stitch.2.2.2.2.2.1 = (ft.s2Valid &&& qget(icD.hitValid)) ∧
      v.stitch.2.2.2.2.1 = 0#1 ∧
      (v.stitch.2.2.2.2.2.1 = 1#1 →
        v.stitch.2.2.2.1 = 0#1 ∧ v.stitch.2.2.2.2.2.2.1 = 0#1 ∧
        v.stitch.2.2.2.2.2.2.2.1 = qget(icD.fetchData) ∧ v.dec.1 = 1#1) := by
    have hS2B1 : (cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1 = 0#1 :=
      (bv32_extract01_of_extract02 _ hFull.pipe.bareMMode.s2PcAligned).2
    have hSEq : v.stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
        (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp s.1))
        (.var 0#1) (.var v.ibusCls.2.2.2.1) (.var qget(icD.fetchData))
        (.var 0#3) (.var effIn.2.2.2.2.2.2.1.2.2.1.2.2.1) (.var 0#1)).interp := by
      rw [v.hLookup.2.2.1, hS2B1, hIcDataEq, hDbgInj0.1, hDbgInj0.2]
    have hSw := rvcStitcher_bareMMode_eval (cpuDecomp s.1) v.ibusCls.2.2.2.1 qget(icD.fetchData)
      effIn.2.2.2.2.2.2.1.2.2.1.2.2.1 hFull.pipe.bareMMode.decompBufZero
      hFull.pipe.bareMMode.decompThrow2Zero
    have hInj0 : v.stitch.2.2.2.2.1 = 0#1 := by
      rw [hSEq]; change BitVec.ofBool (BitVec.ofBool (0#3 == 0#3) == 0#1) = 0#1; decide
    refine ⟨by rw [hSEq, hSw.1, hIbusEqs.2.2.2], hInj0, fun hDV1 => ?_⟩
    have hInV1 : v.ibusCls.2.2.2.1 = 1#1 := by rw [hSEq, hSw.1] at hDV1; exact hDV1
    have hSH := (bv1_and_eq_one_iff _ _).mp (hIbusEqs.2.2.2.symm.trans hInV1)
    have hBare := (hDecInImg hSH.1 hSH.2).2.2
    have hSw1 := hSw.2.2 hInV1 hBare.1
    have hDataEq : v.stitch.2.2.2.2.2.2.2.1 = qget(icD.fetchData) := by rw [hSEq]; exact hSw1.2.2.2
    refine ⟨by rw [hSEq]; exact hSw1.2.1, by rw [hSEq]; exact hSw1.2.2.1, hDataEq, ?_⟩
    rw [v.hLookup.2.2.2.1, hDataEq, rv32Decode_eval_eq]; exact hBare.2.1
  rcases v.hArbJmp with ⟨hArbEq, hJmpEq, hDFDef, hADecV, hADecFl, hADecFn, hADecSR, _, hAExHO,
    hAMemHI, hAMemHO, hAMemFl, hAMemFn, hAMemSR, hAWbHI, hAWbHO, hAWbFl, hAWbFn, hAWbSR,
    hJmp1, hJmp2, hJmp3, hJmp5V, hJmp5P⟩
  have hArb := fourStageArb_props v.arbIn; rw [← hArbEq] at hArb
  have hAnyDecExc0 : v.arbIn.2.1.2.2.2.2.2.1 = 0#1 := by
    rw [hADecSR, hIbusEqs.1, bv1_or_zero]
    rcases bv1_cases v.stitch.2.2.2.2.2.1 with h0 | h1
    · rw [h0]; simp
    · rw [h1, (hStitchEqs.2.2 h1).2.2.2]; decide
  have hDecFlnEq : v.decFlushNext = (v.stitch.2.2.2.2.2.1 &&&
      v.dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := by
    rw [hDFDef, show ((v.stitch.2.2.2.2.2.1 &&& BitVec.ofBool (v.dec.1 == 0#1)) |||
        v.ibusCls.2.2.1) = 0#1 from hADecSR.symm.trans hAnyDecExc0]
    exact bv1_or_zero _
  have hDecRemEq : v.arbOut.1.2.1 =
      (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1)) := by
    rw [hArb.2.2.2.2.2.2.2.2.1, hAnyDecExc0, hExFl.2.1, hExFl.1, hAMemFn, hAWbFn, hAWbFl,
      hAMemFl, hADecFl, hDbgInj0.2, hWbBus0, hCsrTrap0.1, hCsrTrap0.2]
    simp only [bv1_zero_or, bv1_or_zero]
    rcases bv1_cases v.wbCommit.2.1 with h | h <;>
    rcases bv1_cases ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) with k | k <;>
    simp [h, k]
  have hExRemEq : v.arbOut.2.1.2.1 =
      (v.wbCommit.2.1 ||| ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1)) := by
    rw [hArb.2.2.2.2.2.1, hExFl.2.2.1, hExFl.1, hAMemFn, hAWbFn, hAWbFl, hAMemFl,
      hWbBus0, hCsrTrap0.1, hCsrTrap0.2]
    simp only [bv1_zero_or, bv1_or_zero]
    rcases bv1_cases v.wbCommit.2.1 with h | h <;>
    rcases bv1_cases ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) with k | k <;>
    simp [h, k]
  have hMemRemEq : v.arbOut.2.2.1.2.1 = v.wbCommit.2.1 := by
    rw [hArb.2.2.1, hAMemSR, hAWbFn, hAWbFl, hAMemFl, hWbBus0, hCsrTrap0.1, hCsrTrap0.2]
    simp only [bv1_zero_or, bv1_or_zero]
  have hWbStuckEq : v.arbOut.2.2.2.1.2.2.2.1 = v.wbCommit.2.2.2.1 := by
    rw [hArb.1, hAWbHI, hAWbHO]; simp
  have hMemStuckEq : v.arbOut.2.2.1.2.2.2.1 = (v.arbIn.2.2.2.1.2.1 ||| v.wbCommit.2.2.2.1) := by
    rw [hArb.2.2.2.1, hAMemHO, hWbStuckEq]; simp
  have hJumpV : v.jumpOut.1 = (v.arbOut.1.2.1 ||| v.decFlushNext) := by
    have hJ : v.jumpOut.1 = (v.jumpIn.1.1 ||| (v.jumpIn.2.1.1 |||
        (v.jumpIn.2.2.1.1 ||| (v.jumpIn.2.2.2.1.1 ||| v.jumpIn.2.2.2.2.1.1)))) := by
      rw [hJmpEq]; rcases v.jumpIn with ⟨⟨_, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩,
        ⟨_, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩; rfl
    rw [hJ, hJmp1, hJmp2, hJmp3, hExFl.2.2.2, hJmp5V, hCsrTrap0.1, hCsrTrap0.2,
      hDecRemEq, ← hDecFlnEq]
    simp only [bv1_zero_or]
    rcases bv1_cases v.wbCommit.2.1 with h | h <;>
    rcases bv1_cases ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) with k | k <;>
    rcases bv1_cases v.decFlushNext with f | f <;> simp [h, k, f]
  have hJumpPcAl : v.jumpOut.1 = 1#1 → v.jumpOut.2.1.extractLsb' 0 2 = 0#2 := by
    have hJ2 : v.jumpOut.2.1 =
        if (v.jumpIn.1.1 != 0#1) = true then v.jumpIn.1.2.1
        else if (v.jumpIn.2.1.1 != 0#1) = true then v.jumpIn.2.1.2.1
        else if (v.jumpIn.2.2.1.1 != 0#1) = true then v.jumpIn.2.2.1.2.1
        else if (v.jumpIn.2.2.2.1.1 != 0#1) = true then v.jumpIn.2.2.2.1.2.1
        else v.jumpIn.2.2.2.2.1.2.1 := by
      rw [hJmpEq]; rcases v.jumpIn with ⟨⟨_, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩,
        ⟨_, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩; rfl
    intro hJV1
    rw [hJ2, hJmp1, hJmp2, hJmp3, hExFl.2.2.2, hJmp5P, hCsrTrap0.1, hCsrTrap0.2]
    rcases bv1_cases v.wbCommit.2.1 with hR0 | hR1
    · simp only [hR0, bv1_zero_or, show (0#1 != 0#1) = false by decide, Bool.false_eq_true,
        ↓reduceIte]
      rcases bv1_cases ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) with hMB0 | hMB1
      · simp only [hMB0, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [hJumpV, hDecRemEq, hR0, hMB0, bv1_zero_or, bv1_zero_or, hDecFlnEq] at hJV1
        obtain ⟨hDV1, hPr1⟩ := (bv1_and_eq_one_iff _ _).mp hJV1
        obtain ⟨hS2, hHv⟩ := (bv1_and_eq_one_iff _ _).mp (hStitchEqs.1 ▸ hDV1)
        have hData := (hStitchEqs.2.2 hDV1).2.2.1
        have hBt := hBtfnAl hS2 hHv; unfold btfnPredNextPc at hBt; dsimp only at hBt
        have hDecEq : v.dec = DecodeSpecs.rv32DecodeEval qget(icD.fetchData) := by
          rw [v.hLookup.2.2.2.1, hData, rv32Decode_eval_eq]
        rw [hData, hDecEq]
        generalize DecodeSpecs.rv32DecodeEval qget(icD.fetchData) = d at hBt hDecEq ⊢
        have hPr1' : (Decode.Rv32DecodedRec.ofQ d).ctrl.predBranched = 1#1 := by
          rw [← hDecEq]; exact hPr1
        rw [hPr1'] at hBt; simp only [↓reduceIte] at hBt
        have hEqOff := jumpSel_eq_ofQ d.2.2.2.1.2.2.1
          (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
            (.var (qget(icD.fetchData).extractLsb' 7 25))).interp
          (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
            (.var (qget(icD.fetchData).extractLsb' 7 25))).interp
        rw [hEqOff]; exact hBt
      · simp only [hMB1, show (1#1 != 0#1) = true by decide, ↓reduceIte]
        obtain ⟨hM1, hBD1⟩ := (bv1_and_eq_one_iff _ _).mp hMB1
        obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hM1)
        have hMs := hFull.pipe.stageSpec.memSpec m hMG
        exact (hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hBD1).symm ▸ hMs.nextPcAligned
    · simp only [hR1, show (1#1 != 0#1) = true by decide, ↓reduceIte]
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := by
        rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1
        · rw [v.hLookup.2.2.2.2.2] at hR1
          exact absurd (((wbCommit_eval_props _).2.1 h0).1.symm.trans hR1) (by decide)
        · exact h1
      obtain ⟨w, hWG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.wbPresence.mpr hW1)
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      exact (show (cpuStages s.1).2.2.1.2.1 = w.pc from hWs.pcMatch).symm ▸ hWs.pcAligned
  rcases v.hFetchDecomp with ⟨hFtStep, hFInT2, hFInDSt, hFInDFln, hFInNT2, hFInS2H, hFInMB,
    hFInIbFl, hFInRedo, hFInJV, hFInJP, hS1ODef, hS1IDef, hIbFlDef, hPcSelDef,
    hDecStep, hDInDSt, hDInDRem, hDInDFire, hDInJV, hDInJP, hDInInj, hDInRvc⟩
  have hMmuBusy0 : v.fIn.2.2.2.2.2.2.1 = 0#1 := by
    rw [hFInMB, show asPtwBv3 (cpuMmu s.1).2.2.1.1 = 0#3 from hFull.pipe.bareMMode.ptwIdle]; simp
  have hS1OutEq : v.s1OutRdy = (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) &&&
      BitVec.ofBool (v.ibusCls.2.1 == 0#1)) := by
    rw [hS1ODef, hFInDSt, hFInDFln, hFInNT2, hFInS2H, hIbusEqs.2.1, hIbusEqs.2.2.1]
    rcases bv1_cases ft.s2Valid with hS0 | hS1
    · have hS0' : (cpuFetch s.1).2.2.2.2.1 = 0#1 := hS0
      rw [hS0, hS0']; simp [bv1_one_or, bv1_and_one]
    · have hS1' : (cpuFetch s.1).2.2.2.2.1 = 1#1 := hS1
      rcases bv1_cases qget(icD.hitValid) with hH0 | hH1
      · rw [hS1, hS1', hH0]; simp
      · have hDV1 : v.stitch.2.2.2.2.2.1 = 1#1 := by rw [hStitchEqs.1, hS1, hH1]; decide
        rw [hS1, hS1', hH1, (hStitchEqs.2.2 hDV1).1]; simp [bv1_or_one, bv1_and_one]
  have hPcSelVal : v.pcSel =
      if v.jumpOut.1 = 1#1 then v.jumpOut.2.1
      else if v.ibusCls.2.1 = 1#1 then ft.s2Pc
      else if ft.inc = 1#1 then ft.pcReg + 4#32 else ft.pcReg := by
    rw [hPcSelDef, hFInT2,
      show (cpuDecomp s.1).2.2.2.2.2.1 = 0#1 from hFull.pipe.bareMMode.decompThrow2Zero]
    exact nextPc_bareMMode_eq (cpuFetch s.1).2.2.1 (cpuFetch s.1).2.2.2.2.2.1 v.jumpOut.2.1
      (cpuFetch s.1).2.1 v.ibusCls.2.1 v.jumpOut.1
      hFull.pipe.bareMMode.pcRegAligned hFull.pipe.bareMMode.s2PcAligned
  have hPcSelLo0 : BitVec.cast (by decide : 31 + 1 = 32) (v.pcSel.extractLsb' 1 31 ++ 0#1) =
      v.pcSel := by
    apply bv32_lo1_zero_of_extract02; rw [hPcSelVal]
    rcases bv1_cases v.jumpOut.1 with hJ0 | hJ1
    · simp only [hJ0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
      rcases bv1_cases v.ibusCls.2.1 with hR0 | hR1
      · simp only [hR0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
        rcases bv1_cases ft.inc with hI0 | hI1
        · simp only [hI0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
          exact hFull.pipe.bareMMode.pcRegAligned
        · simp only [hI1, ↓reduceIte]
          have hpc : ft.pcReg.toNat % 4 = 0 := by
            simpa [BitVec.extractLsb'_toNat] using
              congrArg BitVec.toNat hFull.pipe.bareMMode.pcRegAligned
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add,
            BitVec.toNat_ofNat]; omega
      · simp only [hR1, ↓reduceIte]; exact hFull.pipe.bareMMode.s2PcAligned
    · simp [hJ1, hJumpPcAl hJ1]
  have hFtAll : let ft' := Fetch.FetchStateRec.ofQ (cpuFetch s'.1)
      ft'.s1InValid = (if (v.s1OutRdy != 0#1) = true then
        (BitVec.ofBool (v.fIn.2.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (v.fIn.1 == 0#1))
        else (BitVec.ofBool (v.ibusFlush == 0#1) &&& ft.s1InValid)) ∧
      ft'.s2Valid = (if (v.s1OutRdy != 0#1) = true then
        (ft.s1InValid &&& BitVec.ofBool (v.ibusFlush == 0#1))
        else (BitVec.ofBool (v.ibusFlush == 0#1) &&& ft.s2Valid)) ∧
      ft'.s2Pc = (if (v.s1OutRdy != 0#1) = true then ft.pcReg else ft.s2Pc) ∧
      ft'.pcReg = (if ((v.s1OutRdy ||| (v.ibusCls.2.1 ||| v.jumpOut.1)) != 0#1) = true
        then v.pcSel else ft.pcReg) ∧
      ft'.inc = (if (v.s1OutRdy != 0#1) = true then
        (if (BitVec.ofBool (v.fIn.1 == 0#1) != 0#1) = true then
          BitVec.ofBool (v.fIn.2.2.2.2.2.2.2.1 == 0#1) else 0#1)
        else if ((v.ibusCls.2.1 ||| v.jumpOut.1) != 0#1) = true then 0#1 else ft.inc) := by
    have hRes := fetchNext_bareMMode_projs (cpuFetch s.1) effIn.2.1 v.fIn
      hFull.pipe.bareMMode.fetchBooted hMmuBusy0
    have hPcSelEq : v.pcSel = evalQFns Fetch.nextPcFn
        ((cpuFetch s.1).2.2.1, (cpuFetch s.1).2.1, (cpuFetch s.1).2.2.2.2.2.1, v.fIn.2.1,
         v.fIn.2.2.2.2.2.2.2.2.2.1, v.fIn.2.2.2.2.2.2.2.2.2.2.1,
         v.fIn.2.2.2.2.2.2.2.2.2.2.2.1, ()) := by
      rw [hPcSelDef, hFInRedo, hFInJV, hFInJP]
    dsimp only at hRes
    rw [← hS1ODef, ← hPcSelEq, hPcSelLo0, hFInIbFl, hFInRedo, hFInJV] at hRes
    dsimp only; rw [hFtStep, hRst0]; exact hRes
  have hDecPc' : (Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)).decodePc =
      if ((v.jumpOut.1 &&& (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) ||| v.arbOut.1.2.1)) != 0#1)
        = true then v.jumpOut.2.1
      else if (v.arbOut.1.2.2.2.2.2.1 != 0#1) = true then
        (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc + 4#32
      else (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
    rw [hDecStep, hRst0, qDecompStep_decodePc_eq, hDInDSt, hDInDRem, hDInDFire, hDInJV, hDInJP,
      hDInInj, hDInRvc, hStitchEqs.2.1]
    simp only [show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide, bv1_and_one]
    rcases bv1_cases v.arbOut.1.2.2.2.2.2.1 with hF0 | hF1
    · simp [hF0]; rfl
    · have hDV1 : v.stitch.2.2.2.2.2.1 = 1#1 := by
        rw [hArb.2.2.2.2.2.2.2.2.2.2.1, v.hArbJmp.2.2.2.1] at hF1
        exact ((bv1_and_eq_one_iff _ _).mp hF1).1
      rw [(hStitchEqs.2.2 hDV1).2.1]; simp [hF1]; rfl
  have hIcDec' : icDecode (cpuICache s'.1) =
      if (BitVec.ofBool (v.s1OutRdy == 0#1) != 0#1) = true then icDecode (cpuICache s.1)
      else (v.icIn.2.2.1.2.2.1, v.icMmu, v.icIn.2.2.1.1, v.icIn.2.2.1.2.1, ()) := by
    have hIcEqs := icacheNext_postFlush_eqs v.icIn (v.hStgIc.2.2.2.1.trans hRst0)
      (by rw [v.hStgIc.2.2.2.2.1]; exact hFull.pipe.bareMMode.icFlushPendZero)
      (by rw [v.hStgIc.2.2.2.2.1]; exact hFull.pipe.bareMMode.icFlushDone)
      (v.hStgIc.2.2.2.2.2.2.2.trans hIbusOk)
    rw [v.hStgIc.2.2.1, hIcEqs.1, v.hStgIc.2.2.2.2.1, v.hStgIc.2.2.2.2.2.1, v.hStgIc.2.2.2.2.2.2.1]
  have hIcMmuAddr : BitVec.cast (by decide : 20 + 12 = 32)
      (qget(v.icMmu.tlb.ppn) ++ qget(v.icMmu.pageOff)) = ft.pcReg := by
    have hSatp0 : v.mmuLIn.2.1.1 = 0#1 := by
      rw [v.hCsrMmu.2.2.2.2.2.2.1, v.hCsrMmu.2.2.1, (csrTrapEarly_projs v.csrEIn).1,
        v.hCsrMmu.2.2.2.1]
      exact hFull.pipe.bareMMode.satpBare
    have hPpn : v.mmuRes.1.2.2.2.2.1 = ft.pcReg.extractLsb' 12 20 := by
      rw [v.hCsrMmu.2.2.2.2.2.1, mmuLookup_itlb_paddrHi_of_satpBare v.mmuLIn hSatp0,
        v.hCsrMmu.2.2.2.2.2.2.2.1]; rfl
    rw [v.hCsrMmu.2.2.2.2.2.2.2.2]
    change BitVec.cast (by decide : 20 + 12 = 32)
      (v.mmuRes.1.2.2.2.2.1 ++ (cpuFetch s.1).2.2.1.extractLsb' 0 12) = ft.pcReg
    rw [hPpn]; exact bv32_split_12_20 ft.pcReg
  exact ⟨hRst0, hWbBus0, hIbusEqs, hStitchEqs, hDecFlnEq, hDecRemEq, hExRemEq, hMemRemEq,
    hWbStuckEq, hMemStuckEq, hJumpV, hS1OutEq, hFtAll, hPcSelVal, hDecPc', hIcDec', hIcMmuAddr⟩

/-! ## 4. `FetchPcLockstepInv` Preservation (`fetchPcLockstepInv_preserve`) -/

private theorem fetchPcLockstepInv_preserve
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    (hLock : FetchPcLockstepInv s)
    (v : FetchStageViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1)
    (w : FetchStageWave123 v) :
    FetchPcLockstepInv s' := by
  let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
  let ft' := Fetch.FetchStateRec.ofQ (cpuFetch s'.1)
  let decSt := Fetch.DecompStateRec.ofQ (cpuDecomp s.1)
  let decSt' := Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)
  let icD := icDecode (cpuICache s.1)
  let icD' := icDecode (cpuICache s'.1)
  have hArb := fourStageArb_props v.arbIn; rw [← v.hArbJmp.1] at hArb
  have hS2Mmu' : ft'.s2Valid = 1#1 → BitVec.cast (by decide : 20 + 12 = 32)
      (qget(icD'.mmu.tlb.ppn) ++ qget(icD'.mmu.pageOff)) = ft'.s2Pc := by
    intro hS2'
    rw [show icD' = _ from w.icDec', w.ftAll.2.2.1]
    rcases bv1_cases v.s1OutRdy with hR0 | hR1
    · simp only [hR0, show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide,
        show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      rw [w.ftAll.2.1, hR0] at hS2'
      simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hS2'
      exact hLock.s2MmuEq ((bv1_and_eq_one_iff _ _).mp hS2').2
    · simp only [hR1, show BitVec.ofBool (1#1 == 0#1) = 0#1 by decide,
        show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact w.icMmuAddr
  have hNotPredOfJump0 : v.jumpOut.1 = 0#1 → ¬decPredActive s := by
    intro hJ0 ⟨hS2, hHv, hPr⟩
    have hFln0 := (bv1_or_eq_zero (w.jumpV ▸ hJ0)).2
    rw [w.decFlnEq] at hFln0
    have hDV1 : v.stitch.2.2.2.2.2.1 = 1#1 := by rw [w.stitchEqs.1, hS2, hHv]; decide
    have hData := (w.stitchEqs.2.2 hDV1).2.2.1
    have hPr' : v.dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 := by
      rw [v.hLookup.2.2.2.1, hData, rv32Decode_eval_eq]; exact hPr
    rw [hDV1, hPr'] at hFln0; exact absurd hFln0 (by decide)
  rcases bv1_cases v.jumpOut.1 with hJ0 | hJ1
  · have hNP : ¬decPredActive s := hNotPredOfJump0 hJ0
    have hDR0 : v.arbOut.1.2.1 = 0#1 := (bv1_or_eq_zero (w.jumpV ▸ hJ0)).1
    have hDF0 : v.decFlushNext = 0#1 := (bv1_or_eq_zero (w.jumpV ▸ hJ0)).2
    rcases bv1_cases v.ibusCls.2.1 with hRd0 | hRd1
    · have hIbFl0 : v.ibusFlush = 0#1 := by
        rw [v.hFetchDecomp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hDR0, hDF0, hRd0]; simp
      rcases bv1_cases v.arbOut.1.2.2.2.1 with hDSt0 | hDSt1
      · have hS1O1 : v.s1OutRdy = 1#1 := by rw [w.s1OutEq, hDSt0, hRd0]; decide
        have hS2Hit : ft.s2Valid = 1#1 → qget(icD.hitValid) = 1#1 := fun hS2 => by
          rw [w.ibusEqs.2.2.1, hS2, bv1_one_and] at hRd0
          rcases bv1_cases qget(icD.hitValid) with h0 | h1
          · rw [h0] at hRd0; exact absurd hRd0 (by decide)
          · exact h1
        have hFireEq : v.arbOut.1.2.2.2.2.2.1 = ft.s2Valid := by
          rw [hArb.2.2.2.2.2.2.2.2.2.2.1, v.hArbJmp.2.2.2.1, hArb.2.2.2.2.2.2.2.2.2.1,
            hDSt0, hDR0, w.stitchEqs.1]
          rcases bv1_cases ft.s2Valid with h0 | h1
          · rw [h0]; simp
          · rw [h1, hS2Hit h1]; decide
        have hDecPcEq : decSt'.decodePc =
            if ft.s2Valid = 1#1 then decSt.decodePc + 4#32 else decSt.decodePc := by
          rw [show decSt'.decodePc = _ from w.decPc', hJ0, hFireEq]
          rcases bv1_cases ft.s2Valid with h | h <;> simp [h, decSt]
        have hS2V' : ft'.s2Valid = ft.s1InValid := by
          rw [w.ftAll.2.1, hS1O1, hIbFl0]; simp [bv1_and_one]; rfl
        have hS2Pc' : ft'.s2Pc = ft.pcReg := by rw [w.ftAll.2.2.1, hS1O1]; rfl
        have hPcReg' : ft'.pcReg =
            if ft'.s2Valid = 1#1 then decSt'.decodePc + 4#32 else decSt'.decodePc := by
          rw [w.ftAll.2.2.2.1, hS1O1, bv1_one_or, w.pcSelVal, hJ0, hRd0, hS2V']
          simp only [show (1#1 != 0#1) = true by decide, show (0#1 : BitVec 1) ≠ 1#1 by decide,
            ↓reduceIte]
          rcases bv1_cases ft.s1InValid with h1_0 | h1_1
          · simp only [h1_0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
            rw [hLock.s1EmptyPcEq hNP h1_0, hDecPcEq]
          · obtain ⟨hInc1, hPc1⟩ := hLock.s1PcEq hNP h1_1
            simp only [h1_1, hInc1, ↓reduceIte]
            rw [hPc1, hDecPcEq]
        refine ⟨fun hS2' => ?_, hS2Mmu', fun _ hS1' => ?_, fun _ hS1' => ?_⟩
        · rw [hS2V'] at hS2'; rw [hS2Pc', (hLock.s1PcEq hNP hS2').2, hDecPcEq]
        · rw [w.ftAll.1, hS1O1] at hS1'
          simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hS1'
          obtain ⟨hFH0, hIcH0⟩ := (bv1_and_eq_one_iff _ _).mp hS1'
          refine ⟨?_, hPcReg'⟩; rw [w.ftAll.2.2.2.2, hS1O1, hIcH0, hFH0]; simp
        · rw [w.ftAll.1, hS1O1] at hS1'
          simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hS1'
          have hInc0' : ft'.inc = 0#1 := by
            rw [w.ftAll.2.2.2.2, hS1O1]
            rcases bv1_cases (BitVec.ofBool (v.fIn.1 == 0#1)) with ha0 | ha1
            · simp [ha0]
            · rw [ha1, bv1_and_one] at hS1'; simp [ha1, hS1']
          change (if ft'.inc = 1#1 then ft'.pcReg + 4#32 else ft'.pcReg) =
            if ft'.s2Valid = 1#1 then decSt'.decodePc + 4#32 else decSt'.decodePc
          rw [hInc0', hPcReg']; simp
      · have hS1O0 : v.s1OutRdy = 0#1 := by rw [w.s1OutEq, hDSt1]; simp
        have hFire0 : v.arbOut.1.2.2.2.2.2.1 = 0#1 := by
          rw [hArb.2.2.2.2.2.2.2.2.2.2.1, hArb.2.2.2.2.2.2.2.2.2.1, hDSt1]; simp
        have hDecPcEq : decSt'.decodePc = decSt.decodePc := by
          rw [show decSt'.decodePc = _ from w.decPc', hJ0, hFire0]; simp [decSt]
        have hS1V' : ft'.s1InValid = ft.s1InValid := by
          rw [w.ftAll.1, hS1O0, hIbFl0]; simp [bv1_one_and]; rfl
        have hS2V' : ft'.s2Valid = ft.s2Valid := by
          rw [w.ftAll.2.1, hS1O0, hIbFl0]; simp [bv1_one_and]; rfl
        have hS2Pc' : ft'.s2Pc = ft.s2Pc := by rw [w.ftAll.2.2.1, hS1O0]; rfl
        have hPcR' : ft'.pcReg = ft.pcReg := by rw [w.ftAll.2.2.2.1, hS1O0, hRd0, hJ0]; rfl
        have hInc' : ft'.inc = ft.inc := by rw [w.ftAll.2.2.2.2, hS1O0, hRd0, hJ0]; rfl
        exact
          { s2PcEq := fun h => by rw [hS2Pc', hDecPcEq]; exact hLock.s2PcEq (hS2V' ▸ h)
            s2MmuEq := hS2Mmu'
            s1PcEq := fun _ h => by
              rw [hInc', hPcR', hS2V', hDecPcEq]; exact hLock.s1PcEq hNP (hS1V' ▸ h)
            s1EmptyPcEq := fun _ h => by
              rw [hInc', hPcR', hS2V', hDecPcEq]; exact hLock.s1EmptyPcEq hNP (hS1V' ▸ h) }
    · have hS1O0 : v.s1OutRdy = 0#1 := by rw [w.s1OutEq, hRd1]; simp
      have hIbFl1 : v.ibusFlush = 1#1 := by
        rw [v.hFetchDecomp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRd1, bv1_or_one, bv1_or_one]
      have hS2V1 : ft.s2Valid = 1#1 := by
        rw [w.ibusEqs.2.2.1] at hRd1; exact ((bv1_and_eq_one_iff _ _).mp hRd1).1
      have hHv0 : qget(icD.hitValid) = 0#1 := by
        rw [w.ibusEqs.2.2.1] at hRd1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hRd1).2)
      have hFire0 : v.arbOut.1.2.2.2.2.2.1 = 0#1 := by
        rw [hArb.2.2.2.2.2.2.2.2.2.2.1, v.hArbJmp.2.2.2.1, w.stitchEqs.1, hHv0]; simp
      have hDecPcEq : decSt'.decodePc = decSt.decodePc := by
        rw [show decSt'.decodePc = _ from w.decPc', hJ0, hFire0]; simp [decSt]
      have hS1V' : ft'.s1InValid = 0#1 := by rw [w.ftAll.1, hS1O0, hIbFl1]; simp
      have hS2V' : ft'.s2Valid = 0#1 := by rw [w.ftAll.2.1, hS1O0, hIbFl1]; simp
      have hInc' : ft'.inc = 0#1 := by rw [w.ftAll.2.2.2.2, hS1O0, hRd1]; simp
      have hPcR' : ft'.pcReg = decSt.decodePc := by
        rw [w.ftAll.2.2.2.1, hS1O0, hRd1, bv1_one_or, bv1_zero_or, w.pcSelVal, hJ0, hRd1]
        simp only [show (1#1 != 0#1) = true by decide, show (0#1 : BitVec 1) ≠ 1#1 by decide,
          ↓reduceIte]
        exact hLock.s2PcEq hS2V1
      exact
        { s2PcEq := fun h => absurd (hS2V'.symm.trans h) (by decide)
          s2MmuEq := hS2Mmu'
          s1PcEq := fun _ h => absurd (hS1V'.symm.trans h) (by decide)
          s1EmptyPcEq := fun _ _ => by
            change (if ft'.inc = 1#1 then ft'.pcReg + 4#32 else ft'.pcReg) =
              if ft'.s2Valid = 1#1 then decSt'.decodePc + 4#32 else decSt'.decodePc
            rw [hInc', hS2V', hPcR', hDecPcEq] }
  · rcases bv1_cases (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) ||| v.arbOut.1.2.1) with
        hHold | hTake
    · have hDSt1 : v.arbOut.1.2.2.2.1 = 1#1 := by
        have h0 := (bv1_or_eq_zero hHold).1
        rcases bv1_cases v.arbOut.1.2.2.2.1 with h | h
        · rw [h] at h0; exact absurd h0 (by decide)
        · exact h
      have hDR0 : v.arbOut.1.2.1 = 0#1 := (bv1_or_eq_zero hHold).2
      have hDF1 : v.decFlushNext = 1#1 := by rw [w.jumpV, hDR0, bv1_zero_or] at hJ1; exact hJ1
      rw [w.decFlnEq] at hDF1
      obtain ⟨hDV1, hPr1⟩ := (bv1_and_eq_one_iff _ _).mp hDF1
      obtain ⟨hS2, hHv⟩ := (bv1_and_eq_one_iff _ _).mp (w.stitchEqs.1 ▸ hDV1)
      have hRd0 : v.ibusCls.2.1 = 0#1 := by rw [w.ibusEqs.2.2.1, hHv]; simp
      have hIbFl0 : v.ibusFlush = 0#1 := by
        rw [v.hFetchDecomp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hDR0, hDSt1, hRd0]; simp
      have hS1O0 : v.s1OutRdy = 0#1 := by rw [w.s1OutEq, hDSt1]; simp
      have hFire0 : v.arbOut.1.2.2.2.2.2.1 = 0#1 := by
        rw [hArb.2.2.2.2.2.2.2.2.2.2.1, hArb.2.2.2.2.2.2.2.2.2.1, hDSt1]; simp
      have hDecPcEq : decSt'.decodePc = decSt.decodePc := by
        rw [show decSt'.decodePc = _ from w.decPc', hJ1, hHold, hFire0]; simp [decSt]
      have hS2V' : ft'.s2Valid = 1#1 := by rw [w.ftAll.2.1, hS1O0, hIbFl0, hS2]; simp
      have hS2Pc' : ft'.s2Pc = ft.s2Pc := by rw [w.ftAll.2.2.1, hS1O0]; rfl
      have hIcD'Eq : icD' = icD := by rw [show icD' = _ from w.icDec', hS1O0]; rfl
      have hPred' : decPredActive s' := by
        refine ⟨hS2V', by rw [show icDecode (cpuICache s'.1) = icD' from rfl, hIcD'Eq]; exact hHv,
          ?_⟩
        have hData := (w.stitchEqs.2.2 hDV1).2.2.1
        have hDecEq : v.dec = DecodeSpecs.rv32DecodeEval v.stitch.2.2.2.2.2.2.2.1 :=
          v.hLookup.2.2.2.1.trans (rv32Decode_eval_eq _)
        change (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval qget(icD'.fetchData))).ctrl.predBranched = 1#1
        rw [hIcD'Eq, ← hData, ← hDecEq]; exact hPr1
      exact
        { s2PcEq := fun _ => by rw [hS2Pc', hDecPcEq]; exact hLock.s2PcEq hS2
          s2MmuEq := hS2Mmu'
          s1PcEq := fun hNP' _ => absurd hPred' hNP'
          s1EmptyPcEq := fun hNP' _ => absurd hPred' hNP' }
    · have hIbFl1 : v.ibusFlush = 1#1 := by
        rw [v.hFetchDecomp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rcases bv1_cases v.arbOut.1.2.1 with hR0 | hR1
        · rw [hR0, bv1_or_zero] at hTake
          rw [w.jumpV, hR0, bv1_zero_or] at hJ1
          rw [hR0, hJ1, hTake, bv1_zero_or, bv1_one_and, bv1_one_or]
        · rw [hR1, bv1_one_or]
      have hDecPcEq : decSt'.decodePc = v.jumpOut.2.1 := by
        rw [show decSt'.decodePc = _ from w.decPc', hJ1, hTake]; rfl
      have hS2V' : ft'.s2Valid = 0#1 := by
        rw [w.ftAll.2.1, hIbFl1]; rcases bv1_cases v.s1OutRdy with h | h <;> simp [h]
      have hPcR' : ft'.pcReg = v.jumpOut.2.1 := by
        rw [w.ftAll.2.2.2.1, hJ1, bv1_or_one, bv1_or_one, w.pcSelVal, hJ1]; rfl
      refine ⟨fun h => absurd (hS2V'.symm.trans h) (by decide), hS2Mmu',
        fun _ hS1' => ?_, fun _ hS1' => ?_⟩
      · rcases bv1_cases v.s1OutRdy with hO0 | hO1
        · rw [w.ftAll.1, hO0, hIbFl1] at hS1'; simp at hS1'
        · rw [w.ftAll.1, hO1] at hS1'
          simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hS1'
          obtain ⟨hFH0, hIcH0⟩ := (bv1_and_eq_one_iff _ _).mp hS1'
          refine ⟨?_, by
            change ft'.pcReg = if ft'.s2Valid = 1#1 then decSt'.decodePc + 4#32 else decSt'.decodePc
            rw [hS2V', hPcR', hDecPcEq]; simp⟩
          rw [w.ftAll.2.2.2.2, hO1, hIcH0, hFH0]; simp
      · have hInc0' : ft'.inc = 0#1 := by
          rw [w.ftAll.2.2.2.2]
          rcases bv1_cases v.s1OutRdy with hO0 | hO1
          · rw [hO0, hJ1, bv1_or_one]; simp
          · rw [w.ftAll.1, hO1] at hS1'
            simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hS1'
            rcases bv1_cases (BitVec.ofBool (v.fIn.1 == 0#1)) with ha0 | ha1
            · simp [hO1, ha0]
            · rw [ha1, bv1_and_one] at hS1'; simp [hO1, ha1, hS1']
        change (if ft'.inc = 1#1 then ft'.pcReg + 4#32 else ft'.pcReg) =
          if ft'.s2Valid = 1#1 then decSt'.decodePc + 4#32 else decSt'.decodePc
        rw [hInc0', hS2V', hPcR', hDecPcEq]

/-! ## 5. `SpecDecodeBoundInv` & Stage-PC Provenance Preservation -/

private theorem stageRegsNext_pc_projs (ps : StageRegs.PipeStagesState.interp)
    (a : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hWE : a.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let sr := StageRegs.PipeStagesStateRec.ofQ ps
    let sr' := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn ps (0#1, a, dp, ())).1
    sr'.ex.valid = (if (a.2.2.1 != 0#1) = true then
      BitVec.ofBool (a.2.2.2.2.1 == 0#1) &&& sr.ex.valid else a.1 &&& a.2.1) ∧
    (a.2.2.1 = 0#1 → sr'.ex.pc = dp.1) ∧ (a.2.2.1 = 1#1 → sr'.ex.pc = sr.ex.pc) ∧
    sr'.mem.valid = (if (a.2.2.2.2.2.1 != 0#1) = true then
      BitVec.ofBool (a.2.2.2.2.2.2.2.1 == 0#1) &&& sr.mem.valid
      else sr.ex.valid &&& a.2.2.2.1) ∧
    (a.2.2.2.2.2.1 = 0#1 → sr'.mem.pc = sr.ex.pc) ∧
    (a.2.2.2.2.2.1 = 1#1 → sr'.mem.pc = sr.mem.pc ∧ sr'.mem.branchDo = sr.mem.branchDo) ∧
    sr'.wb.valid = (if (a.2.2.2.2.2.2.2.2.1 != 0#1) = true then
      BitVec.ofBool (a.2.2.2.2.2.2.2.2.2.1 == 0#1) &&& sr.wb.valid
      else sr.mem.valid &&& a.2.2.2.2.2.2.1) ∧
    (a.2.2.2.2.2.2.2.2.1 = 0#1 → sr'.wb.pc = sr.mem.pc) ∧
    (a.2.2.2.2.2.2.2.2.1 = 1#1 → sr'.wb.pc = sr.wb.pc) := by
  rcases ps with ⟨ex, mem, wb, ptw, ⟨⟩⟩
  rcases a with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  dsimp only at hWE; subst hWE
  dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
    StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ, StageRegs.MemStageRec.ofQ,
    StageRegs.WbStageRec.ofQ, StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
    StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.MemStage,
    StageRegs.MemStageRec.qtype, StageRegs.WbStage, StageRegs.WbStageRec.qtype,
    StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn,
    StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
    StageRegs.StageRegsStepInRec.qtype, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, fun h => by subst h; rfl, fun h => by subst h; rfl, ?_,
    fun h => by subst h; rfl, fun h => by subst h; exact ⟨rfl, rfl⟩, ?_,
    fun h => by subst h; simp only [show ((BitVec.ofBool (0#1 == 0#1) &&&
      BitVec.ofBool (0#1 == 0#1)) != 0#1) = true by decide, ↓reduceIte]; rfl,
    fun h => by subst h; simp only [show ((BitVec.ofBool (1#1 == 0#1) &&&
      BitVec.ofBool (0#1 == 0#1)) != 0#1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]; rfl⟩ <;>
  · rcases bv1_cases exS with rfl | rfl <;> rcases bv1_cases mS with rfl | rfl <;>
    rcases bv1_cases wS with rfl | rfl <;> simp
    all_goals rfl

private theorem specDecodeBoundInv_and_stagePcs_preserve
    {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost}
    (hFull : FullCoreInv img baseAddr s env g)
    (hFull' : FullCoreInv img baseAddr s' env' g')
    (hStep : CoreBusStep s env inp s' env')
    (hDecInImg : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧ IsBareMModeRv32imInst inst)
    (v : FetchStageViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1)
    (w : FetchStageWave123 v) :
    SpecDecodeBoundInv s' g' ∧
    (∀ w', g'.wbG = some w' →
      (∃ m, g.memG = some m ∧ w'.pc = m.pc) ∨ (∃ wb, g.wbG = some wb ∧ w'.pc = wb.pc)) ∧
    (∀ m', g'.memG = some m' →
      (∃ e, g.exG = some e ∧ m'.pc = e.pc ∧
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1)) ∨
      (∃ m, g.memG = some m ∧ m'.pc = m.pc)) ∧
    (∀ e', g'.exG = some e' →
      (e'.pc = (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc ∧
        (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 ∧
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1)) ∨
      (∃ e, g.exG = some e ∧ e'.pc = e.pc ∧
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1))) ∧
    (∀ m, g.memG = some m →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 →
      g'.exG = none ∧
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1 ∧
      (m.ctrl.isDiv = 0#1 →
        (∀ wb, g.wbG = some wb → wb.ctrl.memEn = 0#1) →
        g'.memG = none ∧ ∃ w', g'.wbG = some w' ∧ w'.pc = m.pc)) := by
  let decSt := Fetch.DecompStateRec.ofQ (cpuDecomp s.1)
  let icD := icDecode (cpuICache s.1)
  let stg := StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)
  let stg' := StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)
  have hArb := fourStageArb_props v.arbIn; rw [← v.hArbJmp.1] at hArb
  have hCodeEq : env'.codeMem = env.codeMem := by rw [hStep.2]; rfl
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hFull.pipe.bareMMode.excValidsZero
    rw [hE0, w.wbBus0]; simp
  let arbT : StageRegs.StageArbCtrl.interp :=
    (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
      v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
      v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
      v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
  have hStgVals := stageRegsNext_pc_projs (cpuStages s.1) arbT v.stgDp hWbExc0
  have hStgEq : stg' = StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn (cpuStages s.1) (0#1, arbT, v.stgDp, ())).1 := by
    dsimp only [stg']; rw [v.hStgIc.1, w.effRst0]
  rw [← hStgEq, v.hStgIc.2.1] at hStgVals
  have hNoBranchFlush : stg.mem.valid = 1#1 → stg.mem.branchDo = 1#1 →
      g'.exG = none ∧ (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1 ∧
      (v.wbCommit.2.1 = 0#1 → v.wbCommit.2.2.2.1 = 0#1 → stg.mem.ctrl.isDiv = 0#1 →
        g'.memG = none ∧ stg'.wb.valid = 1#1 ∧ stg'.wb.pc = stg.mem.pc) := by
    intro hMV1 hBD1
    have hMB1 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 1#1 := by
      change (stg.mem.valid &&& stg.mem.branchDo) = 1#1; rw [hMV1, hBD1]; decide
    have hDR1 : v.arbOut.1.2.1 = 1#1 := by rw [w.decRemEq, hMB1, bv1_or_one]
    have hER1 : v.arbOut.2.1.2.1 = 1#1 := by rw [w.exRemEq, hMB1, bv1_or_one]
    have hDM0 : v.arbOut.1.2.2.2.2.1 = 0#1 := by rw [hArb.2.2.2.2.2.2.2.2.2.1, hDR1]; simp
    have hEM0 : v.arbOut.2.1.2.2.2.2.1 = 0#1 := by rw [hArb.2.2.2.2.2.2.2.1, hER1]; simp
    have hExV0' : stg'.ex.valid = 0#1 := by
      rw [hStgVals.1]; dsimp only [arbT]
      rcases bv1_cases v.arbOut.2.1.2.2.2.1 with h | h <;> simp [h, hDM0, hER1]
    have hExNone' : g'.exG = none := by
      cases hEG' : g'.exG with
      | none => rfl
      | some _ =>
        have := hFull'.pipe.exPresence.mp (by simp [hEG']); rw [hExV0'] at this; cases this
    have hIbFl1 : v.ibusFlush = 1#1 := by
      rw [v.hFetchDecomp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hDR1, bv1_one_or]
    have hS2V0' : (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1 := by
      rw [w.ftAll.2.1, hIbFl1]; rcases bv1_cases v.s1OutRdy with h | h <;> simp [h]
    refine ⟨hExNone', hS2V0', fun hRd0 hWS0 hDiv0 => ?_⟩
    have hMDiv0 : v.arbIn.2.2.2.1.2.1 = 0#1 := by
      rw [v.hArbJmp.2.2.2.2.2.2.2.2.2.1]
      change (stg.mem.valid &&& (stg.mem.ctrl.isDiv &&& _)) = 0#1; rw [hDiv0]; simp
    have hMS0 : v.arbOut.2.2.1.2.2.2.1 = 0#1 := by rw [w.memStuckEq, hMDiv0, hWS0]; decide
    have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := w.memRemEq.trans hRd0
    have hMM1 : v.arbOut.2.2.1.2.2.2.2.1 = 1#1 := by rw [hArb.2.2.2.2.1, hMS0, hMR0]; decide
    have hMemV0' : stg'.mem.valid = 0#1 := by
      rw [hStgVals.2.2.2.1]; dsimp only [arbT]; rw [hMS0, hEM0]; simp
    have hMemNone' : g'.memG = none := by
      cases hMG' : g'.memG with
      | none => rfl
      | some _ =>
        have := hFull'.pipe.memPresence.mp (by simp [hMG']); rw [hMemV0'] at this; cases this
    have hWS0' : v.arbOut.2.2.2.1.2.2.2.1 = 0#1 := w.wbStuckEq.trans hWS0
    refine ⟨hMemNone', ?_, hStgVals.2.2.2.2.2.2.2.1 hWS0'⟩
    rw [hStgVals.2.2.2.2.2.2.1]; dsimp only [arbT]; rw [hWS0', hMV1, hMM1]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- SpecDecodeBoundInv s' g'
    intro m' hMG' hBD1'
    have hMV1' : stg'.mem.valid = 1#1 := hFull'.pipe.memPresence.mp (by simp [hMG'])
    have hMPc' : stg'.mem.pc = m'.pc := (hFull'.pipe.stageSpec.memSpec m' hMG').stageMatch.1
    rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
    · rw [hStgVals.2.2.2.1] at hMV1'; dsimp only [arbT] at hMV1'
      simp only [hMS0, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hMV1'
      obtain ⟨hExV1, hEM1⟩ := (bv1_and_eq_one_iff _ _).mp hMV1'
      obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hExV1)
      have hES0 : v.arbOut.2.1.2.2.2.1 = 0#1 := by
        rw [hArb.2.2.2.2.2.2.2.1] at hEM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).1)
      have hER0 : v.arbOut.2.1.2.1 = 0#1 := by
        rw [hArb.2.2.2.2.2.2.2.1] at hEM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).2)
      have hRd0 : v.wbCommit.2.1 = 0#1 := (bv1_or_eq_zero (w.exRemEq ▸ hER0)).1
      have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 :=
        (bv1_or_eq_zero (w.exRemEq ▸ hER0)).2
      have hDR0 : v.arbOut.1.2.1 = 0#1 := by rw [w.decRemEq, hRd0, hMB0]; decide
      have hNoMB : ¬(stg.mem.valid = 1#1 ∧ stg.mem.branchDo = 1#1) := fun ⟨h1, h2⟩ => by
        change (stg.mem.valid &&& stg.mem.branchDo) = 0#1 at hMB0
        rw [h1, h2] at hMB0; exact absurd hMB0 (by decide)
      have hDecEqBtfn : decSt.decodePc = btfnPredNextPc e.pc e.inst :=
        hFull.pipe.stageSpec.pcChain.exToDec e hEG hNoMB
      have hPcEq : m'.pc = e.pc :=
        hMPc'.symm.trans ((hStgVals.2.2.2.2.1 hMS0).trans
          (hFull.pipe.stageSpec.exSpec e hEG).stageMatch.1)
      have hInstEq : m'.inst = e.inst := by
        have hF1 := (hFull'.pipe.stageSpec.memSpec m' hMG').fetchedCode
        have hF2 := (hFull.pipe.stageSpec.exSpec e hEG).fetchedCode
        rw [hCodeEq, hPcEq] at hF1; exact hF1.symm.trans hF2
      have hBtfnEq : btfnPredNextPc m'.pc m'.inst = decSt.decodePc := by
        rw [hPcEq, hInstEq, hDecEqBtfn]
      have hEx'Pc : ∀ e', g'.exG = some e' → e'.pc = btfnPredNextPc m'.pc m'.inst := by
        intro e' hEG'
        rw [hBtfnEq, ← (hFull'.pipe.stageSpec.exSpec e' hEG').stageMatch.1]; exact hStgVals.2.1 hES0
      refine ⟨hEx'Pc, fun hS2' => ?_⟩
      have hIbFl0 : v.ibusFlush = 0#1 := by
        rw [w.ftAll.2.1] at hS2'
        rcases bv1_cases v.ibusFlush with h0 | h1; exact h0
        rcases bv1_cases v.s1OutRdy with s0 | s0 <;> simp [h1, s0] at hS2'
      cases hEG' : g'.exG with
      | none =>
        have hExV0' : stg'.ex.valid = 0#1 := by
          rcases bv1_cases stg'.ex.valid with h0 | h1; exact h0
          have := hFull'.pipe.exPresence.mpr h1; simp [hEG'] at this
        rw [hStgVals.1] at hExV0'; dsimp only [arbT] at hExV0'
        simp only [hES0, show (0#1 != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hExV0'
        have hFire0 : v.arbOut.1.2.2.2.2.2.1 = 0#1 := by
          rw [hArb.2.2.2.2.2.2.2.2.2.2.1, v.hArbJmp.2.2.2.1]; exact hExV0'
        have hJmpCond0 : (v.jumpOut.1 &&&
            (BitVec.ofBool (v.arbOut.1.2.2.2.1 == 0#1) ||| v.arbOut.1.2.1)) = 0#1 := by
          rw [w.jumpV, hDR0, bv1_zero_or, bv1_or_zero]
          rw [v.hFetchDecomp.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hIbFl0
          exact (bv1_or_eq_zero (bv1_or_eq_zero hIbFl0).2).1
        rw [w.decPc', hJmpCond0, hFire0]; simp [hBtfnEq, decSt]
      | some e' =>
        have hExV1' : stg'.ex.valid = 1#1 := hFull'.pipe.exPresence.mp (by simp [hEG'])
        rw [hStgVals.1] at hExV1'; dsimp only [arbT] at hExV1'
        simp only [hES0, show (0#1 != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hExV1'
        obtain ⟨hDV1, hDM1⟩ := (bv1_and_eq_one_iff _ _).mp hExV1'
        have hDSt0 : v.arbOut.1.2.2.2.1 = 0#1 := by
          rw [hArb.2.2.2.2.2.2.2.2.2.1] at hDM1
          exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hDM1).1)
        have hDF0 : v.decFlushNext = 0#1 := by
          rw [v.hFetchDecomp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hDR0, hDSt0] at hIbFl0
          simpa [bv1_and_one] using (bv1_or_eq_zero (bv1_or_eq_zero hIbFl0).2).1
        have hJ0 : v.jumpOut.1 = 0#1 := by rw [w.jumpV, hDR0, hDF0]; decide
        have hFire1 : v.arbOut.1.2.2.2.2.2.1 = 1#1 := by
          rw [hArb.2.2.2.2.2.2.2.2.2.2.1, v.hArbJmp.2.2.2.1, hDV1, hDM1]; decide
        have hE'Pc : e'.pc = decSt.decodePc := (hEx'Pc e' hEG').trans hBtfnEq
        have hE'Inst : e'.inst = qget(icD.fetchData) := by
          have hF := (hFull'.pipe.stageSpec.exSpec e' hEG').fetchedCode
          obtain ⟨hS2, hHv⟩ := (bv1_and_eq_one_iff _ _).mp (w.stitchEqs.1 ▸ hDV1)
          rw [hCodeEq, hE'Pc] at hF; exact hF.symm.trans (hDecInImg hS2 hHv).2.1
        have hPr0 :
            (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e'.inst)).ctrl.predBranched
            = 0#1 := by
          rw [w.decFlnEq, hDV1, bv1_one_and] at hDF0
          have hData := (w.stitchEqs.2.2 hDV1).2.2.1
          have hDecEq : v.dec = DecodeSpecs.rv32DecodeEval v.stitch.2.2.2.2.2.2.2.1 :=
            v.hLookup.2.2.2.1.trans (rv32Decode_eval_eq _)
          change
            (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e'.inst)).ctrl.predBranched =
            0#1
          rw [hE'Inst, ← hData, ← hDecEq]; exact hDF0
        rw [w.decPc', hJ0, hFire1]; simp only [bv1_zero_and, show (0#1 != 0#1) = false by decide,
          show (1#1 != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte]
        unfold btfnPredNextPc; dsimp only; rw [hPr0, hE'Pc]; simp [decSt]
    · rw [hStgVals.2.2.2.1] at hMV1'; dsimp only [arbT] at hMV1'
      simp only [hMS1, show (1#1 != 0#1) = true by decide, ↓reduceIte] at hMV1'
      have hFl := hNoBranchFlush ((bv1_and_eq_one_iff _ _).mp hMV1').2
        ((hStgVals.2.2.2.2.2.1 hMS1).2.symm.trans hBD1')
      exact ⟨fun _ h => by simp [hFl.1] at h, fun h => absurd (hFl.2.1.symm.trans h) (by decide)⟩
  · -- wb' provenance
    intro w' hWG'
    have hWV1' : stg'.wb.valid = 1#1 := hFull'.pipe.wbPresence.mp (by simp [hWG'])
    have hWPc' : stg'.wb.pc = w'.pc := (hFull'.pipe.stageSpec.wbSpec w' hWG').pcMatch
    rw [hStgVals.2.2.2.2.2.2.1] at hWV1'; dsimp only [arbT] at hWV1'
    rcases bv1_cases v.arbOut.2.2.2.1.2.2.2.1 with hWS0 | hWS1
    · simp only [hWS0, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hWV1'
      obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp
        (hFull.pipe.memPresence.mpr ((bv1_and_eq_one_iff _ _).mp hWV1').1)
      exact Or.inl ⟨m, hMG, hWPc'.symm.trans ((hStgVals.2.2.2.2.2.2.2.1 hWS0).trans
        (hFull.pipe.stageSpec.memSpec m hMG).stageMatch.1)⟩
    · simp only [hWS1, show (1#1 != 0#1) = true by decide, ↓reduceIte] at hWV1'
      obtain ⟨wb, hWG⟩ := Option.isSome_iff_exists.mp
        (hFull.pipe.wbPresence.mpr ((bv1_and_eq_one_iff _ _).mp hWV1').2)
      exact Or.inr ⟨wb, hWG, hWPc'.symm.trans ((hStgVals.2.2.2.2.2.2.2.2 hWS1).trans
        (hFull.pipe.stageSpec.wbSpec wb hWG).pcMatch)⟩
  · -- mem' provenance
    intro m' hMG'
    have hMV1' : stg'.mem.valid = 1#1 := hFull'.pipe.memPresence.mp (by simp [hMG'])
    have hMPc' : stg'.mem.pc = m'.pc := (hFull'.pipe.stageSpec.memSpec m' hMG').stageMatch.1
    rw [hStgVals.2.2.2.1] at hMV1'; dsimp only [arbT] at hMV1'
    rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
    · simp only [hMS0, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hMV1'
      obtain ⟨hExV1, hEM1⟩ := (bv1_and_eq_one_iff _ _).mp hMV1'
      obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hExV1)
      have hER0 : v.arbOut.2.1.2.1 = 0#1 := by
        rw [hArb.2.2.2.2.2.2.2.1] at hEM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).2)
      have hMB0 := (bv1_or_eq_zero (w.exRemEq ▸ hER0)).2
      exact Or.inl ⟨e, hEG, hMPc'.symm.trans ((hStgVals.2.2.2.2.1 hMS0).trans
        (hFull.pipe.stageSpec.exSpec e hEG).stageMatch.1), fun hM1 => by
        change (stg.mem.valid &&& stg.mem.branchDo) = 0#1 at hMB0
        rw [hM1, bv1_one_and] at hMB0; exact hMB0⟩
    · simp only [hMS1, show (1#1 != 0#1) = true by decide, ↓reduceIte] at hMV1'
      obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp
        (hFull.pipe.memPresence.mpr ((bv1_and_eq_one_iff _ _).mp hMV1').2)
      exact Or.inr ⟨m, hMG, hMPc'.symm.trans ((hStgVals.2.2.2.2.2.1 hMS1).1.trans
        (hFull.pipe.stageSpec.memSpec m hMG).stageMatch.1)⟩
  · -- ex' provenance
    intro e' hEG'
    have hExV1' : stg'.ex.valid = 1#1 := hFull'.pipe.exPresence.mp (by simp [hEG'])
    have hExPc' : stg'.ex.pc = e'.pc := (hFull'.pipe.stageSpec.exSpec e' hEG').stageMatch.1
    rw [hStgVals.1] at hExV1'; dsimp only [arbT] at hExV1'
    rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
    · simp only [hES0, show (0#1 != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hExV1'
      obtain ⟨hDV1, hDM1⟩ := (bv1_and_eq_one_iff _ _).mp hExV1'
      obtain ⟨hS2, hHv⟩ := (bv1_and_eq_one_iff _ _).mp (w.stitchEqs.1 ▸ hDV1)
      have hDR0 : v.arbOut.1.2.1 = 0#1 := by
        rw [hArb.2.2.2.2.2.2.2.2.2.1] at hDM1
        exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hDM1).2)
      have hMB0 := (bv1_or_eq_zero (w.decRemEq ▸ hDR0)).2
      exact Or.inl ⟨hExPc'.symm.trans (hStgVals.2.1 hES0), hS2, hHv, fun hM1 => by
        change (stg.mem.valid &&& stg.mem.branchDo) = 0#1 at hMB0
        rw [hM1, bv1_one_and] at hMB0; exact hMB0⟩
    · simp only [hES1, show (1#1 != 0#1) = true by decide, ↓reduceIte] at hExV1'
      obtain ⟨hER0, hExV1⟩ := (bv1_and_eq_one_iff _ _).mp hExV1'
      have hER0' : v.arbOut.2.1.2.1 = 0#1 := beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp hER0)
      have hMB0 := (bv1_or_eq_zero (w.exRemEq ▸ hER0')).2
      obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hExV1)
      exact Or.inr ⟨e, hEG, hExPc'.symm.trans ((hStgVals.2.2.1 hES1).trans
        (hFull.pipe.stageSpec.exSpec e hEG).stageMatch.1), fun hM1 => by
        change (stg.mem.valid &&& stg.mem.branchDo) = 0#1 at hMB0
        rw [hM1, bv1_one_and] at hMB0; exact hMB0⟩
  · -- mem.branchDo = 1 flush & non-memory wb advance
    intro m hMG hBD1
    have hFl := hNoBranchFlush (hFull.pipe.memPresence.mp (by simp [hMG])) hBD1
    refine ⟨hFl.1, hFl.2.1, fun hDiv0 hWbNoMem => ?_⟩
    have hMDiv0 : stg.mem.ctrl.isDiv = 0#1 :=
      (hFull.pipe.stageSpec.memSpec m hMG).stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hDiv0
    have hWbStRd0 : v.wbCommit.2.1 = 0#1 ∧ v.wbCommit.2.2.2.1 = 0#1 := by
      have hPtwW0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := hFull.pipe.bareMMode.ptwShareZero.2
      cases hWG : g.wbG with
      | none =>
        have hW0 : (cpuStages s.1).2.2.1.1 = 0#1 := by
          rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1; exact h0
          have := hFull.pipe.wbPresence.mpr h1; simp [hWG] at this
        rw [v.hLookup.2.2.2.2.2]; exact ⟨((wbCommit_eval_props _).2.1 hW0).1,
          ((wbCommit_eval_props _).2.1 hW0).2.2 hPtwW0⟩
      | some wb =>
        have hEn0 : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1 :=
          (hFull.pipe.stageSpec.wbSpec wb hWG).ctrlMatch.2.2.2.1.trans (hWbNoMem wb hWG)
        rw [v.hLookup.2.2.2.2.2]
        exact ⟨((wbCommit_eval_props _).2.2.1 hEn0).1,
          ((wbCommit_eval_props _).2.2.1 hEn0).2.2 hPtwW0⟩
    obtain ⟨hMemNone', hWV1', hWPc'⟩ := hFl.2.2 hWbStRd0.1 hWbStRd0.2 hMDiv0
    obtain ⟨w', hWG'⟩ := Option.isSome_iff_exists.mp (hFull'.pipe.wbPresence.mpr hWV1')
    exact ⟨hMemNone', w', hWG',
      (hFull'.pipe.stageSpec.wbSpec w' hWG').pcMatch.symm.trans
        (hWPc'.trans (hFull.pipe.stageSpec.memSpec m hMG).stageMatch.1)⟩

/-- Bundled 1-step preservation of `FetchPcLockstepInv`, `SpecDecodeBoundInv`, and stage-PC
provenance directly over `CoreBusStep`. -/
theorem fetchLockstep_and_specBound_preserve
    {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost}
    (hFull : FullCoreInv img baseAddr s env g)
    (hFull' : FullCoreInv img baseAddr s' env' g')
    (hLock : FetchPcLockstepInv s)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hDecInImg : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧ IsBareMModeRv32imInst inst)
    (hBtfnAl : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      (btfnPredNextPc (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
        qget((icDecode (cpuICache s.1)) .fetchData)).extractLsb' 0 2 = 0#2) :
    FetchPcLockstepInv s' ∧
    SpecDecodeBoundInv s' g' ∧
    (∀ w', g'.wbG = some w' →
      (∃ m, g.memG = some m ∧ w'.pc = m.pc) ∨ (∃ wb, g.wbG = some wb ∧ w'.pc = wb.pc)) ∧
    (∀ m', g'.memG = some m' →
      (∃ e, g.exG = some e ∧ m'.pc = e.pc ∧
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1)) ∨
      (∃ m, g.memG = some m ∧ m'.pc = m.pc)) ∧
    (∀ e', g'.exG = some e' →
      (e'.pc = (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc ∧
        (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 ∧
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1)) ∨
      (∃ e, g.exG = some e ∧ e'.pc = e.pc ∧
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1))) ∧
    (∀ m, g.memG = some m →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 →
      g'.exG = none ∧
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1 ∧
      (m.ctrl.isDiv = 0#1 →
        (∀ wb, g.wbG = some wb → wb.ctrl.memEn = 0#1) →
        g'.memG = none ∧ ∃ w', g'.wbG = some w' ∧ w'.pc = m.pc)) := by
  let effIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  obtain ⟨v0⟩ := stepCpuAclk_fetchStageView s.1 effIn
  have v : FetchStageViewAt s.1 effIn s'.1 := hStep.1.1 ▸ v0
  have w := fetchStageView_wave123 hFull hNoRst hDbgIdle hDecInImg hBtfnAl v
  exact ⟨fetchPcLockstepInv_preserve hLock v w,
    specDecodeBoundInv_and_stagePcs_preserve hFull hFull' hStep hDecInImg v w⟩

/-! ## 6. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.fetchLockstep_and_specBound_preserve'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fetchLockstep_and_specBound_preserve

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

end
