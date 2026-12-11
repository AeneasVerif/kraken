/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeAuxPreserve
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Baochip-1x Whole-Chip-to-Core Trace Extraction & M2 Crossbar Coupling
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ChipTraceSpec`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) whole-chip-to-core extraction and M2 fabric coupling specifications
reusable by both Milestone 3 (`Baochip1xRefinesKraken`) and Milestone 4 (`Bao1xEndToEnd`) without
pulling `Kraken.*` into M4's public TCB:

1. **Whole-SoC Reset & `debugResetSync` Preservation**
   (`qCsrSubsys_vexReset_zero_and_debugResetSync_preserved`,
    `qCramAxiSoc_vexReset_zero_and_debugResetSync_preserved`):
   Proves `socOut.vexReset = 0#1`, `socOut.vexDebugReset = 0#1`, and `debugResetSync = (0#1, 0#1)`
   preservation under `rst = 0#1`, `jtagTrstN = 1#1`, `debugResetOut = 0#1`.
2. **Whole-Chip-to-Core Single-Cycle Extraction (`quartzChipClosedRun_extract_vexStep`):**
   Extracts `Core.qVexRiscvCore.stepFn`, `CacheRams16Step`, exact 0-cycle Port-E1 IBus pass-through,
   and clean core reset/JTAG pins from `QuartzChipClosedRun` + `Bao1xCleanPinSchedule`.
3. **Crossbar DBus Port Coupling (`ChipM2FabricCoupled`) & Live `FabricM2` Grounding:**
   - `baochip1x_idle_fabric_step_coupled`: proves non-vacuity on live crossbar-idle / no-DBus cycles
     via `qAxiCrossbar_{rd,wr}_m2Idle_preserved` and `baochip1x_step_core_and_m2`.
   - `baochip1x_m2_resp_forward_bridge`: proves live M2 read/write response forwarding matches
     `env.dbusAxiRsp` via `baochip1x_m2_{r,b}Resp_forward`.
   - `quartzChipClosedRun_to_vexCoreBusStep`: lifts `QuartzChipClosedRun` + `ChipM2FabricCoupled`
     + `Bao1xCleanChipEntry` directly into a `VexCoreBusStep` trace with `DebugAclkIdle` and
     `debugResetSync` preservation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18

/-! ## 1. Whole-SoC `vexReset`, `vexDebugReset`, and `debugResetSync` Preservation -/

/-- `qCsrSubsys.stepFn` emits `vexReset = 0#1` and preserves `debugResetSync = (0#1, 0#1, ())`
whenever `tickAclk = 1#1`, `rst = 0#1`, `debugResetOut = 0#1`, and `debugResetSync` starts idle. -/
theorem qCsrSubsys_vexReset_zero_and_debugResetSync_preserved
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp)
    (hAclk : qget(inp.ticks.tickAclk) = 1#1)
    (hRst : qget(inp.rst) = 0#1)
    (hDbgOut : qget(inp.debugResetOut) = 0#1)
    (hSync : qget(st.debugResetSync) = (0#1, 0#1, ())) :
    let res := qCsrSubsys.stepFn st inp
    qget(res.2 .vexReset) = 0#1 ∧
    qget(res.1 .debugResetSync) = (0#1, 0#1, ()) := by
  rcases st with ⟨br, irqs, mb, tt, tm, d11, cu, isl, rstat, dbgSync, wt, ⟨⟩⟩
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqB, mbS, cuS, trim, dbgOut, idleM, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hAclk hRst hDbgOut hSync
  subst hAclk; subst hRst; subst hDbgOut; subst hSync
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize (Mailbox.mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize (TicktimerSusres.ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize (Timers.qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (Timers.qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (CoreUser.qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [qDebugResetSync, mkSeq, stepDebugResetSync, qClockGate,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  exact ⟨rfl, rfl⟩

/-- `qCramAxiSoc.stepFn` emits `vexReset = 0#1`, `vexDebugReset = 0#1`, and preserves
`csrSubsys.debugResetSync = (0#1, 0#1, ())` whenever `tickAclkPos = 1#1`, `rst = 0#1`,
`jtagTrstN = 1#1`, `debugResetOut = 0#1`, and `debugResetSync` starts idle. -/
theorem qCramAxiSoc_vexReset_zero_and_debugResetSync_preserved
    (soc : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (hPos : qget(inp.ticks.tickAclkPos) = 1#1)
    (hRst : qget(inp.rst) = 0#1)
    (hTrst : qget(inp.jtagTrstN) = 1#1)
    (hDbgOut : qget(inp.debugResetOut) = 0#1)
    (hSync : qget(soc.csrSubsys.debugResetSync) = (0#1, 0#1, ())) :
    let res := qCramAxiSoc.stepFn soc inp
    qget(res.2 .vexReset) = 0#1 ∧
    qget(res.2 .vexDebugReset) = 0#1 ∧
    qget(res.1 .csrSubsys.debugResetSync) = (0#1, 0#1, ()) := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst, jTrst, dAw, dW, dBr, dAr, dRr, pRsp, m2W, m2R,
    irqs, eMb, cuE, trim, dbgOut, idleE, mbSr, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hPos hRst hTrst hDbgOut
  subst hPos; subst hRst; subst hTrst; subst hDbgOut
  have hFactor :
      ∃ csrIn : CsrSubsysIn.qtype.interp,
        qget(csrIn.ticks.tickAclk) = 1#1 ∧
        qget(csrIn.rst) = 0#1 ∧
        qget(csrIn.debugResetOut) = 0#1 ∧
        qget((qCramAxiSoc.stepFn soc
          ((1#1, tkAon, tkNeg, ()), 0#1, 1#1, dAw, dW, dBr, dAr, dRr, pRsp, m2W, m2R,
           irqs, eMb, cuE, trim, 0#1, idleE, mbSr, ())).2 .vexReset) =
          qget((qCsrSubsys.stepFn qget(soc.csrSubsys) csrIn).2 .vexReset) ∧
        qget((qCramAxiSoc.stepFn soc
          ((1#1, tkAon, tkNeg, ()), 0#1, 1#1, dAw, dW, dBr, dAr, dRr, pRsp, m2W, m2R,
           irqs, eMb, cuE, trim, 0#1, idleE, mbSr, ())).2 .vexDebugReset) = 0#1 ∧
        qget((qCramAxiSoc.stepFn soc
          ((1#1, tkAon, tkNeg, ()), 0#1, 1#1, dAw, dW, dBr, dAr, dRr, pRsp, m2W, m2R,
           irqs, eMb, cuE, trim, 0#1, idleE, mbSr, ())).1 .csrSubsys) =
          (qCsrSubsys.stepFn qget(soc.csrSubsys) csrIn).1 := by
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
    generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
    generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
    generalize (SramWrappers.qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
    generalize (SramWrappers.qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
    generalize (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = brFn
    generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨csrIn, hA, hR, hD, hVexRst, hDbgRst, hCsrSt⟩ := hFactor
  have hCsr := qCsrSubsys_vexReset_zero_and_debugResetSync_preserved
    qget(soc.csrSubsys) csrIn hA hR hD hSync
  refine ⟨hVexRst.trans hCsr.1, hDbgRst, ?_⟩
  have hLift : ∀ (s1 : CramAxiSocState.interp) (c1 : CsrSubsysState.interp),
      qget(s1.csrSubsys) = c1 → qget(c1.debugResetSync) = (0#1, 0#1, ()) →
      qget(s1.csrSubsys.debugResetSync) = (0#1, 0#1, ()) := by
    intro s1 c1 hEq hS; subst hEq; exact hS
  exact hLift _ _ hCsrSt hCsr.2

/-- `qCramAxiSoc.stepFn` emits `vexDebugReset = 0#1` whenever `jtagTrstN = 1#1`. -/
private theorem qCramAxiSoc_vexDebugReset_zero
    (soc : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (hTrst : qget(inp.jtagTrstN) = 1#1) :
    qget((qCramAxiSoc.stepFn soc inp).2 .vexDebugReset) = 0#1 := by
  rcases inp with ⟨ticks, rst, jTrst, dAw, dW, dBr, dAr, dRr, pRsp, m2W, m2R,
    irqs, eMb, cuE, trim, dbgOut, idleE, mbSr, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTrst
  subst hTrst
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  repeat rw [FastWf.bindQFns_interp]
  generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
  generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
  generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
  generalize (SramWrappers.qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
  generalize (SramWrappers.qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
  generalize (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = brFn
  generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  rfl

set_option maxRecDepth 200000 in
private theorem baochip1x_step_soc_eq
    (s : Baochip1xState.interp) (e : Baochip1xSiliconWrapIn.interp)
    (hTk : qget(e.ticks) = ClockTicks5.allActive) (hS : qget(e.testSe) = 0#1)
    (hCa : qget(e.func.cacheSramExt.cmAtpg) = 0#1) :
    qget((qBaochip1xSiliconWrap.stepFn s e).1 .soc) =
    (qCramAxiSoc.stepFn qget(s.soc)
      (socInOfBaochip1x s ClockTicks5.allActive qget(e.func))).1 := by
  rcases s with ⟨vexSt, sramSt, socSt, ⟨⟩⟩
  rcases e with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
    ⟨aclk, trm, cB, cA, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩, mExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTk hS hCa
  subst hTk; subst hS; subst hCa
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
  change qget((qBaochip1xSiliconWrap.stepFn st0 (ClockTicks5.allActive, 0#1, inp0, ())).1 .soc) =
    (qCramAxiSoc.stepFn qget(st0.soc) (socInOfBaochip1x st0 ClockTicks5.allActive inp0)).1
  rw [qBaochip1xSiliconWrap_functional_transparent, qBaochip1x_stepFn_eq]
  dsimp only [baochip1xCoreStepFn]
  erw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
       FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [socInOfBaochip1x, st0, inp0, QSeqModule.stepFn, combEval]
  generalize (DbusAxi.dbusAxiFullOut.body QType.interp QType.interpFn).interp = fAxi
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbg
  generalize (qCramAxiSoc.step QType.interp QType.interpFn).interp = fSoc
  generalize (Core.qVexRiscvCore.step QType.interp QType.interpFn).interp = fVex
  generalize (stepVexCacheSramsFn QType.interp QType.interpFn).interp = fSram
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, mkSocInFromMoore, ClockTicks5.allActive,
    QVec.getD, QVec.replicate, QVec.modify]
  rfl

/-- Single-step whole-chip extraction of `vexIn.rst = 0#1`, `vexIn.debugReset = 0#1`,
`vexIn.ticks.tickAclkPos = 1#1`, JTAG pins idle, and `debugResetSync` preservation. -/
theorem baochip1x_step_vex_clean_pins
    (st : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) (hClean : Bao1xCleanPins wInp) :
    let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
    let res := qBaochip1xSiliconWrap.stepFn st effIn
    let vexIn := vexInOfBaochip1x st effIn
    feedRamsToVexCore rams.cache vexIn = vexIn ∧
    qget(vexIn.ticks.tickAclkPos) = 1#1 ∧
    qget(vexIn.jtag.tms) = 0#1 ∧
    qget(vexIn.jtag.tdi) = 0#1 ∧
    qget(vexIn.debugReset) = 0#1 ∧
    (qget(st.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) →
     DebugAclkIdle qget(st.vexCore.debugAclk) →
     qget(vexIn.rst) = 0#1 ∧
     qget(res.1 .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ())) := by
  extract_lets effIn res vexIn
  rcases hClean with ⟨⟨hSe, _, _, hCB, hCA, _, _, _⟩, hTks, hRst, hTrst, hTms, hTdi, _⟩
  have hEffTks : qget(effIn.ticks) = ClockTicks5.allActive := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hTks
  have hEffSe : qget(effIn.testSe) = 0#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hSe
  have hEffCa : qget(effIn.func.cacheSramExt.cmAtpg) = 0#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, ⟨aclk, trm, cB, cA, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hCA
  have hEffRst : qget(effIn.func.rst) = 0#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hRst
  have hEffTrst : qget(effIn.func.jtagTrstN) = 1#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hTrst
  have hEffTms : qget(effIn.func.jtag.tms) = 0#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hTms
  have hEffTdi : qget(effIn.func.jtag.tdi) = 0#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hTdi
  have hFeedId : feedRamsToVexCore rams.cache vexIn = vexIn := by
    change feedRamsToVexCore rams.cache (vexInOfBaochip1x st effIn) = vexInOfBaochip1x st effIn
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, ⟨aclk, trm, cB, cA, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩, mExt, ⟨⟩⟩, ⟨⟩⟩
    dsimp only [effIn, feedChipRams18, feedChipRams18In, feedRamsToCacheSramExt,
      feedChipBusEnv, feedChipBusEnvIn, vexInOfBaochip1x, mkVexInFromSocOut,
      feedRamsToVexCore, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  have hVexTick : qget(vexIn.ticks.tickAclkPos) = 1#1 := by
    change qget((mkVexInFromSocOut qget(effIn.ticks) qget(effIn.func)
      qget(effIn.func.cacheSramExt)
      (qCramAxiSoc.stepFn qget(st.soc)
        (socInOfBaochip1x st qget(effIn.ticks) qget(effIn.func))).2) .ticks.tickAclkPos) = 1#1
    rw [hEffTks]; rfl
  have hVexTms : qget(vexIn.jtag.tms) = 0#1 := hEffTms
  have hVexTdi : qget(vexIn.jtag.tdi) = 0#1 := hEffTdi
  let socIn := socInOfBaochip1x st qget(effIn.ticks) qget(effIn.func)
  let socRes := qCramAxiSoc.stepFn qget(st.soc) socIn
  have hSocPos : qget(socIn.ticks.tickAclkPos) = 1#1 := by
    change qget((mkSocInFromMoore qget(st.vexCore.cpuAclk)
      (combEval DbusAxi.dbusAxiFullOut qget(st.vexCore.cpuAclk.dbusAxi))
      (combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk))
      qget(effIn.ticks) qget(effIn.func)) .ticks.tickAclkPos) = 1#1
    rw [hEffTks]; rfl
  have hSocRst : qget(socIn.rst) = 0#1 := hEffRst
  have hSocTrst : qget(socIn.jtagTrstN) = 1#1 := hEffTrst
  have hDbgRstZero : qget(socRes.2 .vexDebugReset) = 0#1 :=
    qCramAxiSoc_vexDebugReset_zero qget(st.soc) socIn hSocTrst
  refine ⟨hFeedId, hVexTick, hVexTms, hVexTdi, hDbgRstZero, ?_⟩
  intro hSync hDbgIdle
  have hDbgOut : qget(socIn.debugResetOut) = 0#1 :=
    (debugAclkMooreOut_quiescent qget(st.vexCore.debugAclk) hDbgIdle).2.1
  have hSocSync := qCramAxiSoc_vexReset_zero_and_debugResetSync_preserved
    qget(st.soc) socIn hSocPos hSocRst hSocTrst hDbgOut hSync
  have hResSoc : qget(res.1 .soc) = socRes.1 := by
    have h := baochip1x_step_soc_eq st effIn hEffTks hEffSe hEffCa
    simpa only [res, socRes, socIn, hEffTks] using h
  refine ⟨hSocSync.1, ?_⟩
  have hLift : ∀ (s1 : Baochip1xState.interp) (so1 : CramAxiSocState.interp),
      qget(s1.soc) = so1 → qget(so1.csrSubsys.debugResetSync) = (0#1, 0#1, ()) →
      qget(s1.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) := by
    intro s1 so1 hEq hS; subst hEq; exact hS
  exact hLift _ _ hResSoc hSocSync.2.2

/-! ## 2. Whole-Chip-to-Core Extraction on `QuartzChipClosedRun` -/

/-- **Whole-Chip-to-Core Single-Cycle Extraction (`quartzChipClosedRun_extract_vexStep`):**
On any `QuartzChipClosedRun q0 inputs ramTrace envTrace k` with `Bao1xCleanPinSchedule inputs k`,
every cycle `t < k` extracts:
1. `feedRamsToVexCore (ramTrace t).cache vexIn = vexIn`,
2. Exact `Core.qVexRiscvCore.stepFn` next-state transition,
3. Exact `16`-macro `CacheRams16Step` driven by `projCmdsFromCoreOut`,
4. Exact 0-cycle Port-E1 IBus pass-through (`vexIn.ibusRsp = (envTrace t).ibusRsp`),
5. Exact clean `tickAclkPos = 1#1`, `debugReset = 0#1`, JTAG idle (`tms = tdi = 0#1`),
6. Exact `vexIn.rst = 0#1` and `debugResetSync` preservation under `DebugAclkIdle`. -/
theorem quartzChipClosedRun_extract_vexStep
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat)
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace k)
    (hPins : Bao1xCleanPinSchedule inputs k)
    (t : Nat) (ht : t < k) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let st := fun j => qBaochip1xSiliconWrap.stateAt q0 effIn j
    let vexIn := vexInOfBaochip1x (st t) (effIn t)
    let vexRes := Core.qVexRiscvCore.stepFn qget((st t) .vexCore) vexIn
    feedRamsToVexCore (ramTrace t).cache vexIn = vexIn ∧
    qget((st (t + 1)) .vexCore) = vexRes.1 ∧
    CacheRams16Step (projCmdsFromCoreOut vexRes.2) (ramTrace t).cache (ramTrace (t + 1)).cache ∧
    qget(vexIn.ibusRsp) = (envTrace t).ibusRsp ∧
    qget(vexIn.ticks.tickAclkPos) = 1#1 ∧
    qget(vexIn.debugReset) = 0#1 ∧
    qget(vexIn.jtag.tms) = 0#1 ∧
    qget(vexIn.jtag.tdi) = 0#1 ∧
    (qget((st t) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) →
     DebugAclkIdle qget((st t) .vexCore.debugAclk) →
     qget(vexIn.rst) = 0#1 ∧
     qget((st (t + 1)) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ())) := by
  extract_lets effIn st vexIn vexRes
  have hStep := baochip1x_step_core_and_m2 (st t) (ramTrace t) (envTrace t) (inputs t) (hPins t ht)
  have hCleanPins :=
    baochip1x_step_vex_clean_pins (st t) (ramTrace t) (envTrace t) (inputs t) (hPins t ht)
  have hRunOut := (quartzChipClosedRun_iff_chipOut q0 inputs ramTrace envTrace k).mp hRun t ht
  have hCacheStep :
      CacheRams16Step (projCmdsFromCoreOut vexRes.2) (ramTrace t).cache (ramTrace (t + 1)).cache :=
    by
      have h1 := hRunOut.1.1
      change CacheRams16Step
        (projCmdsFromBaochip1xOut (qBaochip1xSiliconWrap.stepFn (st t) (effIn t)).2)
        (ramTrace t).cache (ramTrace (t + 1)).cache at h1
      rwa [hStep.2.2.1] at h1
  exact ⟨hCleanPins.1, hStep.2.1, hCacheStep, hStep.2.2.2.1, hCleanPins.2.1,
    hCleanPins.2.2.2.2.1, hCleanPins.2.2.1, hCleanPins.2.2.2.1, hCleanPins.2.2.2.2.2⟩

/-! ## 3. Crossbar DBus Port Coupling (`ChipM2FabricCoupled`) & Live `FabricM2` Grounding -/

/-- **Crossbar DBus Port Coupling (`ChipM2FabricCoupled`):**
Couples a closed-loop whole-chip `QuartzChipClosedRun q0 inputs ramTrace envTrace k` to an
effective core-interface bus environment sequence `coreEnv : Nat → Bao1xBusEnvState` across the
`754`-FF M2 `AxiCrossbar`:
- `initEq`: starts identically at `coreEnv 0 = envTrace 0`,
- `ibusSynced`: Port E1 (IBus) is 0-cycle synchronous at every cycle `t < k`,
- `coreStepEquiv`: at every cycle `t < k`, stepping `Core.qVexRiscvCore` with the live `AxiCrossbar`
  response `vexIn` equals stepping it with `feedVexCoreBusEnv (coreEnv t) vexIn`,
- `coreEnvStep`: `coreEnv` obeys `Bao1xBusEnvStep` on `busCmdOfCoreOut`,
- `finalMemEq`: at horizon `k`, logical external memory (`applyPendingDbusWrites`) under `coreEnv k`
  agrees with `envTrace k`. -/
structure ChipM2FabricCoupled
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace : Nat → Bao1xBusEnvState)
    (coreEnv : Nat → Bao1xBusEnvState)
    (k : Nat) : Prop where
  initEq : coreEnv 0 = envTrace 0
  ibusSynced : ∀ t < k,
    (coreEnv t).codeMem = (envTrace t).codeMem ∧
    (coreEnv t).burstActive = (envTrace t).burstActive ∧
    (coreEnv t).burstAddr = (envTrace t).burstAddr ∧
    (coreEnv t).beatIdx = (envTrace t).beatIdx
  coreStepEquiv : ∀ t < k,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let st := qBaochip1xSiliconWrap.stateAt q0 effIn t
    let vexIn := vexInOfBaochip1x st (effIn t)
    Core.qVexRiscvCore.stepFn qget(st.vexCore)
      (feedRamsToVexCore (ramTrace t).cache (feedVexCoreBusEnv (coreEnv t) vexIn)) =
    Core.qVexRiscvCore.stepFn qget(st.vexCore) vexIn
  coreEnvStep : ∀ t < k,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let st := qBaochip1xSiliconWrap.stateAt q0 effIn t
    let vexOut :=
      (Core.qVexRiscvCore.stepFn qget(st.vexCore) (vexInOfBaochip1x st (effIn t))).2
    Bao1xBusEnvStep (busCmdOfCoreOut vexOut) (coreEnv t) (coreEnv (t + 1))
  finalMemEq :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _stK := qBaochip1xSiliconWrap.stateAt q0 effIn k
    applyPendingDbusWrites (cpuDbusAxi qget(_stK.vexCore.cpuAclk)) (coreEnv k).extMem =
    applyPendingDbusWrites (cpuDbusAxi qget(_stK.vexCore.cpuAclk)) (envTrace k).extMem

private theorem bv1_or_one_l (x : BitVec 1) : (1#1 ||| x) = 1#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide

private theorem bv1_and_zero_l (x : BitVec 1) : (0#1 &&& x) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide

private theorem bv1_and_zero_r (x : BitVec 1) : (x &&& 0#1) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide

private theorem qeexpr_letE_step {tx t : QType} {nm : String}
    {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} :
    (QEExpr.letE nm a body).interp = (body a.interp).interp := rfl

private theorem stepFork2_idle (rst : BitVec 1)
    (eFA eFD eAR eDR : QExpr QType.interp QType.interpFn (.bits 1))
    (hFA : eFA.interp = 1#1) (hFD : eFD.interp = 1#1) :
    (DbusAxi.stepFork2 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var 0#1) eFA eFD eAR eDR).interp =
    (0#1, 0#1, eAR.interp &&& eDR.interp, 1#1, 1#1, ()) := by
  have hBase : ∀ (aR dR : BitVec 1),
      (DbusAxi.stepFork2 (var := QType.interp) (fn := QType.interpFn)
        (.var rst) (.var 0#1) (.var 1#1) (.var 1#1) (.var aR) (.var dR)).interp =
      (0#1, 0#1, aR &&& dR, 1#1, 1#1, ()) := by
    intro aR dR
    rcases bv1_cases rst with rfl | rfl <;>
    rcases bv1_cases aR with rfl | rfl <;>
    rcases bv1_cases dR with rfl | rfl <;>
    rfl
  have hEq : (DbusAxi.stepFork2 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var 0#1) eFA eFD eAR eDR).interp =
      (DbusAxi.stepFork2 (var := QType.interp) (fn := QType.interpFn)
        (.var rst) (.var 0#1) (.var eFA.interp) (.var eFD.interp)
        (.var eAR.interp) (.var eDR.interp)).interp := rfl
  rw [hEq, hFA, hFD]
  exact hBase eAR.interp eDR.interp

private theorem stepM2sPipe_congr_args
    (eR eV eRdy : QExpr QType.interp QType.interpFn (.bits 1))
    (eP : QExpr QType.interp QType.interpFn DbusCmdPayload)
    (eM : QExpr QType.interp QType.interpFn DbusCmdStage) :
    (DbusAxi.stepM2sPipe (var := QType.interp) (fn := QType.interpFn) eR eV eRdy eP eM).interp =
    (DbusAxi.stepM2sPipe (var := QType.interp) (fn := QType.interpFn)
      (.var eR.interp) (.var eV.interp) (.var eRdy.interp)
      (.var eP.interp) (.var eM.interp)).interp := rfl

private theorem stepS2mPipe_congr_args
    (eR eV eF eRdy : QExpr QType.interp QType.interpFn (.bits 1))
    (eP : QExpr QType.interp QType.interpFn DbusCmdPayload)
    (eM eS : QExpr QType.interp QType.interpFn DbusCmdStage) :
    (DbusAxi.stepS2mPipe (var := QType.interp) (fn := QType.interpFn)
      eR eV eF eRdy eP eM eS).interp =
    (DbusAxi.stepS2mPipe (var := QType.interp) (fn := QType.interpFn)
      (.var eR.interp) (.var eV.interp) (.var eF.interp) (.var eRdy.interp)
      (.var eP.interp) (.var eM.interp) (.var eS.interp)).interp := rfl

private theorem dbusAxiNext_idle_indep_ready
    (rst cmdV : BitVec 1) (cmdP : DbusCmdPayload.interp)
    (st : DbusAxiState.interp)
    (hS2m : qget(st.s2m.valid) = 0#1)
    (hForkA : qget(st.forkAddrEn) = 1#1) (hForkD : qget(st.forkDataEn) = 1#1)
    (awR1 wR1 arR1 awR2 wR2 arR2 : BitVec 1)
    (rResp : BitVec 2) (rData : BitVec 32) :
    DbusAxi.dbusAxiNext.eval (rst, (st, (cmdV, cmdP, awR1, wR1, 0#1, arR1, 0#1, rResp, rData, ())))
      =
    DbusAxi.dbusAxiNext.eval (rst, (st, (cmdV, cmdP, awR2, wR2, 0#1, arR2, 0#1, rResp, rData, ())))
    := by
  rcases st with ⟨m2s, ⟨s2mV, ⟨wr, addr, data, mask, sz, last, ⟨⟩⟩, ⟨⟩⟩, pend, inB, fA, fD, rsp, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hS2m hForkA hForkD
  subst hS2m; subst hForkA; subst hForkD
  have hStep : ∀ (aR wR rR : BitVec 1),
      (DbusAxi.dbusAxiNext.body QType.interp QType.interpFn).interp
        (rst, ((m2s, (0#1, (wr, addr, data, mask, sz, last, ()), ()), pend, inB, 1#1, 1#1, rsp, ()),
          (cmdV, cmdP, aR, wR, 0#1, rR, 0#1, rResp, rData, ()))) =
      (let m2sN := (DbusAxi.stepM2sPipe (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var cmdV) (.var 1#1) (.var cmdP) (.var m2s)).interp
       let s2mN := (DbusAxi.stepS2mPipe (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var cmdV) (.var 0#1) (.var 1#1) (.var cmdP) (.var m2s)
          (.var (0#1, (wr, addr, data, mask, sz, last, ()), ()))).interp
       (m2sN, s2mN, if (rst != 0#1) = true then 0#3 else pend,
        BitVec.ofBool (rst == 0#1) &&& inB, 1#1, 1#1,
        (0#1, BitVec.ofBool (BitVec.ofBool (rResp == AxiResp.okay.toQ) == 0#1), rData, ()), ())) :=
    by
      intro aR wR rR
      dsimp only [DbusAxi.dbusAxiNext, mkCombE, DbusAxi.dbusAxiNextBody, QFns.interp]
      repeat rw [qeexpr_letE_step]
      have hBind : ∀ (eFA eFD eAR eDR : QExpr QType.interp QType.interpFn (.bits 1))
          (_ : eFA.interp = 1#1) (_ : eFD.interp = 1#1)
          (b : Fork2StepOut.interp → QEExpr QType.interp QType.interpFn DbusAxiState),
          (QEExpr.bind "fk" (DbusAxi.stepFork2 (var := QType.interp) (fn := QType.interpFn)
            (.var rst) (.var 0#1) eFA eFD eAR eDR) b).interp =
          (b (0#1, 0#1, eAR.interp &&& eDR.interp, 1#1, 1#1, ())).interp := by
        intro eFA eFD eAR eDR hFA hFD b
        change (b _).interp = _
        rw [stepFork2_idle rst eFA eFD eAR eDR hFA hFD]
      dsimp only [QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QType.structGetAt]
      simp only [bv1_and_zero_l]
      rw [hBind _ _ _ _ rfl rfl]
      dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
        DbusAxiState, DbusAxiStateRec.qtype, DbusRsp, DbusRspRec.qtype, qStepUpDown,
        QExpr.btrue, QExpr.bfalse]
      rw [stepM2sPipe_congr_args, stepS2mPipe_congr_args]
      dsimp only [QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QType.structGetAt]
      simp only [quartz_simp, bv1_and_zero_l, bv1_and_zero_r, bv1_or_one_l,
        show ((0#1 : BitVec 1) = 1#1) ↔ False by decide, ↓reduceIte]
      rfl
  exact (hStep awR1 wR1 arR1).trans (hStep awR2 wR2 arR2).symm

private theorem bindQFns_congr {a b t1 t2 : QType}
    {f : QFns QType.interp QType.interpFn t1 t2}
    {body : (t1.interp → t2.interp) → QFns QType.interp QType.interpFn a b}
    {x1 x2 : a.interp}
    (h : ∀ g : t1.interp → t2.interp, (body g).interp x1 = (body g).interp x2) :
    (bindQFns f body).interp x1 = (bindQFns f body).interp x2 := by
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp]; exact h f.interp

private theorem bindQFns_elim {a b t1 t2 : QType}
    {f : QFns QType.interp QType.interpFn t1 t2}
    {body : (t1.interp → t2.interp) → QFns QType.interp QType.interpFn a b}
    {x : a.interp} {P : b.interp → Prop}
    (h : ∀ g : t1.interp → t2.interp, P ((body g).interp x)) :
    P ((bindQFns f body).interp x) := by
  rw [FastWf.bindQFns_interp]; exact h f.interp

private theorem qeexpr_bind_step {tx t : QType} {nm : String}
    {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} :
    (QEExpr.bind nm a body).interp = (body a.interp).interp := rfl

private theorem qeexpr_letE_congr {tx t : QType} {nm : String}
    {a : QExpr QType.interp QType.interpFn tx}
    {b1 b2 : tx.interp → QEExpr QType.interp QType.interpFn t}
    (h : ∀ x : tx.interp, (b1 x).interp = (b2 x).interp) :
    (QEExpr.letE nm a b1).interp = (QEExpr.letE nm a b2).interp :=
  h a.interp

private theorem qeexpr_bind_congr {tx t : QType} {nm : String}
    {a : QEExpr QType.interp QType.interpFn tx}
    {b1 b2 : tx.interp → QEExpr QType.interp QType.interpFn t}
    (h : ∀ x : tx.interp, (b1 x).interp = (b2 x).interp) :
    (QEExpr.bind nm a b1).interp = (QEExpr.bind nm a b2).interp :=
  h a.interp

private theorem qeexpr_letE_congr_eq {tx t : QType} {nm : String}
    {a1 a2 : QExpr QType.interp QType.interpFn tx}
    {b1 b2 : tx.interp → QEExpr QType.interp QType.interpFn t}
    (ha : a1.interp = a2.interp)
    (hb : ∀ x : tx.interp, (b1 x).interp = (b2 x).interp) :
    (QEExpr.letE nm a1 b1).interp = (QEExpr.letE nm a2 b2).interp := by
  change (b1 a1.interp).interp = (b2 a2.interp).interp
  rw [ha]; exact hb a2.interp

private def qeval {t : QType} (e : QEExpr QType.interp QType.interpFn t) : t.interp := e.interp

private theorem qeval_letE_step_both {tx t : QType} {nm : String}
    {a1 a2 : QExpr QType.interp QType.interpFn tx}
    {b1 b2 : tx.interp → QEExpr QType.interp QType.interpFn t}
    (h : qeval (b1 a1.interp) = qeval (b2 a2.interp)) :
    qeval (QEExpr.letE nm a1 b1) = qeval (QEExpr.letE nm a2 b2) := h

private theorem qeval_letE_congr_eq {tx t : QType} {nm : String}
    {a1 a2 : QExpr QType.interp QType.interpFn tx}
    {b1 b2 : tx.interp → QEExpr QType.interp QType.interpFn t}
    (ha : a1.interp = a2.interp)
    (hb : ∀ x : tx.interp, qeval (b1 x) = qeval (b2 x)) :
    qeval (QEExpr.letE nm a1 b1) = qeval (QEExpr.letE nm a2 b2) := by
  change (b1 a1.interp).interp = (b2 a2.interp).interp; rw [ha]; exact hb a2.interp

private theorem qeval_bind_congr_eq {tx t : QType} {nm : String}
    {a1 a2 : QEExpr QType.interp QType.interpFn tx}
    {b1 b2 : tx.interp → QEExpr QType.interp QType.interpFn t}
    (ha : qeval a1 = qeval a2)
    (hb : ∀ x : tx.interp, qeval (b1 x) = qeval (b2 x)) :
    qeval (QEExpr.bind nm a1 b1) = qeval (QEExpr.bind nm a2 b2) := by
  change (b1 a1.interp).interp = (b2 a2.interp).interp
  have ha' : a1.interp = a2.interp := ha
  rw [ha']; exact hb a2.interp

private theorem qeval_upd_congr_val {tx : QType} {p : QPath} {idx s v1 v2}
    (hv : v1.interp = v2.interp) :
    qeval (QEExpr.upd p idx s v1 : QEExpr QType.interp QType.interpFn (p.plug tx)) =
    qeval (QEExpr.upd p idx s v2 : QEExpr QType.interp QType.interpFn (p.plug tx)) := by
  change p.upd s.interp idx.interp (fun _ => v1.interp) =
    p.upd s.interp idx.interp (fun _ => v2.interp)
  rw [hv]

private theorem qeval_ret_congr {t : QType} {a1 a2 : QExpr QType.interp QType.interpFn t}
    (ha : a1.interp = a2.interp) :
    qeval (QEExpr.ret a1) = qeval (QEExpr.ret a2) := ha

private theorem qeval_eq_of_interp_eq {t : QType} {a1 a2 : QEExpr QType.interp QType.interpFn t}
    (h : a1.interp = a2.interp) : qeval a1 = qeval a2 := h

private theorem interp_eq_of_qeval_eq {t : QType} {a1 a2 : QEExpr QType.interp QType.interpFn t}
    (h : qeval a1 = qeval a2) : a1.interp = a2.interp := h

attribute [irreducible] qeval

local syntax "solve_qeval_congr" : tactic
local macro_rules
  | `(tactic| solve_qeval_congr) => `(tactic|
      first
      | rfl
      | (apply qeval_letE_congr_eq; · rfl; · intro _; solve_qeval_congr)
      | (apply qeval_bind_congr_eq; · solve_qeval_congr; · intro _; solve_qeval_congr)
      | (apply qeval_upd_congr_val; rfl)
      | (apply qeval_ret_congr; rfl)
      | (apply qeval_eq_of_interp_eq;
         dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
           QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]; rfl))

private theorem stepCpuAclk_dbusAxi_congr
    (cpu : Core.CpuAclkState.interp) (rst : BitVec 1) (resetVec extIrq : BitVec 32)
    (ibusRsp : IBusMemRspIn.interp) (d1 d2 : DBusAxiRspIn.interp)
    (sramRd : CacheSramRdIn.interp) (dbgM : Debug.DebugAclkMooreOut.interp) (tdo : BitVec 1)
    (hDbus : ∀ (cmdV : BitVec 1) (cmdP : DbusCmdPayload.interp),
      DbusAxi.dbusAxiNext.eval (rst, (qget(cpu.dbusAxi),
        (cmdV, cmdP, qget(d1.awReady), qget(d1.wReady), qget(d1.b.valid),
         qget(d1.arReady), qget(d1.r.valid), qget(d1.r.resp), qget(d1.r.data), ()))) =
      DbusAxi.dbusAxiNext.eval (rst, (qget(cpu.dbusAxi),
        (cmdV, cmdP, qget(d2.awReady), qget(d2.wReady), qget(d2.b.valid),
         qget(d2.arReady), qget(d2.r.valid), qget(d2.r.resp), qget(d2.r.data), ())))) :
    Core.combEval Core.stepCpuAclk
      (cpu, (rst, resetVec, extIrq, ibusRsp, d1, sramRd, dbgM, tdo, ())) =
    Core.combEval Core.stepCpuAclk
      (cpu, (rst, resetVec, extIrq, ibusRsp, d2, sramRd, dbgM, tdo, ())) := by
  dsimp only [Core.combEval, Core.stepCpuAclk]
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  apply bindQFns_congr; intro _
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  have hDbus' : ∀ (cmdV : BitVec 1) (cmdP : DbusCmdPayload.interp),
      (DbusAxi.dbusAxiNext.body QType.interp QType.interpFn).interp
        (rst, (qget(cpu.dbusAxi),
          (cmdV, cmdP, qget(d1.awReady), qget(d1.wReady), qget(d1.b.valid),
           qget(d1.arReady), qget(d1.r.valid), qget(d1.r.resp), qget(d1.r.data), ()))) =
      (DbusAxi.dbusAxiNext.body QType.interp QType.interpFn).interp
        (rst, (qget(cpu.dbusAxi),
          (cmdV, cmdP, qget(d2.awReady), qget(d2.wReady), qget(d2.b.valid),
           qget(d2.arReady), qget(d2.r.valid), qget(d2.r.resp), qget(d2.r.data), ()))) := hDbus
  clear hDbus
  revert hDbus'
  generalize (DbusAxi.dbusAxiNext.body QType.interp QType.interpFn).interp = f31
  intro hDbus
  dsimp only [QPath.get, QType.structGetAt] at hDbus
  change (QEExpr.letE _ _ _).interp = (QEExpr.letE _ _ _).interp
  apply interp_eq_of_qeval_eq
  apply qeval_letE_step_both
  apply qeval_letE_step_both
  apply qeval_letE_step_both
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  (apply qeval_letE_congr_eq; · rfl); intro _
  apply qeval_letE_step_both
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
  repeat (first
    | (apply qeval_letE_congr_eq; · rfl); intro _
    | (apply qeval_bind_congr_eq; · solve_qeval_congr); intro _)
  apply qeval_eq_of_interp_eq
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, DbusAxiIn, DbusAxiInRec.qtype]
  erw [hDbus]
  rfl

private theorem stepCpuAclk_out_dbusAxi
    (cpu : Core.CpuAclkState.interp) (inp : Core.CpuAclkIn.interp) :
    qget((Core.combEval Core.stepCpuAclk (cpu, inp)).2.1 .dbusAxi) =
    Core.combEval DbusAxi.dbusAxiFullOut qget(cpu.dbusAxi) := by
  dsimp only [Core.combEval, Core.stepCpuAclk]
  rw [FastWf.bindQFns_interp]
  generalize (DbusAxi.dbusAxiFullOut.body QType.interp QType.interpFn).interp = fFull
  let P : CpuAclkStepOut.interp → Prop :=
    fun o => qget(o.2.1 .dbusAxi) = fFull qget(cpu.dbusAxi)
  change P _
  repeat (apply bindQFns_elim; intro _)
  dsimp only [P, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    CpuAclkStepOut, CpuAclkStepOutRec.qtype, VexCoreOut, VexCoreOutRec.qtype]

private theorem qVexRiscvCore_dbusAxi_congr
    (st : Core.VexCoreState.interp) (inp1 inp2 : Core.VexCoreIn.interp)
    (hTicks : qget(inp1.ticks) = qget(inp2.ticks))
    (hRst : qget(inp1.rst) = qget(inp2.rst))
    (hDbgRst : qget(inp1.debugReset) = qget(inp2.debugReset))
    (hRVec : qget(inp1.externalResetVector) = qget(inp2.externalResetVector))
    (hIrq : qget(inp1.extIrq) = qget(inp2.extIrq))
    (hJtag : qget(inp1.jtag) = qget(inp2.jtag))
    (hIbus : qget(inp1.ibusRsp) = qget(inp2.ibusRsp))
    (hSram : qget(inp1.sramRd) = qget(inp2.sramRd))
    (hDbus : ∀ (cmdV : BitVec 1) (cmdP : DbusCmdPayload.interp),
      DbusAxi.dbusAxiNext.eval (qget(inp1.rst), (qget(st.cpuAclk.dbusAxi),
        (cmdV, cmdP, qget(inp1.dbusAxi.awReady), qget(inp1.dbusAxi.wReady),
         qget(inp1.dbusAxi.b.valid), qget(inp1.dbusAxi.arReady), qget(inp1.dbusAxi.r.valid),
         qget(inp1.dbusAxi.r.resp), qget(inp1.dbusAxi.r.data), ()))) =
      DbusAxi.dbusAxiNext.eval (qget(inp1.rst), (qget(st.cpuAclk.dbusAxi),
        (cmdV, cmdP, qget(inp2.dbusAxi.awReady), qget(inp2.dbusAxi.wReady),
         qget(inp2.dbusAxi.b.valid), qget(inp2.dbusAxi.arReady), qget(inp2.dbusAxi.r.valid),
         qget(inp2.dbusAxi.r.resp), qget(inp2.dbusAxi.r.data), ())))) :
    Core.qVexRiscvCore.stepFn st inp1 = Core.qVexRiscvCore.stepFn st inp2 := by
  rcases inp1 with ⟨t1, r1, dr1, rv1, iq1, jt1, ib1, db1, sr1, ⟨⟩⟩
  rcases inp2 with ⟨t2, r2, dr2, rv2, iq2, jt2, ib2, db2, sr2, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTicks hRst hDbgRst hRVec hIrq hJtag hIbus
  dsimp only [QPath.get, QType.structGetAt] at hSram hDbus
  subst hTicks; subst hRst; subst hDbgRst; subst hRVec; subst hIrq; subst hJtag; subst hIbus
  subst hSram
  have hCpu := stepCpuAclk_dbusAxi_congr qget(st.cpuAclk) r1 rv1 iq1 ib1 db1 db2 sr1
    (Core.combEval Debug.debugAclkMooreOut qget(st.debugAclk)) qget(st.jtagTckNeg.tdoReg) hDbus
  dsimp only [QSeqModule.stepFn, Core.qVexRiscvCore, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (Debug.stepDebugAclk.body QType.interp QType.interpFn).interp = fDbgA
  generalize (Debug.stepJtagTckPos.body QType.interp QType.interpFn).interp = fTckP
  generalize (Debug.stepJtagTckNeg.body QType.interp QType.interpFn).interp = fTckN
  dsimp only [Core.combEval] at hCpu
  revert hCpu
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbgM
  generalize (Core.stepCpuAclk.body QType.interp QType.interpFn).interp = fCpu
  intro hCpu
  dsimp only [QFns.interp]
  rw [qeexpr_letE_step, qeexpr_letE_step, qeexpr_letE_step, qeexpr_letE_step]
  rw [qeexpr_bind_step]
  apply qeexpr_letE_congr_eq
  · dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      CpuAclkIn, CpuAclkInRec.qtype]
    exact hCpu
  · intro _
    repeat (first
      | apply qeexpr_letE_congr; intro _
      | apply qeexpr_bind_congr; intro _
      | (apply qeexpr_letE_congr_eq; · rfl); intro _)
    rfl

set_option maxHeartbeats 400000 in
/-- **Live `FabricM2` Idle-Cycle Grounding Lemma (`baochip1x_idle_fabric_step_coupled`):**
Proves non-vacuity of `ChipM2FabricCoupled` directly on live `qBaochip1xSiliconWrap.stepFn` via
`qAxiCrossbar_{rd,wr}_m2Idle_preserved` and `baochip1x_step_core_and_m2`: on any crossbar-idle,
no-pending-DBus cycle, `CramAxiSocM2IdleInv` is preserved, `qVexRiscvCore.stepFn` under
`feedVexCoreBusEnv env vexIn` equals `qVexRiscvCore.stepFn` under live `vexIn`, AND
`env.step (busCmdOfCoreOut vexRes.2) = env.step (busCmdOfChipOut res.2)`. -/
theorem baochip1x_idle_fabric_step_coupled
    (st : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp)
    (hClean : Bao1xCleanPins wInp)
    (hSocIdle : CramAxiSocM2IdleInv qget(st.soc))
    (hEnvIdle : env.awPending = false ∧ env.rValid = 0#1 ∧ env.bValid = 0#1)
    (hDbusIdle :
      qget((cpuDbusAxi qget(st.vexCore.cpuAclk)) .s2m.valid) = 0#1 ∧
      qget((cpuDbusAxi qget(st.vexCore.cpuAclk)) .forkAddrEn) = 1#1 ∧
      qget((cpuDbusAxi qget(st.vexCore.cpuAclk)) .forkDataEn) = 1#1)
    (hIdleRMatch :
      let _effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
      let cbRes := qAxiCrossbar.stepFn qget(st.soc.crossbar)
        (cbInOfSoc qget(st.soc) (socInOfBaochip1x st ClockTicks5.allActive qget(_effIn.func)))
      qget(cbRes.2 .sR.data) = env.rData ∧ qget(cbRes.2 .sR.resp) = AxiResp.okay.toQ) :
    let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
    let res := qBaochip1xSiliconWrap.stepFn st effIn
    let vexIn := vexInOfBaochip1x st effIn
    let vexRes := Core.qVexRiscvCore.stepFn qget(st.vexCore) vexIn
    CramAxiSocM2IdleInv qget(res.1 .soc) ∧
    Core.qVexRiscvCore.stepFn qget(st.vexCore)
      (feedRamsToVexCore rams.cache (feedVexCoreBusEnv env vexIn)) = vexRes ∧
    env.step (busCmdOfCoreOut vexRes.2) = env.step (busCmdOfChipOut res.2) := by
  extract_lets effIn res vexIn vexRes
  rcases baochip1x_step_core_and_m2 st rams env wInp hClean with
    ⟨_, _, _, hIbRsp, hIbCmd, hCbSt, hM2Aw, hM2W, _, hM2Ar, _, hDbEq, _, _, hAds⟩
  have hCleanVex := baochip1x_step_vex_clean_pins st rams env wInp hClean
  let socIn := socInOfBaochip1x st ClockTicks5.allActive qget(effIn.func)
  let cbIn := cbInOfSoc qget(st.soc) socIn
  let cbRes := qAxiCrossbar.stepFn qget(st.soc.crossbar) cbIn
  have hAxiZero :
      let a := combEval DbusAxi.dbusAxiFullOut qget(st.vexCore.cpuAclk.dbusAxi)
      qget(a.axiAr.valid) = 0#1 ∧ qget(a.axiAw.valid) = 0#1 ∧ qget(a.axiW.valid) = 0#1 := by
    have hV0 : qget(st.vexCore.cpuAclk.dbusAxi.s2m.valid) = 0#1 := hDbusIdle.1
    rcases hAx : qget(st.vexCore.cpuAclk.dbusAxi) with ⟨m2s, ⟨s2mV, s2mP, ⟨⟩⟩, pend, inB, fA, fD,
      rsp, ⟨⟩⟩
    have hV : s2mV = 0#1 := by
      have h : qget((qget(st.vexCore.cpuAclk.dbusAxi)) .s2m.valid) = 0#1 := hV0
      rw [hAx] at h; exact h
    subst hV
    dsimp only [combEval, DbusAxi.dbusAxiFullOut, mkCombE, mkComb, DbusAxi.dbusAxiFullOutBody,
      DbusAxi.haltWhen, DbusAxiOut, DbusAxiOutRec.qtype, AxiSlaveAddrChan.qtype, AxiWChan.qtype,
      AxiWPayload.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
    exact ⟨by simp only [quartz_simp],
           by simp only [quartz_simp]; exact bv1_and_zero_l _,
           by simp only [quartz_simp]⟩
  have hEffRst : qget(effIn.func.rst) = 0#1 := by
    rcases hClean with ⟨_, _, hR, _, _, _, _⟩
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hR
  have hCbRst : qget(cbIn.rst) = 0#1 := hEffRst
  have hSp := qAxiCrossbar_stepFn_split qget(st.soc.crossbar) cbIn
  have hRdStEq : qget((qget(st.soc.crossbar)) .rd) = qget(st.soc.crossbar.rd) := rfl
  have hWrStEq : qget((qget(st.soc.crossbar)) .wr) = qget(st.soc.crossbar.wr) := rfl
  rw [hCbRst, hRdStEq, hWrStEq] at hSp
  have hCbR2 : qget((qvec3Get qget(cbIn.mRd.ports) ⟨2, by decide⟩) .rvalid) = 0#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hEnvIdle.2.1
  have hCbB2 : qget((qvec3Get qget(cbIn.mWr.ports) ⟨2, by decide⟩) .bvalid) = 0#1 := by
    rcases wInp with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm,
      trim, cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
    exact hEnvIdle.2.2
  have hRdPres := qAxiCrossbar_rd_m2Idle_preserved qget(st.soc.crossbar.rd) qget(cbIn.sAr)
    qget(cbIn.sRready) qget(cbIn.mRd) hSocIdle.1.1 hAxiZero.1
    hSocIdle.2.1.2.1 hSocIdle.2.2.2.1 hCbR2
  have hWrPres := qAxiCrossbar_wr_m2Idle_preserved qget(st.soc.crossbar.wr) qget(cbIn.sAw)
    qget(cbIn.sW) qget(cbIn.sBready) qget(cbIn.mWr) hSocIdle.1.2 hAxiZero.2.1
    hSocIdle.2.1.2.2.2.2.1 hSocIdle.2.2.2.2.2.2.1 hCbB2
  have hAdsPres := hAds hSocIdle hEnvIdle.2.1 hEnvIdle.2.2
    (Or.inl hAxiZero.1) (Or.inl hAxiZero.2.1)
  have hCbIdleNext : CrossbarM2IdleInv qget(res.1 .soc.crossbar) := by
    rw [hCbSt]
    exact ⟨hSp.1.symm ▸ hRdPres.1, hSp.2.1.symm ▸ hWrPres.1⟩
  have hVexRVal : qget(vexIn.dbusAxi.r.valid) = 0#1 :=
    (congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.r.valid)) hDbEq).trans
      ((congrArg (fun r : AxiRChan.qtype.interp => qget(r.valid)) hSp.2.2.2.1).trans
        hRdPres.2.2.1)
  have hVexBVal : qget(vexIn.dbusAxi.b.valid) = 0#1 :=
    (congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.b.valid)) hDbEq).trans
      ((congrArg (fun b : AxiBChan.qtype.interp => qget(b.valid)) hSp.2.2.2.2.2.2.2.2.1).trans
        hWrPres.2.2.2.1)
  have hVexRData : qget(vexIn.dbusAxi.r.data) = env.rData :=
    (congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.r.data)) hDbEq).trans hIdleRMatch.1
  have hVexRResp : qget(vexIn.dbusAxi.r.resp) = AxiResp.okay.toQ :=
    (congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.r.resp)) hDbEq).trans hIdleRMatch.2
  have hFeedComm :
      feedRamsToVexCore rams.cache (feedVexCoreBusEnv env vexIn) =
      feedVexCoreBusEnv env vexIn := by
    have hSwap : ∀ (v : Core.VexCoreIn.interp),
        feedRamsToVexCore rams.cache (feedVexCoreBusEnv env v) =
        feedVexCoreBusEnv env (feedRamsToVexCore rams.cache v) := by
      intro ⟨t, r, dr, rv, iq, jt, ib, db, sr, ⟨⟩⟩; rfl
    rw [hSwap vexIn, hCleanVex.1]
  have hVexStepEq :
      Core.qVexRiscvCore.stepFn qget(st.vexCore)
        (feedRamsToVexCore rams.cache (feedVexCoreBusEnv env vexIn)) = vexRes := by
    rw [hFeedComm]
    refine qVexRiscvCore_dbusAxi_congr qget(st.vexCore) (feedVexCoreBusEnv env vexIn) vexIn
      rfl rfl rfl rfl rfl rfl hIbRsp.symm rfl ?_
    intro cmdV cmdP
    have hB1 : qget((feedVexCoreBusEnv env vexIn) .dbusAxi.b.valid) = 0#1 := hEnvIdle.2.2
    have hR1 : qget((feedVexCoreBusEnv env vexIn) .dbusAxi.r.valid) = 0#1 := hEnvIdle.2.1
    have hD1 : qget((feedVexCoreBusEnv env vexIn) .dbusAxi.r.data) = env.rData := rfl
    have hResp1 : qget((feedVexCoreBusEnv env vexIn) .dbusAxi.r.resp) = AxiResp.okay.toQ := rfl
    rw [hB1, hR1, hD1, hResp1, hVexBVal, hVexRVal, hVexRData, hVexRResp]
    exact dbusAxiNext_idle_indep_ready _ cmdV cmdP _ hDbusIdle.1 hDbusIdle.2.1 hDbusIdle.2.2
      _ _ _ _ _ _ AxiResp.okay.toQ env.rData
  have hVexOutAxi : qget(vexRes.2 .dbusAxi) =
      combEval DbusAxi.dbusAxiFullOut qget(st.vexCore.cpuAclk.dbusAxi) := by
    have hCore : qget(vexRes.2 .dbusAxi) =
        qget((Core.combEval Core.stepCpuAclk (qget(st.vexCore.cpuAclk),
          (qget(vexIn.rst), qget(vexIn.externalResetVector), qget(vexIn.extIrq),
           qget(vexIn.ibusRsp), qget(vexIn.dbusAxi), qget(vexIn.sramRd),
           Core.combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk),
           qget(st.vexCore.jtagTckNeg.tdoReg), ()))).2.1 .dbusAxi) := by
      dsimp only [vexRes, QSeqModule.stepFn, Core.qVexRiscvCore, mkSeq, combEval]
      repeat rw [FastWf.bindQFns_interp]
      generalize (Core.stepCpuAclk.body QType.interp QType.interpFn).interp = fCpu
      generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbg
      generalize (Debug.stepDebugAclk.body QType.interp QType.interpFn).interp = fDbgA
      generalize (Debug.stepJtagTckPos.body QType.interp QType.interpFn).interp = fTckP
      generalize (Debug.stepJtagTckNeg.body QType.interp QType.interpFn).interp = fTckN
      rfl
    exact hCore.trans (stepCpuAclk_out_dbusAxi _ _)
  have hM2Ar0 : (busCmdOfChipOut res.2).arValid = 0#1 := by
    dsimp only [busCmdOfChipOut]
    change qget((qget(res.2 .m2Ar)) .valid) = 0#1
    rw [hM2Ar]
    exact (congrArg (fun a : AxiMasterAddrArray3.qtype.interp =>
      qget((qvec3Get qget(a.ports) ⟨2, by decide⟩) .valid)) hSp.2.2.2.2.1).trans
      (hRdPres.2.2.2 ⟨2, by decide⟩).1
  have hM2Aw0 : (busCmdOfChipOut res.2).awValid = 0#1 := by
    dsimp only [busCmdOfChipOut]
    change qget((qget(res.2 .m2Aw)) .valid) = 0#1
    rw [hM2Aw]
    exact (congrArg (fun a : AxiMasterAddrArray3.qtype.interp =>
      qget((qvec3Get qget(a.ports) ⟨2, by decide⟩) .valid))
      hSp.2.2.2.2.2.2.2.2.2.1).trans (hWrPres.2.2.2.2 ⟨2, by decide⟩).1
  have hM2W0 : (busCmdOfChipOut res.2).wValid = 0#1 := by
    dsimp only [busCmdOfChipOut]
    change qget((qget(res.2 .m2W)) .valid) = 0#1
    rw [hM2W]
    exact (congrArg (fun wb : AxiMasterWArray3.qtype.interp =>
      qget((qvec3Get qget(wb.w) ⟨2, by decide⟩) .valid))
      hSp.2.2.2.2.2.2.2.2.2.2).trans (hWrPres.2.2.2.2 ⟨2, by decide⟩).2.1
  have hCoreAr0 : (busCmdOfCoreOut vexRes.2).arValid = 0#1 := by
    dsimp only [busCmdOfCoreOut]
    exact (congrArg (fun a : DbusAxiOut.interp => qget(a.axiAr.valid)) hVexOutAxi).trans hAxiZero.1
  have hCoreAw0 : (busCmdOfCoreOut vexRes.2).awValid = 0#1 := by
    dsimp only [busCmdOfCoreOut]
    exact (congrArg (fun a : DbusAxiOut.interp => qget(a.axiAw.valid)) hVexOutAxi).trans
      hAxiZero.2.1
  have hCoreW0 : (busCmdOfCoreOut vexRes.2).wValid = 0#1 := by
    dsimp only [busCmdOfCoreOut]
    exact (congrArg (fun a : DbusAxiOut.interp => qget(a.axiW.valid)) hVexOutAxi).trans
      hAxiZero.2.2
  have hIbCmdEq : (busCmdOfCoreOut vexRes.2).ibusCmdValid = (busCmdOfChipOut res.2).ibusCmdValid ∧
      (busCmdOfCoreOut vexRes.2).ibusCmdAddr = (busCmdOfChipOut res.2).ibusCmdAddr :=
    ⟨(congrArg (fun i : IBusMemCmdOut.interp => i.1) hIbCmd).symm,
     (congrArg (fun i : IBusMemCmdOut.interp => i.2.1) hIbCmd).symm⟩
  have hEnvStepEq : env.step (busCmdOfCoreOut vexRes.2) = env.step (busCmdOfChipOut res.2) := by
    unfold Bao1xBusEnvState.step
    simp only [hIbCmdEq.1, hIbCmdEq.2, hEnvIdle.1, hEnvIdle.2.1, hEnvIdle.2.2,
      hCoreAr0, hCoreAw0, hCoreW0, hM2Ar0, hM2Aw0, hM2W0,
      show ((0#1 : BitVec 1) == 1#1) = false by decide,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨hCbIdleNext, hAdsPres.1, hAdsPres.2⟩, hVexStepEq, hEnvStepEq⟩

/-- **Live `FabricM2` Read/Write Response Forwarding Bridge (`baochip1x_m2_resp_forward_bridge`):**
Directly lifts `FabricM2.baochip1x_m2_rResp_forward` and `FabricM2.baochip1x_m2_bResp_forward` to
show that whenever M2 holds the crossbar response grant, `vexIn.dbusAxi` matches `env.dbusAxiRsp`
on the granted response channel. -/
theorem baochip1x_m2_resp_forward_bridge
    (st : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) (hClean : Bao1xCleanPins wInp) :
    let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
    let _vexIn := vexInOfBaochip1x st effIn
    (qget(st.soc.crossbar.rd.rArb.grantValid) = 1#1 →
     qget(st.soc.crossbar.rd.rArb.grantEncoded) = AxiAperture.m2.toQ →
     qget(_vexIn.dbusAxi.r.valid) = qget(env.dbusAxiRsp.r.valid) ∧
     qget(_vexIn.dbusAxi.r.data) = qget(env.dbusAxiRsp.r.data) ∧
     qget(_vexIn.dbusAxi.r.resp) = qget(env.dbusAxiRsp.r.resp)) ∧
    (qget(st.soc.crossbar.wr.bArb.grantValid) = 1#1 →
     qget(st.soc.crossbar.wr.bArb.grantEncoded) = AxiAperture.m2.toQ →
     qget(_vexIn.dbusAxi.b.valid) = qget(env.dbusAxiRsp.b.valid)) := by
  constructor
  · intro hGv hGe
    have h := baochip1x_m2_rResp_forward st rams env wInp hClean hGv hGe
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro hGv hGe
    exact (baochip1x_m2_bResp_forward st rams env wInp hClean hGv hGe).1

/-! ## 4. Multi-Cycle Whole-Chip-to-`VexCoreBusStep` Lift -/

/-- **Whole-Chip-to-`VexCoreBusStep` Trace Lift (`quartzChipClosedRun_to_vexCoreBusStep`):**
Lifts any `QuartzChipClosedRun q0 inputs ramTrace envTrace k` with `Bao1xCleanPinSchedule`,
`ChipM2FabricCoupled`, `Bao1xCleanChipEntry`, and quiescent JTAG/no-ebreak into a `k`-cycle
`VexCoreBusStep` trace with `tickAclkPos = 1#1`, `rst = 0#1`, and inductive preservation of
`DebugAclkIdle` and `debugResetSync = (0#1, 0#1, ())`. -/
theorem quartzChipClosedRun_to_vexCoreBusStep
    (img : ByteArray) (baseAddr pc0 : BitVec 32)
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (k : Nat)
    (hClean0 : Bao1xCleanChipEntry img baseAddr (q0, ramTrace 0) (envTrace 0) pc0)
    (hPins : Bao1xCleanPinSchedule inputs k)
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace k)
    (hCoupled : ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv k)
    (hFccAll : ∀ t < k,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := qBaochip1xSiliconWrap.stateAt q0 effIn t
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEbreakAll : ∀ t < k,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let st := qBaochip1xSiliconWrap.stateAt q0 effIn t
      let vexIn := vexInOfBaochip1x st (effIn t)
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk)
      let effVex := feedRamsToVexCore (ramTrace t).cache (feedVexCoreBusEnv (coreEnv t) vexIn)
      let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) :=
        effVex
      qget((Core.combEval Core.stepCpuAclk
        (qget(st.vexCore.cpuAclk),
          (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            qget(st.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let st := fun j => qBaochip1xSiliconWrap.stateAt q0 effIn j
    let vs : Nat → Invariants.CoreInv.CoreWithRams Core.VexCoreState.interp :=
      fun j => (qget((st j) .vexCore), (ramTrace j).cache)
    let vexIn := fun j => vexInOfBaochip1x (st j) (effIn j)
    (∀ t < k, VexCoreBusStep (vs t) (coreEnv t) (vexIn t) (vs (t + 1)) (coreEnv (t + 1))) ∧
    (∀ t < k, qget((vexIn t) .ticks.tickAclkPos) = 1#1) ∧
    (∀ t < k, qget((vexIn t) .rst) = 0#1) ∧
    (∀ t ≤ k,
      DebugAclkIdle qget((st t) .vexCore.debugAclk) ∧
      qget((st t) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ())) := by
  extract_lets effIn st vs vexIn
  have hVexStep : ∀ t < k,
      VexCoreBusStep (vs t) (coreEnv t) (vexIn t) (vs (t + 1)) (coreEnv (t + 1)) := by
    intro t ht
    have hEx := quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace k hRun hPins t ht
    have hEq := hCoupled.coreStepEquiv t ht
    have hEnv := hCoupled.coreEnvStep t ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change qget((st (t + 1)) .vexCore) =
        (Core.qVexRiscvCore.stepFn qget((st t) .vexCore)
          (feedRamsToVexCore (ramTrace t).cache (feedVexCoreBusEnv (coreEnv t) (vexIn t)))).1
      rw [hEq]; exact hEx.2.1
    · change CacheRams16Step
        (projCmdsFromCoreOut (Core.qVexRiscvCore.stepFn qget((st t) .vexCore)
          (feedRamsToVexCore (ramTrace t).cache (feedVexCoreBusEnv (coreEnv t) (vexIn t)))).2)
        (ramTrace t).cache (ramTrace (t + 1)).cache
      rw [hEq]; exact hEx.2.2.1
    · change Bao1xBusEnvStep
        (busCmdOfCoreOut (Core.qVexRiscvCore.stepFn qget((st t) .vexCore)
          (feedRamsToVexCore (ramTrace t).cache (feedVexCoreBusEnv (coreEnv t) (vexIn t)))).2)
        (coreEnv t) (coreEnv (t + 1))
      rw [hEq]; exact hEnv
  have hTick : ∀ t < k, qget((vexIn t) .ticks.tickAclkPos) = 1#1 := fun t ht =>
    (quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace k hRun hPins t ht).2.2.2.2.1
  have hInd : ∀ t ≤ k,
      DebugAclkIdle qget((st t) .vexCore.debugAclk) ∧
      qget((st t) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨hClean0.vexClean.debugIdle, hClean0.debugResetSyncIdle⟩
    | succ t ih =>
      intro hle
      have hlt : t < k := Nat.lt_of_succ_le hle
      obtain ⟨hDbgT, hSyncT⟩ := ih (Nat.le_of_lt hlt)
      have hEx := quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace k hRun hPins t hlt
      have hDec := vexCoreBusStep_to_coreBusStep_of_debugIdle (vs t) (vs (t + 1))
        (coreEnv t) (coreEnv (t + 1)) (vexIn t) hDbgT (hTick t hlt)
        (hFccAll t hlt) (hNoEbreakAll t hlt) (hVexStep t hlt)
      exact ⟨hDec.1, (hEx.2.2.2.2.2.2.2.2 hSyncT hDbgT).2⟩
  have hRst : ∀ t < k, qget((vexIn t) .rst) = 0#1 := by
    intro t ht
    obtain ⟨hDbgT, hSyncT⟩ := hInd t (Nat.le_of_lt ht)
    have hEx := quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace k hRun hPins t ht
    exact (hEx.2.2.2.2.2.2.2.2 hSyncT hDbgT).1
  exact ⟨hVexStep, hTick, hRst, hInd⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.quartzChipClosedRun_extract_vexStep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quartzChipClosedRun_extract_vexStep

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1x_idle_fabric_step_coupled'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms baochip1x_idle_fabric_step_coupled

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1x_m2_resp_forward_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms baochip1x_m2_resp_forward_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.quartzChipClosedRun_to_vexCoreBusStep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quartzChipClosedRun_to_vexCoreBusStep

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
