/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Bao1xBoot0SiliconRefinesBase
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x `11,548`-FF Silicon End-to-End Composition for Official `v0.10.0` `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Bao1xBoot0SiliconRefines`)

Re-exports `Bao1xBoot0SiliconRefinesBase` (coupling relations, core bridges, top-level
silicon headlines, and init-state setup) and proves zero-hypothesis active-clock (`k = 2, n = 2`)
trampoline drain, POR reset non-vacuity, and `<= std3` axiom audits.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode

open Kraken.RISCV LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Elab
  LeanQbe.T.Examples.Quartz.Backend LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
  LeanQbe.T.Examples.Quartz.Bao1x.Arch LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

public section

/-! ## 4. Concrete Trampoline State & Active-Clock Non-Vacuity (`k = 2, n = 2`) -/

private def boot0ConcreteIdleCrossbar : CrossbarState.qtype.interp :=
  let mR : CrossbarWrMasterState.qtype.interp :=
    qupd(CrossbarWrMasterState.qtype.default with own.wSelectNew := 1#1)
  qupd(CrossbarState.qtype.default with wr.masters := qv3 mR mR mR)

private def boot0TrampCsrFile : CsrFileRec :=
  { (CsrFileRec.ofQ CsrFile.default) with
      privilege := Arch.VexRiscv.PrivMode.machine
      mstatus   := { (CsrFileRec.ofQ CsrFile.default).mstatus with
                       mpp := Arch.VexRiscv.PrivMode.machine
                       spp := 1#1 }
      satp      := { mode := 0#1, asid := 0#9, ppn := 0#22 }
      mTrap     := { (CsrFileRec.ofQ CsrFile.default).mTrap with
                       tvecBase := BOOT0_RESET_PC.extractLsb' 2 30
                       tvecMode := 0#2 } }

private def boot0TrampKrakenCsrs : Kraken.RISCV.CsrFile 32 :=
  { mstatus := 0x0000_1900#32, mtvec := BOOT0_RESET_PC }

private def mkTrampMmioState (pc : BitVec 32) (tk : Nat) : MmioState 32 where
  mach := { data := { regs := ({} : RegFile 32), dmem := Boot0.boot0ConcreteDmem,
                      csrs := boot0TrampKrakenCsrs }
          , pc := Boot0.pc64 pc }
  mmioLog := []
  tick := tk

/-- Concrete `11,548`-FF `Baochip1xState` at Boot0 entry `absPc = 0x6000_0000` satisfying
`CoreBareMModeInv` (incl. `coreInvConcrete.holds`: post-flush ICache/DCache with `loaderWays = 1#4`
and `flushCounter = 0x80#8`, `dbusAxi.forkAddrEn = forkDataEn = 1#1`), POR-reset CSRs
(`mtvec = 0x6000_0000`, `mstatus = 0x1900` with `mpp = 3, spp = 1`, M-mode, `satp = 0`), idle SoC
crossbar/adapters, and the exact `sliceWbInst`/`sliceMemInst` slices of `bao1x-boot0.img`'s two
entry `jal x0` instructions (`0x3000_006f` in WB at `0x6000_0000`, `0x1000_006f` in MEM at
`0x6000_0300`, `PC_START` in decode). Scope: `boot0_trampoline_k2_n2_coupled` drains these two
pre-loaded WB/MEM stages across 2 live `aclkPos = 1#1` cycles of `qBaochip1xSiliconWrap` (does NOT
prove a POR-to-trampoline ICache fetch/decode prefix from `bao1x-boot0.img`). -/
def boot0ConcreteTramp0Quartz : Baochip1xState.interp :=
  let wbCtrl : StageRegs.WbCtrlRec := ⟨EnvCtrl.none.toQ, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
  let ft : Fetch.FetchStateRec :=
    { pcReg := Boot0.PC_START, inc := 0#1, booted := 1#1, s1InValid := 0#1, s2Valid := 0#1,
      s2Pc := Boot0.PC_START }
  let dec : Fetch.DecompStateRec :=
    { decodePc := Boot0.PC_START, bufData := 0#16, bufValid := 0#1, bufValidLatch := 0#1,
      throw2Latch := 0#1, throw2Reg := 0#1 }
  let mem : StageRegs.MemStageRec :=
    { valid := 1#1, pc := Boot0.PC_ENTRY_TRAMP1, inst := ⟨0#2, 1#2, 0#2, 0#3, 0#5⟩,
      ctrl := ⟨wbCtrl, 0#1, 0#1, 0#1, ShiftCtrl.disable.toQ⟩, rs1 := 0#32, branchDo := 0#1,
      rfData := 0#32, storeData := 0#32, shiftRight := 0#32, branchCalcHi31 := 0#31 }
  let wb : StageRegs.WbStageRec :=
    { valid := 1#1, pc := Boot0.PC_ENTRY_TRAMP0, inst := ⟨3#2, 0#3, 0#5⟩, ctrl := wbCtrl,
      rfData := 0#32, storeData := 0#32 }
  let stgs : StageRegs.PipeStagesStateRec :=
    ⟨StageRegs.ExStageRec.ofQ (QType.default _), mem, wb, ⟨0#1, 0#1⟩⟩
  let rf : RegFile.RegFileStateRec := ⟨0#1, ⟨0#1, 0#5, 0#32⟩, QVec.replicate 32 0#32⟩
  let ic : ICache.ICacheStateRec :=
    ⟨ICache.ICacheDecodeStateRec.ofQ (QType.default _),
      ⟨0#1, 0#27, 0#1, 0#1, 0x80#8, 1#1, 0#1, 0#2, 0#2⟩⟩
  let dc : DataCache.DataCacheStateRec :=
    ⟨DataCache.DCacheStageARec.ofQ (QType.default _),
      DataCache.DCacheMmuRspRec.ofQ (QType.default _),
      DataCache.DCacheStageBRec.ofQ (QType.default _),
      ⟨0#32, 0#1, 0#1, 0x80#8, 0#1, 0#1, 0#1, 0#1, 0#3, 1#4, 0#1, 0#1⟩⟩
  let axi : DbusAxi.DbusAxiStateRec :=
    ⟨DbusAxi.DbusCmdStageRec.ofQ (QType.default _), DbusAxi.DbusCmdStageRec.ofQ (QType.default _),
      0#3, 0#1, 1#1, 1#1, DbusAxi.DbusRspRec.ofQ (QType.default _)⟩
  let cpu0 : CpuAclkState.interp :=
    (ft.toQ, dec.toQ, stgs.toQ, rf.toQ, QType.default _, QType.default _,
     (boot0TrampCsrFile.toQ, (CsrTrap.CsrMicroRec.ofQ (QType.default _)).toQ, ()),
     QType.default _, ic.toQ, dc.toQ, axi.toQ, ())
  qupd(Baochip1xState.default with
    vexCore.cpuAclk := cpu0,
    soc.crossbar := boot0ConcreteIdleCrossbar,
    soc.csrSubsys.resetStatus := boot0ConcreteResetStatus.toQ)


/-! ### 4a. Active-Clock (`aclkPos = 1#1`) Full-Chip `11,548`-FF Trampoline Helpers (`<= std3`) -/

private theorem bindQFns_elim_tramp {A B C D : QType}
    (f : QFns QType.interp QType.interpFn A B)
    (body : (A.interp → B.interp) → QFns QType.interp QType.interpFn C D)
    {x : C.interp} {P : D.interp → Prop}
    (h : ∀ g : A.interp → B.interp, P ((body g).interp x)) :
    P ((bindQFns f body).interp x) := by
  rw [FastWf.bindQFns_interp]; exact h f.interp

private theorem stepCpuAclk_dbgTap_execEbreak_eq (cpu : Core.CpuAclkState.interp)
    (inp : Core.CpuAclkIn.interp) :
    qget((Core.combEval Core.stepCpuAclk (cpu, inp)) .dbgTap.pipe.execEbreak) =
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak := by
  change (Core.combEval Core.stepCpuAclk (cpu, inp)).2.2.1.2.1.1 = _
  dsimp only [Core.combEval, Core.stepCpuAclk]
  let P : CpuAclkStepOut.interp → Prop := fun o =>
    o.2.2.1.2.1.1 = (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak
  change P _
  repeat (apply bindQFns_elim_tramp; intro _)
  rfl

private theorem stepDebugAclk_buf0_eq (st : Debug.DebugAclkState.interp)
    (inp : Debug.DebugAclkIn.interp) :
    qget((Core.combEval Debug.stepDebugAclk (st, inp)).1 .jtagAclk.flowCcDst.buf0) =
      qget(inp.flowCcSrc.target) := by
  rcases st with ⟨plug, sysDbg, ⟨⟨b0, b1, hit, mV, mP, ⟨⟩⟩, rsp, ⟨⟩⟩, inj, ⟨⟩⟩
  rcases inp with ⟨rst, dbgRst, ⟨srcTgt, srcDat, ⟨⟩⟩, core, decStuck, decFiring, ⟨⟩⟩
  rfl

private theorem vexCore_buf0_split (v : VexCoreState.interp) :
    qget(v.debugAclk.jtagAclk.flowCcDst.buf0) =
      qget((qget(v.debugAclk)) .jtagAclk.flowCcDst.buf0) := rfl

private theorem qVexRiscvCore_aclk1_buf0_eq (st : VexCoreState.interp) (inp : VexCoreIn.interp)
    (hTick : qget(inp.ticks.tickAclkPos) = 1#1) :
    qget((qVexRiscvCore.stepFn st inp).1 .debugAclk.jtagAclk.flowCcDst.buf0) =
      qget(st.jtagTckPos.flowCcSrc.target) := by
  rcases st with ⟨cpuSt, dbgSt, ⟨tapS, fccSrc, jtRest⟩, ⟨tdoReg, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨⟨tP, tN, aP, ⟨⟩⟩, rst, dRst, rv, irq, jt, ib, db, sr, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTick; subst hTick
  have hStep := CoreBridge.qVexRiscvCore_stepFn_eq
    (cpuSt, dbgSt, (tapS, fccSrc, jtRest), (tdoReg, ()), ())
    ((tP, tN, 1#1, ()), rst, dRst, rv, irq, jt, ib, db, sr, ())
  dsimp only [QPath.get, QType.structGetAt] at hStep
  have hAux : ∀ (cpuOut : Core.CpuAclkStepOut.interp),
      let (_, _, dbgTap, decStuck, decFiring, ()) := cpuOut
      qget((Core.combEval Debug.stepDebugAclk
        (dbgSt, (rst, dRst, fccSrc, dbgTap, decStuck, decFiring, ()))).1
        .jtagAclk.flowCcDst.buf0) = qget(fccSrc.target) :=
    fun ⟨_, _, dbgTap, decStuck, decFiring, ⟨⟩⟩ =>
      stepDebugAclk_buf0_eq dbgSt (rst, dRst, fccSrc, dbgTap, decStuck, decFiring, ())
  have hRes := hAux (Core.combEval Core.stepCpuAclk
    (cpuSt, (rst, rv, irq, ib, db, sr, Core.combEval Debug.debugAclkMooreOut dbgSt, tdoReg, ())))
  rw [vexCore_buf0_split, hStep]
  simp only [show ((1#1 : BitVec 1) != 0#1) = true by rfl, ↓reduceIte]
  exact hRes

private theorem dbusAxiFullOut_idle_valids0 (st : DbusAxi.DbusAxiState.interp)
    (hS2m : qget(st.s2m.valid) = 0#1) :
    let _o := Core.combEval DbusAxi.dbusAxiFullOut st
    qget(_o.axiAw.valid) = 0#1 ∧ qget(_o.axiW.valid) = 0#1 ∧ qget(_o.axiAr.valid) = 0#1 := by
  rcases st with ⟨m2s, ⟨sV, sP, ⟨⟩⟩, pw, ib, fa, fd, rsp, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hS2m; subst hS2m
  exact ⟨by change (((0#1 &&& _) &&& _) &&& _) = 0#1; simp,
    by change ((0#1 &&& _) &&& _) = 0#1; simp,
    by change (((0#1 &&& _) &&& _) &&& _) = 0#1; simp⟩

private structure TrampCpuInv (cpu : Core.CpuAclkState.interp)
    (wbV memV : BitVec 1) (wbPc memPc : BitVec 32) : Prop where
  s2V0      : (Fetch.FetchStateRec.ofQ (cpuFetch cpu)).s2Valid = 0#1
  decPcEq   : (Fetch.DecompStateRec.ofQ (cpuDecomp cpu)).decodePc = Boot0.PC_START
  exV0      : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.valid = 0#1
  exEb0     : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak = 0#1
  memV_eq   : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).mem.valid = memV
  memInfo   : memV = 1#1 →
                let m := (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).mem
                m.pc = memPc ∧ m.branchDo = 0#1 ∧ m.ctrl.isDiv = 0#1 ∧ m.ctrl.isCsr = 0#1 ∧
                m.ctrl.shiftCtrl = ShiftCtrl.disable.toQ ∧ m.ctrl.wb.rfWe = 0#1 ∧
                m.ctrl.wb.memEn = 0#1 ∧ m.ctrl.wb.envCtrl = EnvCtrl.none.toQ
  wbV_eq    : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.valid = wbV
  wbInfo    : wbV = 1#1 →
                let w := (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb
                w.pc = wbPc ∧ w.ctrl.rfWe = 0#1 ∧ w.ctrl.memEn = 0#1 ∧
                w.ctrl.envCtrl = EnvCtrl.none.toQ
  ptwSh0    : qget((cpuStages cpu) .ptwShare.mem) = 0#1 ∧ qget((cpuStages cpu) .ptwShare.wb) = 0#1
  bootClr0  : (RegFile.RegFileStateRec.ofQ (cpuRegFile cpu)).bootX0Clr = 0#1
  regsZero  : qvecGet (cpuRegFile cpu).2.2.1 = fun _ => 0#32
  csrsEq    : csrsAgree32 (cpuCsrTrap cpu).1 boot0TrampKrakenCsrs
  noIrq     : NoActiveIrq (cpuCsrTrap cpu)
  extPrev0  : (CsrFileRec.ofQ (cpuCsrTrap cpu).1).irqCsrs.extIrqPending = 0#32
  mie0      : (CsrFileRec.ofQ (cpuCsrTrap cpu).1).mstatus.mie = 0#1
  sie0      : (CsrFileRec.ofQ (cpuCsrTrap cpu).1).mstatus.sie = 0#1
  hadExc0   : qget((cpuCsrTrap cpu) .micro.excPipe.hadException) = 0#1
  excV0     : qget((cpuCsrTrap cpu) .micro.excPipe.excValids) = 0#4
  pend0     : qget((cpuCsrTrap cpu) .micro.pendingIrq.valid) = 0#1
  ptwIdle   : qget((cpuMmu cpu) .ptw.state) = 0#3
  m2sV0     : qget((cpuDbusAxi cpu) .m2s.valid) = 0#1
  s2mV0     : qget((cpuDbusAxi cpu) .s2m.valid) = 0#1

private theorem tramp_stageRegsNext_step (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrlRec.qtype.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hEx0 : st.1.1 = 0#1) (hExEb0 : (StageRegs.ExStageRec.ofQ st.1).ctrl.doEbreak = 0#1)
    (hPtwM0 : st.2.2.2.1.1 = 0#1) (hDecV0 : arb.1 = 0#1)
    (hMemSt0 : arb.2.2.2.2.2.1 = 0#1)
    (hWbSt0 : arb.2.2.2.2.2.2.2.2.1 = 0#1) (hMemMv1 : arb.2.2.2.2.2.2.1 = 1#1)
    (hWbExc0 : arb.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hDecEb0 : (StageRegs.ExCtrlRec.ofQ dp.2.2.2.1).doEbreak = 0#1)
    (hPtw0 : dp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let r := (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let p' := StageRegs.PipeStagesStateRec.ofQ r
    let m0 := (StageRegs.PipeStagesStateRec.ofQ st).mem
    p'.ex.valid = 0#1 ∧ p'.ex.ctrl.doEbreak = 0#1 ∧ p'.mem.valid = 0#1 ∧
    p'.wb.valid = m0.valid ∧ p'.wb.pc = m0.pc ∧ p'.wb.ctrl = m0.ctrl.wb ∧
    qget(r.ptwShare.mem) = 0#1 ∧ qget(r.ptwShare.wb) = 0#1 := by
  rcases st with ⟨⟨eV, ePc, eInst, eRvc, eCtrl, eR1, eR2, ⟨⟩⟩,
    ⟨mV, mPc, mInst, mCtrl, mR1, mBr, mRf, mSd, mSh, mBc, ⟨⟩⟩, wb, ⟨pM, pW, ⟨⟩⟩, ⟨⟩⟩
  rcases arb with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, ⟨⟩⟩
  rcases dp with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, ⟨⟩⟩
  dsimp only at hEx0 hPtwM0 hDecV0 hMemSt0 hWbSt0 hMemMv1 hWbExc0 hPtw0
  subst hEx0; subst hPtwM0; subst hDecV0; subst hMemSt0; subst hWbSt0
  subst hMemMv1; subst hWbExc0; subst hPtw0
  dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ, StageRegs.ExCtrlRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbStageRec.ofQ,
    StageRegs.WbCtrlRec.ofQ, StageRegs.qStageRegsStep, QSeqModule.stepFn, mkSeq,
    StageRegs.stageRegsNext, StageRegs.sliceWbInst, StageRegs.PipeStagesState,
    StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage, StageRegs.ExStageRec.qtype,
    StageRegs.ExCtrl, StageRegs.ExCtrlRec.qtype, StageRegs.MemStage, StageRegs.MemStageRec.qtype,
    StageRegs.WbStage, StageRegs.WbStageRec.qtype, StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype,
    StageRegs.PtwDbusShare, StageRegs.PtwDbusShareRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse]
  rcases bv1_cases a3 with rfl | rfl
  · simp only [show (0#1 != 0#1) = false by decide,
      show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      show (BitVec.ofBool (0#1 == 0#1) &&& BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      bv1_zero_and, bv1_and_zero, bv1_and_one, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hDecEb0, trivial, trivial, trivial, rfl, trivial, trivial⟩
  · simp only [show (0#1 != 0#1) = false by decide,
      show (BitVec.ofBool (1#1 == 0#1) != 0#1) = false by decide,
      show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      show (BitVec.ofBool (0#1 == 0#1) &&& BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      bv1_zero_and, bv1_and_zero, bv1_and_one, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hExEb0, trivial, trivial, trivial, rfl, trivial, trivial⟩

private theorem fourStageArb_tramp_spec
    (decHi decHo decFi decFn decSr exHi exFi exFn exSr memV wbV : BitVec 1) :
    let o := PipeArb.fourStageArb.eval
      (0#1, (0#1, decHi, decHo, decFi, decFn, decSr, ()),
       (0#1, exHi, 0#1, exFi, exFn, exSr, ()),
       (memV, 0#1, 0#1, 0#1, 0#1, 0#1, ()),
       (wbV, 0#1, 0#1, 0#1, 0#1, 0#1, ()), ())
    o.1.2.2.2.2.2.1 = 0#1 ∧ o.2.2.2.1.2.2.2.1 = 0#1 ∧
    o.2.2.1.2.2.2.1 = 0#1 ∧ o.2.2.1.2.2.2.2.1 = 1#1 := by
  dsimp only [QCombModule.eval, PipeArb.fourStageArb, mkCombE, PipeArb.fourStageArbBody,
    PipeArb.FourStageArbOut, PipeArb.FourStageArbOutRec.qtype,
    PipeArb.StageControl, PipeArb.StageControlRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  simp

private theorem dbusAxiNext_idle_preserved (axi : DbusAxi.DbusAxiState.interp)
    (aIn : DbusAxi.DbusAxiIn.interp) (hM0 : qget(axi.m2s.valid) = 0#1)
    (hS0 : qget(axi.s2m.valid) = 0#1) (hC0 : aIn.1 = 0#1) :
    qget((DbusAxi.dbusAxiNext.eval (0#1, axi, aIn)) .m2s.valid) = 0#1 ∧
    qget((DbusAxi.dbusAxiNext.eval (0#1, axi, aIn)) .s2m.valid) = 0#1 := by
  rcases axi with ⟨⟨mV, mP, ⟨⟩⟩, ⟨sV, sP, ⟨⟩⟩, pw, ib, fa, fd, rsp, ⟨⟩⟩
  rcases aIn with ⟨cV, cP, awR, wR, bV, arR, rV, rRp, rD, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hM0 hS0 hC0
  subst hM0; subst hS0; subst hC0
  dsimp only [QCombModule.eval, mkCombE, DbusAxi.dbusAxiNext, DbusAxi.dbusAxiNextBody,
    DbusAxi.haltWhen, DbusAxi.stepFork2, DbusAxi.stepM2sPipe, DbusAxi.stepS2mPipe,
    DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
    DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype,
    DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  simp

private theorem tramp_decompNext_pc_hold (dc : Fetch.DecompState.interp) (rvc : BitVec 32)
    (dIn : Fetch.DecompStepIn.interp) (hJmp0 : qget(dIn.jumpValid) = 0#1)
    (hFire0 : qget(dIn.decIsFiring) = 0#1) :
    (Fetch.DecompStateRec.ofQ (Fetch.qDecompStep.stepFn dc (0#1, rvc, dIn, ())).1).decodePc =
      (Fetch.DecompStateRec.ofQ dc).decodePc := by
  rcases dc with ⟨dPc, bD, bV, bVL, t2L, t2R, ⟨⟩⟩
  rcases dIn with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hJmp0 hFire0
  subst hJmp0; subst hFire0
  dsimp only [Fetch.DecompStateRec.ofQ, Fetch.qDecompStep, QSeqModule.stepFn, mkSeq,
    Fetch.decompNext, Fetch.DecompState, Fetch.DecompStateRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  simp only [show (0#1 != 0#1) = false by decide, bv1_zero_and, Bool.false_eq_true, ↓reduceIte]

private def ramsOfCpuIn (inp : Core.CpuAclkIn.interp) : CacheRams16 :=
  { icacheBanks := fun w => { mem := fun _ => 0#64, rdReg := qvec4Get inp.2.2.2.2.2.1.1 w }
  , icacheTags  := fun w => { mem := fun _ => 0#22, rdReg := qvec4Get inp.2.2.2.2.2.1.2.1 w }
  , dcacheTags  := fun w =>
      { mem := fun _ => 0#22, rdReg := qvec4Get inp.2.2.2.2.2.1.2.2.1.2.1 w }
  , dcacheData  := fun w =>
      { mem := fun _ => 0#32, rdReg := qvec4Get inp.2.2.2.2.2.1.2.2.1.1 w } }

private theorem feedRamsToCpuAclk_ramsOf (inp : Core.CpuAclkIn.interp) :
    feedRamsToCpuAclk (ramsOfCpuIn inp) inp = inp := by
  rcases inp with ⟨r, rv, ei, ib, db, ⟨icB, icT, ⟨dcD, dcT, ⟨⟩⟩, ⟨⟩⟩, dm, jt, ⟨⟩⟩
  rcases icB with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
  rcases icT with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩
  rcases dcD with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩
  rcases dcT with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩
  rfl

private theorem tramp_fetchNext_s2V0 (ft : Fetch.FetchState.interp) (rvc : BitVec 32)
    (fIn : Fetch.FetchStepIn.interp) (hS1V0 : ft.2.2.2.1 = 0#1)
    (hS2V0 : ft.2.2.2.2.1 = 0#1) (hRedo0 : fIn.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hJmp0 : fIn.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (Fetch.FetchStateRec.ofQ (Fetch.qFetchStep.stepFn ft (0#1, rvc, fIn, ())).1).s2Valid = 0#1 := by
  rcases ft with ⟨_, inc, pr, s1, s2, s2p, ⟨⟩⟩
  rcases fIn with ⟨_, _, _, _, _, _, _, _, _, i10, i11, _, ⟨⟩⟩
  dsimp only at hS1V0 hS2V0 hRedo0 hJmp0; subst hS1V0; subst hS2V0; subst hRedo0; subst hJmp0
  dsimp only [Fetch.FetchStateRec.ofQ, Fetch.qFetchStep, QSeqModule.stepFn, mkSeq,
    Fetch.fetchNext, Fetch.nextPc, Fetch.FetchState, Fetch.FetchStateRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse]
  simp only [show (0#1 != 0#1) = false by decide, bv1_zero_and, bv1_and_zero,
    Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem tramp_cpu_step (cpu : Core.CpuAclkState.interp) (inp : Core.CpuAclkIn.interp)
    (wbV memV : BitVec 1) (wbPc memPc : BitVec 32)
    (hInv : TrampCpuInv cpu wbV memV wbPc memPc)
    (hS1 : (Fetch.FetchStateRec.ofQ (cpuFetch cpu)).s1InValid = 0#1 ∨ memV = 0#1)
    (hRst : qget(inp.rst) = 0#1) (hExt0 : qget(inp.extIrq) = 0#32)
    (hDbg : DebugMooreQuiescent qget(inp.dbgMoore)) :
    let cpuN := (Core.combEval Core.stepCpuAclk (cpu, inp)).1
    (memV = 1#1 → TrampCpuInv cpuN memV 0#1 memPc 0#32) ∧
    (memV = 0#1 →
      (Fetch.DecompStateRec.ofQ (cpuDecomp cpuN)).decodePc = Boot0.PC_START ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).ex.valid = 0#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).mem.valid = 0#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.valid = 0#1 ∧
      qvecGet (cpuRegFile cpuN).2.2.1 = (fun _ => 0#32) ∧
      csrsAgree32 (cpuCsrTrap cpuN).1 boot0TrampKrakenCsrs ∧
      NoActiveIrq (cpuCsrTrap cpuN) ∧
      qget((cpuCsrTrap cpuN) .micro.excPipe.hadException) = 0#1 ∧
      qget((cpuCsrTrap cpuN) .micro.excPipe.excValids) = 0#4 ∧
      qget((cpuDbusAxi cpuN) .m2s.valid) = 0#1 ∧
      qget((cpuDbusAxi cpuN) .s2m.valid) = 0#1) := by
  intro cpuN
  have hCpuN : cpuN = (cpuAclkStepFn cpu inp).1 := rfl
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView cpu inp
  rcases v.hW1 with ⟨hAxiOut, hDcWbV, hDcComb, hCsrE, hCsrEIn, hMmuComb, hMmuLIn⟩
  rcases v.hW2 with ⟨_, _, hIbusCls, hStitch, _, _, hWbOut⟩
  rcases v.hW3 with ⟨hWbCom, _, _, _, hArbOut, hJumpOut, _, _, _, _, hForceDp, _, _⟩
  rcases v.hJmpDet with ⟨hJ1, hJ21, _, hJ221, hJ2221, hJ2222⟩
  rcases v.hW4Front with ⟨hFtN, hDecN, _, hFIn, hDIn, _⟩
  rcases v.hW4Pipe with ⟨hStgN, hStgArb, hStgDp, hRfN, _, _⟩
  rcases v.hW4PrivMem with ⟨hCsrN, hCsrNIn, hMmuN, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hAxiN, hAxiNextIn⟩
  have hRstEff : inp.1 = 0#1 := hRst
  have hS2V0 : qget(cpu.fetch).2.2.2.2.1 = 0#1 := hInv.s2V0
  have hEx0 : qget(cpu.stages).1.1 = 0#1 := hInv.exV0
  have hWbMem0 : (qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) = 0#1 := by
    rcases bv1_cases wbV with rfl | rfl
    · rw [show qget(cpu.stages).2.2.1.1 = 0#1 from hInv.wbV_eq]; simp
    · rw [show qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1 = 0#1 from (hInv.wbInfo rfl).2.2.1]; simp
  have hMemBr0 : (qget(cpu.stages).2.1.1 &&& qget(cpu.stages).2.1.2.2.2.2.2.1) = 0#1 := by
    rcases bv1_cases memV with rfl | rfl
    · rw [show qget(cpu.stages).2.1.1 = 0#1 from hInv.memV_eq]; simp
    · rw [show qget(cpu.stages).2.1.2.2.2.2.2.1 = 0#1 from (hInv.memInfo rfl).2.1]; simp
  have hMemDiv0 : (qget(cpu.stages).2.1.1 &&& qget(cpu.stages).2.1.2.2.2.1.2.2.2.1) = 0#1 := by
    rcases bv1_cases memV with rfl | rfl
    · rw [show qget(cpu.stages).2.1.1 = 0#1 from hInv.memV_eq]; simp
    · rw [show qget(cpu.stages).2.1.2.2.2.1.2.2.2.1 = 0#1 from (hInv.memInfo rfl).2.2.1]; simp
  have hIbusCls0 : v.ibusCls.2.2.2.1 = 0#1 ∧ v.ibusCls.2.1 = 0#1 := by
    rw [hIbusCls, hS2V0]
    exact ⟨by change (0#1 &&& _) = 0#1; simp, by change (0#1 &&& _) = 0#1; simp⟩
  have hStV0 : v.stitch.2.2.2.2.2.1 = 0#1 := by
    rw [hStitch]
    have hD : inp.2.2.2.2.2.2.1.2.2.1.1 = Debug.InjectFsm.idle.toQ := hDbg.2.1
    rw [hIbusCls0.1, hD]
    dsimp only [Fetch.rvcStitcher, Fetch.RvcStitchOut, Fetch.RvcStitchOutRec.qtype,
      Debug.InjectFsm.toQ, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
    simp
  have hDcWbV0 : v.dcWbValid = 0#1 := by
    rw [hDcWbV, hWbMem0, show qget(cpu.stages).2.2.2.1.2.1 = 0#1 from hInv.ptwSh0.2]; rfl
  have hDcInv := dcacheWbComb_invalid_spec (cpuDCache cpu, 0#1, (cpuStages cpu).2.2.1.2.2.2.2.2.1,
    v.axiOut.1, v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ()) rfl
  have hDcCmd0 : v.dcComb.2.1.1 = 0#1 := by rw [hDcComb, hDcWbV0]; exact hDcInv.1
  have hWbCom0 : v.wbCommit.2.1 = 0#1 ∧ v.wbCommit.2.2.1 = 0#1 ∧ v.wbCommit.2.2.2.1 = 0#1 := by
    rw [hWbCom]
    exact ⟨by change ((qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) &&& _)
        = 0#1; rw [hWbMem0]; simp,
      by change ((qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) &&& _)
        = 0#1; rw [hWbMem0]; simp,
      by change (_ &&& ((qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) |||
        qget(cpu.stages).2.2.2.1.2.1)) = 0#1
         rw [hWbMem0, show qget(cpu.stages).2.2.2.1.2.1 = 0#1 from hInv.ptwSh0.2]; simp⟩
  have hNoXretWb : v.csrEIn.2.2.2.2.1.1 = 0#1 ∨
      v.csrEIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ := by
    rw [hCsrEIn]
    rcases bv1_cases wbV with rfl | rfl
    · exact Or.inl hInv.wbV_eq
    · exact Or.inr (hInv.wbInfo rfl).2.2.2
  have hTrap0 : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1 ∧
      v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1 ∧ v.csrEarly.2.2.2.2.2.2.1 = 0#1 := by
    rw [hCsrE]; refine ⟨?_, ?_, ?_⟩
    · change (v.csrEIn.1.2.1.2.2.1.2.2.2.1 ||| ((v.csrEIn.1.2.1.1.1 &&& _) &&& _)) = 0#1
      rw [hCsrEIn, show qget(cpu.csrTrap).2.1.2.2.1.2.2.2.1 = 0#1 from hInv.hadExc0,
        show qget(cpu.csrTrap).2.1.1.1 = 0#1 from hInv.pend0]; simp
    · let asBv3 : EnvCtrl.qtype.interp → BitVec 3 := id
      change (v.csrEIn.2.2.2.2.1.1 &&&
        BitVec.ofBool (asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 == EnvCtrl.xret.toQ)) = 0#1
      rcases hNoXretWb with h0 | hN
      · rw [h0]; simp
      · rw [show asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ from hN]
        simp [EnvCtrl.toQ]
    · have hWbMem0' := hWbMem0
      dsimp only [QPath.get] at hWbMem0'
      dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn,
        CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
        QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
      rw [hCsrEIn]; dsimp only [QPath.get, QType.structGetAt]
      rw [← BitVec.and_assoc, hWbMem0']; simp
  have hJmp0 : v.jumpOut.1 = 0#1 := by
    rw [hJumpOut]
    have h1 : v.jumpIn.1.1 = 0#1 := by rw [hJ1, hWbCom0.1]
    have h2 : v.jumpIn.2.1.1 = 0#1 := by rw [hJ21, hTrap0.1, hTrap0.2.1]; rfl
    have h3 : v.jumpIn.2.2.1.1 = 0#1 := by rw [hJ221, hMemBr0]
    have h4 : v.jumpIn.2.2.2.1.1 = 0#1 := by
      rw [hJ2221]; unfold CoreCpuStepView.canonReschedNxt CoreCpuStepView.canonCsrWriteSatp
      rw [hEx0]; simp
    have h5 : v.jumpIn.2.2.2.2.1.1 = 0#1 := by rw [hJ2222, hStV0]; simp
    rcases hJ : v.jumpIn with ⟨⟨j1, p1, ⟨⟩⟩, ⟨j2, p2, ⟨⟩⟩, ⟨j3, p3, ⟨⟩⟩, ⟨j4, p4, ⟨⟩⟩,
      ⟨j5, p5, ⟨⟩⟩, ⟨⟩⟩
    rw [hJ] at h1 h2 h3 h4 h5; dsimp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5
    exact (jumpArb_priority_spec
      ⟨⟨0#1, p1⟩, ⟨0#1, p2⟩, ⟨0#1, p3⟩, ⟨0#1, p4⟩, ⟨0#1, p5⟩⟩).1.trans (by simp)
  have hArb : v.arbOut.1.2.2.2.2.2.1 = 0#1 ∧ v.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
      v.arbOut.2.2.1.2.2.2.1 = 0#1 ∧ v.arbOut.2.2.1.2.2.2.2.1 = 1#1 := by
    rw [hArbOut, v.hArbDet, hRstEff, hStV0, hEx0]
    have hMSt0 : (qget(cpu.stages).2.1.1 &&& (qget(cpu.stages).2.1.2.2.2.1.2.2.2.1 &&&
        BitVec.ofBool (qget(cpu.mulDiv).1.2.2.2.2.1 == 0#1))) = 0#1 := by
      rw [← BitVec.and_assoc, hMemDiv0]; simp
    rw [hMSt0, hMemBr0, hWbCom0.2.2, hWbCom0.1, hWbCom0.2.1, hTrap0.1, hTrap0.2.1]
    simp only [bv1_zero_or]
    exact fourStageArb_tramp_spec _ _ _ _ _ _ _ _ _ _ _
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      (qget(cpu.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    rw [hWbCom0.1, hWbCom0.2.1, show qget(cpu.csrTrap).2.1.2.2.1.1 = 0#4 from hInv.excV0]; rfl
  have hSatp0 : qget(cpu.csrTrap).1.2.2.1.1 = 0#1 := congrArg SatpStateRec.mode hInv.csrsEq.satpZero
  have hMmu := mmu_bareMMode_bypass_and_ptwIdle inp.1 qget(cpu.mmu) v.mmuLIn v.mmuLateIn
    (by rw [hMmuLIn]) (by rw [hMmuLIn, hCsrE, hCsrEIn]; exact hSatp0) hInv.ptwIdle
  have hForceDp0 : v.forceDp = 0#1 := by
    rw [hForceDp, hMmuComb, hMmu.2.2.2.2.2.2.2.1]; simp
  have hDecEb0 : (StageRegs.ExCtrlRec.ofQ v.stgDp.2.2.2.1).doEbreak = 0#1 := by
    rw [hStgDp]
    have hDU0 : inp.2.2.2.2.2.2.1.1.1 = 0#1 := congrArg Prod.fst hDbg.1
    change (_ &&& (_ &&& (inp.2.2.2.2.2.2.1.1.1 &&& _))) = 0#1
    rw [hDU0]; simp
  have hStg := tramp_stageRegsNext_step qget(cpu.stages) v.stgArb v.stgDp hEx0 hInv.exEb0
    hInv.ptwSh0.1 (by rw [hStgArb]; exact hStV0) (by rw [hStgArb]; exact hArb.2.2.1)
    (by rw [hStgArb]; exact hArb.2.1) (by rw [hStgArb]; exact hArb.2.2.2)
    (by rw [hStgArb]; exact hWbExc0) hDecEb0 (by rw [hStgDp]; exact hForceDp0)
  have hPriv3 : qget(cpu.csrTrap).1.1 = Arch.VexRiscv.PrivMode.machine.toQ := by
    have hP := hInv.csrsEq.privM
    change Arch.VexRiscv.PrivMode.ofQ qget(cpu.csrTrap).1.1 = _ at hP
    rcases bv2_cases qget(cpu.csrTrap).1.1 with h | h | h | h
    · rw [h] at hP; cases hP
    · rw [h] at hP; cases hP
    · rw [h] at hP; cases hP
    · exact h
  have hNoCsrWr : Specs.CsrMmuSpecs.csrWrFireOf v.csrNextIn = 0#1 := by
    unfold Specs.CsrMmuSpecs.csrWrFireOf; rw [hCsrNIn, hEx0]; simp
  have hCsrBare := csrTrapNext_bareMMode_preserve v.csrNextIn v.csrEIn
    (by rw [hCsrNIn]; exact hRstEff) (by rw [hCsrNIn]; exact hCsrE)
    (by rw [hCsrNIn, hCsrEIn]) (by rw [hCsrNIn]; exact hPriv3)
    (by rw [hCsrNIn]; exact hSatp0) (by rw [hCsrNIn]; exact hInv.mie0)
    (by rw [hCsrNIn]; exact hInv.sie0) (by rw [hCsrNIn]; exact hInv.hadExc0)
    (by rw [hCsrNIn]; exact hInv.excV0) (by rw [hCsrNIn]; exact hInv.pend0)
    hNoXretWb (by rw [← hCsrE]; exact hTrap0.2.2) hNoCsrWr
    (fun _ => by
      rw [hCsrNIn, hS2V0, hStV0]
      exact ⟨by simp, by rcases bv1_cases v.dec.1 with h | h <;> simp [h]⟩)
    (fun _ => Or.inl (by rw [hCsrNIn]; exact hEx0))
  -- Reuse `CoreMModeRefines.coreWithRamsStep_{quietCsr,noRfWrite}_preserves` via `ramsOfCpuIn`
  let ramsOf : CacheRams16 := ramsOfCpuIn inp
  have hFeedId : feedRamsToCpuAclk ramsOf inp = inp := feedRamsToCpuAclk_ramsOf inp
  obtain ⟨sNext, hWStep⟩ := CoreBridge.coreWithRamsStep_exists_next (cpu, ramsOf) inp
  have hSNextCpu : sNext.1 = cpuN := by rw [hWStep.1, hFeedId]; rfl
  have hNoXret : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.valid = 0#1 ∨
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.ctrl.envCtrl ≠ EnvCtrl.xret.toQ := by
    rcases bv1_cases wbV with rfl | rfl
    · exact Or.inl hInv.wbV_eq
    · exact Or.inr (by rw [(hInv.wbInfo rfl).2.2.2]; simp [EnvCtrl.toQ])
  have hQCsr : CoreQuietCsrStep (cpu, ramsOf) inp sNext :=
    ⟨hRst, by rw [show inp.2.2.1 = 0#32 from hExt0]; decide, hInv.extPrev0, Or.inl hInv.exV0,
     hInv.hadExc0, hInv.pend0, hNoXret,
     (by rw [hSNextCpu, hCpuN]; change qget((cpuAclkStepFn cpu inp).1 .csrTrap).2.1.1.1 = 0#1
         rw [hCsrN]; exact hCsrBare.2.2.2.2.2.2)⟩
  have hCsrAgr' := coreWithRamsStep_quietCsr_preserves hWStep hQCsr hInv.csrsEq hInv.noIrq
  rw [hSNextCpu] at hCsrAgr'
  have hNoRfWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.valid = 0#1 ∨
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.ctrl.rfWe = 0#1 := by
    rcases bv1_cases wbV with rfl | rfl
    · exact Or.inl hInv.wbV_eq
    · exact Or.inr (hInv.wbInfo rfl).2.1
  have hRegs' : qvecGet (cpuRegFile cpuN).2.2.1 = fun _ => 0#32 := by
    have hR := coreWithRamsStep_noRfWrite_preserves_regs hWStep hInv.bootClr0 hNoRfWr
    rw [hSNextCpu] at hR; exact hR.trans hInv.regsZero
  have hBootClr' : (RegFile.RegFileStateRec.ofQ (cpuRegFile cpuN)).bootX0Clr = 0#1 := by
    rw [hCpuN]; dsimp only [cpuRegFile]; rw [hRfN, hRstEff]; rfl
  have hAxi' : qget((cpuDbusAxi cpuN) .m2s.valid) = 0#1 ∧
      qget((cpuDbusAxi cpuN) .s2m.valid) = 0#1 := by
    rw [hCpuN]; dsimp only [cpuDbusAxi]; rw [hAxiN, hRstEff]
    exact dbusAxiNext_idle_preserved qget(cpu.dbusAxi) v.axiNextIn hInv.m2sV0 hInv.s2mV0
      (by rw [hAxiNextIn, hDcCmd0])
  have hDecPc' : (Fetch.DecompStateRec.ofQ (cpuDecomp cpuN)).decodePc = Boot0.PC_START := by
    rw [hCpuN]; dsimp only [cpuDecomp]; rw [hDecN, hRstEff]
    exact (tramp_decompNext_pc_hold qget(cpu.decomp) inp.2.1 v.dIn
      (by rw [hDIn]; exact hJmp0) (by rw [hDIn]; exact hArb.1)).trans hInv.decPcEq
  have hExV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).ex.valid = 0#1 := by
    rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.1
  have hMemV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).mem.valid = 0#1 := by
    rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.2.2.1
  have hWbV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.valid = memV := by
    rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff, hStg.2.2.2.1]; exact hInv.memV_eq
  have hHad' : qget((cpuCsrTrap cpuN) .micro.excPipe.hadException) = 0#1 := by
    rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.2.1
  have hExc' : qget((cpuCsrTrap cpuN) .micro.excPipe.excValids) = 0#4 := by
    rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.2.2.1
  refine ⟨fun hM1 => ?_, fun hM0 => ?_⟩
  · have hS10 : (Fetch.FetchStateRec.ofQ (cpuFetch cpu)).s1InValid = 0#1 := by
      rcases hS1 with h | h; exact h; rw [hM1] at h; cases h
    have hS2' : (Fetch.FetchStateRec.ofQ (cpuFetch cpuN)).s2Valid = 0#1 := by
      rw [hCpuN]; dsimp only [cpuFetch]; rw [hFtN, hRstEff]
      exact tramp_fetchNext_s2V0 qget(cpu.fetch) inp.2.1 v.fIn hS10 hInv.s2V0
        (by rw [hFIn]; exact hIbusCls0.2) (by rw [hFIn]; exact hJmp0)
    exact
      { s2V0     := hS2'
      , decPcEq  := hDecPc'
      , exV0     := hExV'
      , exEb0    := by
          rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.2.1
      , memV_eq  := hMemV'
      , memInfo  := (fun h => by cases h)
      , wbV_eq   := hWbV'
      , wbInfo   := fun h1 => by
          have hm := hInv.memInfo h1
          have hWbPc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.pc = memPc := by
            rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff, hStg.2.2.2.2.1]; exact hm.1
          have hWbCtrl : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.ctrl =
              (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).mem.ctrl.wb := by
            rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.2.2.2.2.2.1
          exact ⟨hWbPc, by rw [hWbCtrl]; exact hm.2.2.2.2.2.1,
            by rw [hWbCtrl]; exact hm.2.2.2.2.2.2.1, by rw [hWbCtrl]; exact hm.2.2.2.2.2.2.2⟩
      , ptwSh0   := by
          rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]
          exact ⟨hStg.2.2.2.2.2.2.1, hStg.2.2.2.2.2.2.2⟩
      , bootClr0 := hBootClr'
      , regsZero := hRegs'
      , csrsEq   := hCsrAgr'.1
      , noIrq    := hCsrAgr'.2.1
      , extPrev0 := hCsrAgr'.2.2
      , mie0     := by
          rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.1
      , sie0     := by
          rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.1
      , hadExc0  := hHad'
      , excV0    := hExc'
      , pend0    := by
          rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.2.2.2
      , ptwIdle  := by
          rw [hCpuN]; dsimp only [cpuMmu]; rw [hMmuN, hMmuComb]; exact hMmu.2.2.2.2.2.2.2.2
      , m2sV0    := hAxi'.1
      , s2mV0    := hAxi'.2 }
  · exact ⟨hDecPc', hExV', hMemV', hWbV'.trans hM0, hRegs', hCsrAgr'.1, hCsrAgr'.2.1,
      hHad', hExc', hAxi'.1, hAxi'.2⟩

private structure ActiveTrampChipInv (q : Baochip1xState.interp) (env : Bao1xBusEnvState)
    (ext : ExtSocPeriphsState) (wbV memV : BitVec 1) (wbPc memPc : BitVec 32) : Prop where
  cpu       : TrampCpuInv qget(q.vexCore.cpuAclk) wbV memV wbPc memPc
  dbgIdle   : DebugAclkIdle qget(q.vexCore.debugAclk)
  fccEq     : qget(q.vexCore.jtagTckPos.flowCcSrc.target) =
                qget(q.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)
  cbIdle    : CrossbarM2IdleInv qget(q.soc.crossbar)
  ad0Idle   : AdapterIdleInv qget(q.soc.adapter0)
  ad1Idle   : AdapterIdleInv qget(q.soc.adapter1)
  adHwInv   : BothAdaptersHwInv q
  csrInv    : CsrSubsysActiveIdleInv qget(q.soc.csrSubsys)
  extMemEq  : env.extMem = boot0ConcretePhysMem
  envR0     : env.rValid = 0#1
  envB0     : env.bValid = 0#1
  extEq     : ext = { regs := fun _ => 0#32, m0Log := [] }

private theorem ActiveTrampChipInv.toRel {q : Baochip1xState.interp} {env : Bao1xBusEnvState}
    {ext : ExtSocPeriphsState} {wbV memV : BitVec 1} {wbPc memPc pc : BitVec 32} {tk : Nat}
    (h : ActiveTrampChipInv q env ext wbV memV wbPc memPc)
    (hPc : CoreBridge.absPc qget(q.vexCore.cpuAclk) = pc) :
    Boot0ChipKrakenRel q env ext (mkTrampMmioState pc tk) := by
  have hRegs : regsAgree32 (qvecGet (cpuRegFile qget(q.vexCore.cpuAclk)).2.2.1)
      (mkTrampMmioState pc tk).mach.data.regs := by
    intro r; rw [h.cpu.regsZero]; cases r <;> rfl
  have hMem : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q.vexCore.cpuAclk)) env.extMem)
      (mkTrampMmioState pc tk).mach.data.dmem := by
    rw [applyPendingDbusWrites_idle _ _ h.cpu.s2mV0 h.cpu.m2sV0, h.extMemEq]
    intro a b hg
    change Boot0.boot0ConcreteDmem.get? a = some b at hg
    change (match Boot0.boot0ConcreteDmem.get? a with | some b => b.toBitVec | none => 0#8) =
      b.toBitVec
    rw [hg]
  exact ⟨hRegs, hMem, Boot0.bao1xBoot0_endToEnd_nonvacuity_witness.1, by rw [hPc]; rfl,
    h.cpu.csrsEq, h.cpu.noIrq, by rw [h.extEq]; exact .nil, h.dbgIdle, h.csrInv.dbgZero,
    h.adHwInv, h.csrInv.bridgeHwInv, h.csrInv.rstVec⟩

private theorem ActiveTrampChipInv.absPc_eq_wb {q : Baochip1xState.interp} {env : Bao1xBusEnvState}
    {ext : ExtSocPeriphsState} {memV : BitVec 1} {wbPc memPc : BitVec 32}
    (h : ActiveTrampChipInv q env ext 1#1 memV wbPc memPc) :
    CoreBridge.absPc qget(q.vexCore.cpuAclk) = wbPc := by
  have hZ := absPc_of_zeroExc qget(q.vexCore.cpuAclk) h.cpu.hadExc0 h.cpu.excV0
  rw [hZ, h.cpu.wbV_eq]; simp [(h.cpu.wbInfo rfl).1]

private theorem baochip1xOutOfParts_m2_valid_eq (v : VexCoreOut.interp)
    (s : CramAxiSocOut.interp) (c : VexCacheSramsOut.interp) :
    qget((baochip1xOutOfParts v s c) .m2Aw.valid) = qget((qget(s.m2Aw)) .valid) ∧
    qget((baochip1xOutOfParts v s c) .m2W.valid) = qget((qget(s.m2W)) .valid) ∧
    qget((baochip1xOutOfParts v s c) .m2Ar.valid) = qget((qget(s.m2Ar)) .valid) :=
  ⟨rfl, rfl, rfl⟩

private theorem csrSubsysActiveIdleInv_chipFields {q : Baochip1xState.interp}
    (h : CsrSubsysActiveIdleInv qget(q.soc.csrSubsys)) :
    debugResetSyncOf q = { debugReset := 0#1, resetDebugLogic := 0#1 } ∧
    CsrBridgeHwInv (csrBridgeOf q) ∧
    (resetStatusOf q).latchedValue = BOOT0_RESET_PC :=
  ⟨h.dbgZero, h.bridgeHwInv, h.rstVec⟩

private theorem bothAdaptersHwInv_of_soc {q : Baochip1xState.interp}
    {s : CramAxiSocState.interp} (hS : qget(q.soc) = s)
    (h0r : AdapterRdMRreadyInv qget(s.adapter0).1)
    (h0w : AdapterWrStateIsArch qget(s.adapter0).2.1)
    (h1r : AdapterRdMRreadyInv qget(s.adapter1).1)
    (h1w : AdapterWrStateIsArch qget(s.adapter1).2.1) : BothAdaptersHwInv q := by
  rcases q with ⟨v, c, soc, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hS; subst hS
  exact ⟨h0r, h0w, h1r, h1w⟩

private theorem chip_csrs_noIrq_of_cpu {q : Baochip1xState.interp}
    {c : Core.CpuAclkState.interp} (hC : qget(q.vexCore.cpuAclk) = c)
    (hCsr : csrsAgree32 (cpuCsrTrap c).1 boot0TrampKrakenCsrs)
    (hNo : NoActiveIrq (cpuCsrTrap c)) :
    csrsAgree32 qget(q.vexCore.cpuAclk.csrTrap.file) boot0TrampKrakenCsrs ∧
    NoActiveIrq qget(q.vexCore.cpuAclk.csrTrap) := by
  rcases q with ⟨⟨cpu, dbg, tp, tn, ⟨⟩⟩, cs, soc, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hC; subst hC
  exact ⟨hCsr, hNo⟩

/-- **Active-Clock (`aclkPos = 1#1`) Single-Cycle `11,548`-FF `qBaochip1xSiliconWrap` Step
(`quartz_activeTramp_step`):** genuinely clocks the full `11,548`-FF chip (CPU + Debug + Crossbar
+ M0/M1 Adapters + CSR Subsystem) on `boot0ConcreteActiveWrapIn` (`aclkPos = 1#1, rst = 0#1`). -/
private theorem quartz_activeTramp_step
    (q : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (ext : ExtSocPeriphsState) (wbV memV : BitVec 1) (wbPc memPc : BitVec 32)
    (hInv : ActiveTrampChipInv q env ext wbV memV wbPc memPc)
    (hS1 : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q.vexCore.cpuAclk))).s1InValid = 0#1 ∨
      memV = 0#1) :
    let wInp := feedChipRams18 rams (feedChipBusEnv env
      (feedChipExtPeriphs ext boot0ConcreteActiveWrapIn))
    let r := qBaochip1xSiliconWrap.stepFn q wInp
    let out2319 := projSiliconOut r.2
    let env' := Bao1xBusEnvState.step (busCmdOfSiliconOut out2319) env
    let ext' := ext.step (pAxiCmdOfSiliconOut out2319)
    (memV = 1#1 → ActiveTrampChipInv r.1 env' ext' memV 0#1 memPc 0#32) ∧
    (memV = 0#1 →
      CoreBridge.absPc qget(r.1 .vexCore.cpuAclk) = Boot0.PC_START ∧
      Boot0ChipKrakenRel r.1 env' ext' (mkTrampMmioState Boot0.PC_START 2)) := by
  intro wInp r out2319 env' ext'
  have hSe : qget(wInp.testSe) = 0#1 := rfl
  have hAtpg : qget(wInp.func.cacheSramExt.cmAtpg) = 0#1 := rfl
  have hDec := qBaochip1xSiliconWrap_step_decompose q wInp hSe hAtpg
  dsimp only at hDec
  change qget(r.1 .vexCore) = _ ∧ qget(r.1 .soc) = _ ∧ r.2 = _ at hDec
  let socIn := socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)
  obtain ⟨v⟩ := qCramAxiSoc_step_view qget(q.soc) socIn
  have hSocNext := v.hNextState; dsimp only [SocNextStateMatch] at hSocNext
  have hSub := v.hSubSteps; dsimp only [SocSubStepsMatch] at hSub
  have hRstIn : qget(socIn.rst) = 0#1 := rfl
  have hAclkIn : qget(socIn.ticks.tickAclkPos) = 1#1 := rfl
  have hAonIn : qget(socIn.ticks.tickAonPos) = 0#1 := rfl
  rw [hRstIn, hAclkIn] at hSocNext
  simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
    Bool.false_eq_true, ↓reduceIte] at hSocNext
  have hDbus0 := dbusAxiFullOut_idle_valids0 qget(q.vexCore.cpuAclk.dbusAxi) hInv.cpu.s2mV0
  have hCbSp := qAxiCrossbar_stepFn_split qget(q.soc.crossbar) v.cbIn
  have hCbEq : (qAxiCrossbar.stepFn qget(q.soc.crossbar) v.cbIn) = (v.cbRun, v.cbOut) := hSub.1.2
  have hCbInRst : qget(v.cbIn.rst) = 0#1 := by rw [hSub.1.1]; exact hRstIn
  have hCbAr0 : qget(v.cbIn.sAr.valid) = 0#1 := by rw [hSub.1.1]; exact hDbus0.2.2
  have hCbAw0 : qget(v.cbIn.sAw.valid) = 0#1 := by rw [hSub.1.1]; exact hDbus0.1
  have hCbR0 : qget((qvec3Get qget(v.cbIn.mRd.ports) ⟨0, by decide⟩) .rvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad0Idle.2.1
  have hCbR1 : qget((qvec3Get qget(v.cbIn.mRd.ports) ⟨1, by decide⟩) .rvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad1Idle.2.1
  have hCbR2 : qget((qvec3Get qget(v.cbIn.mRd.ports) ⟨2, by decide⟩) .rvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.envR0
  have hCbB0 : qget((qvec3Get qget(v.cbIn.mWr.ports) ⟨0, by decide⟩) .bvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad0Idle.2.2.2.2.1
  have hCbB1 : qget((qvec3Get qget(v.cbIn.mWr.ports) ⟨1, by decide⟩) .bvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad1Idle.2.2.2.2.1
  have hCbB2 : qget((qvec3Get qget(v.cbIn.mWr.ports) ⟨2, by decide⟩) .bvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.envB0
  have hRdPres := qAxiCrossbar_rd_m2Idle_preserved qget(q.soc.crossbar.rd) qget(v.cbIn.sAr)
    qget(v.cbIn.sRready) qget(v.cbIn.mRd) hInv.cbIdle.1 hCbAr0 hCbR0 hCbR1 hCbR2
  have hWrPres := qAxiCrossbar_wr_m2Idle_preserved qget(q.soc.crossbar.wr) qget(v.cbIn.sAw)
    qget(v.cbIn.sW) qget(v.cbIn.sBready) qget(v.cbIn.mWr) hInv.cbIdle.2 hCbAw0 hCbB0 hCbB1 hCbB2
  rw [hCbInRst, hCbEq] at hCbSp
  have hCbRunIdle : CrossbarM2IdleInv v.cbRun :=
    ⟨by rw [hCbSp.1]; exact hRdPres.1, by rw [hCbSp.2.1]; exact hWrPres.1⟩
  have hOutM : ∀ k : Fin 3,
      qget((qvec3Get qget(v.cbOut.mAr.ports) k) .valid) = 0#1 ∧
      qget((qvec3Get qget(v.cbOut.mAw.ports) k) .valid) = 0#1 ∧
      qget((qvec3Get qget(v.cbOut.mWb.w) k) .valid) = 0#1 := fun k => by
    have hAr := congrArg Prod.fst hCbSp.2.2.2.2.1
    have hAw := congrArg Prod.fst hCbSp.2.2.2.2.2.2.2.2.2.1
    have hWb := congrArg Prod.fst hCbSp.2.2.2.2.2.2.2.2.2.2
    exact
      ⟨by change qget((qvec3Get (qget(v.cbOut.mAr)).1 k) .valid) = 0#1
          rw [hAr]; exact (hRdPres.2.2.2 k).1,
       by change qget((qvec3Get (qget(v.cbOut.mAw)).1 k) .valid) = 0#1
          rw [hAw]; exact (hWrPres.2.2.2.2 k).1,
       by change qget((qvec3Get (qget(v.cbOut.mWb)).1 k) .valid) = 0#1
          rw [hWb]; exact (hWrPres.2.2.2.2 k).2.1⟩
  have hAd0RunIdle : AdapterIdleInv v.ad0Run := by
    rw [← hSub.2.2.2.2.2.1.2]
    exact adapterIdleInv_preserved qget(q.soc.adapter0) v.ad0In hInv.ad0Idle
      (by rw [hSub.2.2.2.2.2.1.1]; exact (hOutM ⟨0, by decide⟩).1)
      (by rw [hSub.2.2.2.2.2.1.1]; exact (hOutM ⟨0, by decide⟩).2.1)
      (by rw [hSub.2.2.2.2.2.1.1]; exact (hOutM ⟨0, by decide⟩).2.2)
  have hAd1RunIdle : AdapterIdleInv v.ad1Run := by
    rw [← hSub.2.2.2.2.2.2.1.2]
    exact adapterIdleInv_preserved qget(q.soc.adapter1) v.ad1In hInv.ad1Idle
      (by rw [hSub.2.2.2.2.2.2.1.1]; exact (hOutM ⟨1, by decide⟩).1)
      (by rw [hSub.2.2.2.2.2.2.1.1]; exact (hOutM ⟨1, by decide⟩).2.1)
      (by rw [hSub.2.2.2.2.2.2.1.1]; exact (hOutM ⟨1, by decide⟩).2.2)
  have hAd0Hw' : AdapterRdMRreadyInv v.ad0Run.1 ∧ AdapterWrStateIsArch v.ad0Run.2.1 := by
    rw [← hSub.2.2.2.2.2.1.2]
    exact ⟨adapter_rd_mRready_inv_preserved _ _ hInv.adHwInv.1,
           adapter_wr_state_isArch _ _ hInv.adHwInv.2.1⟩
  have hAd1Hw' : AdapterRdMRreadyInv v.ad1Run.1 ∧ AdapterWrStateIsArch v.ad1Run.2.1 := by
    rw [← hSub.2.2.2.2.2.2.1.2]
    exact ⟨adapter_rd_mRready_inv_preserved _ _ hInv.adHwInv.2.2.1,
           adapter_wr_state_isArch _ _ hInv.adHwInv.2.2.2⟩
  have hDbgMoore := debugAclkMooreOut_quiescent qget(q.vexCore.debugAclk) hInv.dbgIdle
  have hCsrInM := hSub.2.2.2.1; dsimp only [SocCsrInMatch] at hCsrInM
  have hCsrAw0 : qget(v.csrIn.csrBus.awValid) = 0#1 := by
    change qget((qget(v.csrIn.csrBus)) .awValid) = 0#1
    rw [hCsrInM.2.2.1, hSub.2.1.1]; exact hInv.ad1Idle.2.2.2.2.2.1
  have hCsrW0 : qget(v.csrIn.csrBus.wValid) = 0#1 := by
    change qget((qget(v.csrIn.csrBus)) .wValid) = 0#1
    rw [hCsrInM.2.2.1, hSub.2.1.1]; exact hInv.ad1Idle.2.2.2.2.2.2
  have hCsrAr0 : qget(v.csrIn.csrBus.arValid) = 0#1 := by
    change qget((qget(v.csrIn.csrBus)) .arValid) = 0#1
    rw [hCsrInM.2.2.1, hSub.2.1.1]; exact hInv.ad1Idle.2.2.1
  have hCsrStep := qCsrSubsys_activeIdle_step qget(q.soc.csrSubsys) v.csrIn hInv.csrInv
    (by rw [hCsrInM.1, hAclkIn, hAonIn]) (by rw [hCsrInM.2.1]; exact hRstIn)
    (by rw [hCsrInM.2.2.2.2.2.2.1]; exact hDbgMoore.2.1) hCsrAw0 hCsrW0 hCsrAr0
  have hCsrEqN : (qCsrSubsys.stepFn qget(q.soc.csrSubsys) v.csrIn).1 = v.csrNxt :=
    congrArg Prod.fst hSub.2.2.2.2.1
  have hCsrEqO : (qCsrSubsys.stepFn qget(q.soc.csrSubsys) v.csrIn).2 = v.csrOut :=
    congrArg Prod.snd hSub.2.2.2.2.1
  dsimp only at hCsrStep
  rw [hCsrEqN, hCsrEqO] at hCsrStep
  have hSocVexRst : qget((qCramAxiSoc.stepFn qget(q.soc) socIn).2 .vexReset) = 0#1 := by
    rw [v.hCoreUser.2.2.2]; exact hCsrStep.2.1
  have hSocCpuIrq : qget((qCramAxiSoc.stepFn qget(q.soc) socIn).2 .cpuIrq) = 0#32 := by
    rw [v.hResetIrq.2, hCsrStep.2.2.1, hCsrStep.2.2.2.1]; decide
  let vexIn := vexInOfBaochip1x q wInp
  have hNoEb : qget((Core.combEval Core.stepCpuAclk
      (qget(q.vexCore.cpuAclk),
        (qget(vexIn.rst), qget(vexIn.externalResetVector), qget(vexIn.extIrq), qget(vexIn.ibusRsp),
         qget(vexIn.dbusAxi), qget(vexIn.sramRd),
         Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk),
         qget(q.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1 :=
    (stepCpuAclk_dbgTap_execEbreak_eq _ _).trans hInv.cpu.exEb0
  have hVexDec := CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu qget(q.vexCore) vexIn
    hInv.dbgIdle rfl hInv.fccEq hNoEb
  have hVexQ := CoreBridge.qVexRiscvCore_domain_quiescence qget(q.vexCore) vexIn
  have hTckHold : qget((qVexRiscvCore.stepFn qget(q.vexCore) vexIn).1 .jtagTckPos) =
      qget(q.vexCore.jtagTckPos) := hVexQ.2.1 rfl
  have hBuf0Eq := qVexRiscvCore_aclk1_buf0_eq qget(q.vexCore) vexIn rfl
  have hDbgMQ : DebugMooreQuiescent
      (Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk)) :=
    debugMooreQuiescent_of_debugAclkIdle qget(q.vexCore.debugAclk) hInv.dbgIdle
  have hCpuStep := tramp_cpu_step qget(q.vexCore.cpuAclk)
    (qget(vexIn.rst), qget(vexIn.externalResetVector), qget(vexIn.extIrq), qget(vexIn.ibusRsp),
     qget(vexIn.dbusAxi), qget(vexIn.sramRd),
     Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk),
     qget(q.vexCore.jtagTckNeg.tdoReg), ())
    wbV memV wbPc memPc hInv.cpu hS1 hSocVexRst hSocCpuIrq hDbgMQ
  have hBusCmd0 :
      (busCmdOfSiliconOut out2319).awValid = 0#1 ∧
      (busCmdOfSiliconOut out2319).wValid = 0#1 ∧
      (busCmdOfSiliconOut out2319).arValid = 0#1 := by
    dsimp only [out2319]
    rw [busCmdOfSiliconOut_projSiliconOut]
    dsimp only [busCmdOfChipOut]
    rw [hDec.2.2]
    exact ⟨by rw [(baochip1xOutOfParts_m2_valid_eq _ _ _).1, v.hBusMboxOut.2.2.2.2.2.1]
              exact (hOutM ⟨2, by decide⟩).2.1,
      by rw [(baochip1xOutOfParts_m2_valid_eq _ _ _).2.1, v.hBusMboxOut.2.2.2.2.2.2.1]
         exact (hOutM ⟨2, by decide⟩).2.2,
      by rw [(baochip1xOutOfParts_m2_valid_eq _ _ _).2.2, v.hBusMboxOut.2.2.2.2.2.2.2.2.1]
         exact (hOutM ⟨2, by decide⟩).1⟩
  have hEnv' : env'.extMem = boot0ConcretePhysMem ∧ env'.rValid = 0#1 ∧ env'.bValid = 0#1 := by
    dsimp only [env']
    simp [Bao1xBusEnvState.step, hBusCmd0.1, hBusCmd0.2.1, hBusCmd0.2.2,
      hInv.extMemEq, hInv.envR0, hInv.envB0]
  have hPAxi := qBaochip1xSiliconWrap_pAxi_all_pins q wInp
  have hExt' : ext' = { regs := fun _ => 0#32, m0Log := [] } := by
    dsimp only [ext', out2319, r]; rw [hInv.extEq]
    have hAw0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).awValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.1]; exact hInv.ad0Idle.2.2.2.2.2.1
    have hW0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).wValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.2.1]; exact hInv.ad0Idle.2.2.2.2.2.2
    have hAr0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).arValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.2.2.2.1]; exact hInv.ad0Idle.2.2.1
    simp [ExtSocPeriphsState.step, hAw0, hW0, hAr0]
  have hCpuEq : qget(r.1 .vexCore.cpuAclk) =
      (Core.combEval Core.stepCpuAclk
        (qget(q.vexCore.cpuAclk),
          (qget(vexIn.rst), qget(vexIn.externalResetVector), qget(vexIn.extIrq),
           qget(vexIn.ibusRsp), qget(vexIn.dbusAxi), qget(vexIn.sramRd),
           Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk),
           qget(q.vexCore.jtagTckNeg.tdoReg), ()))).1 := by
    change qget((qget(r.1 .vexCore)) .cpuAclk) = _
    rw [hDec.1]; exact hVexDec.2.1
  have hDbg' : DebugAclkIdle qget(r.1 .vexCore.debugAclk) := by
    change DebugAclkIdle qget((qget(r.1 .vexCore)) .debugAclk)
    rw [hDec.1]; exact hVexDec.1
  have hAdHw' : BothAdaptersHwInv r.1 :=
    bothAdaptersHwInv_of_soc hDec.2.1
      (by rw [hSocNext.2.1]; exact hAd0Hw'.1) (by rw [hSocNext.2.1]; exact hAd0Hw'.2)
      (by rw [hSocNext.2.2.1]; exact hAd1Hw'.1) (by rw [hSocNext.2.2.1]; exact hAd1Hw'.2)
  have hCsrInv' : CsrSubsysActiveIdleInv qget(r.1 .soc.csrSubsys) := by
    change CsrSubsysActiveIdleInv qget((qget(r.1 .soc)) .csrSubsys)
    rw [hDec.2.1, hSocNext.2.2.2.2.2.2]; exact hCsrStep.1
  refine ⟨fun hM1 => ?_, fun hM0 => ?_⟩
  · exact
      { cpu      := by rw [hCpuEq]; exact hCpuStep.1 hM1
      , dbgIdle  := hDbg'
      , fccEq    := by
          change qget((qget(r.1 .vexCore)) .jtagTckPos.flowCcSrc.target) =
            qget((qget(r.1 .vexCore)) .debugAclk.jtagAclk.flowCcDst.buf0)
          rw [hDec.1, hBuf0Eq]
          exact congrArg (fun (tp : Debug.JtagTckPosState.interp) => qget(tp.flowCcSrc.target))
            hTckHold
      , cbIdle   := by
          change CrossbarM2IdleInv qget((qget(r.1 .soc)) .crossbar)
          rw [hDec.2.1, hSocNext.1]; exact hCbRunIdle
      , ad0Idle  := by
          change AdapterIdleInv qget((qget(r.1 .soc)) .adapter0)
          rw [hDec.2.1, hSocNext.2.1]; exact hAd0RunIdle
      , ad1Idle  := by
          change AdapterIdleInv qget((qget(r.1 .soc)) .adapter1)
          rw [hDec.2.1, hSocNext.2.2.1]; exact hAd1RunIdle
      , adHwInv  := hAdHw'
      , csrInv   := hCsrInv'
      , extMemEq := hEnv'.1
      , envR0    := hEnv'.2.1
      , envB0    := hEnv'.2.2
      , extEq    := hExt' }
  · obtain ⟨hD2, hE2, hM2, hW2, hR2, hC2, hN2, hH2, hX2, hM2s2, hS2m2⟩ := hCpuStep.2 hM0
    have hPc2 : CoreBridge.absPc qget(r.1 .vexCore.cpuAclk) = Boot0.PC_START := by
      rw [hCpuEq, absPc_of_zeroExc _ hH2 hX2]; simp [hW2, hM2, hE2, hD2]
    have hRegs2 : regsAgree32
        (qvecGet (cpuRegFile qget(r.1 .vexCore.cpuAclk)).2.2.1)
        (mkTrampMmioState Boot0.PC_START 2).mach.data.regs := by
      intro rIdx; rw [hCpuEq, hR2]; cases rIdx <;> rfl
    have hMem2 : memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(r.1 .vexCore.cpuAclk)) env'.extMem)
        (mkTrampMmioState Boot0.PC_START 2).mach.data.dmem := by
      rw [hCpuEq, applyPendingDbusWrites_idle _ _ hS2m2 hM2s2, hEnv'.1]
      intro a b hg
      change Boot0.boot0ConcreteDmem.get? a = some b at hg
      change (match Boot0.boot0ConcreteDmem.get? a with | some b => b.toBitVec | none => 0#8) =
        b.toBitVec
      rw [hg]
    have hCsrF := csrSubsysActiveIdleInv_chipFields hCsrInv'
    have hCN := chip_csrs_noIrq_of_cpu hCpuEq hC2 hN2
    refine ⟨hPc2,
      { regsEq       := hRegs2
      , memEq        := hMem2
      , memLayout    := Boot0.bao1xBoot0_endToEnd_nonvacuity_witness.1
      , pcEq         := by rw [hPc2]; rfl
      , csrsEq       := hCN.1
      , noActiveIrq  := hCN.2
      , m0LogRefines := by rw [hExt']; exact .nil
      , debugIdle    := hDbg'
      , dbgRstZero   := hCsrF.1
      , adaptersInv  := hAdHw'
      , csrBridgeInv := hCsrF.2.1
      , rstVecBoot0  := hCsrF.2.2 }⟩

private theorem siliconFunctionalPins_activeWithRst (r : BitVec 1) :
    SiliconFunctionalPins (qupd(boot0ConcreteActiveWrapIn with func.rst := r)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨w, hw⟩ =>
    match w, hw with
    | 0, _ | 1, _ | 2, _ | 3, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem boot0ConcreteActiveWrapIn_pins :
    SiliconFunctionalPins boot0ConcreteActiveWrapIn :=
  siliconFunctionalPins_activeWithRst 0#1

private theorem boot0Tramp0_bareMModeInv (rams0 : CacheRams16)
    (hZeroIc : ∀ w s, tagWordValid ((rams0.icacheTags w).mem s) = 0#1)
    (hZeroDc : ∀ w s, tagWordValid ((rams0.dcacheTags w).mem s) = 0#1) :
    CoreBareMModeInv (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), rams0) := by
  let s : CoreBridge.CoreWithRams := (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), rams0)
  have hEx0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1 := rfl
  have hM2s0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).m2s.valid = 0#1 := rfl
  have hS2m0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).s2m.valid = 0#1 := rfl
  have hPrivArch : Specs.CoreStageSpecs.privBitsIsArch Arch.VexRiscv.PrivMode.machine.toQ := by
    simp [Specs.CoreStageSpecs.privBitsIsArch, Arch.VexRiscv.PrivMode.toQ,
      Arch.VexRiscv.PrivMode.ofQ, Arch.VexRiscv.PrivMode.isArch]
  have hPcAl : Boot0.PC_START.extractLsb' 0 2 = 0#2 := by decide
  exact
    { coreInv := CoreInvBundle.holds_intro coreInvConcrete s
        ⟨fun _ => (by change Boot0.PC_START.extractLsb' 0 1 = 0#1; decide),
         fun ⟨h, _⟩ => (by cases h)⟩
        ⟨fun h => (by rw [hEx0] at h; cases h), fun _ h => (by cases h), fun _ h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
        ⟨fun _ => rfl, fun h => (by cases h)⟩
        (by change (0#6 : BitVec 6).toNat ≤ 33; decide) (fun _ h => (by cases h))
        ⟨hPrivArch, hPrivArch, fun h => (by cases h), Or.inl rfl⟩
        ⟨(by change (0#3 : BitVec 3).ule 4#3 = true; decide), fun h => absurd rfl h⟩
        ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩, Or.inl rfl, fun _ => ⟨rfl, rfl⟩,
         fun h => (by cases h), fun set _ _ _ w1 _ h1 => (by rw [hZeroIc w1 set] at h1; cases h1),
         fun set _ _ w1 _ h1 => (by rw [hZeroDc w1 set] at h1; cases h1)⟩
        ⟨⟨fun h => (by rw [hM2s0] at h; cases h), Or.inl rfl,
          (by change (0#3 : BitVec 3).toNat ≤ 7; decide)⟩,
         ⟨rfl, fun h => (by rw [hS2m0] at h; cases h), fun h => (by rw [hM2s0] at h; cases h)⟩⟩
        (fun h => by rw [hEx0] at h; cases h)
    , aesMutex := ⟨fun h => (by rw [hEx0] at h; cases h), fun _ h => (by cases h),
                   fun _ h => (by cases h)⟩
    , bootX0ClrZero := rfl, fetchBooted := rfl
    , privMachine := by change (boot0TrampCsrFile.toQ).1 = _; rfl
    , satpBare := rfl, mieZero := rfl, sieZero := rfl
    , hadExcZero := rfl, excValidsZero := rfl, pendingIrqZero := rfl
    , decompBufZero := rfl, decompThrow2Zero := rfl
    , pcRegAligned := hPcAl, s2PcAligned := hPcAl, decodePcAligned := hPcAl
    , dcFlushWaitDoneZero := rfl, dcFlushStartZero := rfl
    , dcFlushDone := by change (0x80#8 : BitVec 8).extractLsb' 7 1 = 1#1; decide
    , icFlushPendZero := rfl
    , icFlushDone := by change (0x80#8 : BitVec 8).extractLsb' 7 1 = 1#1; decide
    , icFlushReadyPrevOne := rfl
    , ptwIdle := rfl, ptwShareZero := ⟨rfl, rfl⟩, dbusForkEnOne := ⟨rfl, rfl⟩
    , icDecTlbBypass := fun h => by cases h }

/-- **Active-Clock (`aclkPos = 1#1`) Live `k = 2, n = 2` Pre-Loaded Trampoline Drain Witness
(`boot0_trampoline_k2_n2_coupled`, `<= std3`):**
Starts from `boot0ConcreteTramp0Quartz` — which satisfies `CoreBareMModeInv` (incl.
`coreInvConcrete.holds`), POR-reset CSRs (`mstatus = 0x1900`, `mtvec = 0x6000_0000`), and exact
`sliceWbInst`/`sliceMemInst` slices of `bao1x-boot0.img`'s two entry `jal x0` instructions — and
clocks the full `11,548`-FF `qBaochip1xSiliconWrap` for **2 genuinely active clock cycles
(`aclkPos = 1#1`, `SiliconFunctionalPins`, `rst = 0#1`)**, proving per-cycle `Boot0ChipKrakenRel`
(`relAt 0/1/2`), `tickToCycle`/`extMipFn`/`m1Read` coupling, and live hardware PC drain
`0x6000_0000 → 0x6000_0300 → 0x6000_0400` in lockstep with `Boot0.Boot0Step` (scope: drains the
two pre-loaded WB/MEM stages; does NOT prove a POR-to-trampoline ICache fetch/decode prefix). -/
theorem boot0_trampoline_k2_n2_coupled :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
      (extTrace : Nat → ExtSocPeriphsState) (stTrace : Nat → MmioState 32),
      CoreBareMModeInv (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), (ramTrace 0).cache) ∧
      (∀ k, QuartzBoot0ClosedRun boot0ConcreteTramp0Quartz
        (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace k) ∧
      Boot0QuartzTraceCoupled boot0ConcreteTramp0Quartz
        (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
        2 id (fun _ => 0#32) (fun _ _ bits => 0#bits) 2 stTrace ∧
      (let effIn := boot0EffIn (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
       CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 0)
         .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 ∧
       CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1)
         .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP1 ∧
       CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 2)
         .vexCore.cpuAclk) = Boot0.PC_START) ∧
      (stTrace 0).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0 ∧
      (stTrace 1).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP1 ∧
      (stTrace 2).mach.pc = Boot0.pc64 Boot0.PC_START := by
  let rams0 : ChipRams18 :=
    { cache :=
        { icacheBanks := fun _ => { mem := fun _ => 0#64, rdReg := 0#64 }
        , icacheTags  := fun _ => { mem := fun _ => 0#22, rdReg := 0#22 }
        , dcacheTags  := fun _ => { mem := fun _ => 0#22, rdReg := 0#22 }
        , dcacheData  := fun _ => { mem := fun _ => 0#32, rdReg := 0#32 } }
    , mbox := fun _ => { mem := fun _ => 0#32, rdReg := 0#32 } }
  let ext0 : ExtSocPeriphsState := { regs := fun _ => 0#32, m0Log := [] }
  obtain ⟨ramTr, envTr, extTr, hRam0, hEnv0, hExt0, hQAll⟩ :=
    QuartzBoot0ClosedRun.exists_run boot0ConcreteTramp0Quartz rams0 boot0ConcreteBusEnv ext0
      (fun _ => boot0ConcreteActiveWrapIn)
  have hBare0 : CoreBareMModeInv
      (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), (ramTr 0).cache) := by
    rw [hRam0]; exact boot0Tramp0_bareMModeInv rams0.cache (fun _ _ => rfl) (fun _ _ => rfl)
  have hInv0 : ActiveTrampChipInv boot0ConcreteTramp0Quartz (envTr 0) (extTr 0)
      1#1 1#1 Boot0.PC_ENTRY_TRAMP0 Boot0.PC_ENTRY_TRAMP1 := by
    have hCsr : CsrFileRec.ofQ (cpuCsrTrap qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)).1 =
        boot0TrampCsrFile := CsrFileRec.ofQ_toQ _
    have hCsrsAgree : csrsAgree32 (cpuCsrTrap qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)).1
        boot0TrampKrakenCsrs :=
      ⟨by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; decide, by rw [hCsr]; decide,
       by rw [hCsr]; decide, by rw [hCsr]; decide, by rw [hCsr]; rfl, by rw [hCsr]; rfl,
       by rw [hCsr]; decide, by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; decide,
       by decide, by decide, by decide⟩
    have hNoIrq : NoActiveIrq (cpuCsrTrap qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)) :=
      ⟨by rw [hCsr]; rfl, rfl, Or.inl (by rw [hCsr]; decide), Or.inl (by rw [hCsr]; rfl),
       by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; rfl⟩
    have hRegs0 : qvecGet (cpuRegFile qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)).2.2.1 =
        fun _ => 0#32 := by
      funext ⟨i, hi⟩
      exact (by decide : ∀ k : Fin 32, qvecGet (QVec.replicate 32 0#32) k = 0#32) ⟨i, hi⟩
    have hCb0 : CrossbarM2IdleInv qget(boot0ConcreteTramp0Quartz.soc.crossbar) :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ =>
          match i, hi with | 0, _ | 1, _ | 2, _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ =>
          match i, hi with | 0, _ | 1, _ | 2, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
    have hAdHw0 : BothAdaptersHwInv boot0ConcreteTramp0Quartz :=
      ⟨fun h => absurd h (by decide), trivial, fun h => absurd h (by decide), trivial⟩
    have hIrqAon0 : ∀ i : Fin 20,
        qget((qget(boot0ConcreteTramp0Quartz.soc.csrSubsys.irqBanks).getD
          IrqBankState.default i.val) .aon.pending) = 0#16 := fun ⟨i, hi⟩ => by
      have hAll : ∀ k : Fin 20,
          qget(((QVec.replicate 20 IrqBankState.default).getD
            IrqBankState.default k.val) .aon.pending) = 0#16 := by decide
      exact hAll ⟨i, hi⟩
    have hRstV0 : (ResetStatusState.ofQ
        qget(boot0ConcreteTramp0Quartz.soc.csrSubsys.resetStatus)).latchedValue =
        BOOT0_RESET_PC := by
      change (ResetStatusState.ofQ boot0ConcreteResetStatus.toQ).latchedValue = _
      rw [ResetStatusState.ofQ_toQ]; rfl
    refine
      { cpu :=
          { s2V0 := rfl, decPcEq := rfl, exV0 := rfl, exEb0 := rfl, memV_eq := rfl,
            memInfo := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            wbV_eq := rfl, wbInfo := fun _ => ⟨rfl, rfl, rfl, rfl⟩,
            ptwSh0 := ⟨rfl, rfl⟩, bootClr0 := rfl, regsZero := hRegs0,
            csrsEq := hCsrsAgree, noIrq := hNoIrq, extPrev0 := by rw [hCsr]; rfl,
            mie0 := by rw [hCsr]; rfl, sie0 := by rw [hCsr]; rfl,
            hadExc0 := rfl, excV0 := rfl, pend0 := rfl, ptwIdle := rfl, m2sV0 := rfl, s2mV0 := rfl }
      , dbgIdle := ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                    rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      , fccEq := rfl
      , cbIdle := hCb0
      , ad0Idle := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      , ad1Idle := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      , adHwInv := hAdHw0
      , csrInv := ⟨rfl, rfl, rfl, hIrqAon0, rfl, rfl, rfl, rfl, rfl, hRstV0, rfl⟩
      , extMemEq := by rw [hEnv0]; rfl
      , envR0 := by rw [hEnv0]; rfl
      , envB0 := by rw [hEnv0]; rfl
      , extEq := hExt0 }
  let effIn := boot0EffIn (fun _ => boot0ConcreteActiveWrapIn) ramTr envTr extTr
  have hStep0 := (quartz_activeTramp_step boot0ConcreteTramp0Quartz (ramTr 0) (envTr 0) (extTr 0)
    1#1 1#1 Boot0.PC_ENTRY_TRAMP0 Boot0.PC_ENTRY_TRAMP1 hInv0 (Or.inl rfl)).1 rfl
  have hRun0 := hQAll 2 0 (by decide)
  have hInv1 : ActiveTrampChipInv
      (qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1) (envTr 1) (extTr 1)
      1#1 0#1 Boot0.PC_ENTRY_TRAMP1 0#32 := by
    rw [hRun0.2.1, hRun0.2.2]; exact hStep0
  have hStep1 := (quartz_activeTramp_step
    (qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1) (ramTr 1) (envTr 1) (extTr 1)
    1#1 0#1 Boot0.PC_ENTRY_TRAMP1 0#32 hInv1 (Or.inr rfl)).2 rfl
  have hRun1 := hQAll 2 1 (by decide)
  have hPc0 : CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz
      effIn 0) .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 := hInv0.absPc_eq_wb
  have hPc1 : CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz
      effIn 1) .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP1 := hInv1.absPc_eq_wb
  have hPc2 : CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz
      effIn 2) .vexCore.cpuAclk) = Boot0.PC_START := hStep1.1
  have hRel2 : Boot0ChipKrakenRel
      (qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 2) (envTr 2) (extTr 2)
      (mkTrampMmioState Boot0.PC_START 2) := by
    rw [hRun1.2.1, hRun1.2.2]; exact hStep1.2
  let st0 := mkTrampMmioState Boot0.PC_ENTRY_TRAMP0 0
  let st1 := mkTrampMmioState Boot0.PC_ENTRY_TRAMP1 1
  let st2 := mkTrampMmioState Boot0.PC_START 2
  let stTr : Nat → MmioState 32 := fun i => match i with | 0 => st0 | 1 => st1 | _ => st2
  let envM := extSocPeriphsMmioEnv extTr id (fun _ => 0#32) (fun _ _ bits => 0#bits)
  have hJalGen : ∀ (pc tgt : BitVec 32) (imm : Int64) (tk : Nat),
      Boot0.boot0FetchDecode pc = some (4, ⟨.JAL .x0 (.int64 imm)⟩) →
      pc + imm.toBitVec.setWidth 32 = tgt → tgt.toNat % 2 = 0 →
      Boot0.Boot0Step envM (mkTrampMmioState pc tk) (mkTrampMmioState tgt (tk + 1)) := by
    intro pc tgt imm tk hD hT hA
    have hS := Boot0.boot0Step_jal (env := envM) (st := mkTrampMmioState pc tk) rfl hD hT hA
    rwa [Boot0.regFile_set_x0] at hS
  have hIsa0 : Boot0.Boot0Step envM st0 st1 :=
    hJalGen Boot0.PC_ENTRY_TRAMP0 Boot0.PC_ENTRY_TRAMP1 0x300 0 (by decide) (by decide) (by decide)
  have hIsa1 : Boot0.Boot0Step envM st1 st2 :=
    hJalGen Boot0.PC_ENTRY_TRAMP1 Boot0.PC_START 0x100 1 (by decide) (by decide) (by decide)
  refine ⟨ramTr, envTr, extTr, stTr, hBare0, hQAll, ?_, ⟨hPc0, hPc1, hPc2⟩, rfl, rfl, rfl⟩
  exact
    { pinsOk           := fun _ _ => boot0ConcreteActiveWrapIn_pins
    , run              := hQAll 2
    , perCycleCoupling := ⟨id, rfl, rfl, fun _ _ => Or.inr rfl,
        fun t ht => by
          match t with
          | 0 => exact hInv0.toRel hPc0
          | 1 => exact hInv1.toRel hPc1
          | 2 => exact hRel2
          | m + 3 => omega,
        fun t ht _ => by
          match t with
          | 0 => exact ⟨rfl, hInv0.cpu.extPrev0.symm, fun _ _ _ _ h => by cases h⟩
          | 1 => exact ⟨rfl, hInv1.cpu.extPrev0.symm, fun _ _ _ _ h => by cases h⟩
          | m + 2 => omega⟩
    , pcEntry0         := rfl
    , mtvecInRom       := by decide
    , isaSteps         := fun i hi => by
        match i with
        | 0 => exact hIsa0
        | 1 => exact hIsa1
        | m + 2 => omega }

/-- Standalone synthetic `ExtSocPeriphsState` bus-model pin-replay witness inhabiting
`Boot0EarlyInitPinWitness` (NOTE: uses `SocStepView.boot0EarlyInit_witness_bundle`'s synthetic
bus-model pin arrays `inps`/`outs`, NOT `qBaochip1xSiliconWrap.outAt`). -/
private theorem boot0EarlyInitPinWitness_nonvacuous :
    ∃ (ext : ExtSocPeriphsState) (inps : Nat → Baochip1xSiliconWrapIn.interp)
      (outs : Nat → BitVec 2319) (k : Nat) (stEnd : MmioState 32),
      Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
        inps outs k stEnd ∧
      ExtHwInitOnPins boot0SceramWord inps outs k ∧
      ExtSocPeriphsInitialized boot0SceramWord ext ∧
      ExtPeriphsDrained ext := by
  obtain ⟨log, inps, outs, k, hEarly, hExtLog, hNoClob, hBack, hPins, hExtInit, hDr, hRef⟩ :=
    boot0EarlyInit_witness_bundle
  let ext : ExtSocPeriphsState :=
    { regs := applyM0LogWrites (fun _ => 0#32) (m0EventsOf log), m0Log := m0EventsOf log }
  let stEnd := mkConcreteMmioState Boot0.PC_ENTRY_TRAMP0 log 0
  have hRel := mkConcreteQuartzAtPc_rel Boot0.PC_ENTRY_TRAMP0 log 0 ext hRef
  have hW : Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
      inps outs k stEnd :=
    { relEnd       := hRel
    , mtvecStartTr := rfl
    , m1Init       := mkConcreteQuartzAtPc_m1 Boot0.PC_ENTRY_TRAMP0
    , earlyInit    := hEarly
    , extLog       := hExtLog
    , pinsBacked   := hBack
    , extDrained   := hDr
    , noClobber    := hNoClob }
  exact ⟨ext, inps, outs, k, stEnd, hW, hPins, hExtInit, hDr⟩

/-- **HEADLINE 4 — Zero-Hypothesis Concrete Non-Vacuity Witness
(`baochip1xSilicon_boot0_closedRun_nonvacuity`, `<= std3`):**
Proves unconditionally (ZERO uninstantiated hypotheses!) concrete inhabitation across both real
active-clock `qBaochip1xSiliconWrap` execution and unit/bus-model interfaces:
1. Concrete `Boot0QuartzInitState boot0ConcreteInitQuartz` inhabitation,
2. Live active-clock (`aclkPos = 1#1`) `qBaochip1xSiliconWrap.stepFn` on `boot0ConcreteInitQuartz`
   driving physical pin `siliconOutCoreuserVex = 0x18#8` and next-cycle `coreuserVex = 0x18#8`,
3. Live active-clock (`aclkPos = 1#1`, `rst = 1#1`) POR reset on `qBaochip1xSiliconWrap` to
   `0x6000_0000` (`CoreResetState`, `BothAdaptersHwInv`, `CsrBridgeHwInv`),
4. Live active-clock (`aclkPos = 1#1`, `SiliconFunctionalPins`) **`k = 2, n = 2`**
   `QuartzBoot0ClosedRun` + `Boot0QuartzTraceCoupled` (`boot0_trampoline_k2_n2_coupled`) advancing
   `qBaochip1xSiliconWrap`'s `CoreBridge.absPc` across `0x6000_0000 → 0x6000_0300 → 0x6000_0400`
   in per-cycle lockstep (`relAt 0/1/2`) with `Boot0.Boot0Step`,
5. Sub-word 8-bit `LBU` M0 read refinement (`M0EventRefines` at `0x5000_0001`),
6. Standalone synthetic bus-model pin-replay inhabitation of `Boot0EarlyInitPinWitness` /
   `ExtHwInitOnPins` / `ExtSocPeriphsInitialized` / `ExtPeriphsDrained` (explicitly synthetic pin
   arrays, NOT `qBaochip1xSiliconWrap.outAt`; single-transaction hardware pin backing is proved in
   `SocStepView.m0_{write,read}_roundtrip_to_pins_and_log`),
7. Universal totality of `SiliconBoot0ClosedRun.exists_run`, and
8. Zero-hypothesis RFC 8032 strict Ed25519ph signature witness, all 4 burned-in 192-byte
   `MemHasVerifyingKey` keys, and concrete `Boot0Steps` early-init execution! -/
theorem baochip1xSilicon_boot0_closedRun_nonvacuity :
    Boot0QuartzInitState boot0ConcreteInitQuartz ∧
    (let res := qBaochip1xSiliconWrap.stepFn boot0ConcreteInitQuartz boot0ConcreteActiveWrapIn
     siliconOutCoreuserVex (projSiliconOut res.2) = BOOT0_COREUSER_VEX_BOOT0 ∧
     (coreUserOf res.1).pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0) ∧
    (let rstIn := qupd(boot0ConcreteActiveWrapIn with func.rst := 1#1)
     let st1 := (qBaochip1xSiliconWrap.stepFn Baochip1xState.default rstIn).1
     let cpu1 := qget(st1.vexCore.cpuAclk)
     CoreBridge.absPc cpu1 = Boot0.BOOT0_START ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).privilege = .M ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).satp = 0#32 ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).mtvec = Boot0.BOOT0_START ∧
     CoreResetState cpu1 ∧ BothAdaptersHwInv st1 ∧ CsrBridgeHwInv (csrBridgeOf st1)) ∧
    (∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
       (extTrace : Nat → ExtSocPeriphsState) (stTrace : Nat → MmioState 32),
       CoreBareMModeInv (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), (ramTrace 0).cache) ∧
       (∀ k, QuartzBoot0ClosedRun boot0ConcreteTramp0Quartz
         (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace k) ∧
       Boot0QuartzTraceCoupled boot0ConcreteTramp0Quartz
         (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
         2 id (fun _ => 0#32) (fun _ _ bits => 0#bits) 2 stTrace ∧
       (let effIn := boot0EffIn (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
        CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 0)
          .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 ∧
        CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1)
          .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP1 ∧
        CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 2)
          .vexCore.cpuAclk) = Boot0.PC_START) ∧
       (stTrace 0).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0 ∧
       (stTrace 1).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP1 ∧
       (stTrace 2).mach.pc = Boot0.pc64 Boot0.PC_START) ∧
    M0EventRefines (.read 0x5000_0001#32 0xab#32 8) (.read 0x5000_0001#32 0x0000_ab00#32 32) ∧
    (∃ (ext : ExtSocPeriphsState) (inps : Nat → Baochip1xSiliconWrapIn.interp)
       (outs : Nat → BitVec 2319) (k : Nat) (stEnd : MmioState 32),
       Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
         inps outs k stEnd ∧
       ExtHwInitOnPins boot0SceramWord inps outs k ∧
       ExtSocPeriphsInitialized boot0SceramWord ext ∧
       ExtPeriphsDrained ext) ∧
    (∀ (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
         BitVec Baochip1xState.size × BitVec 2319) (a0 : BitVec Baochip1xState.size)
       (rams0 : ChipRams18),
       ∃ ramTrace envTrace extTrace,
         ramTrace 0 = rams0 ∧
         ∀ k, SiliconBoot0ClosedRun siliconStep a0 (fun _ => boot0ConcreteActiveWrapIn)
           ramTrace envTrace extTrace k) ∧
    (Boot0.rfc8032Ed25519phStrictOracle.validPubkey Boot0.rfc8032DemoPk ∧
     Boot0.rfc8032Ed25519phStrictOracle.sigAccepted Boot0.rfc8032DemoPk Boot0.rfc8032DemoSig
       Boot0.BOOT1_START 0#32 0#32 Boot0.boot0ConcreteDmem ∧
     (∀ k : Fin 4, ∃ dmemVk : Mem 32,
       Boot0.MemHasVerifyingKey dmemVk 0x611f_0000#32 (Boot0.bao1xBoot0Pubkeys k).pk ∧
       Boot0.rfc8032Ed25519phStrictOracle.validPubkey (Boot0.bao1xBoot0Pubkeys k).pk) ∧
     (∃ nCu stCu, Boot0.Boot0Steps Boot0.boot0ConcreteEnv nCu Boot0.boot0ConcreteInitState stCu ∧
       stCu.mach.pc = Boot0.pc64 0x6000_2c18#32 ∧ Boot0.RrcSecModeInit stCu.mmioLog ∧
       Boot0.CoreUserBoot0Init stCu.mmioLog)) := by
  have hInit := mkConcreteQuartzAtPc_init Boot0.PC_ENTRY_TRAMP0
  have hLive := qBaochip1x_boot0Init_coreuserVex_0x18 boot0ConcreteInitQuartz
    boot0ConcreteActiveWrapIn hInit boot0ConcreteActiveWrapIn_pins rfl rfl
  have hPor :
      let rstIn := qupd(boot0ConcreteActiveWrapIn with func.rst := 1#1)
      let st1 := (qBaochip1xSiliconWrap.stepFn Baochip1xState.default rstIn).1
      let cpu1 := qget(st1.vexCore.cpuAclk)
      CoreBridge.absPc cpu1 = Boot0.BOOT0_START ∧
      (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).privilege = .M ∧
      (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).satp = 0#32 ∧
      (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).mtvec = Boot0.BOOT0_START ∧
      CoreResetState cpu1 ∧ BothAdaptersHwInv st1 ∧ CsrBridgeHwInv (csrBridgeOf st1) := by
    let rstIn := qupd(boot0ConcreteActiveWrapIn with func.rst := 1#1)
    have hR := Boot0.qBaochip1xSiliconWrap_reset_to_boot0 Baochip1xState.default rstIn
      (siliconFunctionalPins_activeWithRst 1#1) rfl rfl rfl
    exact ⟨hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1⟩
  have hE2e := Boot0.bao1xBoot0_endToEnd_nonvacuity_witness
  have hRfc := Boot0.rfc8032_strict_sig_nonvacuous Boot0.boot0ConcreteDmem
  refine ⟨hInit, ⟨hLive.1, hLive.2.1⟩, hPor, boot0_trampoline_k2_n2_coupled,
    m0EventRefines_lbu_nonvacuous, boot0EarlyInitPinWitness_nonvacuous, ?_,
    ⟨hRfc.1, hRfc.2.1, Boot0.memHasVerifyingKey_nonvacuous_boot0_pubkeys 0x611f_0000#32,
     hE2e.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  intro siliconStep a0 r0
  obtain ⟨rT, eT, xT, hR0, _, _, hSiAll⟩ :=
    SiliconBoot0ClosedRun.exists_run siliconStep a0 r0 boot0ConcreteBusEnv
      { regs := fun _ => 0#32, m0Log := [] } (fun _ => boot0ConcreteActiveWrapIn)
  exact ⟨rT, eT, xT, hR0, hSiAll⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`: strictly `[propext, Classical.choice, Quot.sound]`) -/

/-- Short-named `<= 100c` axiom-guard theorems transitively exercising each of the 4 headlines. -/
theorem boot0Quartz_e2e_ax
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (tickToCycle : Nat → Nat) (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (n : Nat) (stTrace : Nat → MmioState 32) (oracle : Boot0.SigCheckOracle)
    (hCoupled : Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
      tickToCycle extMipFn m1Read n stTrace)
    (hEmpty0 : (extTrace 0).m0Log = [])
    (hValidStrb : ValidRiscvM0Writes q0 inputs ramTrace envTrace extTrace k)
    (hMtvec : (stTrace n).mach.data.csrs.mtvec = BOOT0_MTVEC_ADDR)
    (hM1 : Boot0M1InitRegisters
      (qBaochip1xSiliconWrap.stateAt q0 (boot0EffIn inputs ramTrace envTrace extTrace) k))
    (hEarly : Boot0.EarlyInitComplete (stTrace n).mach.data.csrs (stTrace n).mmioLog)
    (hExtLog : EarlyInitM0LogExt (stTrace n).mmioLog)
    (hPinsBacked :
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      M0LogBackedByPins effIn
        (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t))
        0 k (extTrace k).m0Log)
    (hExtDrained : ExtPeriphsDrained (extTrace k))
    (hNoClob : M0NoClobberAfterInit (extTrace k).m0Log) :
    Boot0QuartzInitState
      (qBaochip1xSiliconWrap.stateAt q0 (boot0EffIn inputs ramTrace envTrace extTrace) k) :=
  (baochip1xQuartz_boot0_earlyInit_and_security q0 inputs ramTrace envTrace extTrace k
    tickToCycle extMipFn m1Read n stTrace oracle hCoupled hEmpty0 hValidStrb
    hMtvec hM1 hEarly hExtLog hPinsBacked hExtDrained hNoClob).2.1

theorem boot0Silicon_earlyInit_ax
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat) (stEnd : MmioState 32)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hSiRun : SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k)
    (hEmpty0 : (extTrace 0).m0Log = [])
    (hValidWr : ValidRiscvM0WritesSilicon siliconStep a0 inputs ramTrace envTrace extTrace k)
    (hInitW :
      let bij := Classical.choice hCert.bijection.2.2
      let q0 := unpackSiliconState bij invBit a0
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k →
      Boot0EarlyInitPinWitness
        (qBaochip1xSiliconWrap.stateAt q0 effIn k) (envTrace k) (extTrace k)
        effIn (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)) k stEnd) :
    ExtSocPeriphsInitialized boot0SceramWord (extTrace k) :=
  (baochip1xSilicon_boot0_earlyInit_of_cert hCert a0 inputs ramTrace envTrace extTrace k
    stEnd hPins hSiRun hEmpty0 hValidWr hInitW).2.2.1

theorem boot0Silicon_secCrypto_ax
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (extTrace : Nat → ExtSocPeriphsState) (tickToCycle : Nat → Nat)
    (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (oracle : Boot0.SigCheckOracle) :
    Boot0.boot0AuditCaveats.holds :=
  (baochip1xSilicon_boot0_security_and_crypto_of_cert hCert extTrace tickToCycle extMipFn
    m1Read oracle).2.2.1.2

theorem boot0Silicon_nonvacuity_ax : Boot0QuartzInitState boot0ConcreteInitQuartz :=
  baochip1xSilicon_boot0_closedRun_nonvacuity.1

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Quartz_e2e_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Quartz_e2e_ax

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Silicon_earlyInit_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Silicon_earlyInit_ax

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Silicon_secCrypto_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Silicon_secCrypto_ax

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Silicon_nonvacuity_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Silicon_nonvacuity_ax

end -- public section

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
