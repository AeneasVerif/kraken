/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateTypes
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateRvc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateMulDiv
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateCore
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateICache
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateQspi
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgatePeriphs
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Variant A4 (`S`, `1,268` FFs) `tt_um_tv0bio_harvard` SoC Architecture in Agate (`AgateSoc`)

Pure cycle-accurate hardware semantics for Variant A4 (`1,268` FFs = `173` AON + `1,095` gated):
- **Address Map:** `0x0000_0000..1F_FFFF` Flash, `0x0040_0000..5F_FFFF` PSRAM,
  `0x0080_0000..00FF` MMIO (`MmioReg`), `0x2000_0000..01FF` `512 B` D-TCM.
- **Variant A4 (`S`) Delta:** `qspiCfg : BitVec 9` (reset `2#9`, bit `8` = `QSPI_CFG[13]`
  `earlyRestartEn` toggling Word-0 non-aborting early-restart in `AgateICache`, `80` FFs).
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_enum! (width := 3) SocFsm where
  | fetch := 0 | sramW := 1 | exec := 2 | mulWait := 3
  | memWait := 4 | dreadW := 5 | mmioRd := 6 | fastSt := 7
quartz_enum! (width := 4) MmioReg where
  | uartData := 0 | uartCtrl := 1 | timer := 2 | wfe := 4 | wakeTgt := 5
  | qspiCfg := 8 | ioCfg := 9 | rawSpi := 10 | wdt := 11
  | dac := 12 | adc := 13 | exti := 14 | none := 15
quartz_struct! AgateFetchBuf where (hi16 : BitVec 16) (valid pend : BitVec 1)
end

@[expose] public section
def agateSocStateTy : QType :=
  .struct "AgateSocStateA4"
    [ ("wfe", AgateWfeState.qtype),       ("timer", AgateTimerState.qtype)
    , ("rstSyncTop", .bits 2),            ("core", AgateCoreState.qtype)
    , ("mul", AgateMulDivState.qtype),    ("qspi", AgateQspiState.qtype)
    , ("uart", AgateUartState.qtype),     ("irq", AgateIrqState.qtype)
    , ("pinmux", AgatePinmuxState.qtype), ("icache", AgateICacheState.qtype)
    , ("fbuf", AgateFetchBuf.qtype),      ("fsm", SocFsm.qtype)
    , ("irStrad", .bool),                 ("mmioOffQ", MmioReg.qtype)
    , ("irWordHi", .bits 30),             ("irIsComp", .bool)
    , ("irValid", .bool),                 ("uartBaud", .bits 12)
    , ("uartLoopback", .bool),            ("qspiCfg", .bits 9)
    , ("cacheCfg", .bits 4),              ("extiPend", .bits 8)
    , ("mixed", AgateMixedState.qtype) ]

def agateSocResetState : agateSocStateTy.interp :=
  ( agateWfeReset.toQ, agateTimerReset.toQ, 0#2, agateCoreReset.toQ
  , QType.default AgateMulDivState.qtype, agateQspiReset.toQ, agateUartReset.toQ
  , QType.default AgateIrqState.qtype, agatePinmuxReset.toQ, QType.default AgateICacheState.qtype
  , QType.default AgateFetchBuf.qtype
  , 0#3, 0#1, 0#4, 0#30, 0#1, 0#1, 0x008#12, 0#1, 2#9, 0#4, 0#8, agateMixedReset.toQ, () )

/-- M-mode & bring-up CSR decode table returning `(csrKnown, csrRdata)`. -/
def aSocCsrRead (irq : AExpr (.base AgateIrqState.qtype)) (timerCyc mepcPre : AB 32)
    (effDbgEn pend2 pend1 pend0 : ABool) (csrA : AB 12) :
    AEExpr (.base (.pair .bool (.bits 32))) :=
  (agate|
    let irq := $irq
    match $csrA with
    | CsrAddr.mstatus  => (true, zext(irq.mstatusMpie ++ 0#3 ++ irq.mstatusMie ++ 0#3))
    | CsrAddr.misa     => (true, 0x40001014) | CsrAddr.mie => (true, zext(irq.mie))
    | CsrAddr.mtvec    => (true, zext(irq.mtvecBase ++ 0#5 ++ irq.mtvecVect))
    | CsrAddr.mepc     => (true, $mepcPre)   | CsrAddr.mcause => (true, zext(irq.mcause))
    | CsrAddr.mip      => (true, zext($pend2 ++ $pend1 ++ $pend0))
    | CsrAddr.tcontrol => (true, zext($effDbgEn ++ 0#4))
    | CsrAddr.bringup  => (true, zext(irq.safeguardTripped ++ irq.wdtFired))
    | CsrAddr.mcycle | CsrAddr.cycle => (true, $timerCyc) | CsrAddr.mimpid => (true, 0x54563048)
    | CsrAddr.mvendorid | CsrAddr.marchid | CsrAddr.mhartid => (true, 0) | _ => (false, 0))

/-- Registered MMIO peripheral readback mux indexed by `st.mmioOffQ`. -/
def aSocMmioRead (st : AExpr (.base agateSocStateTy))
    (timerCyc : AB 32) (rstDone qspiBusyPre : ABool) (extiTrig : AB 8) :
    AEExpr (.base (.bits 32)) :=
  (agate|
    let st := $st; let p := st.pinmux; let d := st.mixed.dac; let a := st.mixed.adc
    match st.mmioOffQ with
    | MmioReg.uartData | MmioReg.uartCtrl => zext((!st.uart.txBusy) ++ st.uart.rxOverrun ++
        st.uart.cnt ++ st.uart.cnt ++ st.uart.fifo0)
    | MmioReg.timer => $timerCyc
    | MmioReg.wfe => zext(st.wfe.deadlineMissed ++ 0#1 ++ st.wfe.wakeCause ++
                          ($rstDone && st.wfe.sleepQ))
    | MmioReg.qspiCfg => zext(st.qspiCfg[8] ++ st.qspiCfg[7] ++ st.qspiCfg[6] ++ $qspiBusyPre ++
                              st.cacheCfg ++ st.qspiCfg[5:0])
    | MmioReg.ioCfg => zext(p.bioHiEn ++ p.edgeSrcUio ++ p.uioWakeEn ++ p.uioIrqEn ++
        p.bio9En ++ p.dacPwmEn ++ p.adcFbEn ++ p.bootPort ++ p.ioLock ++ p.bioInSrc ++
        p.uioBioEn ++ p.faultInSel ++ p.uartRxSel ++ 0#1 ++ p.uoFunc)
    | MmioReg.dac => zext(d.outQ ++ 0#2 ++ d.en ++ d.mode ++ d.level)
    | MmioReg.adc => zext(a.pinSel ++ a.winSel ++ a.divSel ++ a.fbOut ++ a.done ++
                          (a.state != AdcFsm.idle) ++ 0#3 ++ a.res)
    | MmioReg.exti => zext($extiTrig ++ st.extiPend) | _ => 0)

/-- `BIO-Light` `qwait` stall predicate (timer/UART/edge/EXTI wait masks). -/
def aSocQwaitHold (st : AExpr (.base agateSocStateTy))
    (uiSync2 uioSync2 uioLowSync2 extiMask : AB 8) : AEExpr (.base .bool) :=
  (agate|
    let st := $st; let qwM := st.core.qwaitMsk
    let edgeCur := if st.pinmux.edgeSrcUio then $uioSync2 else $uiSync2
    let legWait := (qwM[0] && (st.timer.cntLo[3:0] != 0)) ||
                   (qwM[1] && (st.timer.cntLo[7:0] != 0)) ||
                   (qwM[2] && st.uart.txBusy) || (qwM[3] && (!st.uart.cnt))
    let uiCond8 := if qwM[3] then edgeCur &&& ~~~st.wfe.uiPrev else edgeCur ^^^ st.wfe.uiPrev
    let pinVec8 := if qwM[2] then (if qwM[3] then $uioSync2 else $uioLowSync2) &&& $extiMask
                   else uiCond8 &&& st.wfe.wakePinMask
    st.core.qwaitReq &&
      (if qwM[1:0] == 3 then !((pinVec8 != 0) || st.wfe.wakeCause[0]) else legWait))

/-- Full Variant A4 (`S`, `1,268` FFs) SoC combinational step calling the 11 Agate submodules. -/
def aSocBody : AEExpr (.base (.pair agateSocStateTy AgateSocOut.qtype)) :=
  let resetStateLit := agateSocResetState
  let wfeRstLit := agateWfeReset.toQ; let timerRstLit := agateTimerReset.toQ
  (agate|
    use rvc    := qAgateRvcDecomp; use mul    := qAgateMulDiv
    use core   := qAgateCore;      use qspi   := qAgateQspi
    use uart   := qAgateUart;      use irq    := qAgateIrq
    use pinmux := qAgatePinmux;    use icache := qAgateICache
    use timer  := qAgateTimerWdt;  use wfe    := qAgateWfeAon
    use mixed  := qAgateMixedSig
    arg arg : (.pair agateSocStateTy AgateSocIn.qtype)
    let (st, inp) := arg; let q := st.qspi; let icCcState := st.icache.ccState
    -- 1. Reset, active-CPU gating, & synchronized pinmux inputs
    let rstSyncQ := st.rstSyncTop[1]; let rstDone := st.wfe.rstSync[2]
    let warmRstN := !st.timer.wdtTripped
    let activeCpu := rstDone && warmRstN && inp.ena && st.wfe.clkEnQ && (!st.core.halted)
    let uiSync2 := st.wfe.uiSync2; let uioLowSync2 := st.wfe.uioLowSync2
    let uioSync2 := ~~~uioLowSync2; let pinFaultIn := $aMux8(uiSync2, st.pinmux.faultInSel)
    let cs2Idle := (!warmRstN) || q.cs0ActQ || q.cs1ActQ || (!q.cs2ActQ)
    let cs1Idle := (!warmRstN) || q.cs0ActQ || (!q.cs1ActQ)
    let effUioBioEn := match st.pinmux.bootPort with
      | 0 => (st.pinmux.uioBioEn[7] && cs2Idle) ++ (st.pinmux.uioBioEn[6] && cs1Idle) ++ 0#6
      | 1 => st.pinmux.uioBioEn &&& 0xF0 | 2 => st.pinmux.uioBioEn | _ => 0
    let extiMask := effUioBioEn &&& st.core.bioMask; let extiTrig := uioLowSync2 &&& extiMask
    let pinQspiIn := match st.pinmux.bootPort with | 0 | 3 => inp.uio_in
      | 1 => 0#2 ++ inp.uio_in[3] ++ inp.uio_in[2] ++ 0#1 ++ inp.uio_in[1] ++ inp.uio_in[0] ++ 0#1
      | _ => 0#5 ++ inp.ui_in[0] ++ 0#2
    -- 2. Pipeline decode, `qwait`, QSPI RX unpack, IRQ, CSR, & MMIO readback
    let isFetch := st.fsm == SocFsm.fetch; let isSramW := st.fsm == SocFsm.sramW
    let isExec  := st.fsm == SocFsm.exec;  let isMemW  := st.fsm == SocFsm.memWait
    let isMmioR := st.fsm == SocFsm.mmioRd; let isFastS := st.fsm == SocFsm.fastSt
    let actFetch := activeCpu && isFetch; let actSramW := activeCpu && isSramW
    let actExec  := activeCpu && isExec
    let curPcHalf := st.core.pcHi[0]; let seqHalf := curPcHalf ^^^ st.irIsComp
    let timerCyc := st.timer.cntHi ++ st.timer.cntLo
    let irWord := st.irWordHi ++ st.irValid ++ st.irValid
    let irOpc := irWord[6:0]; let irF3 := irWord[14:12]; let irF7 := irWord[31:25]
    let qwaitHold := $aSocQwaitHold(st, uiSync2, uioSync2, uioLowSync2, extiMask)
    let qspiReadyPre := warmRstN && (q.state == QspiFsm.idle)
    let qspiStreamHld := warmRstN && (q.state == QspiFsm.streamHold)
    let qspiBusyPre := q.isWrite || ((q.state == QspiFsm.desel) && q.rawActQ)
    let qspiDoneSt := warmRstN && (q.state == QspiFsm.done)
    let qspiWordVal := warmRstN && ((q.state == QspiFsm.done) || (q.state == QspiFsm.dataCommit)) &&
                       (!q.isWrite) && (!q.rawActQ)
    let qspiRespDone := qspiDoneSt && ((!q.isBurst32) || (q.wordIdx == 31))
    let (qspiRdata, qspiDataLoad) := $aQspiRxUnpack(q)
    let effDbgEn := (!st.timer.wdtLock) && st.irq.dbgEn; let mepcPre := 0#11 ++ st.irq.mepcHi ++ 0#1
    let irq2Src := pinFaultIn || (st.pinmux.uioIrqEn && (st.extiPend != 0))
    let pend2 := irq2Src && st.irq.mie[2]; let pend1 := st.uart.cnt && st.irq.mie[1]
    let pend0 := st.wfe.wakeCause[0] && st.irq.mie[0]
    let irqAnyPre := pend2 || pend1 || pend0; let asyncIrqPre := st.irq.mstatusMie && irqAnyPre
    let canAsyncTrap := actFetch && (!st.irStrad) && (!qwaitHold)
    let fetchTrap := canAsyncTrap && asyncIrqPre
    let trapTarget := 0#11 ++ st.irq.mtvecBase ++ 0#1 ++
                      (if st.irq.mtvecVect then $aIrqCause(isExec, pend2, pend1) else 0#3) ++ 0#2
    let csrA := irWord[31:20]
    let (csrKnown, csrRdata) :=
      $aSocCsrRead(st.irq, timerCyc, mepcPre, effDbgEn, pend2, pend1, pend0, csrA)
    let mmioRdata := $aSocMmioRead(st, timerCyc, rstDone, qspiBusyPre, extiTrig)
    -- 3. Commit, load-data mux, & RVC+Zcb decompressor
    let isLoadOp := irOpc == RvOpc.load; let isStoreOp := irOpc == RvOpc.store
    let isWfiOp := irWord == SysInst.wfi; let stRdy := qspiReadyPre && (icCcState == IcFsm.idle)
    let isMulOp := (irOpc == RvOpc.op) && $aIsMulDivOp(irF3, irF7)
    let adcBusy := st.mixed.adc.state != AdcFsm.idle
    let wfiRdy := stRdy && (!st.uart.txBusy) && (!st.uart.rxBusy) && (!adcBusy)
    let mwStRdy := if st.mmioOffQ == MmioReg.wfe then wfiRdy else stRdy
    let rawRdDn := (st.mmioOffQ == MmioReg.rawSpi) && qspiReadyPre
    let dUncDn := (icCcState == IcFsm.refillD) && qspiRespDone
    let icUncDn := (icCcState == IcFsm.refillI) && st.cacheCfg[2] && qspiRespDone
    let coreCommit := activeCpu && (match st.fsm with
      | SocFsm.exec    => (!isLoadOp) && (!isMulOp) && ((!isStoreOp) || stRdy) &&
                          ((!isWfiOp) || wfiRdy)
      | SocFsm.mulWait => (!st.mul.busy) || (st.mul.cnt == 0)
      | SocFsm.memWait => (isStoreOp && mwStRdy) || (isLoadOp && (dUncDn || rawRdDn))
      | SocFsm.fastSt  => !qspiWordVal
      | SocFsm.dreadW | SocFsm.mmioRd => true | _ => false)
    let loadData := if isMemW && dUncDn then qspiDataLoad
      else if (isMmioR && (st.mmioOffQ == MmioReg.rawSpi)) || (isMemW && rawRdDn) then qspiRdata
      else if isMmioR then mmioRdata else inp.sram_dout
    let coldWordSrc := if isFetch && icUncDn then qspiRdata else inp.sram_dout
    let fetchHalf := if isFetch || isSramW
                     then (if curPcHalf then coldWordSrc[31:16] else coldWordSrc[15:0])
                     else (if seqHalf then st.fbuf.hi16 else inp.sram_dout[15:0])
    let isHalfComp := fetchHalf[1:0] != 3; let rvcRes := rvc(fetchHalf)
    let fetchedInstr := if isHalfComp then rvcRes.instr32 else coldWordSrc
    let fetchedValid := if isHalfComp then rvcRes.valid else true
    let needStradCld := (!st.irStrad) && curPcHalf && (!isHalfComp)
    let ovHiIs32 := st.fbuf.hi16[1:0] == 3
    let ovStradRdy := seqHalf && st.fbuf.valid && ovHiIs32 && st.fbuf.pend
    let ovStradNeed := seqHalf && st.fbuf.valid && ovHiIs32 && (!st.fbuf.pend)
    let ovHoldPend := seqHalf && st.fbuf.valid && (!ovHiIs32) && st.fbuf.pend
    let ovLoadHi16 := ovStradRdy || ((!seqHalf) && st.fbuf.pend)
    let ovNextRdy := (seqHalf && st.fbuf.valid && (!ovHiIs32)) || ovLoadHi16
    -- 4. Step Core (`mul` peek breaks combinational `shared33` loop), memory map, & peripherals
    let (_, mulShared33) := mul(st.mul, default)
    let (coreNext1, coreOut) := core(st.core, { rstN := warmRstN, en := coreCommit || fetchTrap
      , instrValid := st.irValid, isComp := st.irIsComp, mulBusy := st.mul.busy
      , irqTake := fetchTrap, dbgEn := effDbgEn, csrKnown := csrKnown, instr := irWord
      , rdata := loadData, cycleCnt := timerCyc, trapTarget := trapTarget, mepc := mepcPre
      , csrRdata := csrRdata, mulShared33 := mulShared33
      , bioIn := st.extiPend ++ uiSync2 ++ (if st.pinmux.bioInSrc then uioSync2 else uiSync2) })
    let effAddr := coreOut.effAddr; let wd := coreOut.storeWdata; let mmioOff := effAddr[5:2]
    let memPhase := activeCpu && (isExec || isMemW || isFastS)
    let memActive := memPhase && (coreOut.memIsLoad || coreOut.memIsStore)
    let isMmio    := memActive && (effAddr[31:8]  == 0x008000)
    let isPsram   := memActive && (effAddr[31:21] == 0x002)
    let isFlashRd := memActive && (!coreOut.memIsStore) && (effAddr[31:21] == 0)
    let isDtcm    := memActive && (effAddr[31:9]  == 0x100000)
    let isUnmapRd := memActive && coreOut.memIsLoad && (!isMmio) && (!isPsram) &&
                     (!isFlashRd) && (!isDtcm)
    let isMmioSt  := isMmio && coreOut.memIsStore
    let mmioSlp   := isMmioSt && (mmioOff == MmioReg.wfe) && wd[0]
    let slpBounce := actExec && isStoreOp && stRdy && mmioSlp && (!wfiRdy)
    let commitEff := coreCommit && (!slpBounce)
    let stFireNB  := activeCpu && coreOut.memIsStore &&
                     ((isExec && stRdy) || (isMemW && mwStRdy) || (isFastS && (!qspiWordVal)))
    let mmioWr     := stFireNB && (!slpBounce) && isMmio
    let rawSpiGo   := mmioWr && (mmioOff == MmioReg.rawSpi)
    let qcCfgWr    := mmioWr && (mmioOff == MmioReg.qspiCfg)
    let wfeCfgWr   := mmioWr && (mmioOff == MmioReg.wfe)
    let uartCtrlWr := mmioWr && (mmioOff == MmioReg.uartCtrl)
    let (mulN, _) := mul(st.mul, { rstN := warmRstN, isClmul := coreOut.mulDivIsClmul
      , start := actExec && coreOut.mulDivReq && (!st.mul.busy), f3 := coreOut.mulDivF3
      , opA := coreOut.rawV1, opB := coreOut.rawV2 })
    let timerN := timer(st.timer, { rstN := rstDone
      , wdtCfgWe := mmioWr && (mmioOff == MmioReg.wdt), wd := wd })
    let (uartN, uartTx) := uart(st.uart, { rstN := warmRstN
      , txValid := mmioWr && (mmioOff == MmioReg.uartData)
      , rxPin := $aMux8(uiSync2, st.pinmux.uartRxSel)
      , rxRead := activeCpu && isMmioR && (st.mmioOffQ == MmioReg.uartData)
      , clrOverrun := uartCtrlWr && wd[13], loopback := st.uartLoopback
      , baudDiv := st.uartBaud, txData := wd[7:0] })
    let sgClr := commitEff && coreOut.csrWe && (csrA == CsrAddr.bringup) && coreOut.csrWdata[1]
    let (wfeN, (clkEn, sleeping)) := wfe(st.wfe, { ena := inp.ena, cfgWe := wfeCfgWr
      , coreHalted := st.core.halted && stRdy, faultIn := pinFaultIn
      , wdtTripped := st.timer.wdtTripped, uioWakeEn := st.pinmux.uioWakeEn
      , edgeSrcUio := st.pinmux.edgeSrcUio, clrFaultCause := sgClr
      , sleepReq := (!adcBusy) && wfiRdy &&
          ((commitEff && isExec && coreOut.isWfi && (!irqAnyPre)) || (wfeCfgWr && wd[0]))
      , wakeTargetWe := mmioWr && (mmioOff == MmioReg.wakeTgt), cycleCnt := timerCyc[23:0]
      , uiIn := inp.ui_in, uioIn := inp.uio_in, uioWakeMask := extiMask, wd := wd })
    let irqRawN := irq(st.irq, { rstN := warmRstN, wdtLock := st.timer.wdtLock
      , wdtEvent := st.timer.wdtTripped
      , faultEvent := pinFaultIn || (st.wfe.wakeCause[3] && (!sgClr))
      , irqTimer := st.wfe.wakeCause[0], irqUartRx := st.uart.cnt, irqFault := irq2Src
      , coreCommit := commitEff, canAsyncTrap := canAsyncTrap, corePcHi := st.core.pcHi
      , coreIsMret := commitEff && coreOut.isMret, coreIsEbreak := commitEff && coreOut.isEbreakTrap
      , csrWe := commitEff && coreOut.csrWe, csrWdata := coreOut.csrWdata, csrAddr := csrA })
    let coreRawN := { coreNext1 with
      pcHi := if slpBounce then st.core.pcHi else coreNext1.pcHi
    , qwaitReq := if slpBounce then st.core.qwaitReq else coreNext1.qwaitReq &&
                    (!(actFetch && st.core.qwaitReq && (!qwaitHold) && (!fetchTrap))) }
    -- 5. Overlapped IF / Static-BTFNT redirect & ICache / QSPI / MixedSig / Pinmux
    let isNonSeq := coreOut.brTaken || (irOpc == RvOpc.jal) || (irOpc == RvOpc.jalr) ||
                    coreOut.isMret || coreOut.isEbreakTrap
    let isHardFl := coreOut.fenceI || coreOut.isWfi || coreRawN.halted ||
                    (irWord[11:7] == BioReg.qwait) || asyncIrqPre || qcCfgWr ||
                    (wfeCfgWr && (wd[0] || wd[2])) || (coreOut.isMret && irqAnyPre)
    let isAnyFl := isNonSeq || isHardFl
    let sramFree := match st.fsm with | SocFsm.exec => (!isLoadOp) && (!isStoreOp)
      | SocFsm.dreadW | SocFsm.mmioRd | SocFsm.mulWait => true | _ => false
    let staticRed := actExec && (!asyncIrqPre) &&
                     ((irOpc == RvOpc.jal) || ((irOpc == RvOpc.branch) && irWord[31]))
    let canFastR := staticRed && commitEff && isNonSeq && (!isHardFl)
    let ovPrefReq := commitEff && sramFree && (!staticRed) && (!isWfiOp) && (!ovHoldPend)
    let ifDemReq := actFetch && (!qwaitHold) && (!fetchTrap)
    let ovDelta : Nat := (if (!curPcHalf) && st.irIsComp then 0 else 1) +
                         (if ovStradRdy then 2 else if ovNextRdy || ovStradNeed then 1 else 0)
    let seqOff : Nat := if ifDemReq then st.irStrad.toNat
                        else if actSramW then (if st.irStrad then 2 else 1) else ovDelta
    let wfiPend := actExec && isWfiOp && (!irqAnyPre)
    let (icRawN, icOut) := icache(st.icache, { rstN := warmRstN, clkEn := clkEn
      , ifReq := ifDemReq || actSramW || staticRed || ovPrefReq, ifSpec := !ifDemReq
      , fenceI := commitEff && coreOut.fenceI
      , dReq := memPhase && (isDtcm || isPsram || isFlashRd) && (coreOut.memIsLoad || stFireNB)
      , dIsStore := coreOut.memIsStore, dIsPsram := isPsram, dIsFlash := isFlashRd
      , abortPref := wfiPend || mmioSlp || (isMmioSt && (mmioOff == MmioReg.qspiCfg)) ||
                     st.core.halted
      , earlyRestartEn := st.qspiCfg[8]
      , rawSpiBusy := (isMmioSt && (mmioOff == MmioReg.rawSpi)) ||
                      (memPhase && isPsram && coreOut.memIsStore && (!stRdy))
      , qspiReady := qspiReadyPre, qspiStreamHold := qspiStreamHld
      , qspiStreamHit := qspiStreamHld &&
          $aQspiStreamMatch(q, st.qspiCfg[0], st.qspiCfg[1],
                            isFlashRd, isPsram && (!coreOut.memIsStore), effAddr[23:0])
      , qspiWordValid := qspiWordVal, qspiRespDone := qspiRespDone, qRawEn := st.qspiCfg[2]
      , cacheCfg := st.cacheCfg
      , ifPcWord := if staticRed then effAddr[20:2] else wrap(st.core.pcHi[19:1].toNat + seqOff)
      , dAddr := effAddr[23:0], dXferSize := irF3[1:0], dWdata := wd, qspiWordData := qspiRdata
      , dWstrb := coreOut.memWstrb, qspiWordIdx := q.wordIdx })
    let (qspiN, qspiOut) := qspi(st.qspi, { rstN := warmRstN
      , reqValid := rawSpiGo || icOut.qspiStart, reqAbort := icOut.qspiAbort
      , isBurst32 := (!rawSpiGo) && icOut.qspiBurst32
      , reqKind := if rawSpiGo then QspiReq.rawSpi else if icOut.qspiIsPsram then
          (if icOut.qspiIsStore then QspiReq.psramWr else QspiReq.psramRd) else QspiReq.flashRd
      , xferSize := if rawSpiGo then (if st.qspiCfg[7] then irF3[1:0] else 0)
                    else icOut.qspiXferSize
      , qspiCfg := st.qspiCfg[7:0], uioIn := pinQspiIn, addr := icOut.qspiAddr
      , wdata := coreOut.rawV2 })
    let (mixedN, (dacOut, adcFb)) := mixed(st.mixed, { rstN := warmRstN
      , dacCfgWe := mmioWr && (mmioOff == MmioReg.dac)
      , adcCfgWe := mmioWr && (mmioOff == MmioReg.adc)
      , adcSyncIn := $aMux8(uiSync2, st.mixed.adc.pinSel), wd := wd, timerLo18 := timerCyc[17:0] })
    let (pinmuxN, pinmuxOut) := pinmux(st.pinmux, { ena := inp.ena
      , wdtLock := st.timer.wdtLock, cfgWe := mmioWr && (mmioOff == MmioReg.ioCfg)
      , uartTx := uartTx, adcFbOut := adcFb, dacPwmOut := dacOut && clkEn, cfgWdata := wd
      , uiIn := uiSync2, qspiUioOut := qspiOut.uioOut, qspiUioOe := qspiOut.uioOe
      , bioOe := st.core.bioDir, rawStrap := inp.ui_in[7:6], bioOut := st.core.bioOut
      , statusBits := st.core.halted ++ sleeping ++
                      st.timer.wdtTripped ++ (warmRstN && st.uart.cnt) })
    -- 6. Pipeline FSM, fetch buffer, IR, config, & 3-domain reset/clock-enable update
    let sramRdHit := icOut.ifHit && icOut.sramRen
    let fastStOk := (!coreOut.memIsStore) || isDtcm ||
      ((!isPsram) && (!mmioSlp) &&
       ((!isMmio) || ((mmioOff != MmioReg.rawSpi) && (mmioOff != MmioReg.qspiCfg))))
    let fsmRawN := if !activeCpu then st.fsm
      else if commitEff && (!(isFetch || isSramW)) then
        (if isAnyFl then (if canFastR && sramRdHit then SocFsm.sramW else SocFsm.fetch)
         else if ovNextRdy then SocFsm.exec
         else if ovPrefReq && sramRdHit then SocFsm.sramW else SocFsm.fetch)
      else match st.fsm with
        | SocFsm.fetch => if qwaitHold || fetchTrap then SocFsm.fetch
          else if icUncDn then (if needStradCld then SocFsm.fetch else SocFsm.exec)
          else if sramRdHit then SocFsm.sramW else SocFsm.fetch
        | SocFsm.sramW => if needStradCld then (if sramRdHit then SocFsm.sramW else SocFsm.fetch)
                          else SocFsm.exec
        | SocFsm.exec => if isMulOp then SocFsm.mulWait
          else if isWfiOp && (!wfiRdy) then SocFsm.exec
          else if isLoadOp then
            (if isMmio && (mmioOff == MmioReg.rawSpi) && (!qspiReadyPre) then SocFsm.memWait
             else if (!coreOut.memIsLoad) || isMmio || isUnmapRd then SocFsm.mmioRd
             else if icOut.sramRen then SocFsm.dreadW else SocFsm.memWait)
          else if isStoreOp then (if fastStOk then SocFsm.fastSt else SocFsm.memWait)
          else SocFsm.fetch
        | SocFsm.mulWait | SocFsm.fastSt => st.fsm
        | SocFsm.memWait => if isStoreOp then SocFsm.memWait
                            else if icOut.sramRen then SocFsm.dreadW else SocFsm.memWait
        | _ => SocFsm.fetch
    let fWordRdy := actSramW || (ifDemReq && icUncDn); let ovCommit := commitEff && (!isAnyFl)
    let irStradRawN := if !activeCpu then st.irStrad else if fWordRdy then needStradCld
      else if isFetch && fetchTrap then false
      else if commitEff then (!isAnyFl) && ovStradNeed else st.irStrad
    let fbufRawN := { st.fbuf with
      hi16  := if actSramW || (activeCpu && ovCommit && ovLoadHi16)
               then coldWordSrc[31:16] else st.fbuf.hi16
    , valid := if !activeCpu then st.fbuf.valid else if isFetch then false
               else if isSramW then true else if commitEff then (!isAnyFl) && ovLoadHi16
               else if isExec && isWfiOp then false else st.fbuf.valid
    , pend  := if (!activeCpu) || isFetch then false
               else if isSramW then (!needStradCld) && sramRdHit
               else if commitEff then
                 if isAnyFl then false else if ovHoldPend then st.fbuf.pend && (!icOut.sramRen)
                 else if ovNextRdy then ovPrefReq && sramRdHit else false
               else if isExec && isWfiOp then false else st.fbuf.pend && (!icOut.sramRen) }
    let ovLdRdy := ovCommit && ovNextRdy
    let ldComb  := (fWordRdy && st.irStrad) || (ovLdRdy && ovStradRdy)
    let ldStrad := (fWordRdy && (!st.irStrad) && needStradCld) || (ovCommit && ovStradNeed)
    let ldDec   := (fWordRdy && (!st.irStrad) && (!needStradCld)) || (ovLdRdy && (!ovStradRdy))
    let extiBase := if mmioWr && (mmioOff == MmioReg.exti) then st.extiPend &&& ~~~wd[7:0]
                    else st.extiPend
    let clkEnEff := rstSyncQ && clkEn
    let wfeRstN := if rstSyncQ then wfeN else { const(wfeRstLit) with
      wakeTimerEn := st.wfe.wakeTimerEn, deadlinePeriod := st.wfe.deadlinePeriod
      , wakePinMask := st.wfe.wakePinMask }
    let timerRstN := if rstSyncQ then timerN else
      { const(timerRstLit) with wdtWinLo := st.timer.wdtWinLo, wdtWinHi := st.timer.wdtWinHi }
    let topRun :=
      { st with fbuf := fbufRawN, fsm := fsmRawN, irStrad := irStradRawN
      , mmioOffQ := if actExec && (isLoadOp || isStoreOp)
                    then (if isMmio then mmioOff else MmioReg.none) else st.mmioOffQ
      , irWordHi := if ldComb then
                      coldWordSrc[15:0] ++ (if fWordRdy then st.irWordHi[13:0] else fetchHalf[15:2])
                    else if ldStrad then 0#16 ++ fetchHalf[15:2]
                    else if ldDec   then fetchedInstr[31:2] else st.irWordHi
      , irIsComp := if ldComb then false else if ldDec then isHalfComp else st.irIsComp
      , irValid  := if ldComb then true  else if ldDec then fetchedValid else st.irValid
      , uartBaud := if uartCtrlWr then wd[11:0] else st.uartBaud
      , uartLoopback := if uartCtrlWr then wd[12] else st.uartLoopback
      , qspiCfg  := if qcCfgWr then wd[13] ++ wd[12] ++ wd[11] ++ wd[5:0] else st.qspiCfg
      , cacheCfg := if (!st.pinmux.bootSampled) && (uiSync2[7:6] == 3) then 4
                    else if qcCfgWr then wd[9:6] else st.cacheCfg
      , extiPend := if extiBase == 0 then extiTrig else extiBase }
    let topWarm := if warmRstN then topRun else
      { const(resetStateLit) with cacheCfg := if st.pinmux.bootPort == 3 then 4 else 0 }
    let gatedN := { topWarm with core := coreRawN, mul := mulN, qspi := qspiN, uart := uartN
      , irq := irqRawN, pinmux := pinmuxN, icache := icRawN, mixed := mixedN }
    let stNext := if !inp.rst_n then const(resetStateLit) else
      { (if clkEnEff then gatedN else st) with
        wfe := wfeRstN, timer := timerRstN, rstSyncTop := st.rstSyncTop[0] ++ 1#1 }
    (stNext, { default(AgateSocOut.qtype) with clk_en := clkEnEff, uo_out := pinmuxOut.uoOut
      , uio_out := if rstSyncQ then pinmuxOut.uioOut else 0
      , uio_oe := if rstSyncQ then pinmuxOut.uioOe else 0
      , sram_men := rstSyncQ && icOut.sramMen, sram_wen := rstSyncQ && icOut.sramWen
      , sram_ren := rstSyncQ && icOut.sramRen, sram_addr := icOut.sramAddr
      , sram_din := icOut.sramDin, sram_bm := icOut.sramBm, sram_dly := true }))

def aSocBodyFlat : FlatQEExpr (.pair agateSocStateTy AgateSocOut.qtype) :=
  compileBody (a := .pair agateSocStateTy AgateSocIn.qtype) aSocBody

@[reducible] def mkFnEntry {fn : QType → QType → Type} {a b : QType} (f : fn a b) :
    Σ s : QType × QType, fn s.1 s.2 := ⟨(a, b), f⟩

def qAgateSocStep {var fn} :
    QSeqFns var fn agateSocStateTy AgateSocIn.qtype AgateSocOut.qtype :=
  let bodyFlat := aSocBodyFlat
  bindQFns qAgateRvcDecomp fun rvcFn => bindQFns qAgateMulDiv fun mulFn =>
  bindQFns qAgateCore fun coreFn => bindQFns qAgateQspi fun qspiFn =>
  bindQFns qAgateUart fun uartFn => bindQFns qAgateIrq fun irqFn =>
  bindQFns qAgatePinmux fun pinmuxFn => bindQFns qAgateICache fun icacheFn =>
  bindQFns qAgateTimerWdt fun timerFn => bindQFns qAgateWfeAon fun wfeFn =>
  bindQFns qAgateMixedSig fun mixedFn =>
  .retFn "agate_a4_soc" "arg" fun arg =>
    flatQEExprToPhoas [⟨_, arg⟩]
      [ mkFnEntry mixedFn, mkFnEntry wfeFn, mkFnEntry timerFn, mkFnEntry icacheFn
      , mkFnEntry pinmuxFn, mkFnEntry irqFn, mkFnEntry uartFn, mkFnEntry qspiFn
      , mkFnEntry coreFn, mkFnEntry mulFn, mkFnEntry rvcFn ]
      bodyFlat

def qAgateSoc : QSeqModule AgateSocIn.qtype agateSocStateTy AgateSocOut.qtype where
  name := "agate_a4_soc"
  step := fun var fn => qAgateSocStep (var := var) (fn := fn)

def stepAgateSoc (st : agateSocStateTy.interp) (inp : AgateSocIn) :
    agateSocStateTy.interp × AgateSocOut :=
  let (stN, outQ) :=
    (qAgateSocStep (var := QType.interp) (fn := QType.interpFn)).interp (st, inp.toQ)
  (stN, AgateSocOut.ofQ outQ)
end

public section
set_option maxRecDepth 4096 in
theorem agateSoc_layout :
    AgateSocIn.qtype.size = 50 ∧ AgateSocIn.qtype.hasNoPadding = true ∧
    AgateSocOut.qtype.size = 105 ∧ AgateSocOut.qtype.hasNoPadding = true ∧
    agateSocStateTy.size = 1268 ∧ agateSocStateTy.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in -- preflight: allow-maxhb: 1268-FF SoC rfl lowering
theorem qAgateSocBody_sound (envF : AFnEnv)
    (x : (QType.pair agateSocStateTy AgateSocIn.qtype).interp) :
    (aSocBodyFlat.toPhoas [⟨.pair agateSocStateTy AgateSocIn.qtype, x⟩] envF).interp =
    aSocBody.interp [⟨.base (.pair agateSocStateTy AgateSocIn.qtype), x⟩] envF :=
  compileAgateBody_sound (maxW := defaultMaxWidth)
    (a := .pair agateSocStateTy AgateSocIn.qtype) _ _ rfl envF x

theorem qAgateSoc_wf : qAgateSoc.Wf := by
  refine ⟨?_, fun _ h => nomatch h⟩; intro var1 var2 fn1 fn2
  change QFnsRel [] qAgateSocStep qAgateSocStep
  unfold qAgateSocStep
  refine QFnsRel.bindClosed qAgateRvcDecomp_wf fun _ _ =>
         QFnsRel.bindClosed qAgateMulDiv_wf fun _ _ =>
         QFnsRel.bindClosed qAgateCore_wf fun _ _ =>
         QFnsRel.bindClosed qAgateQspi_wf fun _ _ =>
         QFnsRel.bindClosed qAgateUart_wf fun _ _ =>
         QFnsRel.bindClosed qAgateIrq_wf fun _ _ =>
         QFnsRel.bindClosed qAgatePinmux_wf fun _ _ =>
         QFnsRel.bindClosed qAgateICache_wf fun _ _ =>
         QFnsRel.bindClosed qAgateTimerWdt_wf fun _ _ =>
         QFnsRel.bindClosed qAgateWfeAon_wf fun _ _ =>
         QFnsRel.bindClosed qAgateMixedSig_wf fun _ _ =>
         .retFn _ "arg" fun x1 x2 => ?_
  rw [flatQEExprToPhoas_eq, flatQEExprToPhoas_eq]
  exact FlatQEExpr.toPhoas_rel (.cons .nil)
    (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil)))))))))))
    aSocBodyFlat

#assert_std3 agateSoc_layout
#assert_std3 qAgateSocBody_sound
#assert_std3 qAgateSoc_wf
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
