/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateTypes
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compact Peripheral Suite (`AgatePeriphs`)

Six self-contained Agate peripheral blocks (`355` FFs total), each verified by `agate_lower`:
1. **`AgateTimerWdt` (`68` FFs, AON):** 32b cycle counter + windowed WDT (`256*lo`..`256*hi+255`).
2. **`AgateUart` (`62` FFs):** 8N1 UART using `effDiv / 2` (0-gate) & branch-refined `effDiv - 1`.
3. **`AgateIrq` (`47` FFs):** vectored M-mode IRQ (`4`=EBREAK,`3`=fault,`1`=UART,`0`=timer) + CSRs.
4. **`AgatePinmux` (`29` FFs):** `IO_CFG` router for `uo_out` & 4 strap-selected `uio` boot ports.
5. **`AgateMixedSig` (`46` FFs):** `10b ΣΔ-DAC` (`% 1024`, `>= 1024`) / PWM + `1b ΣΔ-ADC`.
6. **`AgateWfeAon` (`103` FFs, AON):** reset sync, WFE clock gate, `deadlinewait` (`tgt + per`).
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_enum! (width := 2) AdcFsm where
  | idle := 0 | prep1 := 1 | meas := 2 | prep0 := 3
quartz_struct! AgateTimerIn where (rstN wdtCfgWe : BitVec 1) (wd : BitVec 32)
quartz_struct! AgateTimerState where
  (cntHi cntLo : BitVec 16) (loWrapQ : BitVec 1) (wdtCnt : BitVec 16)
  (wdtEn wdtLock : BitVec 1) (wdtWinLo wdtWinHi : BitVec 8) (wdtTripped : BitVec 1)
quartz_struct! AgateUartIn where
  (rstN txValid rxPin rxRead clrOverrun loopback : BitVec 1)
  (baudDiv : BitVec 12) (txData : BitVec 8)
quartz_struct! AgateUartState where
  (txBusy : BitVec 1) (txDiv : BitVec 12) (txBit : BitVec 4) (txShift : BitVec 9)
  (rxPrev rxBusy : BitVec 1) (rxDiv : BitVec 12) (rxBit : BitVec 4)
  (rxShift fifo0 : BitVec 8) (cnt rxOverrun : BitVec 1)
quartz_struct! AgateIrqIn where
  (rstN wdtLock wdtEvent faultEvent irqTimer irqUartRx irqFault : BitVec 1)
  (coreCommit canAsyncTrap coreIsMret coreIsEbreak csrWe : BitVec 1)
  (corePcHi : BitVec 20) (csrWdata : BitVec 32) (csrAddr : BitVec 12)
quartz_struct! AgateIrqState where
  (mtvecBase : BitVec 15) (mtvecVect : BitVec 1) (mepcHi : BitVec 20) (mcause mie : BitVec 3)
  (mstatusMie mstatusMpie dbgEn wdtFired safeguardTripped : BitVec 1)
quartz_struct! AgatePinmuxIn where
  (ena wdtLock cfgWe uartTx adcFbOut dacPwmOut : BitVec 1) (cfgWdata : BitVec 32)
  (uiIn qspiUioOut qspiUioOe bioOe : BitVec 8)
  (rawStrap : BitVec 2) (bioOut : BitVec 11) (statusBits : BitVec 4)
quartz_struct! AgatePinmuxState where
  (bootPort : BitVec 2) (bootSampled bootReady : BitVec 1) (uoFunc : BitVec 2)
  (uartRxSel faultInSel : BitVec 3) (uioBioEn : BitVec 8)
  (bioInSrc ioLock adcFbEn dacPwmEn bio9En uioIrqEn uioWakeEn edgeSrcUio bioHiEn : BitVec 1)
quartz_struct! AgatePinmuxOut where (uoOut uioOut uioOe : BitVec 8)
quartz_struct! AgateDacState where
  (en : BitVec 1) (mode : BitVec 2) (level acc : BitVec 10) (outQ : BitVec 1)
quartz_struct! AgateAdcState where
  (state : AdcFsm) (divSel winSel : BitVec 1) (pinSel : BitVec 3) (done fbOut : BitVec 1)
  (res : BitVec 13)
quartz_struct! AgateMixedState where (dac : AgateDacState) (adc : AgateAdcState)
quartz_struct! AgateMixedIn where
  (rstN dacCfgWe adcCfgWe adcSyncIn : BitVec 1) (wd : BitVec 32) (timerLo18 : BitVec 18)
quartz_struct! AgateWfeIn where
  (ena coreHalted faultIn wdtTripped uioWakeEn edgeSrcUio : BitVec 1)
  (cfgWe sleepReq wakeTargetWe clrFaultCause : BitVec 1)
  (cycleCnt : BitVec 24) (uiIn uioIn uioWakeMask : BitVec 8) (wd : BitVec 32)
quartz_struct! AgateWfeState where
  (rstSync : BitVec 3) (sleepQ clkEnQ wakeTimerEn : BitVec 1)
  (wakeTarget : BitVec 24) (deadlinePeriod : BitVec 20) (deadlineMissed : BitVec 1)
  (wakePinMask uiSync1 uiSync2 uiPrev uioLowSync1 uioLowSync2 : BitVec 8) (wakeCause : BitVec 4)
end

@[expose] public section
def agateTimerReset : AgateTimerState :=
  { AgateTimerState.ofQ (QType.default _) with wdtWinHi := 0xFF#8 }
def agateUartReset : AgateUartState :=
  { AgateUartState.ofQ (QType.default _) with txShift := 0x1FF#9, rxPrev := 1#1 }
def agatePinmuxReset : AgatePinmuxState :=
  { AgatePinmuxState.ofQ (QType.default _) with uartRxSel := 3#3, faultInSel := 5#3 }
def agateAdcReset : AgateAdcState := { AgateAdcState.ofQ (QType.default _) with pinSel := 2#3 }
def agateMixedReset : AgateMixedState :=
  { dac := AgateDacState.ofQ (QType.default _), adc := agateAdcReset }
def agateWfeReset : AgateWfeState :=
  { AgateWfeState.ofQ (QType.default _) with
    clkEnQ := 1#1, uiSync1 := 0x1A#8, uiSync2 := 0x1A#8, uiPrev := 0x1A#8 }

@[reducible] def aSticky (rstN set clr cur : ABool) : ABool :=
  (agate| if $set then true else if $rstN && $clr then false else $cur)

/-- 1. Always-on 32-bit cycle counter + sticky windowed watchdog (`68` FFs). -/
def aTimerWdt : AFns (.pair AgateTimerState.qtype AgateTimerIn.qtype) AgateTimerState.qtype :=
  (agate|
    fn simple_timer_wdt_step (arg) :=
      let (st, inp) := arg; let w := inp.wd
      if !inp.rstN then const(agateTimerReset.toQ)
      else
        let wdtPet := inp.wdtCfgWe && w[24]; let wdtTick := st.cntLo[3:0] == 0xF
        let wdtN := st.wdtCnt.toNat
        let wdtTripN := (!st.wdtTripped) && st.wdtEn &&
          ((wdtPet && (wdtN < 256 * st.wdtWinLo.toNat)) ||
           ((!wdtPet) && wdtTick && (256 * st.wdtWinHi.toNat + 255 <= wdtN)))
        let wrCfg := (!st.wdtLock) && inp.wdtCfgWe
        { cntHi := if st.loWrapQ then st.cntHi + 1 else st.cntHi
        , cntLo := st.cntLo + 1, loWrapQ := st.cntLo == 0xFFFE
        , wdtCnt := if st.wdtTripped || (!st.wdtEn) || wdtPet || wdtTripN then 0
                    else if wdtTick then st.wdtCnt + 1 else st.wdtCnt
        , wdtEn := if wrCfg then w[0] || w[1] else st.wdtEn
        , wdtLock := st.wdtLock || (inp.wdtCfgWe && w[1])
        , wdtWinLo := if wrCfg then fitU(min(w[15:8].toNat, w[23:16].toNat)) else st.wdtWinLo
        , wdtWinHi := if wrCfg then w[23:16] else st.wdtWinHi
        , wdtTripped := wdtTripN })

/-- 2. 8N1 UART with 12-bit baud divider, 1×8 RX buffer, and loopback (`62` FFs). -/
def aUart : ASeqFns AgateUartState.qtype AgateUartIn.qtype .bool :=
  (agate|
    fn simple_uart_step (arg) :=
      let (st, inp) := arg; let startBit := 9#4
      let bdN := inp.baudDiv.toNat; let effDivN := if bdN == 0 then 1 else bdN
      let divM1 := fitU(12, effDivN - 1); let halfDiv := fitU(12, effDivN / 2)
      let txPin := if (!inp.rstN) || (!st.txBusy) then true else st.txShift[0]
      let rxIn := if inp.loopback then txPin else inp.rxPin
      let txTick := st.txDiv == 0; let txLast := st.txBit == 0
      let rxStart := (!rxIn) && st.rxPrev; let rxTick := st.rxDiv == 0
      let rxIsStart := st.rxBit == startBit; let rxIsStop := st.rxBit == 0
      let rxCap := st.rxBusy && rxTick && rxIsStop && rxIn
      let hasSpace := (!st.cnt) || inp.rxRead; let canPush := rxCap && hasSpace
      let nxt := if !inp.rstN then const(agateUartReset.toQ) else
        let (txDivN, txBitN, txShiftN) := if !st.txBusy then
          (if inp.txValid then (divM1, startBit, inp.txData ++ 0#1) else (0#12, 0#4, 0x1FF#9))
          else if txTick then (if txLast then (0#12, 0#4, 0x1FF#9)
                               else (divM1, st.txBit - 1, 1#1 ++ st.txShift[8:1]))
          else (st.txDiv - 1, st.txBit, st.txShift)
        let (rxDivN, rxBitN) := if !st.rxBusy then
          (if rxStart then (halfDiv, startBit) else (0#12, 0#4))
          else if rxTick then
            (if rxIsStart then (if !rxIn then (divM1, 8#4) else (0#12, 0#4))
             else if rxIsStop then (0#12, 0#4) else (divM1, st.rxBit - 1))
          else (st.rxDiv - 1, st.rxBit)
        let shN := if inp.txValid || st.txBusy || rxStart || st.rxBusy then
          { st with txDiv := txDivN, txBit := txBitN, txShift := txShiftN
                  , rxDiv := rxDivN, rxBit := rxBitN } else st
        { shN with
          txBusy := if !st.txBusy then inp.txValid else !(txTick && txLast), rxPrev := rxIn
        , rxBusy := if !st.rxBusy then rxStart
                    else if rxTick then (if rxIsStart then !rxIn else !rxIsStop) else true
        , rxShift := if (!st.rxBusy) && rxStart then 0
                     else if st.rxBusy && rxTick && (!rxIsStart) && (!rxIsStop)
                       then rxIn ++ st.rxShift[7:1] else st.rxShift
        , fifo0 := if canPush then st.rxShift else st.fifo0
        , cnt := if canPush then true else if inp.rxRead && st.cnt then false else st.cnt
        , rxOverrun := if rxCap && (!hasSpace) then true
                       else if inp.clrOverrun then false else st.rxOverrun }
      (nxt, txPin))

/-- 3. Vectored M-mode IRQ + SW `EBREAK` + CSR state update (`47` FFs). -/
def aIrq : AFns (.pair AgateIrqState.qtype AgateIrqIn.qtype) AgateIrqState.qtype :=
  (agate|
    fn simple_irq_step (arg) :=
      let (st, inp) := arg
      let pend3 := (!inp.wdtLock) && st.dbgEn && (!inp.coreIsMret) &&
                   inp.coreCommit && inp.coreIsEbreak
      let pend2 := inp.irqFault && st.mie[2]; let pend1 := inp.irqUartRx && st.mie[1]
      let pend0 := inp.irqTimer && st.mie[0]
      let trapTaken := (!inp.coreIsMret) &&
                       (pend3 || (inp.canAsyncTrap && st.mstatusMie && (pend2 || pend1 || pend0)))
      let cause := $aIrqCause(pend3, pend2, pend1)
      let clrBr := inp.csrWe && (inp.csrAddr == CsrAddr.bringup)
      let warmN := if !inp.rstN then default else
        let wr := inp.csrWe; let a := inp.csrAddr; let w := inp.csrWdata
        let wrMtvec := wr && (a == CsrAddr.mtvec); let wrMstat := wr && (a == CsrAddr.mstatus)
        { st with
          mtvecBase := if wrMtvec then w[20:6] else st.mtvecBase
        , mtvecVect := if wrMtvec then w[0] else st.mtvecVect
        , mepcHi := if trapTaken then inp.corePcHi
                    else if wr && (a == CsrAddr.mepc) then w[20:1] else st.mepcHi
        , mcause := if trapTaken then cause
                    else if wr && (a == CsrAddr.mcause) then w[2:0] else st.mcause
        , mie := if wr && (a == CsrAddr.mie) then w[2:0] else st.mie
        , mstatusMie := if trapTaken then false else if inp.coreIsMret then st.mstatusMpie
                        else if wrMstat then w[3] else st.mstatusMie
        , mstatusMpie := if trapTaken then st.mstatusMie else if inp.coreIsMret then true
                         else if wrMstat then w[7] else st.mstatusMpie
        , dbgEn := $aRegClrEn(inp.wdtLock, wr && (a == CsrAddr.tcontrol), w[4], st.dbgEn) }
      { warmN with
        wdtFired := $aSticky(inp.rstN, inp.wdtEvent, clrBr && inp.csrWdata[0], st.wdtFired)
      , safeguardTripped :=
          $aSticky(inp.rstN, inp.faultEvent, clrBr && inp.csrWdata[1], st.safeguardTripped) })

/-- Shared `uio_out`/`uio_oe` boot-port pinmux router (guarantees data/OE symmetry). -/
@[reducible] def aPinmuxUio (bootPort : AB 2) (en6 en7 : ABool) (uioBioEn bio qspi : AB 8) :
    AB 8 :=
  (agate| match $bootPort with
    | 0 => (if $en7 then $bio[7] else $qspi[7]) ++
           (if $en6 then $bio[6] else $qspi[6]) ++ $qspi[5:0]
    | 1 => ($bio[7:4] &&& $uioBioEn[7:4]) ++ $qspi[5] ++ $qspi[4] ++ $qspi[2] ++ $qspi[1]
    | 2 => $bio &&& $uioBioEn | _ => $qspi)

/-- 4. Unified `IO_CFG` pinmux (`29` FFs; cold reset handled at SoC top). -/
def aPinmux : ASeqFns AgatePinmuxState.qtype AgatePinmuxIn.qtype AgatePinmuxOut.qtype :=
  (agate|
    fn simple_pinmux_step (arg) :=
      let (st, inp) := arg; let bio8 := inp.bioOut[7:0]
      let en6 := st.uioBioEn[6] && inp.qspiUioOut[6]; let en7 := st.uioBioEn[7] && inp.qspiUioOut[7]
      let preStrap := (!st.bootSampled) || (!st.bootReady)
      let base8 := match st.uoFunc with
        | 0 => bio8 | 1 => bio8[7:5] ++ inp.uartTx ++ bio8[3:0]
        | 2 => inp.statusBits ++ bio8[3:0] | _ => bio8[7:5] ++ inp.uartTx ++ inp.statusBits
      let portLo5 := if (st.bootPort == 0) || (st.bootPort == 3) then base8[4:0]
        else base8[4] ++ (if st.bootPort == 1 then base8[3] else inp.qspiUioOut[1]) ++
             inp.qspiUioOut[6] ++ inp.qspiUioOut[3] ++ inp.qspiUioOut[0]
      let uoLo5 := if preStrap && ((inp.rawStrap == 1) || (inp.rawStrap == 2))
                   then portLo5[4:3] ++ 5#3 else portLo5
      let w := inp.cfgWdata
      let cfgN := if !((!(inp.wdtLock || st.ioLock)) && inp.cfgWe) then st
        else { st with uoFunc := w[1:0], uartRxSel := w[5:3], faultInSel := w[8:6]
             , uioBioEn := w[16:9], bioInSrc := w[17], ioLock := w[18], adcFbEn := w[21]
             , dacPwmEn := w[22], bio9En := w[23], uioIrqEn := w[24], uioWakeEn := w[25]
             , edgeSrcUio := w[26], bioHiEn := w[27] }
      let nxt := { cfgN with bootPort := if !st.bootSampled then inp.uiIn[7:6] else st.bootPort
                           , bootSampled := true, bootReady := st.bootSampled }
      (nxt,
        { uoOut  := (if st.dacPwmEn then inp.dacPwmOut
                     else if st.bioHiEn then inp.bioOut[10] else base8[7]) ++
                    (if st.adcFbEn then inp.adcFbOut
                     else if st.bioHiEn then inp.bioOut[9] else base8[6]) ++
                    (if st.bio9En then inp.bioOut[8] else base8[5]) ++ uoLo5
        , uioOut := if !inp.ena then 0 else if preStrap then 0xC1
                    else $aPinmuxUio(st.bootPort, en6, en7, st.uioBioEn, bio8, inp.qspiUioOut)
        , uioOe  := if (!inp.ena) || preStrap then 0
                    else $aPinmuxUio(st.bootPort, en6, en7,
                                     st.uioBioEn, inp.bioOe, inp.qspiUioOe) }))

/-- 5. Mixed-signal `10b ΣΔ-DAC / HW PWM` + `1b ΣΔ ADC Assist` (`46` FFs). -/
def aMixedSig : ASeqFns AgateMixedState.qtype AgateMixedIn.qtype (.pair .bool .bool) :=
  (agate|
    fn simple_mixed_sig_step (arg) :=
      let (st, inp) := arg; let d := st.dac; let a := st.adc; let w := inp.wd
      let isSd := d.mode == 0; let sdSum := d.acc.toNat + d.level.toNat
      let pwmTap := match d.mode with
        | 1 => inp.timerLo18[9:0] | 2 => inp.timerLo18[13:4] | _ => inp.timerLo18[17:8]
      let (enN, modeN, lvlN) := if inp.dacCfgWe then (w[12], w[11:10], w[9:0])
                                else (d.en, d.mode, d.level)
      let dacN := if !inp.rstN then default
        else { d with en := enN, mode := modeN, level := lvlN
             , acc := if d.en && isSd then fitU(sdSum % 1024) else 0
             , outQ := if !d.en then false else if isSd then sdSum >= 1024
                       else (pwmTap < d.level) || (d.level == 0x3FF) }
      let t := inp.timerLo18[15:0]
      let m1Tick := if a.divSel then t[3:0] == 0xF else t[2:0] == 7
      let m1WinEnd := match a.winSel ++ a.divSel with
        | 3 => t == 0xFFFF | 2 => t[14:0] == 0x7FFF
        | 1 => t[13:0] == 0x3FFF | _ => t[12:0] == 0x1FFF
      let adcN :=
        if !inp.rstN then const(agateAdcReset.toQ)
        else if inp.adcCfgWe then
          { a with state := if w[0] then AdcFsm.prep0 else AdcFsm.idle, divSel := w[1]
          , winSel := w[2], pinSel := w[5:3], done := false, fbOut := false
          , res := if w[0] then 0 else a.res }
        else
          { a with
            state := match a.state with
              | AdcFsm.prep0 => if m1WinEnd then AdcFsm.prep1 else AdcFsm.prep0
              | AdcFsm.prep1 => if m1WinEnd then AdcFsm.meas  else AdcFsm.prep1
              | AdcFsm.meas  => if m1WinEnd then AdcFsm.idle  else AdcFsm.meas | _ => AdcFsm.idle
          , done  := if (a.state == AdcFsm.meas) && m1WinEnd then true else a.done
          , fbOut := if a.state == AdcFsm.idle then false
                     else if m1Tick then !inp.adcSyncIn else a.fbOut
          , res   := if (a.state == AdcFsm.meas) && m1Tick && inp.adcSyncIn
                     then a.res + 1 else a.res }
      ({ dac := dacN, adc := adcN }, (inp.rstN && d.outQ, inp.rstN && a.fbOut)))

/-- 6. Always-on WFE + recurring `deadlinewait` + pin synchronizers (`103` AON FFs). -/
def aWfeAon : ASeqFns AgateWfeState.qtype AgateWfeIn.qtype (.pair .bool .bool) :=
  (agate|
    fn simple_wfe_aon_step (arg) :=
      let (st, inp) := arg; let w := inp.wd
      let clearCause := inp.cfgWe && w[3]; let rstDone := st.rstSync[2]
      let activeRun := rstDone && inp.ena && (!inp.coreHalted)
      let dlHit := st.wakeTimerEn && (inp.cycleCnt == st.wakeTarget)
      let edgeCur := if inp.edgeSrcUio then ~~~st.uioLowSync2 else st.uiSync2
      let pinWake := (((edgeCur ^^^ st.uiPrev) &&& st.wakePinMask) != 0) ||
                     (inp.uioWakeEn && ((st.uioLowSync2 &&& inp.uioWakeMask) != 0))
      let anyWake := dlHit || pinWake || inp.wdtTripped || inp.faultIn
      let warmClr := (!rstDone) || inp.wdtTripped; let runCfg := activeRun && inp.cfgWe
      let sleepQN := if (!rstDone) || anyWake || ((st.wakeCause != 0) && (!clearCause)) then false
                     else if activeRun && inp.sleepReq then true else st.sleepQ
      let lateArr := inp.cfgWe && w[2] && st.wakeTimerEn &&
                     (inp.cycleCnt != st.wakeTarget) && ((inp.cycleCnt - st.wakeTarget).toInt >= 0)
      let baseCause := if clearCause then 0
                       else if inp.clrFaultCause then st.wakeCause &&& 7 else st.wakeCause
      let nxt :=
        { st with
          rstSync := st.rstSync[1:0] ++ 1#1, sleepQ := sleepQN
        , clkEnQ := if warmClr then true
                    else if (!inp.ena) || inp.coreHalted then false else !sleepQN
        , wakeTimerEn := $aRegClrEn(warmClr, runCfg, w[1], st.wakeTimerEn)
        , wakeTarget := if !rstDone then 0
                        else if activeRun && dlHit && (st.deadlinePeriod != 0)
                          then wrap(st.wakeTarget.toNat + st.deadlinePeriod.toNat)
                        else if activeRun && inp.wakeTargetWe then w[23:0] else st.wakeTarget
        , deadlinePeriod := $aRegClrEn(!rstDone, runCfg, w[31:12], st.deadlinePeriod)
        , deadlineMissed := if warmClr then false else if activeRun &&
                              ((dlHit && (!st.sleepQ) && (!inp.sleepReq)) || lateArr) then true
                            else if activeRun && clearCause then false else st.deadlineMissed
        , wakePinMask := $aRegClrEn(warmClr, runCfg, w[11:4], st.wakePinMask)
        , uiSync1 := inp.uiIn, uiSync2 := st.uiSync1, uiPrev := edgeCur
        , uioLowSync1 := ~~~inp.uioIn, uioLowSync2 := st.uioLowSync1
        , wakeCause := if warmClr then 0 else if activeRun && anyWake
                         then baseCause ||| (inp.faultIn ++ inp.wdtTripped ++ pinWake ++ dlHit)
                       else baseCause }
      (nxt, (rstDone && (st.clkEnQ || inp.wdtTripped), rstDone && st.sleepQ)))
end

agate_lower qAgateTimerWdt := aTimerWdt
agate_lower qAgateUart     := aUart
agate_lower qAgateIrq      := aIrq
agate_lower qAgatePinmux   := aPinmux
agate_lower qAgateMixedSig := aMixedSig
agate_lower qAgateWfeAon   := aWfeAon

public section
theorem agatePeriphs_sizes :
    AgateTimerState.qtype.size = 68 ∧ AgateUartState.qtype.size = 62 ∧
    AgateIrqState.qtype.size = 47 ∧ AgatePinmuxState.qtype.size = 29 ∧
    AgateMixedState.qtype.size = 46 ∧ AgateWfeState.qtype.size = 103 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
#assert_std3 agatePeriphs_sizes
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
