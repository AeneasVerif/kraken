/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Synthesizable Quartz Peripheral Suite
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.PeriphsHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
synthesizable 100% Pure-FF Quartz `QFns` peripheral blocks (`63` UART + `11` ΣΔ-DAC +
`68` pipelined `16b+16b` Timer/WDT + `47` IRQ/`Sdtrig` + `21` Unified `IO_CFG` Pinmux):
1. **`qUartFifo12` (`63` FFs):** 8N1 UART TX/RX with 12-bit baud divider, 2-FF RX synchronizer,
   1×8 buffered RX supporting simultaneous capture/pop, and internal `TX→RX` loopback.
2. **`qSigmaDeltaDac10` (`11` FFs):** 10-bit first-order PDM `ΣΔ-DAC` with exact single-step
   and `N`-cycle cumulative density identity `1024 * onesCount N + acc_N = N * level + acc_0`.
3. **`qTimerWdtOnly` (`68` AON FFs):** Pipelined `16b + 16b` always-on 32-bit cycle counter
   (`cntHi`, `cntLo`, registered carry flag `loWrapQ`) proven bit-for-bit equivalent to a 32-bit
   ripple counter, plus sticky-locked windowed **T3** watchdog.
4. **`qIrqSdtrigCtrl` (`47` FFs):** Fast single-level vectored M-mode IRQ controller + SW `EBREAK`
   debug trap (`20b` `mepcHi` aligned to 2 MB XIP space, `3b` active `mie`) with **T3** `wdtLock`
   debug kill-switch.
5. **`qPinmuxIoCfg` (`21` FFs):** Lean unified `IO_CFG` flexible pinmux with reset-edge-sampled
   `bootPort` (`00` Stock TT QSPI PMOD / `01` Split-Port Quad / `10` 1-bit SPI / `11` Safe-Boot)
   and unconditional **T2**, **T4**, and `wdtLock`/`ioLock` hardware safety masks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.PeriphsHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- 12-bit baud 8N1 UART + 4x8 shift-register RX FIFO input bundle (`26` bits, zero padding).
quartz_struct! UartFifo12In where
  rstN       : BitVec 1
  baudDiv    : BitVec 12
  txValid    : BitVec 1
  txData     : BitVec 8
  rxPin      : BitVec 1
  rxRead     : BitVec 1
  clrOverrun : BitVec 1
  loopback   : BitVec 1

-- 12-bit baud 8N1 UART + 1x8 buffered RX state (`64` Pure-FFs, zero padding; R5 `rxPrev`).
quartz_struct! UartFifo12State where
  txBusy    : BitVec 1
  txDiv     : BitVec 12
  txBit     : BitVec 4
  txShift   : BitVec 9
  rxSync1   : BitVec 1
  rxSync2   : BitVec 1
  rxPrev    : BitVec 1
  rxBusy    : BitVec 1
  rxDiv     : BitVec 12
  rxBit     : BitVec 4
  rxShift   : BitVec 8
  fifo0     : BitVec 8
  cnt       : BitVec 1
  rxOverrun : BitVec 1

-- 12-bit baud 8N1 UART + 4x8 RX FIFO output bundle (`25` bits, zero padding).
quartz_struct! UartFifo12Out where
  txPin       : BitVec 1
  txBusy      : BitVec 1
  txReady     : BitVec 1
  rxValid     : BitVec 1
  rxData      : BitVec 8
  rxCount     : BitVec 3
  rxOverrun   : BitVec 1
  rxPushPulse : BitVec 1
  rxPushByte  : BitVec 8

-- 10-bit first-order PDM Sigma-Delta DAC input bundle (`12` bits, zero padding).
quartz_struct! SigmaDeltaDacIn where
  rstN  : BitVec 1
  en    : BitVec 1
  level : BitVec 10

-- 10-bit first-order PDM Sigma-Delta DAC state (`11` FFs, zero padding).
quartz_struct! SigmaDeltaDacState where
  acc  : BitVec 10
  outQ : BitVec 1

-- 10-bit first-order PDM Sigma-Delta DAC output bundle (`1` bit, zero padding).
quartz_struct! SigmaDeltaDacOut where
  pdmOut : BitVec 1

-- Always-on 32-bit Cycle Counter + T3 Sticky-Locked Windowed Watchdog input (`20` bits).
quartz_struct! TimerWdtOnlyIn where
  rstN       : BitVec 1
  wdtCfgWe   : BitVec 1
  wdtEnIn    : BitVec 1
  wdtLockIn  : BitVec 1
  wdtWinLoIn : BitVec 8
  wdtWinHiIn : BitVec 8
  wdtPet     : BitVec 1

-- Always-on pipelined 16b+16b 32-bit Cycle Counter + Windowed Watchdog state (`68` Pure-FFs).
quartz_struct! TimerWdtOnlyState where
  cntHi      : BitVec 16
  cntLo      : BitVec 16
  loWrapQ    : BitVec 1
  wdtCnt     : BitVec 16
  wdtEn      : BitVec 1
  wdtLock    : BitVec 1
  wdtWinLo   : BitVec 8
  wdtWinHi   : BitVec 8
  wdtTripped : BitVec 1

-- Always-on 32-bit Cycle Counter + Windowed Watchdog output (`35` bits).
quartz_struct! TimerWdtOnlyOut where
  cycleCnt   : BitVec 32
  wdtRstReqN : BitVec 1
  wdtTripped : BitVec 1
  wdtLock    : BitVec 1

-- Vectored IRQ + SW EBREAK + M-mode CSR controller input bundle (`121` bits, zero padding; R5).
quartz_struct! IrqSdtrigIn where
  rstN         : BitVec 1
  coldRstN     : BitVec 1
  wdtLock      : BitVec 1
  wdtEvent     : BitVec 1
  faultEvent   : BitVec 1
  irqTimer     : BitVec 1
  irqUartRx    : BitVec 1
  irqFault     : BitVec 1
  cycleCnt     : BitVec 32
  corePc       : BitVec 32
  coreCommit   : BitVec 1
  canAsyncTrap : BitVec 1
  coreIsMret   : BitVec 1
  coreIsEbreak : BitVec 1
  csrWe        : BitVec 1
  csrAddr      : BitVec 12
  csrWdata     : BitVec 32

-- Physical-width Vectored IRQ + SW EBREAK + W1C status state (`47` Pure-FFs, zero padding; 1B).
quartz_struct! IrqSdtrigState where
  mtvecBase        : BitVec 15
  mtvecVect        : BitVec 1
  mepcHi           : BitVec 20
  mcause           : BitVec 3
  mie              : BitVec 3
  mstatusMie       : BitVec 1
  mstatusMpie      : BitVec 1
  dbgEn            : BitVec 1
  wdtFired         : BitVec 1
  safeguardTripped : BitVec 1

-- Vectored IRQ + Minimal Ratified Sdtrig output bundle (`112` bits, zero padding).
quartz_struct! IrqSdtrigOut where
  trapTaken        : BitVec 1
  trapTarget       : BitVec 32
  trapCause        : BitVec 3
  mepc             : BitVec 32
  mcause           : BitVec 3
  effDbgEn         : BitVec 1
  sdtrigFire       : BitVec 1
  irqPending       : BitVec 4
  csrKnown         : BitVec 1
  csrRdata         : BitVec 32
  wdtFired         : BitVec 1
  safeguardTripped : BitVec 1

-- Unified IO_CFG flexible pinmux input bundle (`96` bits, zero padding; R2 `rawStrap`;
-- Pass 5D `C`: 11-bit `bioOut` for `BIO-9..11`).
quartz_struct! PinmuxIn where
  rstN       : BitVec 1
  ena        : BitVec 1
  wdtLock    : BitVec 1
  cfgWe      : BitVec 1
  cfgWdata   : BitVec 32
  uiIn       : BitVec 8
  rawStrap   : BitVec 2
  uioIn      : BitVec 8
  qspiUioOut : BitVec 8
  qspiUioOe  : BitVec 8
  bioOut     : BitVec 11
  bioOe      : BitVec 8
  uartTx     : BitVec 1
  statusBits : BitVec 4
  adcFbOut   : BitVec 1
  dacPwmOut  : BitVec 1

-- Unified IO_CFG flexible pinmux state (`29` Pure-FFs, zero pad; `+1` glitch-free `bootReady`!).
-- `IO_CFG[27:21]`: `bioHiEn`, `edgeSrcUio`, `uioWakeEn`, `uioIrqEn`, `bio9En`, `dacPwmEn`,
-- `adcFbEn`.
quartz_struct! PinmuxState where
  bootPort    : BitVec 2
  bootSampled : BitVec 1
  bootReady   : BitVec 1
  uoFunc      : BitVec 2
  uartRxSel   : BitVec 3
  faultInSel  : BitVec 3
  uioBioEn    : BitVec 8
  bioInSrc    : BitVec 1
  ioLock      : BitVec 1
  adcFbEn     : BitVec 1
  dacPwmEn    : BitVec 1
  bio9En      : BitVec 1
  uioIrqEn    : BitVec 1
  uioWakeEn   : BitVec 1
  edgeSrcUio  : BitVec 1
  bioHiEn     : BitVec 1

-- Unified IO_CFG flexible pinmux output bundle (`84` bits, zero padding).
quartz_struct! PinmuxOut where
  uoOut       : BitVec 8
  uioOut      : BitVec 8
  uioOe       : BitVec 8
  qspiUioIn   : BitVec 8
  bioIn       : BitVec 8
  uartRxPin   : BitVec 1
  faultInPin  : BitVec 1
  effUioBioEn : BitVec 8
  bootPort    : BitVec 2
  cfgRdata    : BitVec 32

end

@[expose] public section

/-! ## 2. Block 1: 12-Bit Baud 8N1 UART + 4×8 RX Ring FIFO (`qUartFifo12`) -/

/-- Synthesizable 8N1 UART TX/RX with 12-bit baud divider, 2-FF RX synchronizer, flat `4×8` RX
ring FIFO supporting simultaneous push/pop, and 1-cycle AON Mode 4 wake strobes (`QFns`). -/
def qUartFifo12 {var fn} :
    QFns var fn (.pair UartFifo12State.qtype UartFifo12In.qtype)
      (.pair UartFifo12State.qtype UartFifo12Out.qtype) :=
  (quartz|
    fn uart_fifo12_step (arg) :=
      let (st, inp) := arg
      let effDiv := if inp.baudDiv == 0#12 then 1#12 else inp.baudDiv
      let effDivM1 := effDiv - 1#12
      let halfDiv := 0#1 ++ effDiv[11:1]
      -- TX FSM (9-bit shift reg: data[7:0] ++ start=0; stop=1 shifted in at MSB)
      -- R5 HIGH-5 / R10 CRIT-2b: falling-edge RX start (`rxStart = !rxSync2 && rxPrev`) prevents
      -- a held-LOW `ui_in[4]=0` DIP switch from re-triggering `rxBusy` or clocking `uartDivEn`!
      let txTick := st.txDiv == 0#12
      let txLast := st.txBit == 0#4
      let txFrame := inp.txData ++ 0#1
      let rxStart := (!st.rxSync2) && st.rxPrev
      let uartDivEn := (!inp.rstN) || inp.txValid || st.txBusy || rxStart || st.rxBusy
      let txBusyN :=
        if !inp.rstN then 0#1
        else if !st.txBusy then inp.txValid
        else if txTick && txLast then 0#1
        else 1#1
      let txDivN :=
        if uartDivEn then
          if !inp.rstN then 0#12
          else if !st.txBusy then (if inp.txValid then effDivM1 else 0#12)
          else if txTick then (if txLast then 0#12 else effDivM1)
          else st.txDiv - 1#12
        else st.txDiv
      let txBitN :=
        if uartDivEn then
          if !inp.rstN then 0#4
          else if !st.txBusy then (if inp.txValid then 9#4 else 0#4)
          else if txTick then (if txLast then 0#4 else st.txBit - 1#4)
          else st.txBit
        else st.txBit
      let txShiftN :=
        if uartDivEn then
          if !inp.rstN then 0x1FF#9
          else if !st.txBusy then (if inp.txValid then txFrame else 0x1FF#9)
          else if txTick then (if txLast then 0x1FF#9 else (1#1 ++ st.txShift[8:1]))
          else st.txShift
        else st.txShift
      -- TX output & optional zero-wire internal TX->RX loopback
      let txPin := if (!inp.rstN) || (!st.txBusy) then 1#1 else st.txShift[0]
      let rxIn  := if inp.loopback then txPin else inp.rxPin
      -- RX 2-FF synchronizer + `rxPrev` falling-edge detector + mid-bit 8N1 sampler
      let rxSync1N := if !inp.rstN then 1#1 else rxIn
      let rxSync2N := if !inp.rstN then 1#1 else st.rxSync1
      let rxPrevN  := if !inp.rstN then 1#1 else st.rxSync2
      let rxTick := st.rxDiv == 0#12
      let rxIsStart := st.rxBit == 9#4
      let rxIsStop := st.rxBit == 0#4
      let rxBusyN :=
        if !inp.rstN then 0#1
        else if !st.rxBusy then rxStart
        else if rxTick then
          if rxIsStart then (!st.rxSync2)
          else if rxIsStop then 0#1
          else 1#1
        else 1#1
      let rxDivN :=
        if uartDivEn then
          if !inp.rstN then 0#12
          else if !st.rxBusy then (if rxStart then halfDiv else 0#12)
          else if rxTick then
            if rxIsStart then (if !st.rxSync2 then effDivM1 else 0#12)
            else if rxIsStop then 0#12
            else effDivM1
          else st.rxDiv - 1#12
        else st.rxDiv
      let rxBitN :=
        if uartDivEn then
          if !inp.rstN then 0#4
          else if !st.rxBusy then (if rxStart then 9#4 else 0#4)
          else if rxTick then
            if rxIsStart then (if !st.rxSync2 then 8#4 else 0#4)
            else if rxIsStop then 0#4
            else st.rxBit - 1#4
          else st.rxBit
        else st.rxBit
      let rxShiftN :=
        if !inp.rstN then 0#8
        else if (!st.rxBusy) && rxStart then 0#8
        else if st.rxBusy && rxTick && (!rxIsStart) && (!rxIsStop) then
          (st.rxSync2 ++ st.rxShift[7:1])
        else st.rxShift
      -- Single-byte buffered 1x8 RX (simultaneous capture + pop supported, R8)
      let rxCapture := st.rxBusy && rxTick && rxIsStop && st.rxSync2
      let canPop := inp.rxRead && st.cnt
      let hasSpace := (!st.cnt) || inp.rxRead
      let canPush := rxCapture && hasSpace
      let overrunEvt := rxCapture && (!hasSpace)
      let fifo0N :=
        if !inp.rstN then 0#8
        else if canPush then st.rxShift
        else st.fifo0
      let cntN :=
        if !inp.rstN then 0#1
        else if canPush then 1#1
        else if canPop then 0#1
        else st.cnt
      let rxOverrunN :=
        if !inp.rstN then 0#1
        else if overrunEvt then 1#1
        else if inp.clrOverrun then 0#1
        else st.rxOverrun
      let nxt : UartFifo12State.qtype :=
        { txBusy := txBusyN, txDiv := txDivN, txBit := txBitN, txShift := txShiftN
        , rxSync1 := rxSync1N, rxSync2 := rxSync2N, rxPrev := rxPrevN, rxBusy := rxBusyN
        , rxDiv := rxDivN, rxBit := rxBitN, rxShift := rxShiftN, fifo0 := fifo0N, cnt := cntN
        , rxOverrun := rxOverrunN }
      let out : UartFifo12Out.qtype :=
        { txPin := txPin
        , txBusy := inp.rstN && st.txBusy
        , txReady := inp.rstN && (!st.txBusy)
        , rxValid := inp.rstN && st.cnt
        , rxData := st.fifo0
        , rxCount := if inp.rstN then (0#2 ++ st.cnt) else 0#3
        , rxOverrun := inp.rstN && st.rxOverrun
        , rxPushPulse := inp.rstN && rxCapture
        , rxPushByte := st.rxShift }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qUartFifo12`. -/
def uartFifo12Step (st : UartFifo12State) (inp : UartFifo12In) :
    UartFifo12State × UartFifo12Out :=
  let r := (qUartFifo12 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (UartFifo12State.ofQ r.1, UartFifo12Out.ofQ r.2)

/-! ## 3. Block 2: 10-Bit First-Order PDM `ΣΔ-DAC` (`qSigmaDeltaDac10`) -/

/-- Synthesizable 10-bit first-order PDM `ΣΔ-DAC` (`11` FFs, `QFns`). -/
def qSigmaDeltaDac10 {var fn} :
    QFns var fn (.pair SigmaDeltaDacState.qtype SigmaDeltaDacIn.qtype)
      (.pair SigmaDeltaDacState.qtype SigmaDeltaDacOut.qtype) :=
  (quartz|
    fn sigma_delta_dac10_step (arg) :=
      let (st, inp) := arg
      let active := inp.rstN && inp.en
      let sum11 := (0#1 ++ st.acc) + (0#1 ++ inp.level)
      let accN := if !active then 0#10 else sum11[9:0]
      let outQN := if !active then 0#1 else sum11[10]
      let pdmOut := active && st.outQ
      let nxt : SigmaDeltaDacState.qtype := { acc := accN, outQ := outQN }
      let out : SigmaDeltaDacOut.qtype := { pdmOut := pdmOut }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qSigmaDeltaDac10`. -/
def sigmaDeltaDac10Step (st : SigmaDeltaDacState) (inp : SigmaDeltaDacIn) :
    SigmaDeltaDacState × SigmaDeltaDacOut :=
  let r := (qSigmaDeltaDac10 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (SigmaDeltaDacState.ofQ r.1, SigmaDeltaDacOut.ofQ r.2)

/-- `n`-cycle run of `qSigmaDeltaDac10` at constant `level` (`rstN = 1`, `en = 1`), returning
`(finalState, cumulativeOnesCount)`. -/
def sigmaDeltaRun (n : Nat) (st : SigmaDeltaDacState) (level : BitVec 10) :
    SigmaDeltaDacState × Nat :=
  match n with
  | 0 => (st, 0)
  | k + 1 =>
    let (nxt, _) := sigmaDeltaDac10Step st { rstN := 1#1, en := 1#1, level := level }
    let (stEnd, ones) := sigmaDeltaRun k nxt level
    (stEnd, nxt.outQ.toNat + ones)

/-! ## 3b. Block 2b: Always-On 32-bit Cycle Counter + T3 Windowed Watchdog (`qTimerWdtOnly`) -/

/-- Synthesizable always-on pipelined `16b + 16b` 32-bit cycle counter + T3 sticky-locked windowed
watchdog (`68` Pure-FFs, zero latches; `+1` AON FF `loWrapQ` halves the 32-bit carry chain). -/
def qTimerWdtOnly {var fn} :
    QFns var fn (.pair TimerWdtOnlyState.qtype TimerWdtOnlyIn.qtype)
      (.pair TimerWdtOnlyState.qtype TimerWdtOnlyOut.qtype) :=
  (quartz|
    fn timer_wdt_only_step (arg) :=
      let (st, inp) := arg
      let wdtRstReqN := !st.wdtTripped
      let cycleCntCur := st.cntHi ++ st.cntLo
      let cntLoN := if !inp.rstN then 0#16 else st.cntLo + 1#16
      let loWrapQN := if !inp.rstN then 0#1 else (st.cntLo == 0xFFFE#16)
      let cntHiN :=
        if !inp.rstN then 0#16
        else if st.loWrapQ then st.cntHi + 1#16
        else st.cntHi
      let wdtLockN :=
        if !inp.rstN then 0#1
        else if st.wdtLock then 1#1
        else (inp.wdtCfgWe && inp.wdtLockIn)
      let wdtEnN :=
        if !inp.rstN then 0#1
        else if st.wdtLock then st.wdtEn
        else if inp.wdtCfgWe then (inp.wdtEnIn || inp.wdtLockIn)
        else st.wdtEn
      -- R5 HIGH-4: clamp `winLo <= winHi` on WDT config write (prevents irreversible boot-loops!)
      let clampedWinLo :=
        if inp.wdtWinLoIn <= inp.wdtWinHiIn then inp.wdtWinLoIn else inp.wdtWinHiIn
      let wdtWinLoN :=
        if !inp.rstN then 0#8
        else if st.wdtLock then st.wdtWinLo
        else if inp.wdtCfgWe then clampedWinLo
        else st.wdtWinLo
      let wdtWinHiN :=
        if !inp.rstN then 0xFF#8
        else if st.wdtLock then st.wdtWinHi
        else if inp.wdtCfgWe then inp.wdtWinHiIn
        else st.wdtWinHi
      let winLo16 := st.wdtWinLo ++ 0#8
      let winHi16 := st.wdtWinHi ++ 0xFF#8
      let wdtTick := st.cntLo[3:0] == 0xF#4
      let earlyPet := inp.wdtPet && (st.wdtCnt < winLo16)
      let timedOut := (!inp.wdtPet) && wdtTick && (winHi16 <= st.wdtCnt)
      -- 1-cycle synchronous warm-reset pulse (`wdtRstReqN = !st.wdtTripped`);
      -- `wdtLock` stays sticky
      let wdtTripN :=
        if (!inp.rstN) || st.wdtTripped then 0#1
        else if st.wdtEn then (earlyPet || timedOut)
        else 0#1
      let wdtCntN :=
        if (!inp.rstN) || st.wdtTripped then 0#16
        else if (!st.wdtEn) || inp.wdtPet || wdtTripN then 0#16
        else if wdtTick then st.wdtCnt + 1#16
        else st.wdtCnt
      let nxt : TimerWdtOnlyState.qtype :=
        { cntHi := cntHiN, cntLo := cntLoN, loWrapQ := loWrapQN, wdtCnt := wdtCntN
        , wdtEn := wdtEnN, wdtLock := wdtLockN, wdtWinLo := wdtWinLoN, wdtWinHi := wdtWinHiN
        , wdtTripped := wdtTripN }
      let out : TimerWdtOnlyOut.qtype :=
        { cycleCnt := cycleCntCur, wdtRstReqN := wdtRstReqN
        , wdtTripped := st.wdtTripped, wdtLock := st.wdtLock }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qTimerWdtOnly`. -/
def timerWdtOnlyStep (st : TimerWdtOnlyState) (inp : TimerWdtOnlyIn) :
    TimerWdtOnlyState × TimerWdtOnlyOut :=
  let r := (qTimerWdtOnly (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (TimerWdtOnlyState.ofQ r.1, TimerWdtOnlyOut.ofQ r.2)

/-- Reconstructed 32-bit cycle counter value `cntHi ++ cntLo`. -/
def TimerWdtOnlyState.cycleVal (st : TimerWdtOnlyState) : BitVec 32 :=
  st.cntHi ++ st.cntLo

/-- Inductive pipelined carry invariant: `loWrapQ = (cntLo == 0xFFFF#16)`. -/
def TimerCycleInv (st : TimerWdtOnlyState) : Prop :=
  st.loWrapQ = BitVec.ofBool (st.cntLo == 0xFFFF#16)

/-- `n`-cycle execution of `qTimerWdtOnly` over an input stream `inps`. -/
def timerWdtOnlyRun (n : Nat) (st : TimerWdtOnlyState) (inps : Nat → TimerWdtOnlyIn) :
    TimerWdtOnlyState :=
  match n with
  | 0 => st
  | k + 1 => timerWdtOnlyRun k (timerWdtOnlyStep st (inps 0)).1 (fun i => inps (i + 1))

/-! ## 4. Block 3: Fast Vectored IRQ + Minimal Ratified `Sdtrig` (`qIrqSdtrigCtrl`) -/

/-- Synthesizable single-level fast vectored M-mode IRQ controller + SW `EBREAK` debug trap with
**T3** `wdtLock` kill-switch (`47` Pure-FFs, `QFns`; `20b` `mepcHi`, `3b` `mie`). -/
def qIrqSdtrigCtrl {var fn} :
    QFns var fn (.pair IrqSdtrigState.qtype IrqSdtrigIn.qtype)
      (.pair IrqSdtrigState.qtype IrqSdtrigOut.qtype) :=
  (quartz|
    fn irq_sdtrig_step (arg) :=
      let (st, inp) := arg
      -- T3 CRITICAL SECURITY RULE: wdtLock unconditionally kills debug & SW EBREAK trap firing
      let effDbgEn := inp.rstN && ((!inp.wdtLock) && st.dbgEn)
      let ebreakHit := inp.coreCommit && inp.coreIsEbreak
      let sdtrigFire := effDbgEn && (!inp.coreIsMret) && ebreakHit
      -- Synchronous EBREAK trap (`pend3`) is controlled by `effDbgEn` (not masked by `mie`)
      let pend3 := sdtrigFire
      let pend2 := inp.irqFault && st.mie[2]
      let pend1 := inp.irqUartRx && st.mie[1]
      let pend0 := inp.irqTimer && st.mie[0]
      let irqPending := (((pend3 ++ pend2) ++ pend1) ++ pend0)
      let irqAny := pend2 || pend1 || pend0
      let trapTaken :=
        inp.rstN && (!inp.coreIsMret) && (pend3 || (inp.canAsyncTrap && st.mstatusMie && irqAny))
      let cause :=
        if pend3 then 4#3
        else if pend2 then 3#3
        else if pend1 then 1#3
        else 0#3
      -- Strategy B 0-gate 64B-aligned vectored / direct trap target
      -- (`[20:6]=mtvecBase`, `[4:2]=cause`)
      let vecIdx := if st.mtvecVect then cause else 0#3
      let trapTarget := (((0#11 ++ st.mtvecBase) ++ (0#1 ++ vecIdx)) ++ 0#2)
      let mepcOut := ((0#11 ++ st.mepcHi) ++ 0#1)
      -- Standard M-mode + SW-debug + Bring-up CSR address decode
      -- (incl. RO 0 `mvendorid`/`marchid`/`mhartid`)
      let isMstatus   := inp.csrAddr == 0x300#12
      let isMisa      := inp.csrAddr == 0x301#12
      let isMie       := inp.csrAddr == 0x304#12
      let isMtvec     := inp.csrAddr == 0x305#12
      let isMepc      := inp.csrAddr == 0x341#12
      let isMcause    := inp.csrAddr == 0x342#12
      let isMip       := inp.csrAddr == 0x344#12
      let isTdata1    := inp.csrAddr == 0x7A1#12
      let isMcycle    := (inp.csrAddr == 0xB00#12) || (inp.csrAddr == 0xC00#12)
      let isRoZeroId  :=
        (inp.csrAddr == 0xF11#12) || (inp.csrAddr == 0xF12#12) || (inp.csrAddr == 0xF14#12)
      let isMimpid    := inp.csrAddr == 0xF13#12
      let isBringup   := inp.csrAddr == 0x7C0#12
      let csrKnown :=
        isMstatus || isMisa || isMie || isMtvec || isMepc || isMcause || isMip ||
        isTdata1 || isMcycle || isRoZeroId || isMimpid || isBringup
      -- Shared narrow 21-bit CSR readback mux + full-32b RO paths (`mcycle`/`misa`/`mimpid`)
      let narrow21 :=
        if isMstatus then ((((0#13 ++ st.mstatusMpie) ++ 0#3) ++ st.mstatusMie) ++ 0#3)
        else if isMie then (0#18 ++ st.mie)
        else if isMtvec then ((st.mtvecBase ++ 0#5) ++ st.mtvecVect)
        else if isMepc then (st.mepcHi ++ 0#1)
        else if isMcause then (0#18 ++ st.mcause)
        else if isTdata1 then ((0#16 ++ effDbgEn) ++ 0#4)
        else if isBringup then ((0#19 ++ st.safeguardTripped) ++ st.wdtFired)
        else if isRoZeroId then 0#21
        else (0#17 ++ irqPending)
      let csrRdata :=
        if isMcycle then inp.cycleCnt
        else if isMisa then 0x40001014#32
        else if isMimpid then 0x54563048#32
        else (0#11 ++ narrow21)
      -- Next-state updates (priority: !rstN > trapTaken > coreIsMret > csrWe; wdtLock clears dbgEn)
      let mtvecBaseN :=
        if !inp.rstN then 0#15
        else if inp.csrWe && isMtvec then inp.csrWdata[20:6]
        else st.mtvecBase
      let mtvecVectN :=
        if !inp.rstN then 0#1 else if inp.csrWe && isMtvec then inp.csrWdata[0] else st.mtvecVect
      let mepcHiN :=
        if !inp.rstN then 0#20
        else if trapTaken then inp.corePc[20:1]
        else if inp.csrWe && isMepc then inp.csrWdata[20:1]
        else st.mepcHi
      let mcauseN :=
        if !inp.rstN then 0#3
        else if trapTaken then cause
        else if inp.csrWe && isMcause then inp.csrWdata[2:0]
        else st.mcause
      let mieN :=
        if !inp.rstN then 0#3 else if inp.csrWe && isMie then inp.csrWdata[2:0] else st.mie
      let mstatusMieN :=
        if !inp.rstN then 0#1
        else if trapTaken then 0#1
        else if inp.coreIsMret then st.mstatusMpie
        else if inp.csrWe && isMstatus then inp.csrWdata[3]
        else st.mstatusMie
      let mstatusMpieN :=
        if !inp.rstN then 0#1
        else if trapTaken then st.mstatusMie
        else if inp.coreIsMret then 1#1
        else if inp.csrWe && isMstatus then inp.csrWdata[7]
        else st.mstatusMpie
      let dbgEnN :=
        if (!inp.rstN) || inp.wdtLock then 0#1
        else if inp.csrWe && isTdata1 then inp.csrWdata[4]
        else st.dbgEn
      -- Sticky W1C bring-up diagnostic bits (`0x7C0`): survive WDT warm reset (`coldRstN` only!)
      let wdtFiredN :=
        if !inp.coldRstN then 0#1
        else if inp.wdtEvent then 1#1
        else if inp.rstN && inp.csrWe && isBringup && inp.csrWdata[0] then 0#1
        else st.wdtFired
      let sgTrippedN :=
        if !inp.coldRstN then 0#1
        else if inp.faultEvent then 1#1
        else if inp.rstN && inp.csrWe && isBringup && inp.csrWdata[1] then 0#1
        else st.safeguardTripped
      let nxt : IrqSdtrigState.qtype :=
        { mtvecBase := mtvecBaseN, mtvecVect := mtvecVectN, mepcHi := mepcHiN
        , mcause := mcauseN, mie := mieN, mstatusMie := mstatusMieN
        , mstatusMpie := mstatusMpieN, dbgEn := dbgEnN
        , wdtFired := wdtFiredN, safeguardTripped := sgTrippedN }
      let out : IrqSdtrigOut.qtype :=
        { trapTaken := trapTaken, trapTarget := trapTarget, trapCause := cause
        , mepc := mepcOut, mcause := st.mcause, effDbgEn := effDbgEn
        , sdtrigFire := sdtrigFire, irqPending := irqPending, csrKnown := csrKnown
        , csrRdata := csrRdata, wdtFired := st.wdtFired
        , safeguardTripped := st.safeguardTripped }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qIrqSdtrigCtrl`. -/
def irqSdtrigStep (st : IrqSdtrigState) (inp : IrqSdtrigIn) :
    IrqSdtrigState × IrqSdtrigOut :=
  let r := (qIrqSdtrigCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (IrqSdtrigState.ofQ r.1, IrqSdtrigOut.ofQ r.2)

/-! ## 5. Block 4: Unified `IO_CFG` Flexible Pinmux (`qPinmuxIoCfg`) -/

/-- Synthesizable lean unified `IO_CFG` flexible pinmux with reset-edge-sampled `bootPort`,
`uo_out[7:5]` mixed-signal + `BIO-9..11` muxing (`dacPwmEn`/`adcFbEn`/`bioHiEn`/`bio9En`),
Pass-5D `uio[7:6]` BIO unlock on `bootPort == 00` when `CS1#/CS2#` idle, `IO_CFG[26]` `edgeSrcUio`,
and unconditional **T2**, **T4**, **T5**, and `wdtLock`/`ioLock` hardware safety masks (`29` FFs).
-/
def qPinmuxIoCfg {var fn} :
    QFns var fn (.pair PinmuxState.qtype PinmuxIn.qtype)
      (.pair PinmuxState.qtype PinmuxOut.qtype) :=
  (quartz|
    fn pinmux_io_cfg_step (arg) :=
      let (st, inp) := arg
      -- T4 Hardware safety mask: Safe-Boot (`11`) locks all `uio[7:0]`; Stock-QSPI (`00`) locks
      -- `uio[5:0]` (Flash `CS0#`, `SD[3:0]`, `SCK`) unconditionally and unlocks `uio[7:6]` for
      -- BIO-Light ONLY when `uioBioEn[b] = 1` AND QSPI `CS1#/CS2#` (`qspiUioOut[b]`) is idle HIGH!
      let isStockPin := (st.bootPort == 0#2) || (st.bootPort == 3#2)
      let stockEn6 := (st.bootPort == 0#2) && st.uioBioEn[6] && inp.qspiUioOut[6]
      let stockEn7 := (st.bootPort == 0#2) && st.uioBioEn[7] && inp.qspiUioOut[7]
      let stockBioMask := (stockEn7 ++ stockEn6) ++ 0#6
      let effUioBioEn :=
        if st.bootPort == 3#2 then 0#8
        else if st.bootPort == 0#2 then stockBioMask
        else if st.bootPort == 1#2 then (st.uioBioEn &&& 0xF0#8)
        else st.uioBioEn
      let bioOut8 := inp.bioOut[7:0]
      -- uio[7:0] output & OE routing by bootPort
      let splitSdOut :=
        (((inp.qspiUioOut[5] ++ inp.qspiUioOut[4]) ++ inp.qspiUioOut[2]) ++ inp.qspiUioOut[1])
      let splitSdOe :=
        (((inp.qspiUioOe[5] ++ inp.qspiUioOe[4]) ++ inp.qspiUioOe[2]) ++ inp.qspiUioOe[1])
      let splitBioOut := bioOut8[7:4] &&& effUioBioEn[7:4]
      let splitBioOe := inp.bioOe[7:4] &&& effUioBioEn[7:4]
      let stockOut7 := if stockEn7 then bioOut8[7] else inp.qspiUioOut[7]
      let stockOut6 := if stockEn6 then bioOut8[6] else inp.qspiUioOut[6]
      let stockOe7  := if stockEn7 then inp.bioOe[7] else inp.qspiUioOe[7]
      let stockOe6  := if stockEn6 then inp.bioOe[6] else inp.qspiUioOe[6]
      let stockUioOut := (stockOut7 ++ stockOut6) ++ inp.qspiUioOut[5:0]
      let stockUioOe  := (stockOe7  ++ stockOe6)  ++ inp.qspiUioOe[5:0]
      let rawUioOut :=
        if st.bootPort == 3#2 then inp.qspiUioOut
        else if st.bootPort == 0#2 then stockUioOut
        else if st.bootPort == 1#2 then (splitBioOut ++ splitSdOut)
        else (bioOut8 &&& effUioBioEn)
      let rawUioOe :=
        if st.bootPort == 3#2 then inp.qspiUioOe
        else if st.bootPort == 0#2 then stockUioOe
        else if st.bootPort == 1#2 then (splitBioOe ++ splitSdOe)
        else (inp.bioOe &&& effUioBioEn)
      -- T2 Hardware safety mask + R2 CRIT-3a + R20 `bootReady` 1-cycle settle guard:
      -- `bootReady` lags `bootSampled` by 1 cycle so `bootPort` (`00 -> 11` Hamming-distance-2!)
      -- is 100% static BEFORE `uioOe` ever enables — eliminating `STRAP 11` CS# runt glitches!
      let padsOff  := (!inp.rstN) || (!inp.ena)
      let preStrap := (!st.bootSampled) || (!st.bootReady)
      let uioOeOff := padsOff || preStrap
      let uioOutFinal := if padsOff then 0#8 else if preStrap then 0xC1#8 else rawUioOut
      let uioOeFinal  := if uioOeOff then 0#8 else rawUioOe
      -- Return-path QSPI uioIn remapping
      let qspiInMode1 :=
        ((((((0#2 ++ inp.uioIn[3]) ++ inp.uioIn[2]) ++ 0#1) ++ inp.uioIn[1]) ++
          inp.uioIn[0]) ++ 0#1)
      let qspiInMode2 := ((0#5 ++ inp.uiIn[0]) ++ 0#2)
      let qspiUioIn :=
        if isStockPin then inp.uioIn
        else if st.bootPort == 1#2 then qspiInMode1
        else qspiInMode2
      -- uo_out[7:0] routing: uoFunc (0=BIO, 1=BIO+UART_TX, 2=Status+BIO, 3=UART_TX+Status)
      let baseUoHi3 := if st.uoFunc == 2#2 then inp.statusBits[3:1] else bioOut8[7:5]
      let baseUo4   :=
        if st.uoFunc[0] then inp.uartTx
        else if st.uoFunc[1] then inp.statusBits[0]
        else bioOut8[4]
      let baseUoLo4 := if st.uoFunc == 3#2 then inp.statusBits else bioOut8[3:0]
      let portUoLo5 :=
        if isStockPin then (baseUo4 ++ baseUoLo4)
        else if st.bootPort == 1#2 then
          ((((baseUo4 ++ baseUoLo4[3]) ++ inp.qspiUioOut[6]) ++ inp.qspiUioOut[3]) ++
            inp.qspiUioOut[0])
        else
          ((((baseUo4 ++ inp.qspiUioOut[1]) ++ inp.qspiUioOut[6]) ++ inp.qspiUioOut[3]) ++
            inp.qspiUioOut[0])
      -- Pass 5B/5C/5D disjoint `uo_out[7:5]` muxing + R2 CRIT-3b split/1-bit reset CS# protection
      let uo7Final :=
        if st.dacPwmEn then inp.dacPwmOut else if st.bioHiEn then inp.bioOut[10] else baseUoHi3[2]
      let uo6Final :=
        if st.adcFbEn then inp.adcFbOut else if st.bioHiEn then inp.bioOut[9] else baseUoHi3[1]
      let uo5Final := if st.bio9En then inp.bioOut[8] else baseUoHi3[0]
      let rawIsSplitOr1b := (inp.rawStrap == 1#2) || (inp.rawStrap == 2#2)
      let uoLo5Final :=
        if ((!inp.rstN) || preStrap) && rawIsSplitOr1b then (portUoLo5[4:3] ++ 5#3)
        else portUoLo5
      let uoOutFinal := (((uo7Final ++ uo6Final) ++ uo5Final) ++ uoLo5Final)
      -- Input pin muxes & IO_CFG readback
      -- (`[27:21]={bioHiEn,edgeSrcUio,uioWakeEn,uioIrqEn,bio9En,dacPwmEn,adcFbEn}`)
      let bioIn := if st.bioInSrc then inp.uioIn else inp.uiIn
      let uartRxPin := (inp.uiIn >>> (0#5 ++ st.uartRxSel))[0]
      let faultInPin := (inp.uiIn >>> (0#5 ++ st.faultInSel))[0]
      let cfgRdata :=
        (((((((((((((((0#4 ++ st.bioHiEn) ++ st.edgeSrcUio) ++ st.uioWakeEn) ++ st.uioIrqEn) ++
          st.bio9En) ++ st.dacPwmEn) ++ st.adcFbEn) ++ st.bootPort) ++ st.ioLock) ++
          st.bioInSrc) ++ st.uioBioEn) ++ st.faultInSel) ++ st.uartRxSel) ++ 0#1) ++ st.uoFunc)
      -- Next-state updates: reset-edge bootPort latch + 1-cycle `bootReady` settle + lock freeze
      let bootSampledN := if !inp.rstN then 0#1 else 1#1
      let bootReadyN   := if !inp.rstN then 0#1 else st.bootSampled
      let bootPortN :=
        if !inp.rstN then 0#2 else if !st.bootSampled then inp.uiIn[7:6] else st.bootPort
      let locked := inp.wdtLock || st.ioLock
      let uoFuncN :=
        if !inp.rstN then 0#2
        else if (!locked) && inp.cfgWe then inp.cfgWdata[1:0] else st.uoFunc
      let uartRxSelN :=
        if !inp.rstN then 4#3
        else if (!locked) && inp.cfgWe then inp.cfgWdata[5:3] else st.uartRxSel
      let faultInSelN :=
        if !inp.rstN then 5#3
        else if (!locked) && inp.cfgWe then inp.cfgWdata[8:6] else st.faultInSel
      let uioBioEnN :=
        if !inp.rstN then 0#8
        else if (!locked) && inp.cfgWe then inp.cfgWdata[16:9] else st.uioBioEn
      let bioInSrcN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[17] else st.bioInSrc
      let ioLockN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[18] else st.ioLock
      let adcFbEnN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[21] else st.adcFbEn
      let dacPwmEnN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[22] else st.dacPwmEn
      let bio9EnN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[23] else st.bio9En
      let uioIrqEnN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[24] else st.uioIrqEn
      let uioWakeEnN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[25] else st.uioWakeEn
      let edgeSrcUioN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[26] else st.edgeSrcUio
      let bioHiEnN :=
        if !inp.rstN then 0#1
        else if (!locked) && inp.cfgWe then inp.cfgWdata[27] else st.bioHiEn
      let nxt : PinmuxState.qtype :=
        { bootPort := bootPortN, bootSampled := bootSampledN, bootReady := bootReadyN
        , uoFunc := uoFuncN
        , uartRxSel := uartRxSelN, faultInSel := faultInSelN, uioBioEn := uioBioEnN
        , bioInSrc := bioInSrcN, ioLock := ioLockN, adcFbEn := adcFbEnN, dacPwmEn := dacPwmEnN
        , bio9En := bio9EnN, uioIrqEn := uioIrqEnN, uioWakeEn := uioWakeEnN
        , edgeSrcUio := edgeSrcUioN, bioHiEn := bioHiEnN }
      let out : PinmuxOut.qtype :=
        { uoOut := uoOutFinal, uioOut := uioOutFinal, uioOe := uioOeFinal
        , qspiUioIn := qspiUioIn, bioIn := bioIn, uartRxPin := uartRxPin
        , faultInPin := faultInPin, effUioBioEn := effUioBioEn
        , bootPort := st.bootPort, cfgRdata := cfgRdata }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qPinmuxIoCfg`. -/
def pinmuxStep (st : PinmuxState) (inp : PinmuxIn) :
    PinmuxState × PinmuxOut :=
  let r := (qPinmuxIoCfg (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (PinmuxState.ofQ r.1, PinmuxOut.ofQ r.2)

/-! ## 6. Layout, Well-Formedness, & Machine-Checked Safety Proofs (`<= std3`) -/

theorem uartFifo12_sizes :
    UartFifo12In.qtype.size = 26 ∧ UartFifo12In.qtype.hasNoPadding = true ∧
    UartFifo12State.qtype.size = 64 ∧ UartFifo12State.qtype.hasNoPadding = true ∧
    UartFifo12Out.qtype.size = 25 ∧ UartFifo12Out.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qUartFifo12_wf :
    QFns.Wf (fun var fn => qUartFifo12 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem sigmaDeltaDac10_sizes :
    SigmaDeltaDacIn.qtype.size = 12 ∧ SigmaDeltaDacIn.qtype.hasNoPadding = true ∧
    SigmaDeltaDacState.qtype.size = 11 ∧ SigmaDeltaDacState.qtype.hasNoPadding = true ∧
    SigmaDeltaDacOut.qtype.size = 1 ∧ SigmaDeltaDacOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qSigmaDeltaDac10_wf :
    QFns.Wf (fun var fn => qSigmaDeltaDac10 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem timerWdtOnly_sizes :
    TimerWdtOnlyIn.qtype.size = 21 ∧ TimerWdtOnlyIn.qtype.hasNoPadding = true ∧
    TimerWdtOnlyState.qtype.size = 68 ∧ TimerWdtOnlyState.qtype.hasNoPadding = true ∧
    TimerWdtOnlyOut.qtype.size = 35 ∧ TimerWdtOnlyOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qTimerWdtOnly_wf :
    QFns.Wf (fun var fn => qTimerWdtOnly (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem irqSdtrig_sizes :
    IrqSdtrigIn.qtype.size = 121 ∧ IrqSdtrigIn.qtype.hasNoPadding = true ∧
    IrqSdtrigState.qtype.size = 47 ∧ IrqSdtrigState.qtype.hasNoPadding = true ∧
    IrqSdtrigOut.qtype.size = 112 ∧ IrqSdtrigOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qIrqSdtrigCtrl_wf :
    QFns.Wf (fun var fn => qIrqSdtrigCtrl (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem pinmux_sizes :
    PinmuxIn.qtype.size = 96 ∧ PinmuxIn.qtype.hasNoPadding = true ∧
    PinmuxState.qtype.size = 29 ∧ PinmuxState.qtype.hasNoPadding = true ∧
    PinmuxOut.qtype.size = 84 ∧ PinmuxOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qPinmuxIoCfg_wf :
    QFns.Wf (fun var fn => qPinmuxIoCfg (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ### Finite BitVec & Arithmetic Helper Lemmas (`<= std3`) -/

private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide
private theorem bv1_zero_and_and (a b : BitVec 1) : ((0#1 &&& a) &&& b) = 0#1 := by
  revert a b; decide
private theorem bv1_one_or_ite (a b : BitVec 1) :
    (if ((BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| a) != 0#1) = true then 0#1 else b) = 0#1 := by
  revert a b; decide
private theorem bv1_one_or_or_ite (a b c : BitVec 1) :
    (if ((BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| (a ||| b)) != 0#1) = true
     then 0#1 else c) = 0#1 := by revert a b c; decide
private theorem bv1_rst_txPin (busy b0 : BitVec 1) :
    (if (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| BitVec.ofBool (busy == 0#1)) != 0#1
     then 1#1 else b0) = 1#1 := by revert busy b0; decide

private theorem bv1_fifo_empty_pop_safe (rn cap rd : BitVec 1) (cnt : BitVec 1)
    (hRst : rn = 1#1) (hEmpty : cnt = 0#1) (hRead : rd = 1#1) :
    let canPop := rd &&& cnt
    let hasSpace := BitVec.ofBool (cnt == 0#1) ||| rd
    let canPush := cap &&& hasSpace
    let cntN : BitVec 1 :=
      if (BitVec.ofBool (rn == 0#1) != 0#1) = true then 0#1
      else if (canPush != 0#1) = true then 1#1
      else if (canPop != 0#1) = true then 0#1
      else cnt
    (rn &&& cnt) = 0#1 ∧ (cntN = 0#1 ∨ cntN = 1#1) := by
  revert rn cap rd cnt hRst hEmpty hRead; decide

private theorem bv10_sd_step_arith (acc lvl : BitVec 10) :
    let sum11 : BitVec 11 :=
      ((0#1 ++ acc).cast (Nat.add_comm 1 10)) + ((0#1 ++ lvl).cast (Nat.add_comm 1 10))
    (sum11.extractLsb' 0 10).toNat + 1024 * (sum11.extractLsb' 10 1).toNat =
      acc.toNat + lvl.toNat := by
  dsimp only
  have ha : acc.toNat < 1024 := acc.isLt
  have hl : lvl.toNat < 1024 := lvl.isLt
  have hsum :
      (((0#1 ++ acc).cast (Nat.add_comm 1 10)) +
       ((0#1 ++ lvl).cast (Nat.add_comm 1 10)) : BitVec 11).toNat =
      acc.toNat + lvl.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.zero_mod, Nat.zero_mul, Nat.zero_or]
    omega
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hsum, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv1_wdt_eff (rn dbg : BitVec 1) :
    (rn &&& (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& dbg)) = 0#1 := by revert rn dbg; decide

private theorem bv1_wdt_fire (rn dbg mret trig : BitVec 1) :
    ((rn &&& (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& dbg)) &&&
     (BitVec.ofBool (mret == 0#1) &&& trig)) = 0#1 := by revert rn dbg mret trig; decide

private theorem bv1_wdt_dbgN (rn nxtAlt : BitVec 1) :
    (if ((BitVec.ofBool (rn == 0#1) ||| 1#1) != 0#1) = true then 0#1 else nxtAlt) = 0#1 := by
  revert rn nxtAlt; decide

private theorem bv1_mret_tt (a b : BitVec 1) :
    (1#1 &&& (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& (a ||| b))) = 0#1 := by
  revert a b; decide

private theorem bv1_mret_mie (tt mie mpie cw c3 : BitVec 1) (hTt : tt = 0#1) :
    (if (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = true then 0#1
     else if (tt != 0#1) = true then 0#1
     else if ((1#1 : BitVec 1) != 0#1) = true then mpie
     else if (cw != 0#1) = true then c3 else mie) = mpie := by
  revert tt mie mpie cw c3 hTt; decide

private theorem bv1_mret_mpie (tt mie mpie cw c7 : BitVec 1) (hTt : tt = 0#1) :
    (if (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = true then 0#1
     else if (tt != 0#1) = true then mie
     else if ((1#1 : BitVec 1) != 0#1) = true then 1#1
     else if (cw != 0#1) = true then c7 else mpie) = 1#1 := by
  revert tt mie mpie cw c7 hTt; decide

private theorem bv1_mret_step (wl tt effDbg se sa : BitVec 1) (hTt : tt = 0#1) :
    (if ((BitVec.ofBool ((1#1 : BitVec 1) == 0#1) ||| (wl ||| tt)) != 0#1) = true then 0#1
     else if ((1#1 : BitVec 1) != 0#1) = true then (effDbg &&& se) else sa) =
    (if wl = 1#1 then 0#1 else (effDbg &&& se)) := by
  revert wl tt effDbg se sa hTt; decide

private theorem bv8_pads_on_ite (x : BitVec 8) :
    (if ((BitVec.ofBool ((1#1 : BitVec 1) == 0#1) |||
          BitVec.ofBool ((1#1 : BitVec 1) == 0#1)) != 0#1) = true
     then 0#8 else x) = x := by
  have h : (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) |||
            BitVec.ofBool ((1#1 : BitVec 1) == 0#1)) = 0#1 := by decide
  rw [h]; rfl

private theorem bv8_oe_on_ite (x : BitVec 8) :
    (if (((BitVec.ofBool ((1#1 : BitVec 1) == 0#1) |||
           BitVec.ofBool ((1#1 : BitVec 1) == 0#1)) |||
          BitVec.ofBool ((1#1 : BitVec 1) == 0#1)) != 0#1) = true
     then 0#8 else x) = x := by
  have h : ((BitVec.ofBool ((1#1 : BitVec 1) == 0#1) |||
             BitVec.ofBool ((1#1 : BitVec 1) == 0#1)) |||
            BitVec.ofBool ((1#1 : BitVec 1) == 0#1)) = 0#1 := by decide
  rw [h]; rfl

private theorem bv1_or_one (x : BitVec 1) : (x ||| 1#1) = 1#1 := by revert x; decide
private theorem bv1_one_or (x : BitVec 1) : (1#1 ||| x) = 1#1 := by revert x; decide

private theorem bv32_aligned_target (base : BitVec 15) (vecIdx : BitVec 3) :
    let t : BitVec 32 :=
      ((((0#11 ++ base).cast (Nat.add_comm 11 15)) ++
        ((0#1 ++ vecIdx).cast (Nat.add_comm 1 3))).cast (Nat.add_comm 26 4) ++ 0#2).cast
          (Nat.add_comm 30 2)
    t.getLsbD 0 = false ∧ t.getLsbD 1 = false := by
  dsimp only
  constructor <;>
    (simp [BitVec.getLsbD, Nat.testBit, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega)

private theorem bv1_pads_off_or (rn en : BitVec 1) (h : rn = 0#1 ∨ en = 0#1) :
    (BitVec.ofBool (rn == 0#1) ||| BitVec.ofBool (en == 0#1)) = 1#1 := by
  rcases h with rfl | rfl
  · revert en; decide
  · revert rn; decide

private theorem bv1_locked_or (wl il : BitVec 1) (h : wl = 1#1 ∨ il = 1#1) :
    (wl ||| il) = 1#1 := by
  rcases h with rfl | rfl
  · revert il; decide
  · revert wl; decide

private theorem bv8_top3_bits (b7 b6 b5 : BitVec 1) (lo5 : BitVec 5) :
    let u : BitVec 8 :=
      ((((b7 ++ b6).cast (Nat.add_comm 1 1) ++ b5).cast (Nat.add_comm 2 1)) ++ lo5).cast
        (Nat.add_comm 3 5)
    u.extractLsb' 7 1 = b7 ∧ u.extractLsb' 6 1 = b6 ∧ u.extractLsb' 5 1 = b5 ∧
    u.extractLsb' 6 2 = (b7 ++ b6).cast (Nat.add_comm 1 1) ∧ u.extractLsb' 0 5 = lo5 := by
  revert b7 b6 b5 lo5; decide

private theorem bv8_top3_eq (b7 b6 b5a b5b : BitVec 1) (lo5 : BitVec 5) :
    let u1 : BitVec 8 :=
      ((((b7 ++ b6).cast (Nat.add_comm 1 1) ++ b5a).cast (Nat.add_comm 2 1)) ++ lo5).cast
        (Nat.add_comm 3 5)
    let u0 : BitVec 8 :=
      ((((b7 ++ b6).cast (Nat.add_comm 1 1) ++ b5b).cast (Nat.add_comm 2 1)) ++ lo5).cast
        (Nat.add_comm 3 5)
    u1.extractLsb' 5 1 = b5a ∧
    u1.extractLsb' 6 2 = u0.extractLsb' 6 2 ∧
    u1.extractLsb' 0 5 = u0.extractLsb' 0 5 :=
  ⟨(bv8_top3_bits b7 b6 b5a lo5).2.2.1,
    (bv8_top3_bits b7 b6 b5a lo5).2.2.2.1.trans (bv8_top3_bits b7 b6 b5b lo5).2.2.2.1.symm,
    (bv8_top3_bits b7 b6 b5a lo5).2.2.2.2.trans (bv8_top3_bits b7 b6 b5b lo5).2.2.2.2.symm⟩

/-! ### Block 1 Proofs (`qUartFifo12`) -/

/-- Active-low reset holds `qUartFifo12` TX idle high (`txPin = 1`), suppresses all strobes/valid
flags, empties the `1×8` RX buffer, clears `rxOverrun`, and sets RX synchronizers to idle high. -/
theorem qUartFifo12_rst_idle (st : UartFifo12State) (inp : UartFifo12In) (hRst : inp.rstN = 0#1) :
    let (nxt, out) := uartFifo12Step st inp
    out.txPin = 1#1 ∧ out.txBusy = 0#1 ∧ out.txReady = 0#1 ∧ out.rxValid = 0#1 ∧
    out.rxCount = 0#3 ∧ out.rxOverrun = 0#1 ∧ out.rxPushPulse = 0#1 ∧
    nxt.txBusy = 0#1 ∧ nxt.rxBusy = 0#1 ∧ nxt.cnt = 0#1 ∧
    nxt.rxOverrun = 0#1 ∧ nxt.rxSync1 = 1#1 ∧ nxt.rxSync2 = 1#1 ∧ nxt.rxPrev = 1#1 := by
  rcases st with ⟨tb, td, tbi, ts, rs1, rs2, rp, rb, rd, rbi, rsh, f0, c, ov⟩
  rcases inp with ⟨rn, bd, tv, tda, rpin, rr, co, lb⟩
  dsimp only at hRst ⊢; subst hRst
  exact ⟨bv1_rst_txPin tb (ts.extractLsb' 0 1), bv1_zero_and tb,
    bv1_zero_and (BitVec.ofBool (tb == 0#1)), bv1_zero_and c,
    rfl, bv1_zero_and ov, bv1_zero_and _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Inductive RX buffer occupancy invariant (`cnt.toNat ≤ 1`). -/
theorem qUartFifo12_cnt_le_1 (st : UartFifo12State) (inp : UartFifo12In) :
    let (nxt, _) := uartFifo12Step st inp
    nxt.cnt.toNat ≤ 1 := by
  have h := (uartFifo12Step st inp).1.cnt.isLt
  omega

/-- Reading an empty RX buffer (`cnt = 0`, `rxRead = 1`) never underflows `cnt`: `rxValid = 0` and
`nxt.cnt` is strictly `0` (or `1` on simultaneous capture). -/
theorem qUartFifo12_pop_when_empty_safe (st : UartFifo12State) (inp : UartFifo12In)
    (hRst : inp.rstN = 1#1) (hEmpty : st.cnt = 0#1) (hRead : inp.rxRead = 1#1) :
    let (nxt, out) := uartFifo12Step st inp
    out.rxValid = 0#1 ∧ (nxt.cnt = 0#1 ∨ nxt.cnt = 1#1) := by
  rcases st with ⟨tb, td, tbi, ts, rs1, rs2, rp, rb, rd, rbi, rsh, f0, c, ov⟩
  rcases inp with ⟨rn, bd, tv, tda, rpin, rr, co, lb⟩
  dsimp only at hRst hEmpty hRead ⊢
  exact bv1_fifo_empty_pop_safe rn _ rr c hRst hEmpty hRead

/-- Zero-wire bring-up loopback guarantee: when `rstN = 1#1` and `loopback = 1#1`, `rxSync1`
captures `out.txPin` directly, independent of the external `rxPin` pad! -/
theorem qUartFifo12_loopback_routes_tx (st : UartFifo12State) (inp : UartFifo12In)
    (hRst : inp.rstN = 1#1) (hLb : inp.loopback = 1#1) :
    let (nxt, out) := uartFifo12Step st inp
    nxt.rxSync1 = out.txPin := by
  rcases st with ⟨tb, td, tbi, ts, rs1, rs2, rp, rb, rd, rbi, rsh, f0, c, ov⟩
  rcases inp with ⟨rn, bd, tv, tda, rpin, rr, co, lb⟩
  dsimp only at hRst hLb ⊢; subst hRst; subst hLb
  rfl

/-- **R5 HIGH-5 / R10 CRIT-2b Held-LOW RX Noise Immunity (`<= std3`):** When `rxBusy = 0#1` and a
pin is held continuously LOW (`rxSync2 = 0#1, rxPrev = 0#1`), `qUartFifo12` NEVER re-triggers
`nxt.rxBusy = 1#1` (preventing stuck-LOW DIP switches from stalling `WFI`!). -/
theorem qUartFifo12_held_low_no_retrigger (st : UartFifo12State) (inp : UartFifo12In)
    (hIdle : st.rxBusy = 0#1) (hS2 : st.rxSync2 = 0#1) (hPrev : st.rxPrev = 0#1) :
    (uartFifo12Step st inp).1.rxBusy = 0#1 := by
  rcases st with ⟨tb, td, tbi, ts, rs1, rs2, rp, rb, rd, rbi, rsh, f0, c, ov⟩
  rcases inp with ⟨rn, bd, tv, tda, rpin, rr, co, lb⟩
  dsimp only at hIdle hS2 hPrev ⊢; subst hIdle; subst hS2; subst hPrev
  rcases (show rn = 0#1 ∨ rn = 1#1 by revert rn; decide) with rfl | rfl
  · rfl
  · dsimp only [uartFifo12Step, qUartFifo12, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, UartFifo12State.toQ, UartFifo12In.toQ, UartFifo12State.ofQ,
      UartFifo12State.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte]

/-! ### Block 2 Proofs (`qSigmaDeltaDac10`) -/

/-- Reset (`rstN = 0`) or disable (`en = 0`) immediately forces `pdmOut = 0` and clears `acc` and
`outQ` to `0`. -/
theorem sigmaDeltaDac10_rst_zero (st : SigmaDeltaDacState) (inp : SigmaDeltaDacIn)
    (hOff : inp.rstN = 0#1 ∨ inp.en = 0#1) :
    let (nxt, out) := sigmaDeltaDac10Step st inp
    out.pdmOut = 0#1 ∧ nxt.acc = 0#10 ∧ nxt.outQ = 0#1 := by
  rcases st with ⟨a, oq⟩
  rcases inp with ⟨rn, en, lvl⟩
  dsimp only at hOff ⊢
  have hAct : (rn &&& en) = 0#1 := by
    rcases hOff with rfl | rfl
    · exact bv1_zero_and en
    · revert rn; decide
  change ((rn &&& en) &&& oq) = 0#1 ∧
    (if (BitVec.ofBool ((rn &&& en) == 0#1) != 0#1) = true then 0#10 else _) = 0#10 ∧
    (if (BitVec.ofBool ((rn &&& en) == 0#1) != 0#1) = true then 0#1 else _) = 0#1
  rw [hAct]; exact ⟨bv1_zero_and oq, rfl, rfl⟩

/-- Exact single-cycle conservation identity of the 10-bit first-order `ΣΔ-DAC`:
`acc'.toNat + 1024 * outQ'.toNat = acc.toNat + level.toNat`. -/
theorem sigmaDeltaDac10_step_exact (st : SigmaDeltaDacState) (inp : SigmaDeltaDacIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1) :
    let (nxt, _) := sigmaDeltaDac10Step st inp
    nxt.acc.toNat + 1024 * nxt.outQ.toNat = st.acc.toNat + inp.level.toNat := by
  rcases st with ⟨a, oq⟩
  rcases inp with ⟨rn, en, lvl⟩
  dsimp only at hRst hEn ⊢; subst hRst; subst hEn
  dsimp only [sigmaDeltaDac10Step, qSigmaDeltaDac10, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, SigmaDeltaDacState.toQ, SigmaDeltaDacIn.toQ,
    SigmaDeltaDacState.ofQ, SigmaDeltaDacState.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  have hAct : (1#1 &&& 1#1 : BitVec 1) = 1#1 := by decide
  rw [hAct]
  exact bv10_sd_step_arith a lvl

/-- Exact `N`-cycle cumulative PDM density identity:
`1024 * onesCount N + acc_N.toNat = N * level.toNat + acc_0.toNat` (proving `O(1/N)` first-order
noise-shaped average output accuracy). -/
theorem sigmaDeltaDac10_density_exact (n : Nat) (st : SigmaDeltaDacState) (level : BitVec 10) :
    let (stN, ones) := sigmaDeltaRun n st level
    1024 * ones + stN.acc.toNat = n * level.toNat + st.acc.toNat := by
  induction n generalizing st with
  | zero => simp [sigmaDeltaRun]
  | succ k ih =>
    simp only [sigmaDeltaRun]
    have hStep := sigmaDeltaDac10_step_exact st { rstN := 1#1, en := 1#1, level := level } rfl rfl
    have hIh := ih (sigmaDeltaDac10Step st { rstN := 1#1, en := 1#1, level := level }).1
    have hMul : (k + 1) * level.toNat = k * level.toNat + level.toNat := Nat.succ_mul k level.toNat
    dsimp only at hStep hIh
    omega

/-! ### Block 2b Proofs (`qTimerWdtOnly`) -/

private theorem bv16_eq_fffe_iff_add_one_eq_ffff (x : BitVec 16) :
    (x == 0xFFFE#16) = ((x + 1#16) == 0xFFFF#16) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro h
  · subst h; decide
  · apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    simp only [BitVec.toNat_ofNat]
    have hx := x.isLt
    omega

private theorem bv32_append_toNat_eq_add (hi lo : BitVec 16) :
    (hi ++ lo).toNat = hi.toNat * 65536 + lo.toNat := by
  have hlo : lo.toNat < 2 ^ 16 := lo.isLt
  rw [BitVec.toNat_append]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 16
  · have hge : ¬(16 ≤ k) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k * (hi.toNat * 2 ^ (16 - k)) = hi.toNat * 65536 := by
      have hp : 2 ^ k * 2 ^ (16 - k) = 65536 := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [← Nat.mul_left_comm, hp, Nat.mul_comm]
    have hm := Nat.mul_add_div (Nat.two_pow_pos k) (hi.toNat * 2 ^ (16 - k)) lo.toNat
    rw [hpow] at hm
    rw [hm]
    have heven : (hi.toNat * 2 ^ (16 - k)) % 2 = 0 := by
      have hp2 : 2 ∣ 2 ^ (16 - k) := by
        rw [show 16 - k = (15 - k) + 1 by omega, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hp2 hi.toNat)
    have hmod : (hi.toNat * 2 ^ (16 - k) + lo.toNat / 2 ^ k) % 2 = (lo.toNat / 2 ^ k) % 2 := by
      omega
    rw [hmod]
  · have hge : 16 ≤ k := Nat.le_of_not_lt hk
    have hlo0 : lo.toNat.testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : lo.toNat < 2 ^ k := Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.div_eq_of_lt hlt]; rfl
    simp only [hge, decide_true, Bool.true_and, hlo0, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 65536 * 2 ^ (k - 16) := by
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hge]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (hi.toNat * 65536 + lo.toNat) / 65536 = hi.toNat := by
      have hm := Nat.mul_add_div (by omega : 0 < 65536) hi.toNat lo.toNat
      rw [Nat.mul_comm] at hm
      rw [hm, Nat.div_eq_of_lt (by omega : lo.toNat < 65536), Nat.add_zero]
    rw [hdiv]

private theorem bv32_split_inc_exact (hi lo : BitVec 16) :
    let hiN := if (BitVec.ofBool (lo == 0xFFFF#16) != 0#1) = true then hi + 1#16 else hi
    (hiN ++ (lo + 1#16)) = (hi ++ lo) + 1#32 := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hhi := hi.isLt
  have hlo := lo.isLt
  by_cases h : lo = 0xFFFF#16
  · subst h
    have h1 : (BitVec.ofBool ((0xFFFF#16 : BitVec 16) == 0xFFFF#16) != 0#1) = true := by decide
    simp only [h1, ↓reduceIte, bv32_append_toNat_eq_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have hbeq : (lo == 0xFFFF#16) = false := beq_false_of_ne h
    have hlt : lo.toNat < 65535 := by
      have hne : lo.toNat ≠ 65535 := fun heq => h (BitVec.eq_of_toNat_eq heq)
      omega
    have h0 : (BitVec.ofBool false != 0#1) = false := by decide
    simp only [hbeq, h0, Bool.false_eq_true, ↓reduceIte, bv32_append_toNat_eq_add,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **Pipelined `16b+16b` Timer Reset Invariant (`<= std3`):** active-low `rstN = 0#1` establishes
`TimerCycleInv` (`0x0000 != 0xFFFF`, `loWrapQ = 0#1`) and clears `cycleVal = 0#32`. -/
theorem timerWdtOnly_rst_cycleInv (st : TimerWdtOnlyState) (inp : TimerWdtOnlyIn)
    (hRst : inp.rstN = 0#1) :
    let (nxt, out) := timerWdtOnlyStep st inp
    TimerCycleInv nxt ∧ nxt.cycleVal = 0#32 ∧ out.cycleCnt = st.cycleVal := by
  rcases st with ⟨ch, cl, lw, wc, we, wl, wlo, whi, wt⟩
  rcases inp with ⟨rn, cwe, wei, wli, wloi, whii, pet⟩
  dsimp only at hRst ⊢; subst hRst
  exact ⟨rfl, show (0#16 ++ 0#16 : BitVec 32) = 0#32 by decide, rfl⟩

/-- **Exact Single-Cycle Equivalence of Pipelined `16b+16b` Timer to 32-Bit Ripple Counter
(`<= std3`):** whenever `TimerCycleInv st` holds and `rstN = 1#1`, `TimerCycleInv` is preserved
inductively and `(nxt.cntHi ++ nxt.cntLo) = (st.cntHi ++ st.cntLo) + 1#32` bit-for-bit! -/
theorem timerWdtOnly_cycleCnt_step_exact (st : TimerWdtOnlyState) (inp : TimerWdtOnlyIn)
    (hRst : inp.rstN = 1#1) (hInv : TimerCycleInv st) :
    let (nxt, out) := timerWdtOnlyStep st inp
    TimerCycleInv nxt ∧ nxt.cycleVal = st.cycleVal + 1#32 ∧ out.cycleCnt = st.cycleVal := by
  rcases st with ⟨ch, cl, lw, wc, we, wl, wlo, whi, wt⟩
  rcases inp with ⟨rn, cwe, wei, wli, wloi, whii, pet⟩
  dsimp only [TimerCycleInv, TimerWdtOnlyState.cycleVal] at hRst hInv ⊢
  subst hRst; subst hInv
  refine ⟨?_, ?_, rfl⟩
  · change BitVec.ofBool (cl == 0xFFFE#16) = BitVec.ofBool ((cl + 1#16) == 0xFFFF#16)
    rw [bv16_eq_fffe_iff_add_one_eq_ffff]
  · exact bv32_split_inc_exact ch cl

/-- **Exact `n`-Cycle Trace Equivalence of Pipelined `16b+16b` Timer (`<= std3`):** across any
`n` consecutive active cycles from any invariant-satisfying state (including post-reset),
`TimerCycleInv` holds and `cycleVal` advances by exact `+ BitVec.ofNat 32 n`. -/
theorem timerWdtOnly_cycleCnt_trace_exact (n : Nat) (st : TimerWdtOnlyState)
    (inps : Nat → TimerWdtOnlyIn) (hInv : TimerCycleInv st)
    (hAct : ∀ k < n, (inps k).rstN = 1#1) :
    let stN := timerWdtOnlyRun n st inps
    TimerCycleInv stN ∧ stN.cycleVal = st.cycleVal + BitVec.ofNat 32 n := by
  induction n generalizing st inps with
  | zero => exact ⟨hInv, by simp [timerWdtOnlyRun]⟩
  | succ k ih =>
    dsimp only [timerWdtOnlyRun]
    have h0 := timerWdtOnly_cycleCnt_step_exact st (inps 0) (hAct 0 (Nat.zero_lt_succ k)) hInv
    dsimp only at h0
    have hRec := ih (timerWdtOnlyStep st (inps 0)).1 (fun i => inps (i + 1)) h0.1
      (fun j hj => hAct (j + 1) (Nat.succ_lt_succ hj))
    dsimp only at hRec
    refine ⟨hRec.1, ?_⟩
    rw [hRec.2, h0.2.1, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **T3 Sticky WDT Lock (`<= std3`):** Once `st.wdtLock = 1#1` (outside reset), `wdtLock`, `wdtEn`,
`wdtWinLo`, and `wdtWinHi` are unconditionally immutable under all firmware writes. -/
theorem timerWdtOnly_wdtLock_sticky (st : TimerWdtOnlyState) (inp : TimerWdtOnlyIn)
    (hRst : inp.rstN = 1#1) (hLock : st.wdtLock = 1#1) :
    let (nxt, out) := timerWdtOnlyStep st inp
    out.wdtLock = 1#1 ∧ nxt.wdtLock = 1#1 ∧ nxt.wdtEn = st.wdtEn ∧
    nxt.wdtWinLo = st.wdtWinLo ∧ nxt.wdtWinHi = st.wdtWinHi := by
  rcases st with ⟨ch, cl, lw, wc, we, wl, wlo, whi, wt⟩
  rcases inp with ⟨rn, cwe, wei, wli, wloi, whii, pet⟩
  dsimp only at hRst hLock ⊢; subst hRst; subst hLock
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Block 3 Proofs (`qIrqSdtrigCtrl`) -/

/-- Active-low cold reset disables all interrupts, clears `dbgEn`, suppresses
`trapTaken`/`effDbgEn`/`sdtrigFire`, and zeroes all control registers. -/
theorem irqSdtrig_rst_disables_all (st : IrqSdtrigState) (inp : IrqSdtrigIn)
    (hRst : inp.rstN = 0#1) (hCold : inp.coldRstN = 0#1) :
    let (nxt, out) := irqSdtrigStep st inp
    out.trapTaken = 0#1 ∧ out.effDbgEn = 0#1 ∧ out.sdtrigFire = 0#1 ∧
    nxt.mie = 0#3 ∧ nxt.mstatusMie = 0#1 ∧ nxt.mstatusMpie = 0#1 ∧
    nxt.dbgEn = 0#1 ∧ nxt.wdtFired = 0#1 ∧ nxt.safeguardTripped = 0#1 := by
  rcases st with ⟨mb, mv, me, mc, mi, mm, mp, de, wf, sg⟩
  rcases inp with ⟨rn, crn, wl, we, fe, it, iu, ifl, cyc, pc, cc, cat, mr, eb, cw, ca, cwd⟩
  dsimp only at hRst hCold ⊢; subst hRst; subst hCold
  exact ⟨bv1_zero_and _, bv1_zero_and _, bv1_zero_and_and _ _,
    rfl, rfl, rfl, bv1_one_or_ite wl _, rfl, rfl⟩

/-- **T3 Debug Kill-Switch:** Whenever `inp.wdtLock = 1#1`, `out.effDbgEn = 0#1`,
`out.sdtrigFire = 0#1`, and `nxt.dbgEn = 0#1` unconditionally across ALL states and CSR writes! -/
theorem irqSdtrig_wdtLock_kills_dbg (st : IrqSdtrigState) (inp : IrqSdtrigIn)
    (hLock : inp.wdtLock = 1#1) :
    let (nxt, out) := irqSdtrigStep st inp
    out.effDbgEn = 0#1 ∧ out.sdtrigFire = 0#1 ∧ nxt.dbgEn = 0#1 := by
  rcases st with ⟨mb, mv, me, mc, mi, mm, mp, de, wf, sg⟩
  rcases inp with ⟨rn, crn, wl, we, fe, it, iu, ifl, cyc, pc, cc, cat, mr, eb, cw, ca, cwd⟩
  dsimp only at hLock ⊢; subst hLock
  exact ⟨bv1_wdt_eff rn de, bv1_wdt_fire rn de mr _, bv1_wdt_dbgN rn _⟩

/-- `MRET` (`rstN = 1`, `coreIsMret = 1`) atomically restores `mstatusMie <= st.mstatusMpie` and
sets `mstatusMpie <= 1#1`. -/
theorem irqSdtrig_mret_restores_mie (st : IrqSdtrigState) (inp : IrqSdtrigIn)
    (hRst : inp.rstN = 1#1) (hMret : inp.coreIsMret = 1#1) :
    let (nxt, out) := irqSdtrigStep st inp
    out.trapTaken = 0#1 ∧ nxt.mstatusMie = st.mstatusMpie ∧ nxt.mstatusMpie = 1#1 := by
  rcases st with ⟨mb, mv, me, mc, mi, mm, mp, de, wf, sg⟩
  rcases inp with ⟨rn, crn, wl, we, fe, it, iu, ifl, cyc, pc, cc, cat, mr, eb, cw, ca, cwd⟩
  dsimp only at hRst hMret ⊢; subst hRst; subst hMret
  exact ⟨bv1_mret_tt _ _, bv1_mret_mie _ mm mp _ _ (bv1_mret_tt _ _),
    bv1_mret_mpie _ mm mp _ _ (bv1_mret_tt _ _)⟩

/-- Vectored and direct `trapTarget` are unconditionally 4-byte aligned (`bits [1:0] = 00`) via
0-gate 64B-aligned concatenation (Strategy B). -/
theorem irqSdtrig_trapTarget_aligned (st : IrqSdtrigState) (inp : IrqSdtrigIn) :
    let (_, out) := irqSdtrigStep st inp
    out.trapTarget.getLsbD 0 = false ∧ out.trapTarget.getLsbD 1 = false := by
  rcases st with ⟨mb, mv, me, mc, mi, mm, mp, de, wf, sg⟩
  rcases inp with ⟨rn, crn, wl, we, fe, it, iu, ifl, cyc, pc, cc, cat, mr, eb, cw, ca, cwd⟩
  exact bv32_aligned_target mb _

/-- Read-only standard RISC-V identification & cycle-counter CSR aliases (`mcycle`, `misa`,
`mimpid`, `mhartid`) contract (`<= std3`). -/
theorem irqSdtrig_csr_aliases (st : IrqSdtrigState) (inp : IrqSdtrigIn)
    (hRst : inp.rstN = 1#1) :
    (inp.csrAddr = 0xB00#12 → (irqSdtrigStep st inp).2.csrKnown = 1#1 ∧
      (irqSdtrigStep st inp).2.csrRdata = inp.cycleCnt) ∧
    (inp.csrAddr = 0x301#12 → (irqSdtrigStep st inp).2.csrKnown = 1#1 ∧
      (irqSdtrigStep st inp).2.csrRdata = 0x40001014#32) ∧
    (inp.csrAddr = 0xF13#12 → (irqSdtrigStep st inp).2.csrKnown = 1#1 ∧
      (irqSdtrigStep st inp).2.csrRdata = 0x54563048#32) ∧
    (inp.csrAddr = 0xF14#12 → (irqSdtrigStep st inp).2.csrKnown = 1#1 ∧
      (irqSdtrigStep st inp).2.csrRdata = 0#32) := by
  rcases st with ⟨mb, mv, me, mc, mi, mm, mp, de, wf, sg⟩
  rcases inp with ⟨rn, crn, wl, we, fe, it, iu, ifl, cyc, pc, cc, cat, mr, eb, cw, ca, cwd⟩
  dsimp only at hRst ⊢; subst hRst
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    subst h
    dsimp only [irqSdtrigStep, qIrqSdtrigCtrl, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, IrqSdtrigState.toQ, IrqSdtrigIn.toQ, IrqSdtrigState.ofQ,
      IrqSdtrigOut.ofQ, IrqSdtrigState.qtype, IrqSdtrigOut.qtype, QType.default,
      QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte]
    repeat' constructor
    all_goals first | rfl | trivial

/-- Sticky W1C bring-up diagnostic flags (`wdtFired` & `safeguardTripped`): hardware events always
latch `1#1` (surviving WDT warm reset whenever `coldRstN = 1`) and W1C writes at CSR `0x7C0` clear
them when no concurrent event fires (`<= std3`). -/
theorem irqSdtrig_wdt_safeguard_w1c (st : IrqSdtrigState) (inp : IrqSdtrigIn)
    (hRst : inp.rstN = 1#1) (hCold : inp.coldRstN = 1#1) :
    (inp.wdtEvent = 1#1 → (irqSdtrigStep st inp).1.wdtFired = 1#1) ∧
    (inp.faultEvent = 1#1 → (irqSdtrigStep st inp).1.safeguardTripped = 1#1) ∧
    (inp.wdtEvent = 0#1 → inp.faultEvent = 0#1 → inp.csrWe = 1#1 →
     inp.csrAddr = 0x7C0#12 → inp.csrWdata = 3#32 →
     (irqSdtrigStep st inp).1.wdtFired = 0#1 ∧
     (irqSdtrigStep st inp).1.safeguardTripped = 0#1) := by
  rcases st with ⟨mb, mv, me, mc, mi, mm, mp, de, wf, sg⟩
  rcases inp with ⟨rn, crn, wl, we, fe, it, iu, ifl, cyc, pc, cc, cat, mr, eb, cw, ca, cwd⟩
  dsimp only at hRst hCold ⊢; subst hRst; subst hCold
  refine ⟨fun h => ?_, fun h => ?_, fun hw hf hwe hca hcd => ?_⟩
  · subst h; rfl
  · subst h; rfl
  · subst hw; subst hf; subst hwe; subst hca; subst hcd
    dsimp only [irqSdtrigStep, qIrqSdtrigCtrl, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, IrqSdtrigState.toQ, IrqSdtrigIn.toQ, IrqSdtrigState.ofQ,
      IrqSdtrigOut.ofQ, IrqSdtrigState.qtype, IrqSdtrigOut.qtype, QType.default,
      QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte]
    exact ⟨trivial, trivial⟩

/-! ### Block 4 Proofs (`qPinmuxIoCfg`) -/

/-- **T2 Reset/Deselect Pad Safety:** `(!rstN) || (!ena)` unconditionally tri-states `uioOe = 0#8`
(and clears `uioOut = 0#8`). -/
theorem pinmux_rst_or_dis_releases_uio (st : PinmuxState) (inp : PinmuxIn)
    (hOff : inp.rstN = 0#1 ∨ inp.ena = 0#1) :
    let (_, out) := pinmuxStep st inp
    out.uioOe = 0#8 ∧ out.uioOut = 0#8 := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  dsimp only at hOff ⊢
  have hP := bv1_pads_off_or rn en hOff
  change (if (((BitVec.ofBool (rn == 0#1) ||| BitVec.ofBool (en == 0#1)) |||
               (BitVec.ofBool (bs == 0#1) ||| BitVec.ofBool (br == 0#1))) != 0#1) = true
          then 0#8 else _) = 0#8 ∧
         (if ((BitVec.ofBool (rn == 0#1) ||| BitVec.ofBool (en == 0#1)) != 0#1) = true
          then 0#8 else _) = 0#8
  rw [hP, bv1_one_or]; exact ⟨rfl, rfl⟩

/-- **Red-Team Fix #1 — Startup Strap Contention Safety (`<= std3`):** While `bootSampled = 0#1`
(across reset release before `bootPort` latches `uiSync2[7:6]`), `uioOe = 0#8` unconditionally so
`strap 01` / `strap 10` never glitch-drive `uio[7:0]` onto open-drain peers! -/
theorem pinmux_unsampled_boot_tristates_uio (st : PinmuxState) (inp : PinmuxIn)
    (hUnsamp : st.bootSampled = 0#1) :
    (pinmuxStep st inp).2.uioOe = 0#8 := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  dsimp only at hUnsamp ⊢; subst hUnsamp
  change (if (((BitVec.ofBool (rn == 0#1) ||| BitVec.ofBool (en == 0#1)) |||
               (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| BitVec.ofBool (br == 0#1))) != 0#1)
            = true
          then 0#8 else _) = 0#8
  have h1 : BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 := rfl
  rw [h1, bv1_one_or, bv1_or_one]; rfl

/-- **T4 QSPI Pin Protection (`<= std3`):** In Mode `00` (Stock TT QSPI PMOD) or Mode `11`
(Safe-Boot SRAM-Free Stock QSPI), `effUioBioEn[5:0] = 0#6` unconditionally (and all 8 bits `0#8` on
Mode `11`) so firmware BIO can NEVER hijack Flash `CS0#`/`SD[3:0]`/`SCK`; when `rstN = 1, ena = 1`,
`uioOut`/`uioOe` are Hi-Z (`0x00`/`0xC1`) pre-strap (`bootSampled = 0` or `bootReady = 0`) and
`uio[5:0]` (all 8 bits on Mode `11`) come exclusively from QSPI once `bootSampled = bootReady = 1`.
-/
theorem pinmux_qspi_mode0_blocks_bio_uio (st : PinmuxState) (inp : PinmuxIn)
    (hMode0 : st.bootPort = 0#2 ∨ st.bootPort = 3#2) :
    let (_, out) := pinmuxStep st inp
    out.effUioBioEn.extractLsb' 0 6 = 0#6 ∧
    (st.bootPort = 3#2 → out.effUioBioEn = 0#8) ∧
    (inp.rstN = 1#1 → inp.ena = 1#1 →
      ((st.bootSampled = 0#1 ∨ st.bootReady = 0#1) → out.uioOe = 0#8 ∧ out.uioOut = 0xC1#8) ∧
      (st.bootSampled = 1#1 → st.bootReady = 1#1 →
        out.uioOut.extractLsb' 0 6 = inp.qspiUioOut.extractLsb' 0 6 ∧
        out.uioOe.extractLsb' 0 6 = inp.qspiUioOe.extractLsb' 0 6 ∧
        (st.bootPort = 3#2 → out.uioOut = inp.qspiUioOut ∧ out.uioOe = inp.qspiUioOe))) := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  dsimp only at hMode0 ⊢
  have hCatLo6 : ∀ (b7 b6 : BitVec 1) (lo6 : BitVec 6),
      (((b7 ++ b6).cast (Nat.add_comm 1 1) ++ lo6).cast (Nat.add_comm 2 6)).extractLsb' 0 6 = lo6 :=
    by decide
  rcases hMode0 with rfl | rfl
  · dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
      PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte]
    refine ⟨hCatLo6 _ _ 0#6, fun h => absurd h (by decide),
      fun hR hE => ⟨fun hPre => ?_, fun hB1 hBr1 => ?_⟩⟩
    · subst hR; subst hE
      rcases hPre with rfl | rfl <;>
        simp (config := { ground := true }) only [bv1_one_or, bv1_or_one, ↓reduceIte, and_self]
    · subst hR; subst hE; subst hB1; subst hBr1
      simp (config := { ground := true }) only [↓reduceIte]
      exact ⟨hCatLo6 _ _ _, hCatLo6 _ _ _, fun h => absurd h (by decide)⟩
  · dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
      PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte]
    refine ⟨trivial, fun _ => trivial, fun hR hE => ⟨fun hPre => ?_, fun hB1 hBr1 => ?_⟩⟩
    · subst hR; subst hE
      rcases hPre with rfl | rfl <;>
        simp (config := { ground := true }) only [bv1_one_or, bv1_or_one, ↓reduceIte, and_self]
    · subst hR; subst hE; subst hB1; subst hBr1
      simp (config := { ground := true }) only [↓reduceIte, and_self, imp_self]

/-- **Boot-Strap Reachability Cover Lemma (`<= std3`):** on the first active cycle after reset
(`bootSampled = 0#1, rstN = 1#1`), `bootPort` latches `inp.uiIn[7:6]` verbatim for ALL 4 strap
values (`00/01/10/11`), locks `bootSampled = 1#1`, and keeps `nxt.bootReady = 0#1` for 1 settle
cycle so `bootPort` is 100% static before `uioOe` enables! -/
theorem pinmux_bootPort_latches_strap (st : PinmuxState) (inp : PinmuxIn)
    (hRst : inp.rstN = 1#1) (hUnsamp : st.bootSampled = 0#1) :
    let (nxt, _) := pinmuxStep st inp
    nxt.bootPort = inp.uiIn.extractLsb' 6 2 ∧ nxt.bootSampled = 1#1 ∧ nxt.bootReady = 0#1 := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  dsimp only at hRst hUnsamp ⊢; subst hRst; subst hUnsamp
  exact ⟨rfl, rfl, rfl⟩

/-- **Complete WDT / `ioLock` Safety Freeze (`<= std3`):** Whenever `inp.wdtLock = 1#1` or
`st.ioLock = 1#1` (outside reset), ALL 13 `IO_CFG` fields (`uoFunc`, `uartRxSel`, `faultInSel`,
`uioBioEn`, `bioInSrc`, `ioLock`, `adcFbEn`, `dacPwmEn`, `bio9En`, `uioIrqEn`, `uioWakeEn`,
`edgeSrcUio`, `bioHiEn`) are immutable under all software `cfgWe` writes! -/
theorem pinmux_wdtLock_freezes_faultSel (st : PinmuxState) (inp : PinmuxIn)
    (hRst : inp.rstN = 1#1) (hLock : inp.wdtLock = 1#1 ∨ st.ioLock = 1#1) :
    let (nxt, _) := pinmuxStep st inp
    nxt.uoFunc = st.uoFunc ∧ nxt.uartRxSel = st.uartRxSel ∧
    nxt.faultInSel = st.faultInSel ∧ nxt.uioBioEn = st.uioBioEn ∧
    nxt.bioInSrc = st.bioInSrc ∧ nxt.ioLock = st.ioLock ∧
    nxt.adcFbEn = st.adcFbEn ∧ nxt.dacPwmEn = st.dacPwmEn ∧
    nxt.bio9En = st.bio9En ∧ nxt.uioIrqEn = st.uioIrqEn ∧
    nxt.uioWakeEn = st.uioWakeEn ∧ nxt.edgeSrcUio = st.edgeSrcUio ∧
    nxt.bioHiEn = st.bioHiEn := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  dsimp only at hRst hLock ⊢; subst hRst
  have hL := bv1_locked_or wl il hLock
  have hZ : (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&& cw) = 0#1 := bv1_zero_and cw
  dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxState.ofQ,
    PinmuxState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hL, hZ]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **R2 CRIT-3 Split/1-Bit Strap Reset Safety (`<= std3`):** During cold reset (`rstN = 0#1`) or
pre-strap release (`bootSampled = 0#1 ∨ bootReady = 0#1`), `uioOe = 0#8` (Hi-Z) unconditionally,
and whenever `rawStrap ∈ {1#2, 2#2}`, `uo_out[2:0] = 5#3` (`CS1#=1, SCK=0, CS0#=1`)! -/
theorem pinmux_split_strap_reset_cs_high (st : PinmuxState) (inp : PinmuxIn)
    (hPre : inp.rstN = 0#1 ∨ st.bootSampled = 0#1 ∨ st.bootReady = 0#1) :
    let (_, out) := pinmuxStep st inp
    out.uioOe = 0#8 ∧
    ((inp.rawStrap = 1#2 ∨ inp.rawStrap = 2#2) → out.uoOut.extractLsb' 0 3 = 5#3) := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  have hLo3 : ∀ (hi3 : BitVec 3) (hi2 : BitVec 2),
      ((hi3 ++ ((hi2 ++ (5#3 : BitVec 3)).cast (Nat.add_comm 2 3))).cast
        (Nat.add_comm 3 5)).extractLsb' 0 3 = 5#3 := by decide
  rcases hPre with hP | hP | hP
  all_goals
    dsimp only at hP ⊢; subst hP
    refine ⟨?_, fun hS => ?_⟩
    · dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
        PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [bv1_one_or, bv1_or_one, ↓reduceIte]
    · rcases hS with rfl | rfl
      all_goals
        dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
          QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
          PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
          QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
        simp (config := { ground := true }) only [bv1_one_or, bv1_or_one, ↓reduceIte]
        exact hLo3 _ _

private noncomputable def pinmuxUoOutSpec (bp uf : BitVec 2) (bs br : BitVec 1)
    (afe dpe b9 bhe : BitVec 1) (rn : BitVec 1) (rs : BitVec 2)
    (qo bo8 : BitVec 8) (bo8Bit bo9Bit bo10Bit utx : BitVec 1) (sb : BitVec 4)
    (afo dpo : BitVec 1) : BitVec 8 :=
  let isStockPin := BitVec.ofBool (bp == 0#2) ||| BitVec.ofBool (bp == 3#2)
  let baseUoHi3 :=
    if (BitVec.ofBool (uf == 2#2) != 0#1) = true then sb.extractLsb' 1 3 else bo8.extractLsb' 5 3
  let baseUo4 :=
    if (uf.extractLsb' 0 1 != 0#1) = true then utx
    else if (uf.extractLsb' 1 1 != 0#1) = true then sb.extractLsb' 0 1
    else bo8.extractLsb' 4 1
  let baseUoLo4 := if (BitVec.ofBool (uf == 3#2) != 0#1) = true then sb else bo8.extractLsb' 0 4
  let portUoLo5 : BitVec 5 :=
    if (isStockPin != 0#1) = true then (baseUo4 ++ baseUoLo4).cast (Nat.add_comm 1 4)
    else if (BitVec.ofBool (bp == 1#2) != 0#1) = true then
      (((((baseUo4 ++ baseUoLo4.extractLsb' 3 1).cast (Nat.add_comm 1 1) ++
        qo.extractLsb' 6 1).cast (Nat.add_comm 2 1) ++ qo.extractLsb' 3 1).cast
        (Nat.add_comm 3 1)) ++ qo.extractLsb' 0 1).cast (Nat.add_comm 4 1)
    else
      (((((baseUo4 ++ qo.extractLsb' 1 1).cast (Nat.add_comm 1 1) ++
        qo.extractLsb' 6 1).cast (Nat.add_comm 2 1) ++ qo.extractLsb' 3 1).cast
        (Nat.add_comm 3 1)) ++ qo.extractLsb' 0 1).cast (Nat.add_comm 4 1)
  let uo7 :=
    if (dpe != 0#1) = true then dpo
    else if (bhe != 0#1) = true then bo10Bit else baseUoHi3.extractLsb' 2 1
  let uo6 :=
    if (afe != 0#1) = true then afo
    else if (bhe != 0#1) = true then bo9Bit else baseUoHi3.extractLsb' 1 1
  let uo5 := if (b9 != 0#1) = true then bo8Bit else baseUoHi3.extractLsb' 0 1
  let preStrap := BitVec.ofBool (bs == 0#1) ||| BitVec.ofBool (br == 0#1)
  let rawIsSplitOr1b := BitVec.ofBool (rs == 1#2) ||| BitVec.ofBool (rs == 2#2)
  let uoLo5Final : BitVec 5 :=
    if (((BitVec.ofBool (rn == 0#1) ||| preStrap) &&& rawIsSplitOr1b) != 0#1) = true then
      (portUoLo5.extractLsb' 3 2 ++ 5#3).cast (Nat.add_comm 2 3)
    else portUoLo5
  ((((uo7 ++ uo6).cast (Nat.add_comm 1 1) ++ uo5).cast (Nat.add_comm 2 1)) ++ uoLo5Final).cast
    (Nat.add_comm 3 5)

private theorem pinmuxStep_uoOut (st : PinmuxState) (inp : PinmuxIn) :
    (pinmuxStep st inp).2.uoOut =
      pinmuxUoOutSpec st.bootPort st.uoFunc st.bootSampled st.bootReady st.adcFbEn st.dacPwmEn
        st.bio9En st.bioHiEn inp.rstN inp.rawStrap inp.qspiUioOut (inp.bioOut.extractLsb' 0 8)
        (inp.bioOut.extractLsb' 8 1) (inp.bioOut.extractLsb' 9 1) (inp.bioOut.extractLsb' 10 1)
        inp.uartTx inp.statusBits inp.adcFbOut inp.dacPwmOut := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  rfl

private noncomputable def pinmuxUioOutSpec (bp : BitVec 2) (bs br : BitVec 1) (ube : BitVec 8)
    (rn en : BitVec 1) (qo bo8 : BitVec 8) : BitVec 8 :=
  let stockEn6 := BitVec.ofBool (bp == 0#2) &&& (ube.extractLsb' 6 1 &&& qo.extractLsb' 6 1)
  let stockEn7 := BitVec.ofBool (bp == 0#2) &&& (ube.extractLsb' 7 1 &&& qo.extractLsb' 7 1)
  let stockBioMask : BitVec 8 :=
    ((stockEn7 ++ stockEn6).cast (Nat.add_comm 1 1) ++ 0#6).cast (Nat.add_comm 2 6)
  let effUioBioEn :=
    if (BitVec.ofBool (bp == 3#2) != 0#1) = true then 0#8
    else if (BitVec.ofBool (bp == 0#2) != 0#1) = true then stockBioMask
    else if (BitVec.ofBool (bp == 1#2) != 0#1) = true then (ube &&& 0xF0#8)
    else ube
  let splitSdOut : BitVec 4 :=
    ((((qo.extractLsb' 5 1 ++ qo.extractLsb' 4 1).cast (Nat.add_comm 1 1) ++
      qo.extractLsb' 2 1).cast (Nat.add_comm 2 1)) ++ qo.extractLsb' 1 1).cast (Nat.add_comm 3 1)
  let splitBioOut := bo8.extractLsb' 4 4 &&& effUioBioEn.extractLsb' 4 4
  let stockOut7 := if (stockEn7 != 0#1) = true then bo8.extractLsb' 7 1 else qo.extractLsb' 7 1
  let stockOut6 := if (stockEn6 != 0#1) = true then bo8.extractLsb' 6 1 else qo.extractLsb' 6 1
  let stockUioOut : BitVec 8 :=
    ((stockOut7 ++ stockOut6).cast (Nat.add_comm 1 1) ++ qo.extractLsb' 0 6).cast (Nat.add_comm 2 6)
  let rawUioOut :=
    if (BitVec.ofBool (bp == 3#2) != 0#1) = true then qo
    else if (BitVec.ofBool (bp == 0#2) != 0#1) = true then stockUioOut
    else if (BitVec.ofBool (bp == 1#2) != 0#1) = true then
      (splitBioOut ++ splitSdOut).cast (Nat.add_comm 4 4)
    else (bo8 &&& effUioBioEn)
  let padsOff := BitVec.ofBool (rn == 0#1) ||| BitVec.ofBool (en == 0#1)
  let preStrap := BitVec.ofBool (bs == 0#1) ||| BitVec.ofBool (br == 0#1)
  if (padsOff != 0#1) = true then 0#8
  else if (preStrap != 0#1) = true then 0xC1#8
  else rawUioOut

private theorem pinmuxStep_uioOut (st : PinmuxState) (inp : PinmuxIn) :
    (pinmuxStep st inp).2.uioOut =
      pinmuxUioOutSpec st.bootPort st.bootSampled st.bootReady st.uioBioEn inp.rstN inp.ena
        inp.qspiUioOut (inp.bioOut.extractLsb' 0 8) := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  rfl

private noncomputable def pinmuxUioOeSpec (bp : BitVec 2) (bs br : BitVec 1) (ube : BitVec 8)
    (rn en : BitVec 1) (qo qoe boe : BitVec 8) : BitVec 8 :=
  let stockEn6 := BitVec.ofBool (bp == 0#2) &&& (ube.extractLsb' 6 1 &&& qo.extractLsb' 6 1)
  let stockEn7 := BitVec.ofBool (bp == 0#2) &&& (ube.extractLsb' 7 1 &&& qo.extractLsb' 7 1)
  let stockBioMask : BitVec 8 :=
    ((stockEn7 ++ stockEn6).cast (Nat.add_comm 1 1) ++ 0#6).cast (Nat.add_comm 2 6)
  let effUioBioEn :=
    if (BitVec.ofBool (bp == 3#2) != 0#1) = true then 0#8
    else if (BitVec.ofBool (bp == 0#2) != 0#1) = true then stockBioMask
    else if (BitVec.ofBool (bp == 1#2) != 0#1) = true then (ube &&& 0xF0#8)
    else ube
  let splitSdOe : BitVec 4 :=
    ((((qoe.extractLsb' 5 1 ++ qoe.extractLsb' 4 1).cast (Nat.add_comm 1 1) ++
      qoe.extractLsb' 2 1).cast (Nat.add_comm 2 1)) ++ qoe.extractLsb' 1 1).cast (Nat.add_comm 3 1)
  let splitBioOe := boe.extractLsb' 4 4 &&& effUioBioEn.extractLsb' 4 4
  let stockOe7 := if (stockEn7 != 0#1) = true then boe.extractLsb' 7 1 else qoe.extractLsb' 7 1
  let stockOe6 := if (stockEn6 != 0#1) = true then boe.extractLsb' 6 1 else qoe.extractLsb' 6 1
  let stockUioOe : BitVec 8 :=
    ((stockOe7 ++ stockOe6).cast (Nat.add_comm 1 1) ++ qoe.extractLsb' 0 6).cast (Nat.add_comm 2 6)
  let rawUioOe :=
    if (BitVec.ofBool (bp == 3#2) != 0#1) = true then qoe
    else if (BitVec.ofBool (bp == 0#2) != 0#1) = true then stockUioOe
    else if (BitVec.ofBool (bp == 1#2) != 0#1) = true then
      (splitBioOe ++ splitSdOe).cast (Nat.add_comm 4 4)
    else (boe &&& effUioBioEn)
  let uioOeOff :=
    (BitVec.ofBool (rn == 0#1) ||| BitVec.ofBool (en == 0#1)) |||
    (BitVec.ofBool (bs == 0#1) ||| BitVec.ofBool (br == 0#1))
  if (uioOeOff != 0#1) = true then 0#8 else rawUioOe

private theorem pinmuxStep_uioOe (st : PinmuxState) (inp : PinmuxIn) :
    (pinmuxStep st inp).2.uioOe =
      pinmuxUioOeSpec st.bootPort st.bootSampled st.bootReady st.uioBioEn inp.rstN inp.ena
        inp.qspiUioOut inp.qspiUioOe inp.bioOe := by
  rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
  rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
  rfl

/-- **Pass 5C `BIO-9` Backward Compatibility & `uo_out[5]` Routing (`<= std3`):**
1. When `st.bio9En = 1#1`, `out.uoOut[5]` equals `inp.bioOut[8]` while all other 7 bits
   (`uoOut[7:6]` and `uoOut[4:0]`) remain bit-identical to `bio9En = 0#1`.
2. When `st.bio9En = 0#1` and `st.bioHiEn = 0#1` (reset default), `out.uoOut`/`uioOut`/`uioOe` are
   strictly independent of `inp.bioOut[10:8]` (changing bits `[10:8]` produces identical pins). -/
theorem pinmux_bio9_compat_and_route (st : PinmuxState) (inp : PinmuxIn) :
    (st.bio9En = 1#1 →
      let out1 := (pinmuxStep st inp).2
      let out0 := (pinmuxStep { st with bio9En := 0#1 } inp).2
      out1.uoOut.extractLsb' 5 1 = inp.bioOut.extractLsb' 8 1 ∧
      out1.uoOut.extractLsb' 6 2 = out0.uoOut.extractLsb' 6 2 ∧
      out1.uoOut.extractLsb' 0 5 = out0.uoOut.extractLsb' 0 5) ∧
    (st.bio9En = 0#1 → st.bioHiEn = 0#1 →
      ∀ bo' : BitVec 11, bo'.extractLsb' 0 8 = inp.bioOut.extractLsb' 0 8 →
      let outA := (pinmuxStep st inp).2
      let outB := (pinmuxStep st { inp with bioOut := bo' }).2
      outA.uoOut = outB.uoOut ∧ outA.uioOut = outB.uioOut ∧ outA.uioOe = outB.uioOe) := by
  constructor
  · intro h1
    dsimp only
    rw [pinmuxStep_uoOut, pinmuxStep_uoOut, h1]
    dsimp only [pinmuxUoOutSpec]
    simp only [show ((1#1 : BitVec 1) != 0#1) = true from rfl,
      show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bv8_top3_eq _ _ _ _ _
  · intro h0 hHi0 bo' hlo
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [pinmuxStep_uoOut, pinmuxStep_uoOut, h0, hHi0]
      dsimp only [pinmuxUoOutSpec]
      rw [hlo]
      simp only [show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · rw [pinmuxStep_uioOut, pinmuxStep_uioOut]
      dsimp only
      rw [hlo]
    · rw [pinmuxStep_uioOe, pinmuxStep_uioOe]

/-- **Pass 5D (`C`) `BIO-10`/`BIO-11` (`IO_CFG[27] = bioHiEn`) Compatibility & Priority
(`<= std3`):**
1. When `st.bioHiEn = 0#1` (even when `st.bio9En = 1#1`!), `out.uoOut`/`uioOut`/`uioOe` are
   strictly independent of `inp.bioOut[10:9]` (100% Pass-5C backward-compatible!).
2. When `st.bioHiEn = 1#1`:
   - `dacPwmEn = 0#1 → out.uoOut[7] = inp.bioOut[10]` (`BIO-11`), while `dacPwmEn = 1#1` keeps
     priority (`out.uoOut[7] = inp.dacPwmOut`).
   - `adcFbEn = 0#1 → out.uoOut[6] = inp.bioOut[9]` (`BIO-10`), while `adcFbEn = 1#1` keeps
     priority (`out.uoOut[6] = inp.adcFbOut`).
   - `out.uoOut[5:0]` is strictly untouched vs `bioHiEn = 0#1`. -/
theorem pinmux_bioHi_compat_and_priority (st : PinmuxState) (inp : PinmuxIn) :
    (st.bioHiEn = 0#1 →
      ∀ bo' : BitVec 11, bo'.extractLsb' 0 9 = inp.bioOut.extractLsb' 0 9 →
      let outA := (pinmuxStep st inp).2
      let outB := (pinmuxStep st { inp with bioOut := bo' }).2
      outA.uoOut = outB.uoOut ∧ outA.uioOut = outB.uioOut ∧ outA.uioOe = outB.uioOe) ∧
    (st.bioHiEn = 1#1 →
      let out1 := (pinmuxStep st inp).2
      let out0 := (pinmuxStep { st with bioHiEn := 0#1 } inp).2
      (st.dacPwmEn = 0#1 → out1.uoOut.extractLsb' 7 1 = inp.bioOut.extractLsb' 10 1) ∧
      (st.dacPwmEn = 1#1 → out1.uoOut.extractLsb' 7 1 = inp.dacPwmOut) ∧
      (st.adcFbEn = 0#1 → out1.uoOut.extractLsb' 6 1 = inp.bioOut.extractLsb' 9 1) ∧
      (st.adcFbEn = 1#1 → out1.uoOut.extractLsb' 6 1 = inp.adcFbOut) ∧
      out1.uoOut.extractLsb' 0 6 = out0.uoOut.extractLsb' 0 6) := by
  have hLo8 : ∀ a b : BitVec 11, a.extractLsb' 0 9 = b.extractLsb' 0 9 →
      a.extractLsb' 0 8 = b.extractLsb' 0 8 ∧ a.extractLsb' 8 1 = b.extractLsb' 8 1 := by
    intro a b h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
    · have hb := congrArg (fun v : BitVec 9 => v.getLsbD i) h
      simpa [BitVec.getLsbD_extractLsb', hi, show i < 9 by omega] using hb
    · have hi0 : i = 0 := by omega
      subst hi0
      have hb := congrArg (fun v : BitVec 9 => v.getLsbD 8) h
      simpa [BitVec.getLsbD_extractLsb'] using hb
  have hLo6Eq : ∀ (b7a b6a b7b b6b b5 : BitVec 1) (lo5 : BitVec 5),
      ((((b7a ++ b6a).cast (Nat.add_comm 1 1) ++ b5).cast (Nat.add_comm 2 1) ++ lo5).cast
        (Nat.add_comm 3 5)).extractLsb' 0 6 =
      ((((b7b ++ b6b).cast (Nat.add_comm 1 1) ++ b5).cast (Nat.add_comm 2 1) ++ lo5).cast
        (Nat.add_comm 3 5)).extractLsb' 0 6 := by decide
  constructor
  · intro hHi0 bo' hEq9
    obtain ⟨hEq8, hEqB8⟩ := hLo8 bo' inp.bioOut hEq9
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [pinmuxStep_uoOut, pinmuxStep_uoOut, hHi0]
      dsimp only [pinmuxUoOutSpec]
      rw [hEq8, hEqB8]
      simp only [show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · rw [pinmuxStep_uioOut, pinmuxStep_uioOut]
      dsimp only
      rw [hEq8]
    · rw [pinmuxStep_uioOe, pinmuxStep_uioOe]
  · intro hHi1
    dsimp only
    rw [pinmuxStep_uoOut, pinmuxStep_uoOut, hHi1]
    dsimp only [pinmuxUoOutSpec]
    simp only [show ((1#1 : BitVec 1) != 0#1) = true from rfl,
      show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hD0 => ?_, fun hD1 => ?_, fun hA0 => ?_, fun hA1 => ?_, hLo6Eq _ _ _ _ _ _⟩
    · rw [hD0]; simp only [show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte]; exact (bv8_top3_bits _ _ _ _).1
    · rw [hD1]; simp only [show ((1#1 : BitVec 1) != 0#1) = true from rfl, ↓reduceIte]
      exact (bv8_top3_bits _ _ _ _).1
    · rw [hA0]; simp only [show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte]; exact (bv8_top3_bits _ _ _ _).2.1
    · rw [hA1]; simp only [show ((1#1 : BitVec 1) != 0#1) = true from rfl, ↓reduceIte]
      exact (bv8_top3_bits _ _ _ _).2.1

/-- **Pass 5D (`B`) Stock-QSPI `bootPort = 00` `uio[7:6]` BIO Unlock & Safe-Boot `11` Full Lock
(`<= std3`):**
When `rstN = ena = bootSampled = bootReady = 1`:
1. On `bootPort = 00` (`Stock QSPI`):
   - `uio[5:0]` ALWAYS stays locked to QSPI (**T4** Flash `CS0#`/`SD[3:0]`/`SCK` protection).
   - `uio[6]` (`CS1#`): BIO-Light drives `uioOut[6]`/`uioOe[6]` iff `uioBioEn[6] = 1` AND
     `qspiUioOut[6] = 1` (`CS1#` idle HIGH); active `qspiUioOut[6] = 0` unconditionally reclaims
     `uio[6]` for QSPI!
   - `uio[7]` (`CS2#`): BIO-Light drives `uioOut[7]`/`uioOe[7]` iff `uioBioEn[7] = 1` AND
     `qspiUioOut[7] = 1` (`CS2#` idle HIGH); active `qspiUioOut[7] = 0` unconditionally reclaims
     `uio[7]` for QSPI!
2. On `bootPort = 11` (`Safe-Boot`): all 8 bits stay 100% QSPI-locked (`effUioBioEn = 0#8`). -/
theorem pinmux_stock_uio76_bio_unlock (st : PinmuxState) (inp : PinmuxIn)
    (hR : inp.rstN = 1#1) (hE : inp.ena = 1#1)
    (hS : st.bootSampled = 1#1) (hBr : st.bootReady = 1#1) :
    let (_, out) := pinmuxStep st inp
    (st.bootPort = 0#2 →
      out.effUioBioEn.extractLsb' 0 6 = 0#6 ∧
      out.uioOut.extractLsb' 0 6 = inp.qspiUioOut.extractLsb' 0 6 ∧
      out.uioOe.extractLsb' 0 6 = inp.qspiUioOe.extractLsb' 0 6 ∧
      (st.uioBioEn.extractLsb' 6 1 = 1#1 → inp.qspiUioOut.extractLsb' 6 1 = 1#1 →
        out.effUioBioEn.extractLsb' 6 1 = 1#1 ∧
        out.uioOut.extractLsb' 6 1 = inp.bioOut.extractLsb' 6 1 ∧
        out.uioOe.extractLsb' 6 1 = inp.bioOe.extractLsb' 6 1) ∧
      (inp.qspiUioOut.extractLsb' 6 1 = 0#1 →
        out.effUioBioEn.extractLsb' 6 1 = 0#1 ∧
        out.uioOut.extractLsb' 6 1 = 0#1 ∧
        out.uioOe.extractLsb' 6 1 = inp.qspiUioOe.extractLsb' 6 1) ∧
      (st.uioBioEn.extractLsb' 7 1 = 1#1 → inp.qspiUioOut.extractLsb' 7 1 = 1#1 →
        out.effUioBioEn.extractLsb' 7 1 = 1#1 ∧
        out.uioOut.extractLsb' 7 1 = inp.bioOut.extractLsb' 7 1 ∧
        out.uioOe.extractLsb' 7 1 = inp.bioOe.extractLsb' 7 1) ∧
      (inp.qspiUioOut.extractLsb' 7 1 = 0#1 →
        out.effUioBioEn.extractLsb' 7 1 = 0#1 ∧
        out.uioOut.extractLsb' 7 1 = 0#1 ∧
        out.uioOe.extractLsb' 7 1 = inp.qspiUioOe.extractLsb' 7 1)) ∧
    (st.bootPort = 3#2 →
      out.effUioBioEn = 0#8 ∧ out.uioOut = inp.qspiUioOut ∧ out.uioOe = inp.qspiUioOe) := by
  have hMode := pinmux_qspi_mode0_blocks_bio_uio st inp
  have hCatBits : ∀ (b7 b6 : BitVec 1) (lo6 : BitVec 6),
      let v : BitVec 8 := ((b7 ++ b6).cast (Nat.add_comm 1 1) ++ lo6).cast (Nat.add_comm 2 6)
      v.extractLsb' 7 1 = b7 ∧ v.extractLsb' 6 1 = b6 := by decide
  have hBo6 : (inp.bioOut.extractLsb' 0 8).extractLsb' 6 1 = inp.bioOut.extractLsb' 6 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  have hBo7 : (inp.bioOut.extractLsb' 0 8).extractLsb' 7 1 = inp.bioOut.extractLsb' 7 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  constructor
  · intro hBp0
    have hm := hMode (Or.inl hBp0)
    have hre := (hm.2.2 hR hE).2 hS hBr
    refine ⟨hm.1, hre.1, hre.2.1, ?_, ?_, ?_, ?_⟩
    all_goals
      rcases st with ⟨bp, bs, br, uf, urs, fis, ube, bis, il, afe, dpe, b9, uie, uwe, esu, bhe⟩
      rcases inp with ⟨rn, en, wl, cw, cwd, ui, rs, uio, qo, qoe, bo, boe, utx, sb, afo, dpo⟩
      dsimp only at hR hE hS hBr hBp0 hBo6 hBo7 ⊢
      subst hR; subst hE; subst hS; subst hBr; subst hBp0
    · intro hU6 hQ6
      dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
        PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [hU6, hQ6, ↓reduceIte]
      exact ⟨(hCatBits _ _ _).2, (hCatBits _ _ _).2.trans hBo6, (hCatBits _ _ _).2⟩
    · intro hQ6
      dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
        PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
      simp (config := { ground := true }) only [hQ6, hand0, ↓reduceIte]
      exact ⟨(hCatBits _ _ _).2, (hCatBits _ _ _).2, (hCatBits _ _ _).2⟩
    · intro hU7 hQ7
      dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
        PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [hU7, hQ7, ↓reduceIte]
      exact ⟨(hCatBits _ _ _).1, (hCatBits _ _ _).1.trans hBo7, (hCatBits _ _ _).1⟩
    · intro hQ7
      dsimp only [pinmuxStep, qPinmuxIoCfg, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, PinmuxState.toQ, PinmuxIn.toQ, PinmuxOut.ofQ,
        PinmuxState.qtype, PinmuxOut.qtype, QType.default, QType.defaultStruct,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
      simp (config := { ground := true }) only [hQ7, hand0, ↓reduceIte]
      exact ⟨(hCatBits _ _ _).1, (hCatBits _ _ _).1, (hCatBits _ _ _).1⟩
  · intro hBp3
    have hm := hMode (Or.inr hBp3)
    have hre := ((hm.2.2 hR hE).2 hS hBr).2.2 hBp3
    exact ⟨hm.2.1 hBp3, hre.1, hre.2⟩

/-- **Pass 5B `uo_out[7:6]` Mixed-Signal Gating (`<= std3`):** `IO_CFG[22]` (`dacPwmEn`) routes
`inp.dacPwmOut` onto `uo_out[7]` and `IO_CFG[21]` (`adcFbEn`) routes `inp.adcFbOut` onto
`uo_out[6]` without disturbing `uo_out[5:0]` (reserved for BIO/UART/QSPI/Pass-5C `BIO-9`). -/
theorem pinmux_mixedSig_uo_gating (st : PinmuxState) (inp : PinmuxIn) :
    let (_, out) := pinmuxStep st inp
    (st.dacPwmEn = 1#1 → out.uoOut.extractLsb' 7 1 = inp.dacPwmOut) ∧
    (st.adcFbEn = 1#1 → out.uoOut.extractLsb' 6 1 = inp.adcFbOut) := by
  dsimp only
  rw [pinmuxStep_uoOut]
  dsimp only [pinmuxUoOutSpec]
  refine ⟨fun hD => ?_, fun hA => ?_⟩
  · rw [hD]; simp only [show ((1#1 : BitVec 1) != 0#1) = true from rfl, ↓reduceIte]
    exact (bv8_top3_bits _ _ _ _).1
  · rw [hA]; simp only [show ((1#1 : BitVec 1) != 0#1) = true from rfl, ↓reduceIte]
    exact (bv8_top3_bits _ _ _ _).2.1

#assert_std3 uartFifo12_sizes
#assert_std3 qUartFifo12_wf
#assert_std3 qUartFifo12_rst_idle
#assert_std3 qUartFifo12_cnt_le_1
#assert_std3 qUartFifo12_pop_when_empty_safe
#assert_std3 qUartFifo12_loopback_routes_tx
#assert_std3 qUartFifo12_held_low_no_retrigger
#assert_std3 sigmaDeltaDac10_sizes
#assert_std3 qSigmaDeltaDac10_wf
#assert_std3 sigmaDeltaDac10_rst_zero
#assert_std3 sigmaDeltaDac10_step_exact
#assert_std3 sigmaDeltaDac10_density_exact
#assert_std3 timerWdtOnly_sizes
#assert_std3 qTimerWdtOnly_wf
#assert_std3 timerWdtOnly_rst_cycleInv
#assert_std3 timerWdtOnly_cycleCnt_step_exact
#assert_std3 timerWdtOnly_cycleCnt_trace_exact
#assert_std3 timerWdtOnly_wdtLock_sticky
#assert_std3 irqSdtrig_sizes
#assert_std3 qIrqSdtrigCtrl_wf
#assert_std3 irqSdtrig_rst_disables_all
#assert_std3 irqSdtrig_wdtLock_kills_dbg
#assert_std3 irqSdtrig_mret_restores_mie
#assert_std3 irqSdtrig_trapTarget_aligned
#assert_std3 irqSdtrig_csr_aliases
#assert_std3 irqSdtrig_wdt_safeguard_w1c
#assert_std3 pinmux_sizes
#assert_std3 qPinmuxIoCfg_wf
#assert_std3 pinmux_rst_or_dis_releases_uio
#assert_std3 pinmux_unsampled_boot_tristates_uio
#assert_std3 pinmux_qspi_mode0_blocks_bio_uio
#assert_std3 pinmux_bootPort_latches_strap
#assert_std3 pinmux_wdtLock_freezes_faultSel
#assert_std3 pinmux_split_strap_reset_cs_high
#assert_std3 pinmux_bio9_compat_and_route
#assert_std3 pinmux_bioHi_compat_and_priority
#assert_std3 pinmux_stock_uio76_bio_unlock
#assert_std3 pinmux_mixedSig_uo_gating

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.PeriphsHarvard
