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
# `TV0Bio` Synthesizable Quartz Peripherals: QSPI Flash/PSRAM, 8N1 UART, & Timer/WDT/PWM
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) synthesizable Quartz `QFns` peripheral blocks
totaling **`242` FFs** (`95` QSPI + `70` UART + `77` Timer/WDT/PWM):
1. **`qQspiCtrl` (`95` FFs):** Glitch-free registered-CS# (`activeQ`) SPI/QSPI Flash (`uio[0]` CS#,
   read-only `0x03`, sequential XIP streaming `STREAM_HOLD`) & PSRAM (`uio[6]` CS#, read `0x03` /
   write `0x02`) controller with `8`/`16`/`32`-bit transfers (`xferSize`).
   - `qspi_rst_releases_uio` (**T2**): `rstN = 0#1` unconditionally forces `uioOe = 0#8` and
     deasserts both chip-selects (`flashCsN = 1#1`, `psramCsN = 1#1`).
   - `qspi_flash_read_only` (**T4**): whenever `flashCsN = 0#1`, `st.isWrite = 0#1` and the command
     byte is strictly `0x03#8` (never a program/erase opcode).
   - `qspi_cs_mutex`: Flash and PSRAM chip-selects are never asserted simultaneously.
2. **`qUart` (`70` FFs):** Compact 8N1 UART TX/RX with 16-bit baud divider, 2-FF RX synchronizer,
   TX busy/ready, and RX valid/data with clear-on-read.
   - `qUart_rst_idle`: `rstN = 0#1` holds `txPin = 1#1` (idle high) and clears busy/valid flags.
3. **`qTimerWdt` (`77` FFs):** 32-bit free-running `cycleCnt` (for `TV0Bio` `x20` BIO `qwait`),
   sticky-locked windowed watchdog (`wdtRstReqN = 0#1` when tripped), and 8-bit complementary
   dead-time PWM with 0-cycle hardware `faultIn` clamp.
   - `timerWdt_never_shootThrough`, `timerWdt_fault_clamps`, `timerWdt_lock_sticky`,
     `timerWdt_wdt_latches`, `timerWdt_next_mutex`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`) -/

-- QSPI controller input bundle (`70` bits).
-- `reqKind`: `0` = FlashRead (`0x03`), `1` = PsramRead (`0x03`), `2` = PsramWrite (`0x02`).
-- `xferSize`: `0` = 8-bit (`SB`), `1` = 16-bit (`SH`/fetch), `2` = 32-bit (`SW`/`LW`).
quartz_struct! QspiIn where
  rstN     : BitVec 1
  reqValid : BitVec 1
  reqKind  : BitVec 2
  xferSize : BitVec 2
  addr     : BitVec 24
  wdata    : BitVec 32
  uioIn    : BitVec 8

-- QSPI controller flip-flop state (`95` FFs, zero padding).
-- `state`: `0`=IDLE, `1`=CMD, `2`=ADDR, `3`=DATA, `4`=DONE, `5`=STREAM_HOLD.
quartz_struct! QspiState where
  state      : BitVec 3
  activeQ    : BitVec 1
  isFlash    : BitVec 1
  isWrite    : BitVec 1
  xferSize   : BitVec 2
  sck        : BitVec 1
  bitCnt     : BitVec 6
  addrReg    : BitVec 24
  streamAddr : BitVec 24
  dataReg    : BitVec 32

-- QSPI controller output bundle (`60` bits).
-- `uio` pinout: `[0]` Flash CS#, `[1]` MOSI/SD0, `[2]` MISO/SD1 (in), `[3]` SCK,
-- `[4]` SD2/WP#, `[5]` SD3/HOLD#, `[6]` PSRAM CS#, `[7]` spare (in).
quartz_struct! QspiOut where
  ready     : BitVec 1
  respValid : BitVec 1
  rdata     : BitVec 32
  cmdByte   : BitVec 8
  flashCsN  : BitVec 1
  psramCsN  : BitVec 1
  uioOut    : BitVec 8
  uioOe     : BitVec 8

-- 8N1 UART input bundle (`28` bits).
quartz_struct! UartIn where
  rstN    : BitVec 1
  baudDiv : BitVec 16
  txValid : BitVec 1
  txData  : BitVec 8
  rxPin   : BitVec 1
  rxRead  : BitVec 1

-- 8N1 UART flip-flop state (`71` FFs, zero padding).
quartz_struct! UartState where
  txBusy  : BitVec 1
  txDiv   : BitVec 16
  txBit   : BitVec 4
  txShift : BitVec 9
  rxSync1 : BitVec 1
  rxSync2 : BitVec 1
  rxBusy  : BitVec 1
  rxDiv   : BitVec 16
  rxBit   : BitVec 4
  rxShift : BitVec 8
  rxValid : BitVec 1
  rxData  : BitVec 8

-- 8N1 UART output bundle (`12` bits).
quartz_struct! UartOut where
  txPin   : BitVec 1
  txBusy  : BitVec 1
  txReady : BitVec 1
  rxValid : BitVec 1
  rxData  : BitVec 8

-- Timer / Windowed Watchdog / Dead-Time PWM input bundle (`42` bits).
quartz_struct! TimerWdtIn where
  rstN       : BitVec 1
  faultIn    : BitVec 1
  wdtCfgWe   : BitVec 1
  wdtEnIn    : BitVec 1
  wdtLockIn  : BitVec 1
  wdtWinLoIn : BitVec 8
  wdtWinHiIn : BitVec 8
  wdtPet     : BitVec 1
  pwmEn      : BitVec 1
  pwmPeriod  : BitVec 8
  pwmDuty    : BitVec 8
  pwmDead    : BitVec 3

-- Timer / Windowed Watchdog / Dead-Time PWM flip-flop state (`77` FFs, zero padding).
quartz_struct! TimerWdtState where
  cycleCnt   : BitVec 32
  wdtCnt     : BitVec 16
  wdtEn      : BitVec 1
  wdtLock    : BitVec 1
  wdtWinLo   : BitVec 8
  wdtWinHi   : BitVec 8
  wdtTripped : BitVec 1
  pwmCnt     : BitVec 8
  pwmHiQ     : BitVec 1
  pwmLoQ     : BitVec 1

-- Timer / Windowed Watchdog / Dead-Time PWM output bundle (`38` bits).
quartz_struct! TimerWdtOut where
  cycleCnt    : BitVec 32
  pwmHi       : BitVec 1
  pwmLo       : BitVec 1
  wdtRstReqN  : BitVec 1
  wdtTripped  : BitVec 1
  wdtLock     : BitVec 1
  safeClamped : BitVec 1

end

@[expose] public section

/-! ## 2. Block 1: Synthesizable QSPI Flash/PSRAM Controller (`qQspiCtrl`) -/

/-- Request-kind constants for `QspiIn.reqKind`. -/
def reqFlashRead  : BitVec 2 := 0#2
def reqPsramRead  : BitVec 2 := 1#2
def reqPsramWrite : BitVec 2 := 2#2

/-- Synthesizable QSPI Flash (read-only `0x03` with sequential XIP streaming) + PSRAM
(`0x03`/`0x02`, `8`/`16`/`32`-bit) controller with glitch-free registered `activeQ` CS# (`QFns`). -/
def qQspiCtrl {var fn} :
    QFns var fn (.pair QspiState.qtype QspiIn.qtype)
      (.pair QspiState.qtype QspiOut.qtype) :=
  (quartz|
    fn qspi_step (arg) :=
      let (st, inp) := arg
      let reqIsFlash := inp.reqKind == 0#2
      let reqIsPsramRd := inp.reqKind == 1#2
      let reqIsPsramWr := inp.reqKind == 2#2
      let reqStart := inp.reqValid && (reqIsFlash || reqIsPsramRd || reqIsPsramWr)
      let keepStream := st.isFlash && (!st.isWrite)
      let streamHit :=
        (st.state == 5#3) && st.activeQ && keepStream &&
        reqStart && reqIsFlash && (inp.addr == st.streamAddr)
      let inClocking := (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3)
      -- T4: Glitch-free registered-CS# Flash active-low structurally forbids writes & PSRAM mode
      let flashCsN :=
        if (!inp.rstN) || st.isWrite || (!st.activeQ) || (!st.isFlash) then 1#1 else 0#1
      let psramCsN :=
        if (!inp.rstN) || (!st.activeQ) || st.isFlash then 1#1 else 0#1
      -- Command byte: strictly 0x03 for Flash and all reads; 0x02 only for PSRAM writes
      let cmdByte := if st.isWrite && (!st.isFlash) then 0x02#8 else 0x03#8
      let cmdSh := 0#5 ++ st.bitCnt[2:0]
      let cmdShifted := cmdByte >>> cmdSh
      let cmdBit := cmdShifted[0]
      let miso := inp.uioIn[2]
      let mosi :=
        if st.state == 1#3 then cmdBit
        else if st.state == 2#3 then st.addrReg[23]
        else if (st.state == 3#3) && st.isWrite then st.dataReg[31]
        else 0#1
      let sckOut := if inClocking && inp.rstN then st.sck else 0#1
      let uioOut :=
        ((((((0#1 ++ psramCsN) ++ 1#1) ++ 1#1) ++ sckOut) ++ 0#1) ++ mosi) ++ flashCsN
      -- T2: active-low reset unconditionally releases all shared QSPI pads (`uioOe = 0#8`)
      let uioOe := if !inp.rstN then 0#8 else 0x7B#8
      let ready := inp.rstN && ((st.state == 0#3) || streamHit)
      let respValid := inp.rstN && (st.state == 4#3)
      -- Transfer-width helpers (`0`=8b, `1`=16b, `2`=32b)
      let sizeBitsIn :=
        if inp.xferSize == 0#2 then 7#6 else if inp.xferSize == 1#2 then 15#6 else 31#6
      let sizeBitsSt :=
        if st.xferSize == 0#2 then 7#6 else if st.xferSize == 1#2 then 15#6 else 31#6
      let sizeBytesSt :=
        if st.xferSize == 0#2 then 1#24 else if st.xferSize == 1#2 then 2#24 else 4#24
      let wdataInit :=
        if inp.xferSize == 0#2 then (inp.wdata[7:0] ++ 0#24)
        else if inp.xferSize == 1#2 then (inp.wdata[15:0] ++ 0#16)
        else inp.wdata
      -- Next-state logic
      let bitDone := st.bitCnt == 0#6
      let stateN :=
        if !inp.rstN then 0#3
        else if st.state == 0#3 then (if reqStart then 1#3 else 0#3)
        else if st.state == 1#3 then (if st.sck && bitDone then 2#3 else 1#3)
        else if st.state == 2#3 then (if st.sck && bitDone then 3#3 else 2#3)
        else if st.state == 3#3 then (if st.sck && bitDone then 4#3 else 3#3)
        else if st.state == 4#3 then (if st.activeQ && keepStream then 5#3 else 0#3)
        else if st.state == 5#3 then (if streamHit then 3#3 else if reqStart then 0#3 else 5#3)
        else 0#3
      let activeQN :=
        if !inp.rstN then 0#1
        else if st.state == 0#3 then reqStart
        else if (st.state == 1#3) || (st.state == 2#3) then 1#1
        else if st.state == 3#3 then (if st.sck && bitDone then keepStream else 1#1)
        else if st.state == 4#3 then (st.activeQ && keepStream)
        else if st.state == 5#3 then
          (if streamHit then 1#1 else if reqStart then 0#1 else st.activeQ)
        else 0#1
      let isFlashN :=
        if !inp.rstN then 0#1
        else if (st.state == 0#3) && reqStart then reqIsFlash
        else st.isFlash
      let isWriteN :=
        if !inp.rstN then 0#1
        else if (st.state == 0#3) && reqStart then (reqIsPsramWr && (!reqIsFlash))
        else st.isWrite
      let xferSizeN :=
        if !inp.rstN then 0#2
        else if ((st.state == 0#3) && reqStart) || streamHit then inp.xferSize
        else st.xferSize
      let sckN :=
        if !inp.rstN then 0#1
        else if inClocking then (!st.sck)
        else 0#1
      let bitCntN :=
        if !inp.rstN then 0#6
        else if st.state == 0#3 then (if reqStart then 7#6 else 0#6)
        else if st.state == 1#3 then
          if st.sck then (if bitDone then 23#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 2#3 then
          if st.sck then (if bitDone then sizeBitsSt else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 3#3 then
          if st.sck then (if bitDone then 0#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 5#3 then (if streamHit then sizeBitsIn else 0#6)
        else 0#6
      let addrRegN :=
        if !inp.rstN then 0#24
        else if (st.state == 0#3) && reqStart then inp.addr
        else if (st.state == 2#3) && st.sck then (st.addrReg[22:0] ++ 0#1)
        else st.addrReg
      let streamAddrN :=
        if !inp.rstN then 0#24
        else if (st.state == 0#3) && reqStart then inp.addr
        else if (st.state == 3#3) && st.sck && bitDone then (st.streamAddr + sizeBytesSt)
        else st.streamAddr
      let dataRegN :=
        if !inp.rstN then 0#32
        else if (st.state == 0#3) && reqStart then
          if reqIsPsramWr then wdataInit else 0#32
        else if streamHit then 0#32
        else if (st.state == 3#3) && st.sck then
          if st.isWrite then (st.dataReg[30:0] ++ 0#1)
          else (st.dataReg[30:0] ++ miso)
        else st.dataReg
      let nxt : QspiState.qtype :=
        { state := stateN, activeQ := activeQN, isFlash := isFlashN, isWrite := isWriteN
        , xferSize := xferSizeN, sck := sckN, bitCnt := bitCntN
        , addrReg := addrRegN, streamAddr := streamAddrN, dataReg := dataRegN }
      let out : QspiOut.qtype :=
        { ready := ready, respValid := respValid, rdata := st.dataReg, cmdByte := cmdByte
        , flashCsN := flashCsN, psramCsN := psramCsN, uioOut := uioOut, uioOe := uioOe }
      (nxt, out))

/-- Standalone sequential wrapper for `qQspiCtrl`. -/
def qQspiCtrlMod : QSeqModule QspiIn.qtype QspiState.qtype QspiOut.qtype where
  name := "tv0bio_qspi"
  initState := .undef QspiState.qtype
  step := fun {_var _fn} => qQspiCtrl

/-! ## 3. Block 2: Synthesizable 8N1 UART TX/RX (`qUart`) -/

/-- Synthesizable 8N1 UART TX + RX peripheral with 16-bit baud divider (`QFns`). -/
def qUart {var fn} :
    QFns var fn (.pair UartState.qtype UartIn.qtype)
      (.pair UartState.qtype UartOut.qtype) :=
  (quartz|
    fn uart_step (arg) :=
      let (st, inp) := arg
      let effDiv := if inp.baudDiv == 0#16 then 1#16 else inp.baudDiv
      let effDivM1 := effDiv - 1#16
      let halfDiv := 0#1 ++ effDiv[15:1]
      -- Outputs (reset holds TX line idle high and suppresses busy/valid)
      let txPin := if (!inp.rstN) || (!st.txBusy) then 1#1 else st.txShift[0]
      let txBusyOut := inp.rstN && st.txBusy
      let txReadyOut := inp.rstN && (!st.txBusy)
      let rxValidOut := inp.rstN && st.rxValid
      -- TX next-state logic (9-bit shift reg: data[7:0] ++ start=0; stop bit 1 shifted in at MSB)
      let txTick := st.txDiv == 0#16
      let txLast := st.txBit == 0#4
      let txFrame := inp.txData ++ 0#1
      let txBusyN :=
        if !inp.rstN then 0#1
        else if !st.txBusy then inp.txValid
        else if txTick && txLast then 0#1
        else 1#1
      let txDivN :=
        if !inp.rstN then 0#16
        else if !st.txBusy then (if inp.txValid then effDivM1 else 0#16)
        else if txTick then (if txLast then 0#16 else effDivM1)
        else st.txDiv - 1#16
      let txBitN :=
        if !inp.rstN then 0#4
        else if !st.txBusy then (if inp.txValid then 9#4 else 0#4)
        else if txTick then (if txLast then 0#4 else st.txBit - 1#4)
        else st.txBit
      let txShiftN :=
        if !inp.rstN then 0x1FF#9
        else if !st.txBusy then (if inp.txValid then txFrame else 0x1FF#9)
        else if txTick then (if txLast then 0x1FF#9 else (1#1 ++ st.txShift[8:1]))
        else st.txShift
      -- RX next-state logic (2-FF synchronizer + mid-bit 8N1 sampler + clear-on-read)
      let rxSync1N := if !inp.rstN then 1#1 else inp.rxPin
      let rxSync2N := if !inp.rstN then 1#1 else st.rxSync1
      let rxTick := st.rxDiv == 0#16
      let rxIsStart := st.rxBit == 9#4
      let rxIsStop := st.rxBit == 0#4
      let rxBusyN :=
        if !inp.rstN then 0#1
        else if !st.rxBusy then (!st.rxSync2)
        else if rxTick then
          if rxIsStart then (!st.rxSync2)
          else if rxIsStop then 0#1
          else 1#1
        else 1#1
      let rxDivN :=
        if !inp.rstN then 0#16
        else if !st.rxBusy then (if !st.rxSync2 then halfDiv else 0#16)
        else if rxTick then
          if rxIsStart then (if !st.rxSync2 then effDivM1 else 0#16)
          else if rxIsStop then 0#16
          else effDivM1
        else st.rxDiv - 1#16
      let rxBitN :=
        if !inp.rstN then 0#4
        else if !st.rxBusy then (if !st.rxSync2 then 9#4 else 0#4)
        else if rxTick then
          if rxIsStart then (if !st.rxSync2 then 8#4 else 0#4)
          else if rxIsStop then 0#4
          else st.rxBit - 1#4
        else st.rxBit
      let rxShiftN :=
        if !inp.rstN then 0#8
        else if (!st.rxBusy) && (!st.rxSync2) then 0#8
        else if st.rxBusy && rxTick && (!rxIsStart) && (!rxIsStop) then
          (st.rxSync2 ++ st.rxShift[7:1])
        else st.rxShift
      let rxCapture := st.rxBusy && rxTick && rxIsStop && st.rxSync2
      let rxDataN :=
        if !inp.rstN then 0#8
        else if rxCapture then st.rxShift
        else st.rxData
      let rxValidN :=
        if !inp.rstN then 0#1
        else if rxCapture then 1#1
        else if inp.rxRead then 0#1
        else st.rxValid
      let nxt : UartState.qtype :=
        { txBusy := txBusyN, txDiv := txDivN, txBit := txBitN, txShift := txShiftN
        , rxSync1 := rxSync1N, rxSync2 := rxSync2N, rxBusy := rxBusyN, rxDiv := rxDivN
        , rxBit := rxBitN, rxShift := rxShiftN, rxValid := rxValidN, rxData := rxDataN }
      let out : UartOut.qtype :=
        { txPin := txPin, txBusy := txBusyOut, txReady := txReadyOut
        , rxValid := rxValidOut, rxData := st.rxData }
      (nxt, out))

/-- Standalone sequential wrapper for `qUart`. -/
def qUartMod : QSeqModule UartIn.qtype UartState.qtype UartOut.qtype where
  name := "tv0bio_uart"
  initState := .undef UartState.qtype
  step := fun {_var _fn} => qUart

/-! ## 4. Block 3: Synthesizable Cycle Counter, Windowed Watchdog, & Safe PWM (`qTimerWdt`) -/

/-- Synthesizable 32-bit cycle counter + sticky-locked windowed watchdog + hardware-interlocked
dead-time complementary PWM (`QFns`). -/
def qTimerWdt {var fn} :
    QFns var fn (.pair TimerWdtState.qtype TimerWdtIn.qtype)
      (.pair TimerWdtState.qtype TimerWdtOut.qtype) :=
  (quartz|
    fn timer_wdt_step (arg) :=
      let (st, inp) := arg
      let faultActive := inp.faultIn || st.wdtTripped
      -- Output stage: unconditional hardware mutual exclusion + 0-cycle fault/WDT clamp
      let outHi := st.pwmHiQ && (!faultActive)
      let outLo := st.pwmLoQ && (!st.pwmHiQ) && (!faultActive)
      let wdtRstReqN := !st.wdtTripped
      -- Free-running 32-bit cycle counter (fed to TV0Bio x20 BIO qwait/cycle)
      let cycleCntN := if !inp.rstN then 0#32 else st.cycleCnt + 1#32
      -- Sticky-locked watchdog configuration registers (frozen once wdtLock = 1#1)
      let wdtLockN :=
        if !inp.rstN then 0#1
        else if st.wdtLock then 1#1
        else (inp.wdtCfgWe && inp.wdtLockIn)
      let wdtEnN :=
        if !inp.rstN then 0#1
        else if st.wdtLock then st.wdtEn
        else if inp.wdtCfgWe then inp.wdtEnIn
        else st.wdtEn
      let wdtWinLoN :=
        if !inp.rstN then 0#8
        else if st.wdtLock then st.wdtWinLo
        else if inp.wdtCfgWe then inp.wdtWinLoIn
        else st.wdtWinLo
      let wdtWinHiN :=
        if !inp.rstN then 0xFF#8
        else if st.wdtLock then st.wdtWinHi
        else if inp.wdtCfgWe then inp.wdtWinHiIn
        else st.wdtWinHi
      -- Windowed watchdog timer (window = [wdtWinLo << 8, (wdtWinHi << 8) | 0xFF])
      let winLo16 := st.wdtWinLo ++ 0#8
      let winHi16 := st.wdtWinHi ++ 0xFF#8
      let earlyPet := inp.wdtPet && (st.wdtCnt < winLo16)
      let timedOut := (!inp.wdtPet) && (winHi16 <= st.wdtCnt)
      let wdtTripN :=
        if !inp.rstN then 0#1
        else if st.wdtTripped then 1#1
        else if st.wdtEn then (earlyPet || timedOut)
        else 0#1
      let wdtCntN :=
        if !inp.rstN then 0#16
        else if (!st.wdtEn) || inp.wdtPet || wdtTripN then 0#16
        else st.wdtCnt + 1#16
      -- 8-bit complementary dead-time PWM (matching SafeGuard interlock discipline)
      let dead8 := zext(8, inp.pwmDead)
      let effPeriod := if inp.pwmPeriod < 2#8 then 2#8 else inp.pwmPeriod
      let wrapNow := (effPeriod - 1#8) <= st.pwmCnt
      let pwmCntN :=
        if (!inp.rstN) || (!inp.pwmEn) || faultActive then 0#8
        else if wrapNow then 0#8
        else st.pwmCnt + 1#8
      let wantHi :=
        inp.rstN && inp.pwmEn && (!faultActive) && (!wdtTripN) &&
        (dead8 <= st.pwmCnt) && (st.pwmCnt < inp.pwmDuty)
      let loStart := inp.pwmDuty + dead8
      let noOvLo := inp.pwmDuty <= loStart
      let hiEnd := effPeriod - dead8
      let noUfHi := dead8 <= effPeriod
      let wantLo :=
        (!wantHi) && inp.rstN && inp.pwmEn && (!faultActive) && (!wdtTripN) &&
        noOvLo && noUfHi && (loStart <= st.pwmCnt) && (st.pwmCnt < hiEnd)
      let nxt : TimerWdtState.qtype :=
        { cycleCnt := cycleCntN, wdtCnt := wdtCntN, wdtEn := wdtEnN, wdtLock := wdtLockN
        , wdtWinLo := wdtWinLoN, wdtWinHi := wdtWinHiN, wdtTripped := wdtTripN
        , pwmCnt := pwmCntN, pwmHiQ := wantHi, pwmLoQ := wantLo }
      let out : TimerWdtOut.qtype :=
        { cycleCnt := st.cycleCnt, pwmHi := outHi, pwmLo := outLo
        , wdtRstReqN := wdtRstReqN, wdtTripped := st.wdtTripped
        , wdtLock := st.wdtLock, safeClamped := faultActive }
      (nxt, out))

/-- Standalone sequential wrapper for `qTimerWdt`. -/
def qTimerWdtMod : QSeqModule TimerWdtIn.qtype TimerWdtState.qtype TimerWdtOut.qtype where
  name := "tv0bio_timer_wdt"
  initState := .undef TimerWdtState.qtype
  step := fun {_var _fn} => qTimerWdt

/-! ## 5. Layout, Well-Formedness, & Hardware Safety Proofs (`<= std3`) -/

theorem periphs_layout_checks :
    QspiState.qtype.size = 95 ∧
    QspiState.qtype.hasNoPadding = true ∧
    UartState.qtype.size = 70 ∧
    UartState.qtype.hasNoPadding = true ∧
    TimerWdtState.qtype.size = 77 ∧
    TimerWdtState.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qQspiCtrl_wf : QFns.Wf (fun var fn => qQspiCtrl (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qQspiCtrlMod_wf : qQspiCtrlMod.Wf :=
  QSeqModule.wf_of_roundtrip qQspiCtrlMod rfl (fun _ _ => rfl)

theorem qUart_wf : QFns.Wf (fun var fn => qUart (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qUartMod_wf : qUartMod.Wf :=
  QSeqModule.wf_of_roundtrip qUartMod rfl (fun _ _ => rfl)

theorem qTimerWdt_wf : QFns.Wf (fun var fn => qTimerWdt (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qTimerWdtMod_wf : qTimerWdtMod.Wf :=
  QSeqModule.wf_of_roundtrip qTimerWdtMod rfl (fun _ _ => rfl)

/-! ### Finite `BitVec 1` Helper Lemmas (`decide`, `<= std3`) -/

private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by
  revert x; decide

private theorem bv1_rst_flash_cs (wr ix fl : BitVec 1) :
    (if (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) |||
        (wr ||| (BitVec.ofBool (ix == 0#1) ||| BitVec.ofBool (fl == 0#1)))) != 0#1
     then 1#1 else 0#1) = 1#1 := by
  revert wr ix fl; decide

private theorem bv1_rst_psram_cs (ix fl : BitVec 1) :
    (if (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) |||
        (BitVec.ofBool (ix == 0#1) ||| fl)) != 0#1
     then 1#1 else 0#1) = 1#1 := by
  revert ix fl; decide

private theorem bv1_flash_ro (rn wr ix fl : BitVec 1) :
    (if (BitVec.ofBool (rn == 0#1) |||
        (wr ||| (BitVec.ofBool (ix == 0#1) ||| BitVec.ofBool (fl == 0#1)))) != 0#1
     then 1#1 else 0#1) = 0#1 →
    wr = 0#1 ∧
    (if (wr &&& BitVec.ofBool (fl == 0#1)) != 0#1 then 0x02#8 else 0x03#8) = 0x03#8 := by
  revert rn wr ix fl; decide

private theorem bv1_cs_mutex (rn wr ix fl : BitVec 1) :
    ¬ ((if (BitVec.ofBool (rn == 0#1) |||
            (wr ||| (BitVec.ofBool (ix == 0#1) ||| BitVec.ofBool (fl == 0#1)))) != 0#1
        then 1#1 else 0#1) = 0#1 ∧
       (if (BitVec.ofBool (rn == 0#1) |||
            (BitVec.ofBool (ix == 0#1) ||| fl)) != 0#1
        then 1#1 else 0#1) = 0#1) := by
  revert rn wr ix fl; decide

private theorem bv1_rst_uart_txPin (busy bit0 : BitVec 1) :
    (if (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| BitVec.ofBool (busy == 0#1)) != 0#1
     then 1#1 else bit0) = 1#1 := by
  revert busy bit0; decide

private theorem bv1_and_right_isZero_ne (a b c : BitVec 1) :
    ¬ (a &&& c = 1#1 ∧ b &&& (BitVec.ofBool (a == 0#1) &&& c) = 1#1) := by
  revert a b c; decide

private theorem bv1_isZero_and_ne (a b : BitVec 1) :
    ¬ (a = 1#1 ∧ BitVec.ofBool (a == 0#1) &&& b = 1#1) := by
  revert a b; decide

private theorem bv1_fault_clamp (pH pL wt : BitVec 1) :
    (pH &&& BitVec.ofBool ((1#1 ||| wt) == 0#1)) = 0#1 ∧
    (pL &&& (BitVec.ofBool (pH == 0#1) &&& BitVec.ofBool ((1#1 ||| wt) == 0#1))) = 0#1 ∧
    (1#1 ||| wt) = 1#1 := by
  revert pH pL wt; decide

private theorem bv1_trip_clamp (pH pL flt : BitVec 1) :
    (pH &&& BitVec.ofBool ((flt ||| 1#1) == 0#1)) = 0#1 ∧
    (pL &&& (BitVec.ofBool (pH == 0#1) &&& BitVec.ofBool ((flt ||| 1#1) == 0#1))) = 0#1 ∧
    (flt ||| 1#1) = 1#1 := by
  revert pH pL flt; decide

/-! ### QSPI Safety Theorems (`T2`, `T4`, Mutual Exclusion, Reset) -/

/-- **T2 (`qspi_rst_releases_uio`):** Active-low reset unconditionally releases all shared QSPI
pads (`out.uioOe = 0#8`) and deasserts both Flash and PSRAM chip-selects. -/
theorem qspi_rst_releases_uio (st : QspiState) (inp : QspiIn) (hRst : inp.rstN = 0#1) :
    let res := (qQspiCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := QspiOut.ofQ res.2
    out.uioOe = 0#8 ∧ out.flashCsN = 1#1 ∧ out.psramCsN = 1#1 := by
  rcases st with ⟨s, aq, fl, wr, xs, sck, bc, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  dsimp only at hRst ⊢
  subst hRst
  exact ⟨rfl, bv1_rst_flash_cs wr aq fl, bv1_rst_psram_cs aq fl⟩

/-- **T4 (`qspi_flash_read_only`):** Unconditionally across ALL states (including arbitrary
power-on `.undef`) and ALL inputs, whenever Flash CS# is asserted (`out.flashCsN = 0#1`),
`st.isWrite = 0#1` and the active command byte is strictly `0x03#8` (read-only). -/
theorem qspi_flash_read_only (st : QspiState) (inp : QspiIn)
    (hCs : (QspiOut.ofQ ((qQspiCtrl (var := QType.interp) (fn := QType.interpFn)).interp
      (st.toQ, inp.toQ)).2).flashCsN = 0#1) :
    let res := (qQspiCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := QspiOut.ofQ res.2
    st.isWrite = 0#1 ∧ out.cmdByte = 0x03#8 := by
  rcases st with ⟨s, aq, fl, wr, xs, sck, bc, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  exact bv1_flash_ro rn wr aq fl hCs

/-- Unconditional chip-select mutual exclusion: Flash and PSRAM are never selected together. -/
theorem qspi_cs_mutex (st : QspiState) (inp : QspiIn) :
    let res := (qQspiCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := QspiOut.ofQ res.2
    ¬ (out.flashCsN = 0#1 ∧ out.psramCsN = 0#1) := by
  rcases st with ⟨s, aq, fl, wr, xs, sck, bc, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  exact bv1_cs_mutex rn wr aq fl

/-- Synchronous active-low reset returns the QSPI controller to IDLE (`0#3`) with `activeQ = 0`. -/
theorem qspi_rst_clears (st : QspiState) (inp : QspiIn) (hRst : inp.rstN = 0#1) :
    let res := (qQspiCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := QspiState.ofQ res.1
    nxt.state = 0#3 ∧ nxt.activeQ = 0#1 ∧ nxt.isFlash = 0#1 ∧ nxt.isWrite = 0#1 ∧
    nxt.sck = 0#1 ∧ nxt.bitCnt = 0#6 := by
  rcases st with ⟨s, aq, fl, wr, xs, sck, bc, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  dsimp only at hRst ⊢
  subst hRst
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### UART Reset-Idle Theorem -/

/-- Active-low reset holds UART TX idle high (`txPin = 1#1`), suppresses output strobes, and
clears TX/RX busy/valid flip-flops while resetting RX synchronizers to idle high. -/
theorem qUart_rst_idle (st : UartState) (inp : UartIn) (hRst : inp.rstN = 0#1) :
    let res := (qUart (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := UartState.ofQ res.1
    let out := UartOut.ofQ res.2
    out.txPin = 1#1 ∧ out.txBusy = 0#1 ∧ out.txReady = 0#1 ∧ out.rxValid = 0#1 ∧
    nxt.txBusy = 0#1 ∧ nxt.rxBusy = 0#1 ∧ nxt.rxValid = 0#1 ∧
    nxt.rxSync1 = 1#1 ∧ nxt.rxSync2 = 1#1 := by
  rcases st with ⟨tb, td, tbi, ts, rs1, rs2, rb, rd, rbi, rsh, rv, rda⟩
  rcases inp with ⟨rn, bd, tv, tda, rp, rr⟩
  dsimp only at hRst ⊢
  subst hRst
  exact ⟨bv1_rst_uart_txPin tb (ts.extractLsb' 0 1),
    bv1_zero_and tb, bv1_zero_and (BitVec.ofBool (tb == 0#1)), bv1_zero_and rv,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ### Timer / Watchdog / PWM Safety Theorems -/

/-- Unconditional anti-shoot-through across ALL states (including arbitrary power-on `.undef`). -/
theorem timerWdt_never_shootThrough (st : TimerWdtState) (inp : TimerWdtIn) :
    let res := (qTimerWdt (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := TimerWdtOut.ofQ res.2
    ¬ (out.pwmHi = 1#1 ∧ out.pwmLo = 1#1) := by
  change ¬ (st.pwmHiQ &&& BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1) = 1#1 ∧
    st.pwmLoQ &&& (BitVec.ofBool (st.pwmHiQ == 0#1) &&&
      BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1)) = 1#1)
  exact bv1_and_right_isZero_ne _ _ _

/-- Hardware `faultIn = 1#1` immediately clamps both complementary PWM drives low in 0 cycles. -/
theorem timerWdt_fault_clamps (st : TimerWdtState) (inp : TimerWdtIn)
    (hFlt : inp.faultIn = 1#1) :
    let res := (qTimerWdt (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := TimerWdtOut.ofQ res.2
    out.pwmHi = 0#1 ∧ out.pwmLo = 0#1 ∧ out.safeClamped = 1#1 := by
  change (st.pwmHiQ &&& BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1)) = 0#1 ∧
    (st.pwmLoQ &&& (BitVec.ofBool (st.pwmHiQ == 0#1) &&&
      BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1))) = 0#1 ∧
    (inp.faultIn ||| st.wdtTripped) = 1#1
  rw [hFlt]
  exact bv1_fault_clamp _ _ _

/-- Sticky watchdog lock: once `st.wdtLock = 1#1` (and `rstN = 1#1`), `wdtLock` remains `1#1`
and `wdtEn`, `wdtWinLo`, `wdtWinHi` are permanently frozen against software writes until reset. -/
theorem timerWdt_lock_sticky (st : TimerWdtState) (inp : TimerWdtIn)
    (hRst : inp.rstN = 1#1) (hLock : st.wdtLock = 1#1) :
    let res := (qTimerWdt (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := TimerWdtState.ofQ res.1
    nxt.wdtLock = 1#1 ∧ nxt.wdtEn = st.wdtEn ∧
    nxt.wdtWinLo = st.wdtWinLo ∧ nxt.wdtWinHi = st.wdtWinHi := by
  rcases st with ⟨cc, wc, we, wl, wlo, whi, wt, pc, ph, pl⟩
  rcases inp with ⟨rn, flt, wwe, wei, wli, wloi, whii, wp, pe, per, dut, dead⟩
  dsimp only at hRst hLock ⊢
  subst hRst; subst hLock
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Latching watchdog trip: once `st.wdtTripped = 1#1` (and `rstN = 1#1`), `wdtTripped` stays
latched at `1#1`, `wdtRstReqN = 0#1` stays asserted, and both PWM drives clamp low immediately. -/
theorem timerWdt_wdt_latches (st : TimerWdtState) (inp : TimerWdtIn)
    (hRst : inp.rstN = 1#1) (hTrip : st.wdtTripped = 1#1) :
    let res := (qTimerWdt (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := TimerWdtState.ofQ res.1
    let out := TimerWdtOut.ofQ res.2
    nxt.wdtTripped = 1#1 ∧ out.wdtRstReqN = 0#1 ∧ out.pwmHi = 0#1 ∧ out.pwmLo = 0#1 := by
  rcases st with ⟨cc, wc, we, wl, wlo, whi, wt, pc, ph, pl⟩
  rcases inp with ⟨rn, flt, wwe, wei, wli, wloi, whii, wp, pe, per, dut, dead⟩
  dsimp only at hRst hTrip ⊢
  subst hRst; subst hTrip
  have ⟨hHi, hLo, _⟩ := bv1_trip_clamp ph pl flt
  exact ⟨rfl, rfl, hHi, hLo⟩

/-- Registered next-state PWM drives `(pwmHiQ, pwmLoQ)` are strictly mutually exclusive. -/
theorem timerWdt_next_mutex (st : TimerWdtState) (inp : TimerWdtIn) :
    let res := (qTimerWdt (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := TimerWdtState.ofQ res.1
    ¬ (nxt.pwmHiQ = 1#1 ∧ nxt.pwmLoQ = 1#1) := by
  rcases st with ⟨cc, wc, we, wl, wlo, whi, wt, pc, ph, pl⟩
  rcases inp with ⟨rn, flt, wwe, wei, wli, wloi, whii, wp, pe, per, dut, dead⟩
  exact bv1_isZero_and_ne _ _

#assert_std3 periphs_layout_checks
#assert_std3 qQspiCtrl_wf
#assert_std3 qQspiCtrlMod_wf
#assert_std3 qUart_wf
#assert_std3 qUartMod_wf
#assert_std3 qTimerWdt_wf
#assert_std3 qTimerWdtMod_wf
#assert_std3 qspi_rst_releases_uio
#assert_std3 qspi_flash_read_only
#assert_std3 qspi_cs_mutex
#assert_std3 qspi_rst_clears
#assert_std3 qUart_rst_idle
#assert_std3 timerWdt_never_shootThrough
#assert_std3 timerWdt_fault_clamps
#assert_std3 timerWdt_lock_sticky
#assert_std3 timerWdt_wdt_latches
#assert_std3 timerWdt_next_mutex

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
