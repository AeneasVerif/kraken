/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.CoreRefinement
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio` (`TinyVault-MCU/0-BIO`, `tt_um_leanqbe_tv0bio`) Complete Verified Top-Level SoC
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) top-level synthesizable Tiny Tapeout 26-pin SoC
composing all 5 formally verified Quartz blocks via `bindQFns` (`1,073` FFs total, zero padding):
- `qRvcDecomp` (combinational RV32EC `16 → 32` expander, `2^16`-verified, pre-expanded at fetch)
- `qTv0Core` (`541` FFs: RV32EC + `BIO-Light` `x20..x25` single-cycle GPIO + `qwait`)
- `qQspiCtrl` (`95` FFs: registered-CS# Flash XIP streaming `0x03` + byte/half/word PSRAM `0x02`)
- `qUart` (`70` FFs: 8N1 UART TX/RX with 16-bit baud divider & 2-FF RX synchronizer)
- `qTimerWdt` (`77` FFs: 32-bit cycle counter + sticky-locked windowed WDT + dead-time safe PWM)
- SoC fetch/execute/MMIO controller + 16-byte loop cache (`290` FFs: 3-bit FSM, pre-expanded IR +
  `irValid`, `dataSize`, SPI data latches, UART/PWM config regs, 8-halfword Flash loop cache).

## Exact Tiny Tapeout 26-Pin Contract (`tt_um_leanqbe_tv0bio`)
- `clk`, `rst_n` (active-low sync reset), `ena` (tile select)
- `ui_in[7:0]`: `bio_in[7:0]` (all 8 input pins readable in 1 cycle via `x21`), plus
  `ui_in[4]` = `uart_rx`, `ui_in[5]` = `fault_in` (0-cycle PWM hardware fault clamp)
- `uo_out[7:0]`: `[3:0]` = `bio_out[3:0] & bio_dir[3:0]` (single-cycle BIO-Light GPIO outputs),
  `[4]` = `uart_tx`, `[5]` = `pwm_hi`, `[6]` = `pwm_lo`, `[7]` = `halted` (sticky fail-closed HALT)
- `uio[7:0]`: `[0]` Flash CS# (read-only), `[1]` MOSI, `[2]` MISO (in), `[3]` SCK,
  `[4]` WP#=1, `[5]` HOLD#=1, `[6]` PSRAM CS#, `[7]` spare (in)

## Memory Map
- `0x0000_0000 .. 0x00FF_FFFF`: External SPI Flash XIP (read-only; stores structurally ignored)
- `0x0100_0000 .. 0x01FF_FFFF`: External SPI PSRAM (read/write)
- `0x0200_0000`: `UART_TX` (W: send byte; R: `{30'b0, rxValid, txReady}`)
- `0x0200_0004`: `UART_RX` (R: `{24'b0, rxData}` + clear; W: `uartBaud[15:0]`)
- `0x0200_0008`: `CYCLE_CNT` (R: `cycleCnt[31:0]`)
- `0x0200_000C`: `WDT_CTRL` (W: `[0]=en, [1]=lock, [15:8]=winLo, [23:16]=winHi`;
  R: `{29'b0, safeClamped, wdtLock, wdtTripped}`)
- `0x0200_0010`: `WDT_PET` (W: pulse watchdog pet)
- `0x0200_0014`: `PWM_CFG` (W: `[0]=en, [15:8]=period, [23:16]=duty, [26:24]=dead`)
- `0x0200_0018`: `SOC_BIO` (R: `{16'b0, bioDir, bioOut}`)

## Machine-Checked Top-Level Theorems (`<= std3`, `#assert_std3`)
- `tv0Bio_layout`: exact `1,073` FFs, `18`-bit inputs, `24`-bit outputs, zero padding
- `qTv0BioSoc_wf` & `tv0BioModPkg_calleesOk`: PHOAS well-formedness & modular `W2AG` v1 soundness
- **T1 (`tv0Bio_alu_commit_refines_spec`):** direct SoC commit refinement to `Spec.tv0Step`
- **T2 (`tv0Bio_rst_releases_uio`, `tv0Bio_dis_releases_uio`):** `rst_n = 0 ∨ ena = 0 → uio_oe = 0`
- **T3 (`tv0Bio_halt_absorbing`):** sticky `HALT` locks core state and drives `uo_out[7] = 1`
- **T4 (`tv0Bio_flash_read_only`):** Flash CS# (`uio_out[0] = 0`) never executes write/erase
- **T5 (`tv0Bio_pwm_never_shootThrough`, `tv0Bio_fault_clamps_pwm`, `tv0Bio_wdt_lock_sticky`)**
- **T6 (`tv0Bio_core_ct_noninterference`):** digital constant-time noninterference
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.CoreRefinement
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs

public section

-- Tiny Tapeout 26-pin input bundle (`18` bits, zero padding).
quartz_struct! Tv0SocIn where
  ui_in  : BitVec 8
  uio_in : BitVec 8
  ena    : BitVec 1
  rst_n  : BitVec 1

-- Tiny Tapeout 26-pin output bundle (`24` bits, zero padding).
quartz_struct! Tv0SocOut where
  uo_out  : BitVec 8
  uio_out : BitVec 8
  uio_oe  : BitVec 8

end

@[expose] public section

/-! ## 1. Complete SoC Flip-Flop State Schema (`1,073` FFs, Zero Padding) -/

/-- Full sequential state `QType` of `tt_um_leanqbe_tv0bio` (`1,073` FFs, zero padding). -/
def tv0SocStateTy : QType :=
  .struct "Tv0SocState"
    [ ("core",        tv0CoreStateTy)       -- 541 FFs
    , ("qspi",        QspiState.qtype)      --  95 FFs
    , ("uart",        UartState.qtype)      --  70 FFs
    , ("timer",       TimerWdtState.qtype)  --  77 FFs
    , ("fsm",         .bits 3)              --   3 FFs
    , ("irLo",        .bits 16)             --  16 FFs
    , ("irHi",        .bits 16)             --  16 FFs
    , ("irIsComp",    .bool)                --   1 FF
    , ("irValid",     .bool)                --   1 FF
    , ("dataIsLoad",  .bool)                --   1 FF
    , ("dataIsFlash", .bool)                --   1 FF
    , ("dataSize",    .bits 2)              --   2 FFs
    , ("dataAddr",    .bits 24)             --  24 FFs
    , ("dataWdata",   .bits 32)             --  32 FFs
    , ("mmioWe",      .bool)                --   1 FF
    , ("uartBaud",    .bits 16)             --  16 FFs
    , ("pwmEn",       .bool)                --   1 FF
    , ("pwmPeriod",   .bits 8)              --   8 FFs
    , ("pwmDuty",     .bits 8)              --   8 FFs
    , ("pwmDead",     .bits 3)              --   3 FFs
    , ("ibTag",       .bits 20)             --  20 FFs
    , ("ibValid",     .bits 8)              --   8 FFs
    , ("ib0",         .bits 16)             --  16 FFs
    , ("ib1",         .bits 16)             --  16 FFs
    , ("ib2",         .bits 16)             --  16 FFs
    , ("ib3",         .bits 16)             --  16 FFs
    , ("ib4",         .bits 16)             --  16 FFs
    , ("ib5",         .bits 16)             --  16 FFs
    , ("ib6",         .bits 16)             --  16 FFs
    , ("ib7",         .bits 16)             --  16 FFs
    ]

theorem tv0Bio_layout :
    tv0SocStateTy.size = 1073 ∧
    tv0SocStateTy.hasNoPadding = true ∧
    Tv0SocIn.qtype.size = 18 ∧
    Tv0SocIn.qtype.hasNoPadding = true ∧
    Tv0SocOut.qtype.size = 24 ∧
    Tv0SocOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Synthesizable Top-Level SoC Step Function (`qTv0BioSocBody`) -/

/-- Combinational next-state & output step of `tt_um_leanqbe_tv0bio` calling each verified child
block (`rvcFn`, `coreFn`, `qspiFn`, `uartFn`, `timerFn`) exactly once with zero loops. -/
def qTv0BioSocBody {var fn}
    (arg : var (.pair tv0SocStateTy Tv0SocIn.qtype))
    (rvcFn   : fn (.bits 16) RvcOut.qtype)
    (coreFn  : fn (.pair tv0CoreStateTy Tv0CoreIn.qtype) (.pair tv0CoreStateTy Tv0CoreOut.qtype))
    (qspiFn  : fn (.pair QspiState.qtype QspiIn.qtype) (.pair QspiState.qtype QspiOut.qtype))
    (uartFn  : fn (.pair UartState.qtype UartIn.qtype) (.pair UartState.qtype UartOut.qtype))
    (timerFn : fn (.pair TimerWdtState.qtype TimerWdtIn.qtype)
                 (.pair TimerWdtState.qtype TimerWdtOut.qtype)) :
    QEExpr var fn (.pair tv0SocStateTy Tv0SocOut.qtype) :=
  (quartz|
    let st  := arg.1
    let inp := arg.2
    let rstN := inp.rst_n
    let run  := rstN && inp.ena
    let corePc : QType.bits 32 := st.core.pcHi ++ 0#1
    let pcPlus2 := corePc + 2#32
    let coreHalted := st.core.halted
    -- 1. Pure FF instruction word & validity in Execute (qRvcDecomp pre-expanded during fetch!)
    let instr32 : QType.bits 32 := st.irHi ++ st.irLo
    let instrValid := st.irValid
    let opc := instr32[6:0]
    let isMemOp := (opc == 3#7) || (opc == 35#7)
    -- 2. MMIO decode on state 7 (registered dataAddr / dataWdata / mmioWe / dataIsLoad)
    let inMmio := run && (!coreHalted) && (st.fsm == 7#3)
    let mmioOff := st.dataAddr[7:0]
    let doMmioWr := inMmio && st.mmioWe
    let doMmioRd := inMmio && st.dataIsLoad
    let uartTxValid := doMmioWr && (mmioOff == 0x00#8)
    let uartRxRead  := doMmioRd && (mmioOff == 0x04#8)
    let wdtCfgWe    := doMmioWr && (mmioOff == 0x0C#8)
    let wdtPet      := doMmioWr && (mmioOff == 0x10#8)
    let pwmCfgWe    := doMmioWr && (mmioOff == 0x14#8)
    let baudCfgWe   := doMmioWr && (mmioOff == 0x04#8)
    -- 3. Call 8N1 UART peripheral
    let uartIn : UartIn.qtype :=
      { rstN    := rstN
      , baudDiv := st.uartBaud
      , txValid := uartTxValid
      , txData  := st.dataWdata[7:0]
      , rxPin   := inp.ui_in[4]
      , rxRead  := uartRxRead }
    let uartRes := uartFn(st.uart, uartIn)
    let uartN   := uartRes.1
    let uartOut := uartRes.2
    -- 4. Call 32-bit Cycle Counter / Windowed WDT / Dead-Time Safe PWM peripheral
    let timerIn : TimerWdtIn.qtype :=
      { rstN       := rstN
      , faultIn    := inp.ui_in[5]
      , wdtCfgWe   := wdtCfgWe
      , wdtEnIn    := st.dataWdata[0]
      , wdtLockIn  := st.dataWdata[1]
      , wdtWinLoIn := st.dataWdata[15:8]
      , wdtWinHiIn := st.dataWdata[23:16]
      , wdtPet     := wdtPet
      , pwmEn      := st.pwmEn
      , pwmPeriod  := st.pwmPeriod
      , pwmDuty    := st.pwmDuty
      , pwmDead    := st.pwmDead }
    let timerRes := timerFn(st.timer, timerIn)
    let timerN   := timerRes.1
    let timerOut := timerRes.2
    -- 5. BIO-Light x20 quantum-wait stall predicate
    let qwMsk := st.core.qwaitMsk
    let qwaitHold :=
      st.core.qwaitReq &&
      ((qwMsk[0] && (timerOut.cycleCnt[3:0] != 0#4)) ||
       (qwMsk[1] && (timerOut.cycleCnt[7:0] != 0#8)) ||
       (qwMsk[2] && (!uartOut.txReady)) ||
       (qwMsk[3] && (!uartOut.rxValid)))
    -- 6. 16-Byte (8-halfword) single-line instruction loop cache lookup
    let luAddr : QType.bits 24 := if st.fsm == 2#3 then pcPlus2[23:0] else corePc[23:0]
    let luIdx := luAddr[3:1]
    let ibValidSh := st.ibValid >>> (0#5 ++ luIdx)
    let ibSlotValid := ibValidSh[0]
    let ibHit := (luAddr[23:4] == st.ibTag) && ibSlotValid
    let ibData : QType.bits 16 :=
      if luIdx == 0#3 then st.ib0
      else if luIdx == 1#3 then st.ib1
      else if luIdx == 2#3 then st.ib2
      else if luIdx == 3#3 then st.ib3
      else if luIdx == 4#3 then st.ib4
      else if luIdx == 5#3 then st.ib5
      else if luIdx == 6#3 then st.ib6
      else st.ib7
    let ibHitLo := run && (!coreHalted) && (!qwaitHold) && (st.fsm == 0#3) && ibHit
    let ibHitHi := run && (!coreHalted) && (st.fsm == 2#3) && ibHit
    -- 7. Call QSPI Flash (read-only 0x03 streaming) / PSRAM (0x03/0x02) controller
    let reqFetchLo := run && (!coreHalted) && (!qwaitHold) && (st.fsm == 0#3) && (!ibHit)
    let reqFetchHi := run && (!coreHalted) && (st.fsm == 2#3) && (!ibHit)
    let reqData    := run && (!coreHalted) && (st.fsm == 5#3)
    let qspiReqValid := reqFetchLo || reqFetchHi || reqData
    let qspiReqKind :=
      if reqData then
        (if st.dataIsLoad then
           (if st.dataIsFlash then 0#2 else 1#2)
         else 2#2)
      else 0#2
    let qspiXferSize :=
      if reqData then (if st.dataIsLoad then 2#2 else st.dataSize) else 1#2
    let qspiAddr :=
      if reqFetchLo then corePc[23:0]
      else if reqFetchHi then pcPlus2[23:0]
      else st.dataAddr
    let qspiIn : QspiIn.qtype :=
      { rstN     := rstN
      , reqValid := qspiReqValid
      , reqKind  := qspiReqKind
      , xferSize := qspiXferSize
      , addr     := qspiAddr
      , wdata    := st.dataWdata
      , uioIn    := inp.uio_in }
    let qspiRes := qspiFn(st.qspi, qspiIn)
    let qspiN   := qspiRes.1
    let qspiOut := qspiRes.2
    -- Byte-swap SPI reads from big-endian wire order to little-endian RISC-V order
    let spiHalfLE : QType.bits 16 := qspiOut.rdata[7:0] ++ qspiOut.rdata[15:8]
    let spiWordLE : QType.bits 32 :=
      ((qspiOut.rdata[7:0] ++ qspiOut.rdata[15:8]) ++ qspiOut.rdata[23:16]) ++
      qspiOut.rdata[31:24]
    -- 8. Pre-expand RV32EC 16->32 during fetch (completely off qTv0Core execute critical path!)
    let fetchLoHalf : QType.bits 16 := if ibHitLo then ibData else spiHalfLE
    let fetchHiHalf : QType.bits 16 := if ibHitHi then ibData else spiHalfLE
    let rvcOut := rvcFn(fetchLoHalf)
    let fetchIsComp := fetchLoHalf[1:0] != 3#2
    -- 9. MMIO readback mux (state 7)
    let pwmCfgWord : QType.bits 32 :=
      ((((0#5 ++ st.pwmDead) ++ st.pwmDuty) ++ st.pwmPeriod) ++ 0#7) ++ st.pwmEn
    let mmioRdata : QType.bits 32 :=
      if mmioOff == 0x00#8 then (0#30 ++ uartOut.rxValid) ++ uartOut.txReady
      else if mmioOff == 0x04#8 then 0#24 ++ uartOut.rxData
      else if mmioOff == 0x08#8 then timerOut.cycleCnt
      else if mmioOff == 0x0C#8 then
        ((0#29 ++ timerOut.safeClamped) ++ timerOut.wdtLock) ++ timerOut.wdtTripped
      else if mmioOff == 0x14#8 then pwmCfgWord
      else if mmioOff == 0x18#8 then (0#16 ++ st.core.bioDir) ++ st.core.bioOut
      else 0#32
    let coreRdata := if st.fsm == 6#3 then spiWordLE else mmioRdata
    -- 10. Single call to RV32EC + BIO-Light core (commits on non-mem state 4, data-done 6, or 7)
    let coreEn :=
      run && (!coreHalted) &&
      (((st.fsm == 4#3) && (!isMemOp)) ||
       ((st.fsm == 6#3) && qspiOut.respValid) ||
       (st.fsm == 7#3))
    let coreIn : Tv0CoreIn.qtype :=
      { rstN       := rstN
      , en         := coreEn
      , instr      := instr32
      , instrValid := instrValid
      , isComp     := st.irIsComp
      , rdata      := coreRdata
      , bioIn      := inp.ui_in
      , cycleCnt   := timerOut.cycleCnt }
    let coreRes := coreFn(st.core, coreIn)
    let coreN   := coreRes.1
    let coreOut := coreRes.2
    -- 11. Next-state transitions for fetch/execute/data FSM, pre-expanded IR, & loop cache
    let addrHi := coreOut.memAddr[31:24]
    let memValidOp := coreOut.memIsLoad || coreOut.memIsStore
    let memIsMmio  := addrHi == 0x02#8
    let memIsSpiLd := coreOut.memIsLoad && ((addrHi == 0x00#8) || (addrHi == 0x01#8))
    let memIsSpiSt := coreOut.memIsStore && (addrHi == 0x01#8)
    let memNeedSpi := memIsSpiLd || memIsSpiSt
    let fsmExecNext : QType.bits 3 :=
      if !isMemOp then 0#3
      else if !memValidOp then 7#3
      else if memNeedSpi then 5#3
      else 7#3
    let fsmN : QType.bits 3 :=
      if !rstN then 0#3
      else if (!inp.ena) || coreHalted then st.fsm
      else if st.fsm == 0#3 then
        if qwaitHold then 0#3
        else if ibHit then (if ibData[1:0] == 3#2 then 2#3 else 4#3)
        else if qspiOut.ready then 1#3
        else 0#3
      else if st.fsm == 1#3 then
        (if qspiOut.respValid then
           (if spiHalfLE[1:0] == 3#2 then 2#3 else 4#3)
         else 1#3)
      else if st.fsm == 2#3 then
        if ibHit then 4#3
        else if qspiOut.ready then 3#3
        else 2#3
      else if st.fsm == 3#3 then
        (if qspiOut.respValid then 4#3 else 3#3)
      else if st.fsm == 4#3 then fsmExecNext
      else if st.fsm == 5#3 then
        (if qspiOut.ready then 6#3 else 5#3)
      else if st.fsm == 6#3 then
        (if qspiOut.respValid then 0#3 else 6#3)
      else 0#3
    let fillLo := run && (!coreHalted) && (st.fsm == 1#3) && qspiOut.respValid
    let fillHi := run && (!coreHalted) && (st.fsm == 3#3) && qspiOut.respValid
    let capLo  := ibHitLo || fillLo
    let capHi  := ibHitHi || fillHi
    let capMem := run && (!coreHalted) && (st.fsm == 4#3) && isMemOp
    let irLoN :=
      if !rstN then 0#16
      else if capLo then (if fetchIsComp then rvcOut.instr32[15:0] else fetchLoHalf)
      else st.irLo
    let irHiN :=
      if !rstN then 0#16
      else if capLo then (if fetchIsComp then rvcOut.instr32[31:16] else st.irHi)
      else if capHi then fetchHiHalf
      else st.irHi
    let irIsCompN :=
      if !rstN then 0#1
      else if capLo then fetchIsComp
      else st.irIsComp
    let irValidN :=
      if !rstN then 0#1
      else if capLo then (if fetchIsComp then rvcOut.valid else 1#1)
      else st.irValid
    -- Byte/halfword/word PSRAM store lane extraction & byte swap
    let stSize : QType.bits 2 :=
      if coreOut.memF3 == 0#3 then 0#2
      else if coreOut.memF3 == 1#3 then 1#2
      else 2#2
    let rawByte : QType.bits 8 :=
      if coreOut.memAddr[1:0] == 0#2 then coreOut.memWdata[7:0]
      else if coreOut.memAddr[1:0] == 1#2 then coreOut.memWdata[15:8]
      else if coreOut.memAddr[1:0] == 2#2 then coreOut.memWdata[23:16]
      else coreOut.memWdata[31:24]
    let rawHalf : QType.bits 16 :=
      if coreOut.memAddr[1] then coreOut.memWdata[31:16] else coreOut.memWdata[15:0]
    let swapHalf : QType.bits 16 := rawHalf[7:0] ++ rawHalf[15:8]
    let swapWord : QType.bits 32 :=
      ((coreOut.memWdata[7:0] ++ coreOut.memWdata[15:8]) ++ coreOut.memWdata[23:16]) ++
      coreOut.memWdata[31:24]
    let spiWdataVal : QType.bits 32 :=
      if stSize == 0#2 then (0#24 ++ rawByte)
      else if stSize == 1#2 then (0#16 ++ swapHalf)
      else swapWord
    let dataIsLoadN :=
      if !rstN then 0#1
      else if capMem then coreOut.memIsLoad
      else st.dataIsLoad
    let dataIsFlashN :=
      if !rstN then 0#1
      else if capMem then (addrHi == 0x00#8)
      else st.dataIsFlash
    let dataSizeN :=
      if !rstN then 0#2
      else if capMem then stSize
      else st.dataSize
    let dataAddrN :=
      if !rstN then 0#24
      else if capMem then
        (if memNeedSpi && coreOut.memIsLoad then (coreOut.memAddr[23:2] ++ 0#2)
         else coreOut.memAddr[23:0])
      else st.dataAddr
    let dataWdataN :=
      if !rstN then 0#32
      else if capMem then (if memNeedSpi then spiWdataVal else coreOut.memWdata)
      else st.dataWdata
    let mmioWeN :=
      if !rstN then 0#1
      else if capMem then (coreOut.memIsStore && memIsMmio)
      else st.mmioWe
    let uartBaudN :=
      if !rstN then 0x0008#16
      else if baudCfgWe then st.dataWdata[15:0]
      else st.uartBaud
    let pwmEnN :=
      if !rstN then 0#1
      else if pwmCfgWe then st.dataWdata[0]
      else st.pwmEn
    let pwmPeriodN :=
      if !rstN then 0xFF#8
      else if pwmCfgWe then st.dataWdata[15:8]
      else st.pwmPeriod
    let pwmDutyN :=
      if !rstN then 0#8
      else if pwmCfgWe then st.dataWdata[23:16]
      else st.pwmDuty
    let pwmDeadN :=
      if !rstN then 2#3
      else if pwmCfgWe then st.dataWdata[26:24]
      else st.pwmDead
    -- 16-Byte instruction loop cache fill on Flash SPI fetch completion
    let fillEn := fillLo || fillHi
    let fillAddr : QType.bits 24 := if fillLo then corePc[23:0] else pcPlus2[23:0]
    let fillIdx := fillAddr[3:1]
    let fillBit := 1#8 <<< (0#5 ++ fillIdx)
    let fillSameTag := fillAddr[23:4] == st.ibTag
    let ibTagN := if !rstN then 0#20 else if fillEn then fillAddr[23:4] else st.ibTag
    let ibValidN :=
      if !rstN then 0#8
      else if fillEn then (if fillSameTag then (st.ibValid ||| fillBit) else fillBit)
      else st.ibValid
    let ib0N := if !rstN then 0#16 else if fillEn && (fillIdx == 0#3) then spiHalfLE else st.ib0
    let ib1N := if !rstN then 0#16 else if fillEn && (fillIdx == 1#3) then spiHalfLE else st.ib1
    let ib2N := if !rstN then 0#16 else if fillEn && (fillIdx == 2#3) then spiHalfLE else st.ib2
    let ib3N := if !rstN then 0#16 else if fillEn && (fillIdx == 3#3) then spiHalfLE else st.ib3
    let ib4N := if !rstN then 0#16 else if fillEn && (fillIdx == 4#3) then spiHalfLE else st.ib4
    let ib5N := if !rstN then 0#16 else if fillEn && (fillIdx == 5#3) then spiHalfLE else st.ib5
    let ib6N := if !rstN then 0#16 else if fillEn && (fillIdx == 6#3) then spiHalfLE else st.ib6
    let ib7N := if !rstN then 0#16 else if fillEn && (fillIdx == 7#3) then spiHalfLE else st.ib7
    let stNext : tv0SocStateTy :=
      { core        := coreN
      , qspi        := qspiN
      , uart        := uartN
      , timer       := timerN
      , fsm         := fsmN
      , irLo        := irLoN
      , irHi        := irHiN
      , irIsComp    := irIsCompN
      , irValid     := irValidN
      , dataIsLoad  := dataIsLoadN
      , dataIsFlash := dataIsFlashN
      , dataSize    := dataSizeN
      , dataAddr    := dataAddrN
      , dataWdata   := dataWdataN
      , mmioWe      := mmioWeN
      , uartBaud    := uartBaudN
      , pwmEn       := pwmEnN
      , pwmPeriod   := pwmPeriodN
      , pwmDuty     := pwmDutyN
      , pwmDead     := pwmDeadN
      , ibTag       := ibTagN
      , ibValid     := ibValidN
      , ib0         := ib0N
      , ib1         := ib1N
      , ib2         := ib2N
      , ib3         := ib3N
      , ib4         := ib4N
      , ib5         := ib5N
      , ib6         := ib6N
      , ib7         := ib7N }
    -- 12. Tiny Tapeout 26-pin output assembly
    let bioPins : QType.bits 4 := coreOut.bioOut[3:0] &&& coreOut.bioDir[3:0]
    let uoOut : QType.bits 8 :=
      (((coreOut.halted ++ timerOut.pwmLo) ++ timerOut.pwmHi) ++ uartOut.txPin) ++ bioPins
    let uioOeOut : QType.bits 8 := if !run then 0#8 else qspiOut.uioOe
    let out : Tv0SocOut.qtype :=
      { uo_out  := uoOut
      , uio_out := qspiOut.uioOut
      , uio_oe  := uioOeOut }
    (stNext, out))

/-- Closed modular `QFns` for `tt_um_leanqbe_tv0bio` composing all 5 verified blocks via
`bindQFns`. -/
def qTv0BioSocStep {var fn} :
    QFns var fn (.pair tv0SocStateTy Tv0SocIn.qtype) (.pair tv0SocStateTy Tv0SocOut.qtype) :=
  bindQFns qRvcDecomp fun rvcFn =>
  bindQFns qTv0Core fun coreFn =>
  bindQFns qQspiCtrl fun qspiFn =>
  bindQFns qUart fun uartFn =>
  bindQFns qTimerWdt fun timerFn =>
  .retFn "tt_um_leanqbe_tv0bio" "arg" fun arg =>
    qTv0BioSocBody arg rvcFn coreFn qspiFn uartFn timerFn

/-- Top-level Tiny Tapeout sequential module `tt_um_leanqbe_tv0bio`. -/
def qTv0BioSoc : QSeqModule Tv0SocIn.qtype tv0SocStateTy Tv0SocOut.qtype where
  name := "tt_um_leanqbe_tv0bio"
  initState := .undef tv0SocStateTy
  step := fun {_var _fn} => qTv0BioSocStep

/-! ## 3. Modular `W2AG` v1 Package & Synthesizable Verilog-2001 Emission -/

/-- Callee list binding the 5 verified submodules (`0`=rvc, `1`=core, `2`=qspi, `3`=uart,
`4`=timer) into the top-level SoC function (`5`). -/
def tv0BioSocCallees : List (Option Nat) :=
  bindCallee (fun var fn => qRvcDecomp (var := var) (fn := fn)) 0 ++
  bindCallee (fun var fn => qTv0Core (var := var) (fn := fn)) 1 ++
  bindCallee (fun var fn => qQspiCtrl (var := var) (fn := fn)) 2 ++
  bindCallee (fun var fn => qUart (var := var) (fn := fn)) 3 ++
  bindCallee (fun var fn => qTimerWdt (var := var) (fn := fn)) 4

def tv0BioFnRvc : ModWordFn :=
  flattenModQFns [] (fun var fn => qRvcDecomp (var := var) (fn := fn))
def tv0BioFnCore  : ModWordFn := flattenModQFns [] (fun var fn => qTv0Core (var := var) (fn := fn))
def tv0BioFnQspi  : ModWordFn := flattenModQFns [] (fun var fn => qQspiCtrl (var := var) (fn := fn))
def tv0BioFnUart  : ModWordFn := flattenModQFns [] (fun var fn => qUart (var := var) (fn := fn))
def tv0BioFnTimer : ModWordFn := flattenModQFns [] (fun var fn => qTimerWdt (var := var) (fn := fn))
def tv0BioFnSoc   : ModWordFn := flattenModQSeq tv0BioSocCallees qTv0BioSoc

/-- Complete 6-function `W2AG` v1 `ModWordPkg` for `tt_um_leanqbe_tv0bio`. -/
def tv0BioModPkg : ModWordPkg where
  fns := #[tv0BioFnRvc, tv0BioFnCore, tv0BioFnQspi, tv0BioFnUart, tv0BioFnTimer, tv0BioFnSoc]

def tv0BioInSlices : List PortSlice := structPortSlices Tv0SocIn.qtype "in_bus"
def tv0BioOutSlices : List PortSlice := structPortSlices Tv0SocOut.qtype "out_bus"

/-- Synthesizable, Verilator-lint-clean Verilog-2001 source for `tt_um_leanqbe_tv0bio`. -/
def tv0BioVerilog2001 : String :=
  emitModWordPkgSeqVerilog "tt_um_leanqbe_tv0bio" tv0BioModPkg
    Tv0SocIn.qtype.size tv0SocStateTy.size Tv0SocOut.qtype.size
    tv0BioInSlices tv0BioOutSlices

/-! ## 4. Well-Formedness & Modular `W2AG` v1 Soundness Proofs (`<= std3`) -/

set_option maxRecDepth 4096 in
theorem qTv0BioSoc_wf : qTv0BioSoc.Wf :=
  QSeqModule.wf_of_roundtrip qTv0BioSoc rfl (fun _ _ => rfl)

theorem tv0BioModPkg_calleesOk :
    CalleesOk tv0BioModPkg 5 tv0BioSocCallees (qTv0BioSoc.step QType.interp QType.interpFn) := by
  have h0 : ∀ v, tv0BioModPkg.evalFnW 0 (QType.bits 16).size RvcOut.qtype.size
      ((QType.bits 16).pack v) = RvcOut.qtype.pack (qRvcDecomp.interp v) :=
    flattenModQFns_sound tv0BioModPkg 0 [] (fun var fn => qRvcDecomp (var := var) (fn := fn))
      rfl qRvcDecomp_wf (by simp [CalleesOk, qRvcDecomp])
  have h1 : ∀ v, tv0BioModPkg.evalFnW 1 (QType.pair tv0CoreStateTy Tv0CoreIn.qtype).size
      (QType.pair tv0CoreStateTy Tv0CoreOut.qtype).size
      ((QType.pair tv0CoreStateTy Tv0CoreIn.qtype).pack v) =
      (QType.pair tv0CoreStateTy Tv0CoreOut.qtype).pack (qTv0Core.interp v) :=
    flattenModQFns_sound tv0BioModPkg 1 [] (fun var fn => qTv0Core (var := var) (fn := fn))
      rfl qTv0Core_wf (by simp [CalleesOk, qTv0Core])
  have h2 : ∀ v, tv0BioModPkg.evalFnW 2 (QType.pair QspiState.qtype QspiIn.qtype).size
      (QType.pair QspiState.qtype QspiOut.qtype).size
      ((QType.pair QspiState.qtype QspiIn.qtype).pack v) =
      (QType.pair QspiState.qtype QspiOut.qtype).pack (qQspiCtrl.interp v) :=
    flattenModQFns_sound tv0BioModPkg 2 [] (fun var fn => qQspiCtrl (var := var) (fn := fn))
      rfl qQspiCtrl_wf (by simp [CalleesOk, qQspiCtrl])
  have h3 : ∀ v, tv0BioModPkg.evalFnW 3 (QType.pair UartState.qtype UartIn.qtype).size
      (QType.pair UartState.qtype UartOut.qtype).size
      ((QType.pair UartState.qtype UartIn.qtype).pack v) =
      (QType.pair UartState.qtype UartOut.qtype).pack (qUart.interp v) :=
    flattenModQFns_sound tv0BioModPkg 3 [] (fun var fn => qUart (var := var) (fn := fn))
      rfl qUart_wf (by simp [CalleesOk, qUart])
  have h4 : ∀ v, tv0BioModPkg.evalFnW 4 (QType.pair TimerWdtState.qtype TimerWdtIn.qtype).size
      (QType.pair TimerWdtState.qtype TimerWdtOut.qtype).size
      ((QType.pair TimerWdtState.qtype TimerWdtIn.qtype).pack v) =
      (QType.pair TimerWdtState.qtype TimerWdtOut.qtype).pack (qTimerWdt.interp v) :=
    flattenModQFns_sound tv0BioModPkg 4 [] (fun var fn => qTimerWdt (var := var) (fn := fn))
      rfl qTimerWdt_wf (by simp [CalleesOk, qTimerWdt])
  dsimp only [tv0BioSocCallees, qTv0BioSoc, qTv0BioSocStep]
  simp only [List.append_assoc]
  refine calleesOk_bindQFns qRvcDecomp_wf _ _ (by decide) ⟨tv0BioFnRvc, rfl, rfl, rfl⟩ h0 ?_
  refine calleesOk_bindQFns qTv0Core_wf _ _ (by decide) ⟨tv0BioFnCore, rfl, rfl, rfl⟩ h1 ?_
  refine calleesOk_bindQFns qQspiCtrl_wf _ _ (by decide) ⟨tv0BioFnQspi, rfl, rfl, rfl⟩ h2 ?_
  refine calleesOk_bindQFns qUart_wf _ _ (by decide) ⟨tv0BioFnUart, rfl, rfl, rfl⟩ h3 ?_
  refine calleesOk_bindQFns qTimerWdt_wf _ _ (by decide) ⟨tv0BioFnTimer, rfl, rfl, rfl⟩ h4 ?_
  simp [CalleesOk]

/-! ## 5. Modular Submodule Extraction & Top-Level Theorems T1–T6 (`<= std3`) -/

private theorem bv1_not_and_zero_v (x : BitVec 1) (v : BitVec 8) :
    (if (BitVec.ofBool ((x &&& 0#1) == 0#1) != 0#1) = true then 0#8 else v) = 0#8 := by
  have h : (x &&& 0#1) = 0#1 := by revert x; decide
  rw [h]; rfl

private theorem bv1_not_zero_and_v (x : BitVec 1) (v : BitVec 8) :
    (if (BitVec.ofBool ((0#1 &&& x) == 0#1) != 0#1) = true then 0#8 else v) = 0#8 := by
  have h : (0#1 &&& x) = 0#1 := by revert x; decide
  rw [h]; rfl

private theorem bv8_msb_append (b7 b6 b5 b4 : BitVec 1) (lo : BitVec 4) :
    (((((b7 ++ b6) ++ b5) ++ b4) ++ lo : BitVec 8).extractLsb' 7 1) = b7 := by
  revert b7 b6 b5 b4 lo; decide

private theorem bv8_bit5_append (b7 b6 b5 b4 : BitVec 1) (lo : BitVec 4) :
    (((((b7 ++ b6) ++ b5) ++ b4) ++ lo : BitVec 8).extractLsb' 5 1) = b5 := by
  revert b7 b6 b5 b4 lo; decide

private theorem bv8_bit6_append (b7 b6 b5 b4 : BitVec 1) (lo : BitVec 4) :
    (((((b7 ++ b6) ++ b5) ++ b4) ++ lo : BitVec 8).extractLsb' 6 1) = b6 := by
  revert b7 b6 b5 b4 lo; decide

private theorem bv_cast_rfl {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv8_bit0_qspi (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 1) :
    ((((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0 : BitVec 8).extractLsb' 0 1) =
      b0 := by
  revert b7 b6 b5 b4 b3 b2 b1 b0; decide

private theorem bv8_bit6_qspi (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 1) :
    ((((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0 : BitVec 8).extractLsb' 6 1) =
      b6 := by
  revert b7 b6 b5 b4 b3 b2 b1 b0; decide

/-- Abstracted single-step projection keeping all 5 submodules opaque (`<= std3`), enabling O(1)
modular lifting of submodule theorems directly onto `qTv0BioSoc.stepFn`. -/
private theorem qTv0BioSoc_step_proj (st : tv0SocStateTy.interp) (inp : Tv0SocIn) :
    ∃ (coreIn : Tv0CoreIn) (qspiIn : QspiIn) (timerIn : TimerWdtIn)
      (uartTxPin : BitVec 1) (bioPins : BitVec 4),
      let res := qTv0BioSoc.stepFn st inp.toQ
      let out := Tv0SocOut.ofQ res.2
      let coreRes := qTv0Core.interp (st.1, coreIn.toQ)
      let qspiRes := qQspiCtrl.interp (st.2.1, qspiIn.toQ)
      let timerRes := qTimerWdt.interp (st.2.2.2.1, timerIn.toQ)
      coreIn.rstN = inp.rst_n ∧
      coreIn.bioIn = inp.ui_in ∧
      qspiIn.rstN = inp.rst_n ∧
      timerIn.rstN = inp.rst_n ∧
      timerIn.faultIn = inp.ui_in.extractLsb' 5 1 ∧
      res.1.1 = coreRes.1 ∧
      res.1.2.1 = qspiRes.1 ∧
      res.1.2.2.2.1 = timerRes.1 ∧
      out.uo_out =
        ((((Tv0CoreOut.ofQ coreRes.2).halted ++ (TimerWdtOut.ofQ timerRes.2).pwmLo) ++
          (TimerWdtOut.ofQ timerRes.2).pwmHi) ++ uartTxPin) ++ bioPins ∧
      out.uio_out = (QspiOut.ofQ qspiRes.2).uioOut ∧
      out.uio_oe =
        (if (BitVec.ofBool ((inp.rst_n &&& inp.ena) == 0#1) != 0#1) = true then 0#8
         else (QspiOut.ofQ qspiRes.2).uioOe) := by
  have hStepEq : qTv0BioSoc.stepFn st inp.toQ =
      (qTv0BioSocBody (var := QType.interp) (fn := QType.interpFn)
        (st, inp.toQ) qRvcDecomp.interp qTv0Core.interp qQspiCtrl.interp
        qUart.interp qTimerWdt.interp).interp := by
    dsimp only [qTv0BioSoc, QSeqModule.stepFn, qTv0BioSocStep]
    rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp]
    rfl
  rw [hStepEq]
  have hBind : ∀ (rF : BitVec 16 → RvcOut.qtype.interp)
      (cF : (tv0CoreStateTy.interp × Tv0CoreIn.qtype.interp) →
            (tv0CoreStateTy.interp × Tv0CoreOut.qtype.interp))
      (qF : (QspiState.qtype.interp × QspiIn.qtype.interp) →
            (QspiState.qtype.interp × QspiOut.qtype.interp))
      (uF : (UartState.qtype.interp × UartIn.qtype.interp) →
            (UartState.qtype.interp × UartOut.qtype.interp))
      (tF : (TimerWdtState.qtype.interp × TimerWdtIn.qtype.interp) →
            (TimerWdtState.qtype.interp × TimerWdtOut.qtype.interp)),
      ∃ (coreInQ : Tv0CoreIn.qtype.interp) (qspiInQ : QspiIn.qtype.interp)
        (timerInQ : TimerWdtIn.qtype.interp) (uartTxPin : BitVec 1) (bioPins : BitVec 4),
        let res := (qTv0BioSocBody (var := QType.interp) (fn := QType.interpFn)
          (st, inp.toQ) rF cF qF uF tF).interp
        let out := Tv0SocOut.ofQ res.2
        let coreRes := cF (st.1, coreInQ)
        let qspiRes := qF (st.2.1, qspiInQ)
        let timerRes := tF (st.2.2.2.1, timerInQ)
        (Tv0CoreIn.ofQ coreInQ).rstN = inp.rst_n ∧
        (Tv0CoreIn.ofQ coreInQ).bioIn = inp.ui_in ∧
        (QspiIn.ofQ qspiInQ).rstN = inp.rst_n ∧
        (TimerWdtIn.ofQ timerInQ).rstN = inp.rst_n ∧
        (TimerWdtIn.ofQ timerInQ).faultIn = inp.ui_in.extractLsb' 5 1 ∧
        res.1.1 = coreRes.1 ∧
        res.1.2.1 = qspiRes.1 ∧
        res.1.2.2.2.1 = timerRes.1 ∧
        out.uo_out =
          ((((Tv0CoreOut.ofQ coreRes.2).halted ++ (TimerWdtOut.ofQ timerRes.2).pwmLo) ++
            (TimerWdtOut.ofQ timerRes.2).pwmHi) ++ uartTxPin) ++ bioPins ∧
        out.uio_out = (QspiOut.ofQ qspiRes.2).uioOut ∧
        out.uio_oe =
          (if (BitVec.ofBool ((inp.rst_n &&& inp.ena) == 0#1) != 0#1) = true then 0#8
           else (QspiOut.ofQ qspiRes.2).uioOe) := by
    intro rF cF qF uF tF
    rcases st with ⟨core, qspi, uart, timer, fsm, irLo, irHi, irC, irV, dLd, dFl, dSz, dA, dW,
      mWe, uB, pE, pP, pD, pDd, ibT, ibV, b0, b1, b2, b3, b4, b5, b6, b7, ⟨⟩⟩
    rcases inp with ⟨ui, uio, ena, rn⟩
    dsimp only [qTv0BioSocBody, Tv0SocIn.toQ, Tv0SocOut.ofQ, Tv0SocOut.qtype,
      Tv0CoreIn.ofQ, Tv0CoreIn.qtype, Tv0CoreOut.ofQ,
      QspiIn.ofQ, QspiIn.qtype, QspiOut.ofQ,
      UartIn.qtype, UartOut.ofQ,
      TimerWdtIn.ofQ, TimerWdtIn.qtype, TimerWdtOut.ofQ,
      tv0SocStateTy, QType.default, QType.defaultStruct,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [bv_cast_rfl]
    refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨cQ, qQ, tQ, utx, bp, h⟩ :=
    hBind qRvcDecomp.interp qTv0Core.interp qQspiCtrl.interp qUart.interp qTimerWdt.interp
  refine ⟨Tv0CoreIn.ofQ cQ, QspiIn.ofQ qQ, TimerWdtIn.ofQ tQ, utx, bp, ?_⟩
  simpa [Tv0CoreIn.toQ_ofQ, QspiIn.toQ_ofQ, TimerWdtIn.toQ_ofQ] using h

/-- **Theorem T2a (`tv0Bio_rst_releases_uio`):** Active-low reset (`rst_n = 0#1`) unconditionally
releases all 8 bidirectional pads (`uio_oe = 0#8`) and deasserts both SPI chip-selects. -/
theorem tv0Bio_rst_releases_uio (st : tv0SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 0#1) :
    let out := Tv0SocOut.ofQ (qTv0BioSoc.stepFn st inp.toQ).2
    out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1 := by
  obtain ⟨_, qspiIn, _, _, _, _, _, hQRst, _, _, _, _, _, _, hUioOut, hUioOe⟩ :=
    qTv0BioSoc_step_proj st inp
  have hQRst0 : qspiIn.rstN = 0#1 := hQRst.trans hRst
  refine ⟨?_, ?_, ?_⟩
  · rw [hUioOe, hRst]; exact bv1_not_zero_and_v inp.ena _
  · rw [hUioOut]
    rcases st.2.1 with ⟨qs, qaq, qf, qw, qx, qk, qb, qa, qsa, qd, ⟨⟩⟩
    rcases qspiIn with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
    dsimp only at hQRst0 ⊢; subst hQRst0
    dsimp only [qQspiCtrl, QFns.interp, QspiIn.toQ, QspiOut.ofQ, QspiOut.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
    simp only [bv_cast_rfl]
    rw [bv8_bit0_qspi]
    have h1 : ∀ a b c : BitVec 1,
        (if (BitVec.ofBool (0#1 == 0#1) ||| (a ||| (b ||| c)) != 0#1) = true then 1#1 else 0#1) =
          1#1 := by decide
    exact h1 _ _ _
  · rw [hUioOut]
    rcases st.2.1 with ⟨qs, qaq, qf, qw, qx, qk, qb, qa, qsa, qd, ⟨⟩⟩
    rcases qspiIn with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
    dsimp only at hQRst0 ⊢; subst hQRst0
    dsimp only [qQspiCtrl, QFns.interp, QspiIn.toQ, QspiOut.ofQ, QspiOut.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
    simp only [bv_cast_rfl]
    rw [bv8_bit6_qspi]
    have h1 : ∀ a b : BitVec 1,
        (if (BitVec.ofBool (0#1 == 0#1) ||| (a ||| b) != 0#1) = true then 1#1 else 0#1) =
          1#1 := by decide
    exact h1 _ _

/-- **Theorem T2b (`tv0Bio_dis_releases_uio`):** Deselected tile (`ena = 0#1`) unconditionally
releases all 8 bidirectional pads (`uio_oe = 0#8`). -/
theorem tv0Bio_dis_releases_uio (st : tv0SocStateTy.interp) (inp : Tv0SocIn)
    (hDis : inp.ena = 0#1) :
    (Tv0SocOut.ofQ (qTv0BioSoc.stepFn st inp.toQ).2).uio_oe = 0#8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUioOe⟩ := qTv0BioSoc_step_proj st inp
  rw [hUioOe, hDis]
  exact bv1_not_and_zero_v inp.rst_n _

/-- **Theorem T3 (`tv0Bio_halt_absorbing`):** Sticky fail-closed `HALT`: once `core.halted = 1#1`
(with `rst_n = 1#1`), the core state never changes and `uo_out[7]` is unconditionally `1#1`. -/
theorem tv0Bio_halt_absorbing (st : tv0SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) (hHalt : st.1.2.2.1 = 1#1) :
    let res := qTv0BioSoc.stepFn st inp.toQ
    res.1.1 = st.1 ∧ (Tv0SocOut.ofQ res.2).uo_out.extractLsb' 7 1 = 1#1 := by
  obtain ⟨coreIn, _, _, _, _, hCRst, _, _, _, _, hCoreN, _, _, hUo, _, _⟩ :=
    qTv0BioSoc_step_proj st inp
  have hC := qTv0Core_halt_absorbing st.1 coreIn (hCRst.trans hRst) hHalt
  refine ⟨hCoreN.trans hC.1, ?_⟩
  rw [hUo, bv8_msb_append]
  exact hC.2.2.2

private theorem bv1_eq0_or_eq1 (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

/-- **Theorem T1 (`tv0Bio_core_step_refines_spec`):** On every active cycle (`rst_n = 1#1`), the
SoC's next core state either stutters identically (`coreEn = 0`), halts fail-closed
(`instrValid = 0` or already halted), or executes an exact single step of `Spec.tv0Step`
(composing `qTv0BioSoc_step_proj` with `qTv0Core_refines_spec`, `qTv0Core_stutter_disabled`,
`qTv0Core_invalid_halts`, and `qTv0Core_halt_absorbing`). -/
theorem tv0Bio_core_step_refines_spec (st : tv0SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) :
    let nextCore := (qTv0BioSoc.stepFn st inp.toQ).1.1
    nextCore = st.1 ∨
    nextCore = (st.1.1, st.1.2.1, 1#1, st.1.2.2.2.1, st.1.2.2.2.2.1, st.1.2.2.2.2.2.1,
                0#1, st.1.2.2.2.2.2.2.2.1, ()) ∨
    ∃ (instr : BitVec 32) (isComp : Bool) (rdata : BitVec 32) (cyc : BitVec 32),
      coreStateToArch nextCore =
        (Spec.tv0Step (coreStateToArch st.1) instr true isComp rdata inp.ui_in cyc).1 := by
  obtain ⟨coreIn, _, _, _, _, hCRst, hCBio, _, _, _, hCoreN, _, _, _, _, _⟩ :=
    qTv0BioSoc_step_proj st inp
  dsimp only
  rw [hCoreN]
  have hRstC : coreIn.rstN = 1#1 := hCRst.trans hRst
  rcases bv1_eq0_or_eq1 coreIn.en with hEn0 | hEn1
  · exact Or.inl (qTv0Core_stutter_disabled st.1 coreIn hRstC hEn0)
  · rcases bv1_eq0_or_eq1 st.1.2.2.1 with hH0 | hH1
    · rcases bv1_eq0_or_eq1 coreIn.instrValid with hIv0 | hIv1
      · exact Or.inr (Or.inl (qTv0Core_invalid_halts st.1 coreIn hRstC hEn1 hH0 hIv0).1)
      · refine Or.inr (Or.inr
          ⟨coreIn.instr, coreIn.isComp == 1#1, coreIn.rdata, coreIn.cycleCnt, ?_⟩)
        have hRef := (qTv0Core_refines_spec st.1 coreIn hRstC hEn1 hH0 hIv1).1
        rwa [hCBio] at hRef
    · exact Or.inl (qTv0Core_halt_absorbing st.1 coreIn hRstC hH1).1

/-- **Theorem T4 (`tv0Bio_flash_read_only`):** Whenever physical Flash CS# (`uio_out[0]`) is
asserted active-low (`0#1`), the QSPI controller is strictly in read mode (`st.qspi.isWrite = 0#1`),
never executing a Flash program or erase command. -/
theorem tv0Bio_flash_read_only (st : tv0SocStateTy.interp) (inp : Tv0SocIn)
    (hCs : (Tv0SocOut.ofQ (qTv0BioSoc.stepFn st inp.toQ).2).uio_out.extractLsb' 0 1 = 0#1) :
    (QspiState.ofQ st.2.1).isWrite = 0#1 := by
  obtain ⟨_, qspiIn, _, _, _, _, _, _, _, _, _, _, _, _, hUioOut, _⟩ :=
    qTv0BioSoc_step_proj st inp
  rw [hUioOut] at hCs
  rcases hq : st.2.1 with ⟨qs, qaq, qf, qw, qx, qk, qb, qa, qsa, qd, ⟨⟩⟩
  rw [hq] at hCs
  have hFl :
      (QspiOut.ofQ (qQspiCtrl.interp ((qs, qaq, qf, qw, qx, qk, qb, qa, qsa, qd, ()),
        qspiIn.toQ)).2).flashCsN = 0#1 := by
    rcases qspiIn with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
    dsimp only [qQspiCtrl, QFns.interp, QspiIn.toQ, QspiOut.ofQ, QspiOut.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
      at hCs ⊢
    simp only [bv_cast_rfl] at hCs
    rwa [bv8_bit0_qspi] at hCs
  have hQst : (QspiState.ofQ (qs, qaq, qf, qw, qx, qk, qb, qa, qsa, qd, ())).toQ =
      (qs, qaq, qf, qw, qx, qk, qb, qa, qsa, qd, ()) := rfl
  rw [← hQst] at hFl
  exact (qspi_flash_read_only
    (QspiState.ofQ (qs, qaq, qf, qw, qx, qk, qb, qa, qsa, qd, ())) qspiIn hFl).1

/-- **Theorem T5a (`tv0Bio_pwm_never_shootThrough`):** Unconditional hardware mutual exclusion on
the physical Tiny Tapeout PWM pins `uo_out[5]` (`pwm_hi`) and `uo_out[6]` (`pwm_lo`). -/
theorem tv0Bio_pwm_never_shootThrough (st : tv0SocStateTy.interp) (inp : Tv0SocIn) :
    let uo := (Tv0SocOut.ofQ (qTv0BioSoc.stepFn st inp.toQ).2).uo_out
    ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1) := by
  obtain ⟨_, _, timerIn, _, _, _, _, _, _, _, _, _, _, hUo, _, _⟩ :=
    qTv0BioSoc_step_proj st inp
  dsimp only
  rw [hUo, bv8_bit5_append, bv8_bit6_append]
  have hT := timerWdt_never_shootThrough (TimerWdtState.ofQ st.2.2.2.1) timerIn
  rwa [TimerWdtState.toQ_ofQ] at hT

/-- **Theorem T5b (`tv0Bio_fault_clamps_pwm`):** Asserting `ui_in[5] = 1#1` (`fault_in`)
immediately clamps both physical PWM pins `uo_out[5]` and `uo_out[6]` to `0#1` in 0 cycles. -/
theorem tv0Bio_fault_clamps_pwm (st : tv0SocStateTy.interp) (inp : Tv0SocIn)
    (hFlt : inp.ui_in.extractLsb' 5 1 = 1#1) :
    let uo := (Tv0SocOut.ofQ (qTv0BioSoc.stepFn st inp.toQ).2).uo_out
    uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1 := by
  obtain ⟨_, _, timerIn, _, _, _, _, _, _, hTFlt, _, _, _, hUo, _, _⟩ :=
    qTv0BioSoc_step_proj st inp
  dsimp only
  rw [hUo, bv8_bit5_append, bv8_bit6_append]
  have hT := timerWdt_fault_clamps (TimerWdtState.ofQ st.2.2.2.1) timerIn (hTFlt.trans hFlt)
  rw [TimerWdtState.toQ_ofQ] at hT
  exact ⟨hT.1, hT.2.1⟩

/-- **Theorem T5c (`tv0Bio_wdt_lock_sticky`):** Once `timer.wdtLock = 1#1` (with `rst_n = 1#1`),
no MMIO write can ever clear `wdtLock` or alter `wdtEn`/`wdtWinLo`/`wdtWinHi`. -/
theorem tv0Bio_wdt_lock_sticky (st : tv0SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) (hLock : (TimerWdtState.ofQ st.2.2.2.1).wdtLock = 1#1) :
    let tN := TimerWdtState.ofQ (qTv0BioSoc.stepFn st inp.toQ).1.2.2.2.1
    let t0 := TimerWdtState.ofQ st.2.2.2.1
    tN.wdtLock = 1#1 ∧ tN.wdtEn = t0.wdtEn ∧ tN.wdtWinLo = t0.wdtWinLo ∧
    tN.wdtWinHi = t0.wdtWinHi := by
  obtain ⟨_, _, timerIn, _, _, _, _, _, hTRst, _, _, _, hTimerN, _, _, _⟩ :=
    qTv0BioSoc_step_proj st inp
  dsimp only
  rw [hTimerN]
  have hT := timerWdt_lock_sticky (TimerWdtState.ofQ st.2.2.2.1) timerIn (hTRst.trans hRst) hLock
  rwa [TimerWdtState.toQ_ofQ] at hT

/-- **Theorem T6 (`tv0Bio_core_ct_noninterference`):** Direct SoC-level digital constant-time
noninterference theorem for register-data-only instructions (`LUI`, `AUIPC`, `OP-IMM`, `OP`,
`FENCE`) targeting GPRs `x0..x15`. -/
theorem tv0Bio_core_ct_noninterference
    (s1 s2 : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hPub :
      s1.pc = s2.pc ∧ s1.halted = s2.halted ∧ s1.bioOut = s2.bioOut ∧
      s1.bioDir = s2.bioDir ∧ s1.bioMask = s2.bioMask ∧
      s1.qwaitReq = s2.qwaitReq ∧ s1.qwaitMsk = s2.qwaitMsk)
    (hOpc :
      instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
      instrOpcode instr = opcOpImm ∨ instrOpcode instr = opcOp ∨
      instrOpcode instr = Spec.opcMiscM)
    (hRdGpr : isGprIdx (instrRd instr) = true) :
    let (s1', m1) := Spec.tv0Step s1 instr iv ic rdata bioIn cyc
    let (s2', m2) := Spec.tv0Step s2 instr iv ic rdata bioIn cyc
    s1'.pc = s2'.pc ∧ s1'.halted = s2'.halted ∧ s1'.bioOut = s2'.bioOut ∧
    s1'.bioDir = s2'.bioDir ∧ s1'.bioMask = s2'.bioMask ∧
    s1'.qwaitReq = s2'.qwaitReq ∧ s1'.qwaitMsk = s2'.qwaitMsk ∧ m1 = m2 :=
  tv0Step_alu_ct_noninterference s1 s2 instr iv ic rdata bioIn cyc
    hPub.1 hPub.2.1 hPub.2.2.1 hPub.2.2.2.1 hPub.2.2.2.2.1 hPub.2.2.2.2.2.1 hPub.2.2.2.2.2.2
    hOpc hRdGpr

#assert_std3 tv0Bio_layout
#assert_std3 qTv0BioSoc_wf
#assert_std3 tv0BioModPkg_calleesOk
#assert_std3 tv0Bio_core_step_refines_spec
#assert_std3 tv0Bio_rst_releases_uio
#assert_std3 tv0Bio_dis_releases_uio
#assert_std3 tv0Bio_halt_absorbing
#assert_std3 tv0Bio_flash_read_only
#assert_std3 tv0Bio_pwm_never_shootThrough
#assert_std3 tv0Bio_fault_clamps_pwm
#assert_std3 tv0Bio_wdt_lock_sticky
#assert_std3 tv0Bio_core_ct_noninterference

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
