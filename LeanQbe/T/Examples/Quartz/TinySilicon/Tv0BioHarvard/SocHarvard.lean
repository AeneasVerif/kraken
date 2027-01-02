/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardDefs
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Top-Level SoC (`SocHarvard`)

Re-exports `SocHarvardDefs` and defines the single-call acyclic-DAG SoC body
(`qTv0BioHarvardSocBody`), modular `W2AG` packages, Verilog-2001+ICG+SRAM emitter, and
`#assert_std3` safety/coherence proofs.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.PeriphsHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.MixedSigHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel

@[expose] public section

/-- Factored `effUioBioEn` & `pinQspiIn` boot-port pinmux helper (`rfl`-transparent). -/
@[reducible] def qSocBootPortMux {var fn}
    (bootPort : QExpr var fn (.bits 2)) (uioBioEn uiIn uioIn : QExpr var fn (.bits 8))
    (warmRstN cs0 cs1 cs2 : QExpr var fn .bool) :
    QEExpr var fn (.pair (.bits 8) (.bits 8)) :=
  (quartz|
    let bp := $bootPort; let be := $uioBioEn; let uio := $uioIn
    let qspiInMode1 :=
      ((((((0#2 ++ uio[3]) ++ uio[2]) ++ 0#1) ++ uio[1]) ++ uio[0]) ++ 0#1)
    let qspiInMode2 := ((0#5 ++ $uiIn[0]) ++ 0#2)
    let isStockBoot := !(bp[0] ^^^ bp[1])
    let qspiCs1Idle := (!$warmRstN) || $cs0 || (!$cs1)
    let qspiCs2Idle := (!$warmRstN) || $cs0 || $cs1 || (!$cs2)
    let stockEffBioEn := ((be[7] && qspiCs2Idle) ++ (be[6] && qspiCs1Idle)) ++ 0#6
    let eff := if bp == 3#2 then 0#8 else if bp == 0#2 then stockEffBioEn
               else if bp == 1#2 then (be &&& 0xF0#8) else be
    let pq := if isStockBoot then uio else if bp == 1#2 then qspiInMode1 else qspiInMode2
    (eff, pq))

/-- Factored big-endian QSPI shift-register unpack + lane replication (`rfl`-transparent). -/
@[reducible] def qSocQspiRxUnpack {var fn} (q : QExpr var fn QspiHarvardState.qtype) :
    QEExpr var fn (.pair (.bits 32) (.bits 32)) :=
  (quartz|
    let q := $q
    let b := q.dataReg[7:0]
    let h := q.dataReg[7:0] ++ q.dataReg[15:8]
    let w := (((q.dataReg[7:0] ++ q.dataReg[15:8]) ++ q.dataReg[23:16]) ++ q.dataReg[31:24])
    let rdata := if q.xferSize == 0#2 then (0#24 ++ b)
                 else if q.xferSize == 1#2 then (0#16 ++ h) else w
    let dload := if q.xferSize == 0#2 then (((b ++ b) ++ b) ++ b)
                 else if q.xferSize == 1#2 then (h ++ h) else w
    (rdata, dload))

/-- Factored narrow-24b MMIO readback + `IO_CFG` high-nibble helper (`rfl`-transparent). -/
@[reducible] def qSocMmioReadPre {var fn}
    (st : QExpr var fn tv0HarvardSocStateTy)
    (uartTxReadyPre uartRxValidPre syncRstN qEarlyRestartEn qRawCsHold qRxLate qspiBusyPre :
      QExpr var fn .bool)
    (extiTrig : QExpr var fn (.bits 8)) (pinCfg24 : QExpr var fn (.bits 24)) :
    QEExpr var fn (.pair (.bits 4) (.bits 24)) :=
  (quartz|
    let st := $st
    let uartStat12 :=
      (((($uartTxReadyPre ++ st.uart.rxOverrun) ++ st.uart.cnt) ++
        $uartRxValidPre) ++ st.uart.fifo0)
    let wfeStat7 :=
      (((st.wfe.deadlineMissed ++ 0#1) ++ st.wfe.wakeCause) ++ ($syncRstN && st.wfe.sleepQ))
    let qcCfg14 :=
      (((($qEarlyRestartEn ++ $qRawCsHold) ++ $qRxLate) ++ $qspiBusyPre) ++ st.cacheCfg) ++
        st.qspiCfg[5:0]
    let exti16 := $extiTrig ++ st.extiPend
    let dacCfg16 :=
      ((((st.mixed.dac.outQ ++ 0#2) ++ st.mixed.dac.en) ++
        st.mixed.dac.mode) ++ st.mixed.dac.level)
    let adcCfgRes24 :=
      (((((((st.mixed.adc.pinSel ++ st.mixed.adc.winSel) ++ st.mixed.adc.divSel) ++
        st.mixed.adc.fbOut) ++ st.mixed.adc.done) ++
        (st.mixed.adc.state != 0#2)) ++ 0#3) ++ st.mixed.adc.res)
    let mmioLo24 :=
      (if st.mmioOffQ[3:1] == 0#3 then (0#12 ++ uartStat12) else 0#24) |||
      (if st.mmioOffQ == 4#4 then (0#17 ++ wfeStat7) else 0#24) |||
      (if st.mmioOffQ == 8#4 then (0#10 ++ qcCfg14) else 0#24) |||
      (if st.mmioOffQ == 9#4 then $pinCfg24 else 0#24) |||
      (if st.mmioOffQ == 12#4 then (0#8 ++ dacCfg16) else 0#24) |||
      (if st.mmioOffQ == 13#4 then adcCfgRes24 else 0#24) |||
      (if st.mmioOffQ == 14#4 then (0#8 ++ exti16) else 0#24)
    let pinCfgHi4 := if st.mmioOffQ == 9#4 then
      ((st.pinmux.bioHiEn ++ st.pinmux.edgeSrcUio) ++ (st.pinmux.uioWakeEn ++ st.pinmux.uioIrqEn))
      else 0#4
    (pinCfgHi4, mmioLo24))

/-- Factored reset-muxed `tv0HarvardSocStateTy` + `Tv0HarvardSocOut` packer (`rfl`-transparent). -/
@[reducible] def qSocFinishStep {var fn}
    (useClkEnMux p12AonLatchHold : Bool)
    (st : QExpr var fn tv0HarvardSocStateTy) (inp : QExpr var fn Tv0HarvardSocIn.qtype)
    (rstSyncQ clkEnEff : QExpr var fn .bool)
    (wfeN : QExpr var fn WfePatState.qtype) (timerN : QExpr var fn TimerWdtOnlyState.qtype)
    (rstSyncTopRawN : QExpr var fn (.bits 2)) (coreRawN : QExpr var fn tv0CoreHarvardStateTy)
    (mulRawN : QExpr var fn MulDiv8State.qtype) (qspiRawN : QExpr var fn QspiHarvardState.qtype)
    (uartRawN : QExpr var fn UartFifo12State.qtype) (irqRawN : QExpr var fn IrqSdtrigState.qtype)
    (pinmuxRawN : QExpr var fn PinmuxState.qtype)
    (icRawN : QExpr var fn ICacheHarvardState.qtype)
    (fbufRawN : QExpr var fn FetchBufState.qtype) (fsmRawN : QExpr var fn (.bits 3))
    (irStradRawN : QExpr var fn .bool) (mmioOffRawN : QExpr var fn (.bits 4))
    (irWordHiRawN : QExpr var fn (.bits 30)) (irIsCompRawN irValidRawN : QExpr var fn .bool)
    (uartBaudRawN : QExpr var fn (.bits 12)) (uartLbRawN : QExpr var fn .bool)
    (qspiCfgRawN : QExpr var fn (.bits 9)) (cacheCfgRawN : QExpr var fn (.bits 4))
    (extiPendRawN : QExpr var fn (.bits 8)) (mixedRawN : QExpr var fn mixedSigStateTy)
    (pinmuxOut : QExpr var fn PinmuxOut.qtype) (icOut : QExpr var fn ICacheHarvardOut.qtype) :
    QEExpr var fn (.pair tv0HarvardSocStateTy Tv0HarvardSocOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp; let rstSyncQ := $rstSyncQ; let clkEnEff := $clkEnEff
    let wfeN := $wfeN; let timerN := $timerN; let rstSyncTopRawN := $rstSyncTopRawN
    let coreRawN := $coreRawN; let mulRawN := $mulRawN; let qspiRawN := $qspiRawN
    let uartRawN := $uartRawN; let irqRawN := $irqRawN; let pinmuxRawN := $pinmuxRawN
    let icRawN := $icRawN; let fbufRawN := $fbufRawN; let fsmRawN := $fsmRawN
    let irStradRawN := $irStradRawN; let mmioOffRawN := $mmioOffRawN
    let irWordHiRawN := $irWordHiRawN; let irIsCompRawN := $irIsCompRawN
    let irValidRawN := $irValidRawN; let uartBaudRawN := $uartBaudRawN
    let uartLbRawN := $uartLbRawN; let qspiCfgRawN := $qspiCfgRawN
    let cacheCfgRawN := $cacheCfgRawN; let extiPendRawN := $extiPendRawN
    let mixedRawN := $mixedRawN; let pinmuxOut := $pinmuxOut; let icOut := $icOut
    let wfeRstLit : WfePatState.qtype :=
      { rstSync := 0#3, sleepQ := 0#1, clkEnQ := 1#1, wakeTimerEn := 0#1
      , wakeTarget := 0#24, deadlinePeriod := 0#20, deadlineMissed := 0#1
      , wakePinMask := 0#8, uiSync1 := 0x1A#8, uiSync2 := 0x1A#8, uiPrev := 0x1A#8
      , uioLowSync1 := 0#8, uioLowSync2 := 0#8, wakeCause := 0#4 }
    let timerRstLit : TimerWdtOnlyState.qtype :=
      { cntHi := 0#16, cntLo := 0#16, loWrapQ := 0#1, wdtCnt := 0#16
      , wdtEn := 0#1, wdtLock := 0#1, wdtWinLo := 0#8, wdtWinHi := 0xFF#8
      , wdtTripped := 0#1 }
    let wfeRstBase : WfePatState.qtype :=
      if rstSyncQ then wfeN else wfeRstLit
    let timerRstBase : TimerWdtOnlyState.qtype :=
      if rstSyncQ then timerN else timerRstLit
    let wfeRstN : WfePatState.qtype :=
      $(match p12AonLatchHold with
        | true => (quartz|
          { wfeRstBase with
            wakeTimerEn    := if rstSyncQ then wfeN.wakeTimerEn    else st.wfe.wakeTimerEn
          , deadlinePeriod := if rstSyncQ then wfeN.deadlinePeriod else st.wfe.deadlinePeriod
          , wakePinMask    := if rstSyncQ then wfeN.wakePinMask    else st.wfe.wakePinMask })
        | false => (quartz| wfeRstBase))
    let timerRstN : TimerWdtOnlyState.qtype :=
      $(match p12AonLatchHold with
        | true => (quartz|
          { timerRstBase with
            wdtWinLo := if rstSyncQ then timerN.wdtWinLo else st.timer.wdtWinLo
          , wdtWinHi := if rstSyncQ then timerN.wdtWinHi else st.timer.wdtWinHi })
        | false => (quartz| timerRstBase))
    let stNext : tv0HarvardSocStateTy :=
      $(match useClkEnMux with
        | true => (quartz|
          let rn := inp.rst_n
          let coreRstLit : tv0CoreHarvardStateTy := const(coreHarvardStateReset)
          let mulRstLit  : MulDiv8State.qtype := const(QType.default MulDiv8State.qtype)
          let qspiRstLit : QspiHarvardState.qtype :=
            { state := 8#4, flashActQ := 0#1, psramActQ := 0#1, rawActQ := 0#1
            , rawCs2Q := 0#1, rawCpolQ := 0#1, rawCphaQ := 0#1, rxSampQ := 0#1
            , isWrite := 0#1, useQuad := 0#1, xferSize := 0#2, sck := 0#1
            , sckOutQ := 0#1, cs0ActQ := 0#1, cs1ActQ := 0#1, cs2ActQ := 0#1
            , divPhase := 0#1, cnt := 3#5, isBurst32 := 0#1, wordIdx := 0#5
            , addrReg := 0#24, dataReg := 0#32, cemCnt := 0#8 }
          let uartRstLit : UartFifo12State.qtype :=
            { txBusy := 0#1, txDiv := 0#12, txBit := 0#4, txShift := 0x1FF#9
            , rxPrev := 1#1, rxBusy := 0#1, rxDiv := 0#12, rxBit := 0#4
            , rxShift := 0#8, fifo0 := 0#8, cnt := 0#1, rxOverrun := 0#1 }
          let irqRstLit : IrqSdtrigState.qtype := const(QType.default IrqSdtrigState.qtype)
          let pinRstLit : PinmuxState.qtype :=
            { bootPort := 0#2, bootSampled := 0#1, bootReady := 0#1, uoFunc := 0#2
            , uartRxSel := 3#3, faultInSel := 5#3, uioBioEn := 0#8, bioInSrc := 0#1
            , ioLock := 0#1, adcFbEn := 0#1, dacPwmEn := 0#1, bio9En := 0#1
            , uioIrqEn := 0#1, uioWakeEn := 0#1, edgeSrcUio := 0#1, bioHiEn := 0#1 }
          let icRstLit : ICacheHarvardState.qtype := const(QType.default ICacheHarvardState.qtype)
          let fbRstLit : FetchBufState.qtype := { hi16 := 0#16, valid := 0#1, pend := 0#1 }
          let mixRstLit : mixedSigStateTy :=
            { dac := { en := 0#1, mode := 0#2, level := 0#10, acc := 0#10, outQ := 0#1 }
            , adc := { state := 0#2, divSel := 0#1, winSel := 0#1, pinSel := 2#3
                     , done := 0#1, fbOut := 0#1, res := 0#13 } }
          { wfe := if !rn then wfeRstLit else wfeRstN
          , timer := if !rn then timerRstLit else timerRstN
          , rstSyncTop := if !rn then 0#2 else rstSyncTopRawN
          , core := if !rn then coreRstLit else if clkEnEff then coreRawN else st.core
          , mul := if !rn then mulRstLit else if clkEnEff then mulRawN else st.mul
          , qspi := if !rn then qspiRstLit else if clkEnEff then qspiRawN else st.qspi
          , uart := if !rn then uartRstLit else if clkEnEff then uartRawN else st.uart
          , irq := if !rn then irqRstLit else if clkEnEff then irqRawN else st.irq
          , pinmux := if !rn then pinRstLit else if clkEnEff then pinmuxRawN else st.pinmux
          , icache := if !rn then icRstLit else if clkEnEff then icRawN else st.icache
          , fbuf := if !rn then fbRstLit else if clkEnEff then fbufRawN else st.fbuf
          , fsm := if !rn then 0#3 else if clkEnEff then fsmRawN else st.fsm
          , irStrad := if !rn then 0#1 else if clkEnEff then irStradRawN else st.irStrad
          , mmioOffQ := if !rn then 0#4 else if clkEnEff then mmioOffRawN else st.mmioOffQ
          , irWordHi := if !rn then 0#30 else if clkEnEff then irWordHiRawN else st.irWordHi
          , irIsComp := if !rn then 0#1 else if clkEnEff then irIsCompRawN else st.irIsComp
          , irValid := if !rn then 0#1 else if clkEnEff then irValidRawN else st.irValid
          , uartBaud := if !rn then 0x008#12 else if clkEnEff then uartBaudRawN else st.uartBaud
          , uartLoopback := if !rn then 0#1 else if clkEnEff then uartLbRawN else st.uartLoopback
          , qspiCfg := if !rn then 2#9 else if clkEnEff then qspiCfgRawN else st.qspiCfg
          , cacheCfg := if !rn then 0#4 else if clkEnEff then cacheCfgRawN else st.cacheCfg
          , extiPend := if !rn then 0#8 else if clkEnEff then extiPendRawN else st.extiPend
          , mixed := if !rn then mixRstLit else if clkEnEff then mixedRawN else st.mixed
          : tv0HarvardSocStateTy })
        | false => (quartz|
          { wfe := wfeRstN, timer := timerRstN, rstSyncTop := rstSyncTopRawN
          , core := coreRawN, mul := mulRawN, qspi := qspiRawN
          , uart := uartRawN, irq := irqRawN, pinmux := pinmuxRawN, icache := icRawN
          , fbuf := fbufRawN, fsm := fsmRawN, irStrad := irStradRawN, mmioOffQ := mmioOffRawN
          , irWordHi := irWordHiRawN, irIsComp := irIsCompRawN, irValid := irValidRawN
          , uartBaud := uartBaudRawN, uartLoopback := uartLbRawN, qspiCfg := qspiCfgRawN
          , cacheCfg := cacheCfgRawN, extiPend := extiPendRawN
          , mixed := mixedRawN : tv0HarvardSocStateTy }))
    let out : Tv0HarvardSocOut.qtype :=
      { clk_en := clkEnEff, uo_out := pinmuxOut.uoOut
      , uio_out := if rstSyncQ then pinmuxOut.uioOut else 0#8
      , uio_oe  := if rstSyncQ then pinmuxOut.uioOe  else 0#8
      , sram_men := rstSyncQ && icOut.sramMen
      , sram_wen := rstSyncQ && icOut.sramWen
      , sram_ren := rstSyncQ && icOut.sramRen
      , sram_addr := icOut.sramAddr, sram_din := icOut.sramDin
      , sram_bm := icOut.sramBm, sram_dly := icOut.sramDly, sram_bist_en := icOut.sramBistEn
      , sram_bist_men := icOut.sramBistMen, sram_bist_wen := icOut.sramBistWen
      , sram_bist_ren := icOut.sramBistRen }
    (stNext, out))

/-! ## 2. Single-Call Acyclic-DAG Compositional Quartz SoC Body (`qTv0BioHarvardSocBody`) -/

/-- Single-cycle compositional SoC step body wiring ALL 12 formally verified submodules in a
**strictly acyclic single-call DAG** (each submodule called **EXACTLY ONCE**) with 1-ICG dual-bank
clock gating, Core-shared `qHcAdder36Cin` (`M8Slim`), and unified `Split 1K` SRAM boundary pins. -/
def qTv0BioHarvardSocBody {var fn}
    (arg : var (.pair tv0HarvardSocStateTy Tv0HarvardSocIn.qtype))
    (rvcFn : fn (.bits 16) RvcOut.qtype) (mulPreFn : fn MulDiv8State.qtype MulAddReqBundle.qtype)
    (coreFn : fn (.pair tv0CoreHarvardStateTy (.pair Tv0CoreHarvardIn.qtype CoreMulAddIn.qtype))
                 (.pair tv0CoreHarvardStateTy (.pair Tv0CoreHarvardOut.qtype
                   (.pair (.bits 36) (.pair .bool
                     (.pair (.bits 32) (.pair (.bits 32)
                       (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))))))))
    (mulPostFn : fn (.pair MulDiv8State.qtype MulDivSharedIn.qtype)
                    (.pair MulDiv8State.qtype MulDivOut.qtype))
    (qspiFn : fn (.pair QspiHarvardState.qtype QspiHarvardIn.qtype)
                 (.pair QspiHarvardState.qtype QspiHarvardOut.qtype))
    (uartFn : fn (.pair UartFifo12State.qtype UartFifo12In.qtype)
                 (.pair UartFifo12State.qtype UartFifo12Out.qtype))
    (irqFn : fn (.pair IrqSdtrigState.qtype IrqSdtrigIn.qtype)
                (.pair IrqSdtrigState.qtype IrqSdtrigOut.qtype))
    (pinmuxFn : fn (.pair PinmuxState.qtype PinmuxIn.qtype)
                   (.pair PinmuxState.qtype PinmuxOut.qtype))
    (icacheFn : fn (.pair ICacheHarvardState.qtype ICacheHarvardIn.qtype)
                   (.pair ICacheHarvardState.qtype ICacheHarvardOut.qtype))
    (timerFn : fn (.pair TimerWdtOnlyState.qtype TimerWdtOnlyIn.qtype)
                  (.pair TimerWdtOnlyState.qtype TimerWdtOnlyOut.qtype))
    (wfeFn : fn (.pair WfePatState.qtype WfePatIn.qtype) (.pair WfePatState.qtype WfePatOut.qtype))
    (mixedFn : fn (.pair mixedSigStateTy MixedSigIn.qtype)
                  (.pair mixedSigStateTy MixedSigOut.qtype))
    (useClkEnMux : Bool := true)
    (pipeBody : QExpr var fn SocPipeNextIn.qtype → QEExpr var fn SocPipeNextOut.qtype :=
      qSocPipeNextBody)
    (p12AonLatchHold : Bool := true) :
    QEExpr var fn (.pair tv0HarvardSocStateTy Tv0HarvardSocOut.qtype) :=
  (quartz|
    let st := arg.1; let inp := arg.2; let ena := inp.ena
    -- B2 registered 2-FF top reset sync (`rstSyncQ = st.rstSyncTop[1]`); interior `u_step` sees
    -- `rstN = 1#1` so `rst_n` constant-folds completely out of all 12 submodules!
    let rstSyncQ := st.rstSyncTop[1]
    let rstN := 1#1
    let rstDone := st.wfe.rstSync[2]; let syncRstN := rstDone
    let warmRstN := !st.timer.wdtTripped; let mainAwake := st.wfe.clkEnQ
    let coreHalted := st.core.halted
    let activeCpu := $(qSocActiveCpu (quartz| rstN) (quartz| ena) (quartz| rstDone)
      (quartz| st.timer.wdtTripped) (quartz| mainAwake) (quartz| coreHalted))
    -- 1. Registered pinmux input routing & 2-FF AON `ui_in` + inverted AON `uio_in` (R5 HIGH-2!)
    let uiSync2 := st.wfe.uiSync2; let uioLowSync2 := st.wfe.uioLowSync2
    let uioSync2 := ~~~uioLowSync2
    let pinFaultIn := $(qMux8Bit (quartz| uiSync2) (quartz| st.pinmux.faultInSel))
    let pinUartRx  := $(qMux8Bit (quartz| uiSync2) (quartz| st.pinmux.uartRxSel))
    let pinBioIn   := if st.pinmux.bioInSrc then uioSync2 else uiSync2
    let bpTup := $(qSocBootPortMux (quartz| st.pinmux.bootPort) (quartz| st.pinmux.uioBioEn)
      (quartz| inp.ui_in) (quartz| inp.uio_in) (quartz| warmRstN)
      (quartz| st.qspi.cs0ActQ) (quartz| st.qspi.cs1ActQ) (quartz| st.qspi.cs2ActQ))
    let effUioBioEn := bpTup.1; let pinQspiIn := bpTup.2
    let extiMask := effUioBioEn &&& st.core.bioMask; let extiTrig := uioLowSync2 &&& extiMask
    let pinCfg24 :=
      ((((((((((st.pinmux.bio9En ++ st.pinmux.dacPwmEn) ++ st.pinmux.adcFbEn) ++
        st.pinmux.bootPort) ++ st.pinmux.ioLock) ++ st.pinmux.bioInSrc) ++ st.pinmux.uioBioEn) ++
        st.pinmux.faultInSel) ++ st.pinmux.uartRxSel) ++ 0#1) ++ st.pinmux.uoFunc)
    -- 2. Pipeline FSM state decode (0=FETCH..7=FAST_ST)
    let isFetch := st.fsm == 0#3; let isSramW := st.fsm == 1#3; let isExec := st.fsm == 2#3
    let isMulWait := st.fsm == 3#3; let isMemWait := st.fsm == 4#3; let isDReadW := st.fsm == 5#3
    let isMmioRd := st.fsm == 6#3; let isFastSt := st.fsm == 7#3
    -- 3. Unpack config & registered peripheral pre-readbacks (zero duplicate submodule calls!)
    let qQuadEn := st.qspiCfg[0]; let qSlowDiv := st.qspiCfg[1]; let qRawEn := st.qspiCfg[2]
    let qRawCs2 := st.qspiCfg[3]; let qRawCpol := st.qspiCfg[4]; let qRawCpha := st.qspiCfg[5]
    let qRxLate := st.qspiCfg[6]; let qRawCsHold := st.qspiCfg[7]; let qEarlyRestartEn :=
      st.qspiCfg[8]
    let icMode := st.cacheCfg[1:0]
    let icFreeze := st.cacheCfg[2]; let prefDis := st.cacheCfg[3]
    let corePcFull := (0#11 ++ st.core.pcHi) ++ 0#1; let curPcHalf := st.core.pcHi[0]
    let seqHalf := curPcHalf ^^^ st.irIsComp; let seqSameW := (!curPcHalf) && st.irIsComp
    let timerCycleCnt := st.timer.cntHi ++ st.timer.cntLo
    let irWordFull := st.irWordHi ++ (st.irValid ++ st.irValid)
    -- M16_LATE_WARMRST: prune unconditionally redundant early `warmRstN` gates (pushed strictly to
    -- late reset muxes & activeCpu, breaking the 43-stage `wdtTripped` funnel!)
    let uartRxValidPre := st.uart.cnt
    let uartTxReadyPre := !st.uart.txBusy
    let edgeCur := if st.pinmux.edgeSrcUio then uioSync2 else uiSync2
    let qwaitHold :=
      $(qSocQwaitHold (quartz| st.core.qwaitReq) (quartz| st.core.qwaitMsk)
          (quartz| st.timer.cntLo[7:0]) (quartz| uartTxReadyPre) (quartz| uartRxValidPre)
          (quartz| edgeCur) (quartz| st.wfe.uiPrev) (quartz| st.wfe.wakePinMask)
          (quartz| uioLowSync2) (quartz| extiMask) (quartz| st.wfe.wakeCause[0]))
    -- Registered QSPI state outputs (`qspiReadyPre`/`qspiDoneState`/`qspiStreamHoldPre` keep
    -- `warmRstN`!)
    let qspiReadyPre     := warmRstN && (st.qspi.state == 0#4)
    let qspiStreamHoldPre := warmRstN && (st.qspi.state == 10#4)
    let qspiBusyPre      := st.qspi.isWrite || ((st.qspi.state == 8#4) && st.qspi.rawActQ)
    let qspiDoneState    := warmRstN && (st.qspi.state == 6#4)
    let qspiCommitState  := warmRstN && ((st.qspi.state == 6#4) || (st.qspi.state == 11#4))
    let qspiWordValidPre := qspiCommitState && (!st.qspi.isWrite) && (!st.qspi.rawActQ)
    let qspiRespDonePre  := qspiDoneState && ((!st.qspi.isBurst32) || (st.qspi.wordIdx == 31#5))
    let qspiRxTup := $(qSocQspiRxUnpack (quartz| st.qspi))
    let qspiRdataPre := qspiRxTup.1; let qspiDataLoadPre := qspiRxTup.2
    -- Registered MulDiv done flag (M16: `activeCpu` already gates `coreCommit` when
    -- `wdtTripped=1`!)
    let mulDonePre := st.mul.busy && (st.mul.cnt == 0#6)
    -- Registered IRQ / CSR readback & pre-fetch trap evaluation (M16: `activeCpu` gates
    -- `fetchTrap`!)
    let effDbgEnPre := (!st.timer.wdtLock) && st.irq.dbgEn
    let mepcPre     := (0#11 ++ st.irq.mepcHi) ++ 0#1
    let irq2Src     := pinFaultIn || (st.pinmux.uioIrqEn && (st.extiPend != 0#8))
    let pend2Pre    := irq2Src && st.irq.mie[2]
    let pend1Pre := uartRxValidPre && st.irq.mie[1]
    let pend0Pre := st.wfe.wakeCause[0] && st.irq.mie[0]
    let irqAnyPre := pend2Pre || pend1Pre || pend0Pre
    let asyncIrqPre := $(qSocAsyncIrqPre (quartz| 1#1) (quartz| st.irq.mstatusMie)
      (quartz| pend2Pre) (quartz| pend1Pre) (quartz| pend0Pre))
    let fetchTrap := activeCpu && isFetch && (!st.irStrad) && (!qwaitHold) && asyncIrqPre
    let preTrapCause :=
      if isExec then 4#3 else if pend2Pre then 3#3 else if pend1Pre then 1#3 else 0#3
    let preVecIdx := if st.irq.mtvecVect then preTrapCause else 0#3
    let preTrapTarget := (((0#11 ++ st.irq.mtvecBase) ++ (0#1 ++ preVecIdx)) ++ 0#2)
    let mipPre := (((0#1 ++ pend2Pre) ++ pend1Pre) ++ pend0Pre)
    let csrPreTup := $(qSocCsrPreBody (quartz| irWordFull[31:20]) (quartz| st.irq)
      (quartz| effDbgEnPre) (quartz| mipPre))
    let csrKnownPre := csrPreTup.1; let csrNarrow21 := csrPreTup.2.1
    let cIsMcycle := csrPreTup.2.2.1; let cIsMisa := csrPreTup.2.2.2.1
    let cIsMimpid := csrPreTup.2.2.2.2
    -- Registered narrow-24b binary-tree MMIO readback mux (Opt 9 C4 + M16 late warmRstN!)
    let mmioPreTup := $(qSocMmioReadPre (quartz| st) (quartz| uartTxReadyPre)
      (quartz| uartRxValidPre) (quartz| syncRstN) (quartz| qEarlyRestartEn)
      (quartz| qRawCsHold) (quartz| qRxLate) (quartz| qspiBusyPre)
      (quartz| extiTrig) (quartz| pinCfg24))
    let pinCfgHi4 := mmioPreTup.1; let mmioLo24 := mmioPreTup.2
    -- 4. Fast pre-decode on registered `irWordFull` (zero duplicate core!)
    let irOpc := irWordFull[6:0]; let irF3 := irWordFull[14:12]; let irF7 := irWordFull[31:25]
    let isLoadOp := irOpc == 3#7; let isStoreOp := irOpc == 35#7
    -- Opt 9 C4: single shared 32b timerCycleCnt + CSR/MMIO readback bus (`isLoadOp` disjoint!)
    let selTimerRd := (isLoadOp && isMmioRd && (st.mmioOffQ == 2#4)) || ((!isLoadOp) && cIsMcycle)
    let socPeriphLo28 := if isLoadOp then (pinCfgHi4 ++ mmioLo24) else (0#7 ++ csrNarrow21)
    let socPeriphRd32 :=
      (if selTimerRd then timerCycleCnt else 0#32) |||
      (0#4 ++ socPeriphLo28) |||
      (if (!isLoadOp) && cIsMisa then 0x40001014#32 else 0#32) |||
      (if (!isLoadOp) && cIsMimpid then 0x54563048#32 else 0#32)
    let csrRdataPre := socPeriphRd32
    let isWfiOp := irWordFull == 0x10500073#32
    let isMulOp := (irOpc == 51#7) &&
      ((irF7 == 1#7) || ((irF7 == 5#7) && ((irF3 == 1#3) || (irF3 == 3#3))))
    let isQwaitWr := irWordFull[11:7] == 20#5
    let isCtrlOp  := $(qSocIsCtrlOp (quartz| irOpc))
    let storeReadyPre   := qspiReadyPre && (st.icache.ccState == 0#2)
    let fastStReadyPre  := !qspiWordValidPre
    let adcBusyPre      := st.mixed.adc.state != 0#2
    -- R7 MED-3 / R10 CRIT-2a / R14: normal stores stay 1-cycle; `sleepBounce` routes
    -- `sw WFE_CFG(sleep=1)` to `MEM_WAIT` whenever `!wfiReadyPre`!
    let execStoreReady  := storeReadyPre
    let wfiReadyPre     := storeReadyPre && (!st.uart.txBusy) && (!st.uart.rxBusy) && (!adcBusyPre)
    let memWaitStReady  := if st.mmioOffQ == 4#4 then wfiReadyPre else storeReadyPre
    let rawSpiRdDonePre := (st.mmioOffQ == 10#4) && qspiReadyPre
    let dUncachedDonePre  := (st.icache.ccState == 2#2) && qspiRespDonePre
    let icUncachedDonePre := (st.icache.ccState == 1#2) && icFreeze && qspiRespDonePre
    let coreCommit := $(qSocCoreCommit (quartz| activeCpu) (quartz| isExec) (quartz| isMulWait)
      (quartz| isMemWait) (quartz| isFastSt) (quartz| isDReadW) (quartz| isMmioRd)
      (quartz| isLoadOp) (quartz| isStoreOp) (quartz| isWfiOp) (quartz| isMulOp)
      (quartz| execStoreReady) (quartz| wfiReadyPre) (quartz| memWaitStReady)
      (quartz| fastStReadyPre) (quartz| mulDonePre) (quartz| st.mul.busy)
      (quartz| dUncachedDonePre) (quartz| rawSpiRdDonePre))
    let selLoadQspi := (isMmioRd && (st.mmioOffQ == 10#4)) ||
                       (isMemWait && (dUncachedDonePre || rawSpiRdDonePre))
    let loadData :=
      if isMemWait && dUncachedDonePre then qspiDataLoadPre
      else if selLoadQspi then qspiRdataPre
      else if isMmioRd then socPeriphRd32
      else inp.sram_dout
    -- 5. SUBMODULE #1 (`1×`): Shared RVC + Zcb 16 -> 32 decompressor (cold IF & overlapped IF/EX!)
    let isColdFetch := isFetch || isSramW
    let coldWordSrc := if isFetch && icUncachedDonePre then qspiRdataPre else inp.sram_dout
    let coldHalf    := if curPcHalf then coldWordSrc[31:16] else coldWordSrc[15:0]
    let ovHalf      := if seqHalf then st.fbuf.hi16 else inp.sram_dout[15:0]
    let fetchHalf   := if isColdFetch then coldHalf else ovHalf
    let isHalfComp  := fetchHalf[1:0] != 3#2
    let rvcRes      := $rvcFn(fetchHalf)
    let fetchedInstr := if isHalfComp then rvcRes.instr32 else coldWordSrc
    let fetchedValid := if isHalfComp then rvcRes.valid else 1#1
    let needStraddleCold := (!st.irStrad) && curPcHalf && (!isHalfComp)
    let ovHiIs32      := st.fbuf.hi16[1:0] == 3#2
    let ovStradReady  := seqHalf && st.fbuf.valid && ovHiIs32 && st.fbuf.pend
    let ovStradNeedHi := seqHalf && st.fbuf.valid && ovHiIs32 && (!st.fbuf.pend)
    let ovHoldPend    := seqHalf && st.fbuf.valid && (!ovHiIs32) && st.fbuf.pend
    let ovLoadHi16    := ovStradReady || ((!seqHalf) && st.fbuf.pend)
    let ovNextReady   :=
      (seqHalf && st.fbuf.valid && (!ovHiIs32)) || ovStradReady || ((!seqHalf) && st.fbuf.pend)
    -- 6. SUBMODULE #2 (`1×`): Registered `M8Slim` DPCSA/DIV pre-stage → Core shared `HC36_cin`
    let mulPre := $mulPreFn(st.mul)
    let coreMa : CoreMulAddIn.qtype :=
      { mulAddReq := mulPre.mulAddReq, mulAddA := mulPre.mulAddA
      , mulAddB := mulPre.mulAddB, mulAddCin := mulPre.mulAddCin }
    -- 7. SUBMODULE #3 (`1×`): RV32EMC + Zbb/Zba/Zbs/Zbkb/Zbkc/Zicond + Shared-HC36 Core
    let coreIn : Tv0CoreHarvardIn.qtype :=
      { rstN := warmRstN, en := coreCommit || fetchTrap, instr := irWordFull
      , instrValid := st.irValid, isComp := st.irIsComp, rdata := loadData
      , mulDivResult := 0#32, bioIn := (st.extiPend ++ uiSync2) ++ pinBioIn
      , cycleCnt := timerCycleCnt
      , irqTake := fetchTrap, trapTarget := preTrapTarget, dbgEn := effDbgEnPre
      , mepc := mepcPre, csrKnown := csrKnownPre, csrRdata := csrRdataPre }
    let coreRes := $coreFn(st.core, (coreIn, coreMa))
    let coreOut := coreRes.2.1; let mulAddSum := coreRes.2.2.1
    let coreBrTaken := coreRes.2.2.2.1; let coreEffAddr := coreRes.2.2.2.2.1
    let coreRawV2 := coreRes.2.2.2.2.2.1; let coreRawV1 := coreRes.2.2.2.2.2.2.1
    let coreRawStWd := coreRes.2.2.2.2.2.2.2.1; let coreRawCsrW := coreRes.2.2.2.2.2.2.2.2
    -- 7. Full 32-bit address decode (uses raw `coreEffAddr` so `coreOut.memAddr` ANDs DCE!)
    let memPhase := activeCpu && (isExec || isMemWait || isFastSt)
    let memActive := memPhase && (coreOut.memIsLoad || coreOut.memIsStore)
    let hiZero8  := coreEffAddr[31:24] == 0#8
    let loZero12 := coreEffAddr[20:9] == 0#12
    let isMmio := memActive && hiZero8 && coreEffAddr[23] && (!coreEffAddr[22]) &&
                  (!coreEffAddr[21]) && loZero12 && (!coreEffAddr[8])
    let isPsram := memActive && hiZero8 && (!coreEffAddr[23]) && coreEffAddr[22] &&
                   (!coreEffAddr[21])
    let isFlashRd :=
      memActive && (!coreOut.memIsStore) && hiZero8 && (coreEffAddr[23:21] == 0#3)
    let isDtcm := memActive && (coreEffAddr[31:21] == 0x100#11) && loZero12
    let isUnmapRd :=
      memActive && coreOut.memIsLoad && (!isMmio) && (!isPsram) && (!isFlashRd) && (!isDtcm)
    let mmioOff := coreEffAddr[5:2]; let wd := coreRawStWd
    let mmioSleepReq := memPhase && isMmio && coreOut.memIsStore && (mmioOff == 4#4) && wd[0]
    let sleepBounce :=
      activeCpu && isExec && isStoreOp && execStoreReady && mmioSleepReq && (!wfiReadyPre)
    let commitEff := coreCommit && (!sleepBounce)
    let storeFire :=
      activeCpu && coreOut.memIsStore &&
      (((isExec && execStoreReady) && (!sleepBounce)) || (isMemWait && memWaitStReady) ||
       (isFastSt && fastStReadyPre))
    let mmioWr := storeFire && isMmio
    let uartRxRd := activeCpu && isMmioRd && (st.mmioOffQ == 0#4)
    let rawSpiReq := memPhase && isMmio && coreOut.memIsStore && (mmioOff == 10#4)
    let rawSpiLaunch := storeFire && isMmio && (mmioOff == 10#4)
    let qcCfgReq := memPhase && isMmio && coreOut.memIsStore && (mmioOff == 8#4)
    -- 8. SUBMODULE #4 (`1×`): Adder-Free `8`-Cycle `M8Slim` Post-Stage (Shared Core `HC36+BK32`)
    let startMul := activeCpu && isExec && coreOut.mulDivReq && (!st.mul.busy)
    let mulRes   := $mulPostFn(st.mul,
      { rstN := warmRstN, start := startMul, isClmul := coreOut.mulDivIsClmul
      , f3 := coreOut.mulDivF3, opA := coreRawV1, opB := coreRawV2
      , extSum := mulAddSum, extNegB := coreEffAddr : MulDivSharedIn.qtype })
    let mulRawN  := mulRes.1
    -- 9. SUBMODULE #4 (`1×`, Always-On): 32-bit Cycle Counter + T3 Sticky Windowed WDT
    let wdtCfgWr := mmioWr && (mmioOff == 11#4)
    let timerIn : TimerWdtOnlyIn.qtype :=
      { rstN := syncRstN, wdtCfgWe := wdtCfgWr, wdtEnIn := wd[0], wdtLockIn := wd[1]
      , wdtWinLoIn := wd[15:8], wdtWinHiIn := wd[23:16], wdtPet := wdtCfgWr && wd[24] }
    let timerRes := $timerFn(st.timer, timerIn)
    let timerN := timerRes.1; let timerOut := timerRes.2
    -- 10. SUBMODULE #5 (`1×`, Clock-Gated): 1x8 Buffered UART + Loopback
    let uartTxWr := mmioWr && (mmioOff == 0#4); let uartCtrlWr := mmioWr && (mmioOff == 1#4)
    let uartIn : UartFifo12In.qtype :=
      { rstN := warmRstN, baudDiv := st.uartBaud, txValid := uartTxWr, txData := wd[7:0]
      , rxPin := pinUartRx, rxRead := uartRxRd, clrOverrun := uartCtrlWr && wd[13]
      , loopback := st.uartLoopback }
    let uartRes := $uartFn(st.uart, uartIn)
    let uartRawN := uartRes.1; let uartOut := uartRes.2
    -- 11. SUBMODULE #6 (`1×`, Always-On): WFE + 3-FF `rstSync` + Recurring `deadlinewait`
    -- R3 MED-6: `WFI` bypasses sleep as NOP if `(mip & mie) != 0`; R11 MED-2: fault wake -> 0x7C0!
    let wfeCfgWr := mmioWr && (mmioOff == 4#4); let wfeTgtWr := mmioWr && (mmioOff == 5#4)
    let sgClr :=
      commitEff && coreOut.csrWe && (irWordFull[31:20] == 0x7C0#12) && coreRawCsrW[1]
    let coreWfiReq := commitEff && isExec && coreOut.isWfi && (!irqAnyPre)
    let wfeSleepReq :=
      (!adcBusyPre) && ((coreWfiReq || (wfeCfgWr && wd[0])) && wfiReadyPre)
    let wfeIn : WfePatIn.qtype :=
      { rstN := rstN, ena := ena, coreHalted := coreHalted && storeReadyPre
      , faultIn := pinFaultIn, wdtTripped := st.timer.wdtTripped
      , cycleCnt := timerOut.cycleCnt[23:0], uiIn := inp.ui_in
      , uioIn := inp.uio_in, uioWakeMask := extiMask, uioWakeEn := st.pinmux.uioWakeEn
      , edgeSrcUio := st.pinmux.edgeSrcUio, cfgWe := wfeCfgWr, sleepReq := wfeSleepReq
      , wakeTimerEnIn := wd[1], wakePinMaskIn := wd[11:4]
      , wakeTargetIn := wd[23:0], wakeTargetWe := wfeTgtWr
      , deadlinePerIn := wd[31:12], deadlineWaitReq := wfeCfgWr && wd[2]
      , clearCause := wfeCfgWr && wd[3], clrFaultCause := sgClr }
    let wfeRes := $wfeFn(st.wfe, wfeIn); let wfeN := wfeRes.1; let wfeOut := wfeRes.2
    let clkEn  := wfeOut.clkEn
    -- 12. SUBMODULE #8 (`1×`): Vectored M-mode IRQ + SW EBREAK + T3 wdtLock (`0x7C0` survives WDT)
    let irqRes := $irqFn(st.irq,
      { rstN := warmRstN, coldRstN := rstN, wdtLock := timerOut.wdtLock
      , wdtEvent := timerOut.wdtTripped
      , faultEvent := pinFaultIn || (st.wfe.wakeCause[3] && (!sgClr))
      , irqTimer := st.wfe.wakeCause[0], irqUartRx := uartRxValidPre, irqFault := irq2Src
      , cycleCnt := timerOut.cycleCnt, corePc := corePcFull
      , coreCommit := commitEff
      , canAsyncTrap := activeCpu && isFetch && (!st.irStrad) && (!qwaitHold)
      , coreIsMret := commitEff && coreOut.isMret
      , coreIsEbreak := commitEff && coreOut.isEbreakTrap
      , csrWe := commitEff && coreOut.csrWe
      , csrAddr := irWordFull[31:20], csrWdata := coreRawCsrW : IrqSdtrigIn.qtype })
    let irqRawN := irqRes.1
    -- R5 CRIT-1 (`qwaitClr`) + R14 (`sleepBounce` holds `pcHi`/`qwaitReq` cleanly!)
    let qwaitClr := activeCpu && isFetch && st.core.qwaitReq && (!qwaitHold) && (!fetchTrap)
    let coreNext1 := coreRes.1
    let coreRawN : tv0CoreHarvardStateTy :=
      { coreNext1 with
        pcHi := if sleepBounce then st.core.pcHi else coreNext1.pcHi
      , qwaitReq := if sleepBounce then st.core.qwaitReq else (coreNext1.qwaitReq && (!qwaitClr)) }
    -- 13. SUBMODULE #9 (`1×`): Unified Split-1K Cache/TCM + Overlapped IF/EX Arbiter
    -- Shares `coreEffAddr[20:2]` for JAL/BTFNT static redir + 19b half-adder seq incrementer!
    let qcCfgWr     := mmioWr && (mmioOff == 8#4)
    let wfeSleepCmd := wfeCfgWr && (wd[0] || wd[2])
    let isNonSeq    := coreBrTaken || isCtrlOp || coreOut.isMret || coreOut.isEbreakTrap
    let isHardFlush :=
      coreOut.fenceI || coreOut.isWfi || coreRawN.halted || isQwaitWr || asyncIrqPre ||
      qcCfgWr || wfeSleepCmd || (coreOut.isMret && irqAnyPre)
    let isAnyFlush  := isNonSeq || isHardFlush
    let sramFreeSt  := (isExec && (!isLoadOp) && (!isStoreOp)) || isDReadW || isMmioRd || isMulWait
    let isJalOp := irOpc == 111#7; let isBrBackOp := (irOpc == 99#7) && irWordFull[31]
    let staticRedirReq := activeCpu && isExec && (isJalOp || isBrBackOp) && (!asyncIrqPre)
    let canFastRedir := staticRedirReq && commitEff && isNonSeq && (!isHardFlush)
    let ovPrefReq := commitEff && sramFreeSt && (!staticRedirReq) && (!isWfiOp) && (!ovHoldPend)
    let ifDemandReq := activeCpu && isFetch && (!qwaitHold) && (!fetchTrap)
    let ifSramWPref := activeCpu && isSramW
    let ifReqAll := ifDemandReq || ifSramWPref || staticRedirReq || ovPrefReq
    let ovWordDelta2 : QType.bits 2 :=
      (0#1 ++ (!seqSameW)) +
      (if ovStradReady then 2#2 else if ovNextReady || ovStradNeedHi then 1#2 else 0#2)
    let seqOff2 : QType.bits 2 :=
      if ifDemandReq then (0#1 ++ st.irStrad)
      else if ifSramWPref then (if st.irStrad then 2#2 else 1#2)
      else ovWordDelta2
    -- M17_PAR_PC_ADD: 5-stage Kogge-Stone 19b sequential PC-word adder
    let seqPcWord   := $(qParAdd19 (quartz| st.core.pcHi[19:1]) (quartz| 0#17 ++ seqOff2))
    let ifPcWordAll := if staticRedirReq then coreEffAddr[20:2] else seqPcWord
    -- M15_DEC_DREQ: `isDtcm|isPsram|isFlashRd` is disjoint from `isMmio`, so `sleepBounce = 0`!
    let storeFireNoBounce :=
      activeCpu && coreOut.memIsStore &&
      ((isExec && execStoreReady) || (isMemWait && memWaitStReady) ||
       (isFastSt && fastStReadyPre))
    let dReqNow := memPhase && (isDtcm || isPsram || isFlashRd) && (coreOut.memIsLoad ||
      storeFireNoBounce)
    let wfiPending := activeCpu && isExec && isWfiOp && (!irqAnyPre)
    let qspiStreamTimeoutPre :=
      (st.qspi.psramActQ && (qSlowDiv || (!(st.qspi.cemCnt < 127#8)))) ||
      ((!st.qspi.psramActQ) && (st.qspi.cemCnt == 255#8))
    let qspiStreamHitPre :=
      qspiStreamHoldPre && (!qspiStreamTimeoutPre) && (qQuadEn == st.qspi.useQuad) &&
      ((isFlashRd && st.qspi.flashActQ) ||
       (isPsram && (!coreOut.memIsStore) && st.qspi.psramActQ)) &&
      (coreEffAddr[23:0] == st.qspi.addrReg)
    let icacheIn : ICacheHarvardIn.qtype :=
      { rstN := warmRstN, clkEn := clkEn
      , ifReq := ifReqAll, ifSpec := !ifDemandReq, ifPcWord := ifPcWordAll
      , fenceI := commitEff && coreOut.fenceI
      , dReq := dReqNow, dIsStore := coreOut.memIsStore
      , dIsPsram := isPsram, dIsFlash := isFlashRd, dAddr := coreEffAddr[23:0]
      , dWdata := coreRawStWd, dWstrb := coreOut.memWstrb, dXferSize := irF3[1:0]
      , icacheMode := icMode, icacheFreeze := icFreeze
      , prefetchEn := (!prefDis) && (!qRawEn)
      , abortPref := wfiPending || mmioSleepReq || qcCfgReq || coreHalted
      , earlyRestartEn := qEarlyRestartEn
      , rawSpiBusy := rawSpiReq || (memPhase && isPsram && coreOut.memIsStore && (!storeReadyPre))
      , qspiReady := qspiReadyPre, qspiStreamHold := qspiStreamHoldPre
      , qspiStreamHit := qspiStreamHitPre, qspiWordValid := qspiWordValidPre
      , qspiWordIdx := st.qspi.wordIdx, qspiWordData := qspiRdataPre
      , qspiRespDone := qspiRespDonePre, sramDout := inp.sram_dout }
    let icRes  := $icacheFn(st.icache, icacheIn); let icRawN := icRes.1; let icOut := icRes.2
    -- 14. SUBMODULE #9 (`1×`): Hardened Multi-Word Burst QSPI + SPI Modes 0-3 (`qQspiHarvard`)
    let qReqKind := if rawSpiLaunch then 3#2
      else if icOut.qspiIsPsram then (if icOut.qspiIsStore then 2#2 else 1#2) else 0#2
    let rawXferSz := if qRawCsHold then irF3[1:0] else 0#2
    let qspiIn : QspiHarvardIn.qtype :=
      { rstN := warmRstN, coldRstN := rstN, reqValid := rawSpiLaunch || icOut.qspiStart
      , reqAbort := icOut.qspiAbort, reqKind := qReqKind
      , xferSize := if rawSpiLaunch then rawXferSz else icOut.qspiXferSize
      , burstWords := if rawSpiLaunch then 0#5 else icOut.qspiBurstWords
      , quadEn := qQuadEn, slowDiv := qSlowDiv, rxLate := qRxLate, rawSpiEn := qRawEn
      , rawCs2Sel := qRawCs2, rawCpol := qRawCpol, rawCpha := qRawCpha, rawCsHold := qRawCsHold
      , addr := icOut.qspiAddr, wdata := coreRawV2, uioIn := pinQspiIn }
    let qspiRes  := $qspiFn(st.qspi, qspiIn); let qspiRawN := qspiRes.1; let qspiOut := qspiRes.2
    -- 15. SUBMODULE #11 (`1×`): Mixed-Signal (`10b ΣΔ-DAC/PWM` + Mode-1 `1b ΣΔ` ADC Assist)
    let adcSyncIn := $(qMux8Bit (quartz| uiSync2) (quartz| st.mixed.adc.pinSel))
    let mixedRes := $mixedFn(st.mixed,
      { rstN := warmRstN, dacCfgWe := mmioWr && (mmioOff == 12#4), dacEn := wd[12]
      , dacMode := wd[11:10], dacLevel := wd[9:0], adcCfgWe := mmioWr && (mmioOff == 13#4)
      , adcGo := wd[0], adcDivSel := wd[1], adcWinSel := wd[2], adcPinSel := wd[5:3]
      , adcSyncIn := adcSyncIn, timerLo18 := timerCycleCnt[17:0] : MixedSigIn.qtype })
    let mixedRawN := mixedRes.1; let mixedOut := mixedRes.2
    -- 16. SUBMODULE #12 (`1×`): Unified IO_CFG Pinmux (`rstN` resets on cold reset; WDT preserves!)
    let statusBits :=
      (((coreOut.halted ++ wfeOut.sleeping) ++ timerOut.wdtTripped) ++ uartOut.rxValid)
    let pinmuxRes := $pinmuxFn(st.pinmux,
      { rstN := rstN, ena := ena, wdtLock := timerOut.wdtLock
      , cfgWe := mmioWr && (mmioOff == 9#4), cfgWdata := wd
      , uiIn := uiSync2, rawStrap := inp.ui_in[7:6], uioIn := uioSync2
      , qspiUioOut := qspiOut.uioOut, qspiUioOe := qspiOut.uioOe
      , bioOut := coreOut.bioOut, bioOe := coreOut.bioDir
      , uartTx := uartOut.txPin, statusBits := statusBits
      , adcFbOut := mixedOut.adcFbOut, dacPwmOut := mixedOut.dacPwmOut && clkEn : PinmuxIn.qtype })
    let pinmuxRawN := pinmuxRes.1; let pinmuxOut := pinmuxRes.2
    -- 17. 2-Stage Overlapped IF/EX Pipeline FSM, 18-FF Fetch Buffer, & Config Next-State
    let sramRdHit := icOut.ifHit && icOut.sramRen
    let pipeIn : SocPipeNextIn.qtype :=
      { warmRstN := warmRstN, activeCpu := activeCpu, fsm := st.fsm, irStrad := st.irStrad
      , irWordHi := st.irWordHi, irIsComp := st.irIsComp, irValid := st.irValid
      , fbufHi16 := st.fbuf.hi16, fbufValid := st.fbuf.valid, fbufPend := st.fbuf.pend
      , coldWordSrc := coldWordSrc, fetchHalf := fetchHalf, fetchedInstr := fetchedInstr
      , fetchedValid := fetchedValid, isHalfComp := isHalfComp, qwaitHold := qwaitHold
      , fetchTrap := fetchTrap, icUncachedDone := icUncachedDonePre
      , needStraddleCold := needStraddleCold, sramRdHit := sramRdHit
      , sramWPrefFired := ifSramWPref && sramRdHit, coreCommit := commitEff
      , isAnyFlush := isAnyFlush, fastRedirHit := canFastRedir && sramRdHit
      , ovNextReady := ovNextReady, ovStradReady := ovStradReady, ovStradNeedHi := ovStradNeedHi
      , ovLoadHi16 := ovLoadHi16, ovHoldPend := ovHoldPend, ovPrefFired := ovPrefReq && sramRdHit
      , isMulOp := isMulOp, isWfiOp := isWfiOp, wfiReadyPre := wfiReadyPre
      , isLoadOp := isLoadOp, isStoreOp := isStoreOp, memIsLoad := coreOut.memIsLoad
      , memIsStore := coreOut.memIsStore, isMmio := isMmio, isUnmapRd := isUnmapRd
      , isDtcm := isDtcm, isPsram := isPsram, mmioSleepReq := mmioSleepReq, mmioOff := mmioOff
      , rawSpiRdReady := qspiReadyPre, icSramRen := icOut.sramRen }
    let pipeN := $(pipeBody (quartz| pipeIn))
    let fbufRawN : FetchBufState.qtype :=
      { hi16 := pipeN.fbufHi16, valid := pipeN.fbufValid, pend := pipeN.fbufPend }
    let fsmRawN := pipeN.fsm; let irStradRawN := pipeN.irStrad; let irWordHiRawN := pipeN.irWordHi
    let irIsCompRawN := pipeN.irIsComp; let irValidRawN := pipeN.irValid
    let mmioOffRawN := if !warmRstN then 0#4
      else if activeCpu && isExec && (isLoadOp || isStoreOp) then (if isMmio then mmioOff else 15#4)
      else st.mmioOffQ
    let uartBaudRawN := if !warmRstN then 0x008#12 else if uartCtrlWr then wd[11:0] else st.uartBaud
    let uartLbRawN   := if !warmRstN then 0#1 else if uartCtrlWr then wd[12] else st.uartLoopback
    let qspiCfgRawN := if !warmRstN then 2#9
      else if qcCfgWr then (((wd[13] ++ wd[12]) ++ wd[11]) ++ wd[5:0]) else st.qspiCfg
    let safeBootLatch := (!st.pinmux.bootSampled) && (uiSync2[7:6] == 3#2)
    let cacheCfgRawN := if !rstN then 0#4
      else if !warmRstN then (if st.pinmux.bootPort == 3#2 then 4#4 else 0#4)
      else if safeBootLatch then 4#4 else if qcCfgWr then wd[9:6] else st.cacheCfg
    let extiPendRawN := $(qSocExtiNext (quartz| warmRstN) (quartz| mmioWr && (mmioOff == 14#4))
      (quartz| st.extiPend) (quartz| extiTrig) (quartz| wd[7:0]))
    -- B2 D-Input Reset Mux Push + P1-2 (`30/30` Reset-Gated Latch ICGs):
    --   * `rstSyncTop`: 2-FF async-assert (`RESET_B = rst_n`), sync-deassert (`{sync1, 1'b1}`).
    --   * AON bank (`wfe`, `timer`): non-latch DFFs reset to canonical reset value when
    --     `rstSyncQ = 0`; when `p12AonLatchHold = true`, the 45 AON latch bits
    -- (`wfe.deadlinePeriod`,
    --     `wfe.wakePinMask`, `wfe.wakeTimerEn`, `timer.wdtWinLo`, `timer.wdtWinHi`) hold their
    --     state when `rstSyncQ = 0` matching `u_icg_lat_{wdt_win,wfe_dlper,wfe_wmask}` GATE = 0!
    --   * Gated bank (`1,076` FFs): `clkEnEff := rstSyncQ && clkEn` holds `gclk = 0` throughout
    --     the 2-cycle sync-deassert window -> ZERO D-input reset muxes on gated FFs!
    --   * Gold (`useClkEnMux = true`) applies outer `if !inp.rst_n then tv0HarvardResetState`
    --     matching silicon `dfrbpq_1`/`dlhrq_1(.RESET_B(rst_n))` lowering bit-for-bit!
    let clkEnEff := rstSyncQ && clkEn
    let rstSyncTopRawN : QType.bits 2 := st.rstSyncTop[0] ++ 1#1
    $(qSocFinishStep useClkEnMux p12AonLatchHold
        (quartz| st) (quartz| inp) (quartz| rstSyncQ) (quartz| clkEnEff)
        (quartz| wfeN) (quartz| timerN) (quartz| rstSyncTopRawN) (quartz| coreRawN)
        (quartz| mulRawN) (quartz| qspiRawN) (quartz| uartRawN) (quartz| irqRawN)
        (quartz| pinmuxRawN) (quartz| icRawN) (quartz| fbufRawN) (quartz| fsmRawN)
        (quartz| irStradRawN) (quartz| mmioOffRawN) (quartz| irWordHiRawN)
        (quartz| irIsCompRawN) (quartz| irValidRawN) (quartz| uartBaudRawN)
        (quartz| uartLbRawN) (quartz| qspiCfgRawN) (quartz| cacheCfgRawN)
        (quartz| extiPendRawN) (quartz| mixedRawN) (quartz| pinmuxOut) (quartz| icOut)))

/-- Closed modular `QFns` for `TV0Bio-Harvard` (`tt_um_tv0bio_harvard`) composing all 12 verified
Pure-FF blocks via `bindQFns` (each called strictly ONCE), featuring **`8`-cycle `M8Slim`**
folded onto `CoreHarvard`'s shared `qHcAdder36Cin` (`0` extra FFs). -/
def qTv0BioHarvardSocStep {var fn} :
    QFns var fn (.pair tv0HarvardSocStateTy Tv0HarvardSocIn.qtype)
      (.pair tv0HarvardSocStateTy Tv0HarvardSocOut.qtype) :=
  bindQFns qRvcZcbDecomp fun rvcFn =>
  bindQFns qFastMulDiv8SlimPre fun mulPreFn =>
  bindQFns qTv0CoreHarvardShared fun coreFn =>
  bindQFns qFastMulDiv8SlimPost fun mulPostFn =>
  bindQFns qQspiHarvard fun qspiFn =>
  bindQFns qUartFifo12 fun uartFn =>
  bindQFns qIrqSdtrigCtrl fun irqFn =>
  bindQFns qPinmuxIoCfg fun pinmuxFn =>
  bindQFns qICacheHarvard fun icacheFn =>
  bindQFns qTimerWdtOnly fun timerFn =>
  bindQFns qWfePatAon fun wfeFn =>
  bindQFns qMixedSigHarvard fun mixedFn =>
  .retFn "tt_um_tv0bio_harvard" "arg" fun arg =>
    qTv0BioHarvardSocBody arg rvcFn mulPreFn coreFn mulPostFn qspiFn uartFn irqFn pinmuxFn
      icacheFn timerFn wfeFn mixedFn true

/-- Untrusted synthesis-only `QFns` omitting the 1,093 redundant `if clkEn` D-pin muxes (handled
natively in silicon by `u_icg_main` `gclk`, and lowered back to `ite clkEn D Q` by Zero-Gap CEC). -/
def qTv0BioHarvardSocEmitStep {var fn} :
    QFns var fn (.pair tv0HarvardSocStateTy Tv0HarvardSocIn.qtype)
      (.pair tv0HarvardSocStateTy Tv0HarvardSocOut.qtype) :=
  bindQFns qRvcZcbDecomp fun rvcFn =>
  bindQFns qFastMulDiv8SlimPre fun mulPreFn =>
  bindQFns qTv0CoreHarvardShared fun coreFn =>
  bindQFns qFastMulDiv8SlimPost fun mulPostFn =>
  bindQFns qQspiHarvard fun qspiFn =>
  bindQFns qUartFifo12 fun uartFn =>
  bindQFns qIrqSdtrigCtrl fun irqFn =>
  bindQFns qPinmuxIoCfg fun pinmuxFn =>
  bindQFns qICacheHarvard fun icacheFn =>
  bindQFns qTimerWdtOnly fun timerFn =>
  bindQFns qWfePatAon fun wfeFn =>
  bindQFns qMixedSigHarvard fun mixedFn =>
  .retFn "tt_um_tv0bio_harvard" "arg" fun arg =>
    qTv0BioHarvardSocBody arg rvcFn mulPreFn coreFn mulPostFn qspiFn uartFn irqFn pinmuxFn
      icacheFn timerFn wfeFn mixedFn false

/-- Top-level `QSeqModule` for `TV0Bio-Harvard` (`tt_um_tv0bio_harvard`). -/
def qTv0BioHarvardSoc :
    QSeqModule Tv0HarvardSocIn.qtype tv0HarvardSocStateTy Tv0HarvardSocOut.qtype where
  name   := "tt_um_tv0bio_harvard"
  step   := fun var fn => qTv0BioHarvardSocStep (var := var) (fn := fn)

def qTv0BioHarvardSocEmit :
    QSeqModule Tv0HarvardSocIn.qtype tv0HarvardSocStateTy Tv0HarvardSocOut.qtype where
  name   := "tt_um_tv0bio_harvard"
  step   := fun var fn => qTv0BioHarvardSocEmitStep (var := var) (fn := fn)

/-! ## 3. Modular `W2AG` Package, `ZeroGapCert` Cut-BB Slices, & Verilog-2001+ICG+SRAM Emitter -/

def tv0BioHarvardSocCallees : List (Option Nat) :=
  bindCallee (fun var fn => qRvcZcbDecomp (var := var) (fn := fn)) 0 ++
  bindCallee (fun var fn => qFastMulDiv8SlimPre (var := var) (fn := fn)) 1 ++
  bindCallee (fun var fn => qTv0CoreHarvardShared (var := var) (fn := fn)) 2 ++
  bindCallee (fun var fn => qFastMulDiv8SlimPost (var := var) (fn := fn)) 3 ++
  bindCallee (fun var fn => qQspiHarvard (var := var) (fn := fn)) 4 ++
  bindCallee (fun var fn => qUartFifo12 (var := var) (fn := fn)) 5 ++
  bindCallee (fun var fn => qIrqSdtrigCtrl (var := var) (fn := fn)) 6 ++
  bindCallee (fun var fn => qPinmuxIoCfg (var := var) (fn := fn)) 7 ++
  bindCallee (fun var fn => qICacheHarvard (var := var) (fn := fn)) 8 ++
  bindCallee (fun var fn => qTimerWdtOnly (var := var) (fn := fn)) 9 ++
  bindCallee (fun var fn => qWfePatAon (var := var) (fn := fn)) 10 ++
  bindCallee (fun var fn => qMixedSigHarvard (var := var) (fn := fn)) 11

def tv0HarvardFnRvc : ModWordFn :=
  flattenModQFns [] (fun var fn => qRvcZcbDecomp (var := var) (fn := fn))
def tv0HarvardFnMulPre : ModWordFn :=
  flattenModQFns [] (fun var fn => qFastMulDiv8SlimPre (var := var) (fn := fn))
def tv0HarvardFnCore : ModWordFn :=
  flattenModQFns [] (fun var fn => qTv0CoreHarvardShared (var := var) (fn := fn))
def tv0HarvardFnMulPost : ModWordFn :=
  flattenModQFns [] (fun var fn => qFastMulDiv8SlimPost (var := var) (fn := fn))
def tv0HarvardFnQspi : ModWordFn :=
  flattenModQFns [] (fun var fn => qQspiHarvard (var := var) (fn := fn))
def tv0HarvardFnUart : ModWordFn :=
  flattenModQFns [] (fun var fn => qUartFifo12 (var := var) (fn := fn))
def tv0HarvardFnIrq : ModWordFn :=
  flattenModQFns [] (fun var fn => qIrqSdtrigCtrl (var := var) (fn := fn))
def tv0HarvardFnPinmux : ModWordFn :=
  flattenModQFns [] (fun var fn => qPinmuxIoCfg (var := var) (fn := fn))
def tv0HarvardFnICache : ModWordFn :=
  flattenModQFns [] (fun var fn => qICacheHarvard (var := var) (fn := fn))
def tv0HarvardFnTimer : ModWordFn :=
  flattenModQFns [] (fun var fn => qTimerWdtOnly (var := var) (fn := fn))
def tv0HarvardFnWfe : ModWordFn :=
  flattenModQFns [] (fun var fn => qWfePatAon (var := var) (fn := fn))
def tv0HarvardFnMixed : ModWordFn :=
  flattenModQFns [] (fun var fn => qMixedSigHarvard (var := var) (fn := fn))
def tv0HarvardFnSoc     : ModWordFn := flattenModQSeq tv0BioHarvardSocCallees qTv0BioHarvardSoc
def tv0HarvardFnSocEmit : ModWordFn := flattenModQSeq tv0BioHarvardSocCallees qTv0BioHarvardSocEmit

/-- Complete 13-function `W2AG` v1 `ModWordPkg` for `TV0Bio-Harvard` (golden formal spec). -/
def tv0BioHarvardModPkg : ModWordPkg where
  fns :=
    #[ tv0HarvardFnRvc, tv0HarvardFnMulPre, tv0HarvardFnCore, tv0HarvardFnMulPost
     , tv0HarvardFnQspi, tv0HarvardFnUart, tv0HarvardFnIrq, tv0HarvardFnPinmux
     , tv0HarvardFnICache, tv0HarvardFnTimer, tv0HarvardFnWfe, tv0HarvardFnMixed
     , tv0HarvardFnSoc ]

/-- Untrusted ICG-mux-free `ModWordPkg` for Verilog emission (`Opt 9 C1-C4` + `B2` + `P1-2`). -/
def tv0BioHarvardEmitPkg : ModWordPkg where
  fns :=
    #[ tv0HarvardFnRvc, tv0HarvardFnMulPre, tv0HarvardFnCore, tv0HarvardFnMulPost
     , tv0HarvardFnQspi, tv0HarvardFnUart, tv0HarvardFnIrq, tv0HarvardFnPinmux
     , tv0HarvardFnICache, tv0HarvardFnTimer, tv0HarvardFnWfe, tv0HarvardFnMixed
     , tv0HarvardFnSocEmit ]

/-- LSB-first `PortSlice` list for `ZeroGapCert` (`cutBb := true`) matching `Tv0HarvardSocIn`. -/
def tv0HarvardInSlices : List PortSlice :=
  [ { name := "bb_out__u_sram__A_DOUT", width := 32 }
  , { name := "rst_n", width := 1 }
  , { name := "ena", width := 1 }
  , { name := "uio_in", width := 8 }
  , { name := "ui_in", width := 8 } ]

/-- LSB-first `PortSlice` list for `ZeroGapCert` (`cutBb := true`) matching
`Tv0HarvardBoundaryOut`. -/
def tv0HarvardOutSlices : List PortSlice :=
  [ { name := "bb_in__u_sram__A_BIST_REN", width := 1 }
  , { name := "bb_in__u_sram__A_BIST_WEN", width := 1 }
  , { name := "bb_in__u_sram__A_BIST_MEN", width := 1 }
  , { name := "bb_in__u_sram__A_BIST_EN", width := 1 }
  , { name := "bb_in__u_sram__A_DLY", width := 1 }
  , { name := "bb_in__u_sram__A_BM", width := 32 }
  , { name := "bb_in__u_sram__A_DIN", width := 32 }
  , { name := "bb_in__u_sram__A_ADDR", width := 8 }
  , { name := "bb_in__u_sram__A_REN", width := 1 }
  , { name := "bb_in__u_sram__A_WEN", width := 1 }
  , { name := "bb_in__u_sram__A_MEN", width := 1 }
  , { name := "uio_oe", width := 8 }
  , { name := "uio_out", width := 8 }
  , { name := "uo_out", width := 8 } ]

/-- Exact post-reset sequential state of `qTv0BioHarvardSoc` computed directly on `rst_n = 0#1`. -/
def tv0BioHarvardResetMask : Nat :=
  let st0 := tv0HarvardSocStateTy.unpack (BitVec.ofNat tv0HarvardSocStateTy.size 0)
  let inpRst : Tv0HarvardSocIn :=
    { ui_in := 0#8, uio_in := 0#8, ena := 0#1, rst_n := 0#1, sram_dout := 0#32 }
  (tv0HarvardSocStateTy.pack (qTv0BioHarvardSoc.stepFn st0 inpRst.toQ).1).toNat

/-- Emit complete `tt_um_tv0bio_harvard` Verilog-2001 with 1 PDK ICG (`u_icg_main`), XOR-masked
async active-low reset (`rst_n`), and 1 foundry `RM_IHPSG13_1P_256x32_c2_bm_bist u_sram` macro
(strictly matching `tv0HarvardInSlices`/`tv0HarvardOutSlices` under `ZeroGapCert`
`cutBb := true`). -/
def emitTv0BioHarvardVerilog (target : IcgPdkTarget := .ihpSg13g2) (useAsyncRst : Bool := true) :
    String := Id.run do
  let pkg := tv0BioHarvardEmitPkg
  let topName := "tt_um_tv0bio_harvard"
  let stateW := tv0HarvardSocStateTy.size
  let inW := Tv0HarvardSocIn.qtype.size
  let outW := Tv0HarvardSocOut.qtype.size
  let gatedHi := 1095
  let aonHiW := stateW - gatedHi
  let fullMask := tv0BioHarvardResetMask
  let mut parts : Array String := #[]
  parts := parts.push "// Generated by LeanQbe Tv0BioHarvard.SocHarvard (untrusted emitter)"
  parts := parts.push "// Verified post-P&R via ZeroGapCert (cutBb := true) + SramModel (<= std3)"
  parts := parts.push ""
  for h : i in [0:pkg.fns.size] do
    parts := parts.push (emitModWordFnModule topName i pkg.fns[i])
    parts := parts.push ""
  let rootIdx := pkg.fns.size - 1
  let mut top : Array String := #[]
  top := top.push "/* verilator lint_off DECLFILENAME */"
  top := top.push s!"module {topName} ("
  top := top.push "  input  wire [7:0] ui_in,"
  top := top.push "  output wire [7:0] uo_out,"
  top := top.push "  input  wire [7:0] uio_in,"
  top := top.push "  output wire [7:0] uio_out,"
  top := top.push "  output wire [7:0] uio_oe,"
  top := top.push "  input  wire       ena,"
  top := top.push "  input  wire       clk,"
  top := top.push "  input  wire       rst_n"
  top := top.push ");"
  top := top.push "  wire [31:0] sram_dout;"
  top := top.push s!"  wire [{inW - 1}:0] in_packed = \{ui_in, uio_in, ena, rst_n, sram_dout};"
  if useAsyncRst then
    top := top.push (s!"  localparam [{aonHiW - 1}:0] AON_HI_RESET_MASK = " ++
      s!"{vMaskSliceHex fullMask gatedHi aonHiW};")
    top := top.push (s!"  localparam [{gatedHi - 1}:0] GATED_RESET_MASK = " ++
      s!"{vMaskSliceHex fullMask 0 gatedHi};")
    top := top.push s!"  reg  [{aonHiW - 1}:0] state_aon_hi_raw_q;"
    top := top.push s!"  reg  [{gatedHi - 1}:0] state_gated_raw_q;"
    top := top.push (s!"  wire [{aonHiW - 1}:0] state_aon_hi_q = " ++
      "state_aon_hi_raw_q ^ AON_HI_RESET_MASK;")
    top := top.push (s!"  wire [{gatedHi - 1}:0] state_gated_q = " ++
      "state_gated_raw_q ^ GATED_RESET_MASK;")
  else
    top := top.push s!"  reg  [{aonHiW - 1}:0] state_aon_hi_q;"
    top := top.push s!"  reg  [{gatedHi - 1}:0] state_gated_q;"
  top := top.push s!"  wire [{stateW - 1}:0] state_q = \{state_aon_hi_q, state_gated_q};"
  top := top.push s!"  wire [{stateW - 1}:0] state_next;"
  top := top.push s!"  wire [{outW - 1}:0] out_packed;"
  top := top.push s!"  wire [{stateW + inW - 1}:0] step_in = \{state_q, in_packed};"
  top := top.push s!"  wire [{stateW + outW - 1}:0] step_out;"
  top := top.push s!"  {topName}_fn_{rootIdx} u_step (.in_bus(step_in), .out_bus(step_out));"
  top := top.push s!"  assign out_packed = step_out[{outW - 1}:0];"
  top := top.push s!"  assign state_next = step_out[{stateW + outW - 1}:{outW}];"
  top := top.push "  wire icg_clk_en = out_packed[104];"
  top := top.push "  wire gclk;"
  for l in emitIcgInstance target "u_icg_main" "clk" "icg_clk_en" "gclk" do
    top := top.push l
  if useAsyncRst then
    top := top.push "  always @(posedge clk or negedge rst_n) begin"
    top := top.push s!"    if (!rst_n) state_aon_hi_raw_q <= {aonHiW}'d0;"
    top := top.push (s!"    else state_aon_hi_raw_q <= state_next[{stateW - 1}:{gatedHi}] ^ " ++
      "AON_HI_RESET_MASK;")
    top := top.push "  end"
    top := top.push "  always @(posedge gclk or negedge rst_n) begin"
    top := top.push s!"    if (!rst_n) state_gated_raw_q <= {gatedHi}'d0;"
    top := top.push (s!"    else state_gated_raw_q <= state_next[{gatedHi - 1}:0] ^ " ++
      "GATED_RESET_MASK;")
    top := top.push "  end"
  else
    top := top.push "  always @(posedge clk) begin"
    top := top.push s!"    state_aon_hi_q <= state_next[{stateW - 1}:{gatedHi}];"
    top := top.push "  end"
    top := top.push "  always @(posedge gclk) begin"
    top := top.push s!"    state_gated_q <= state_next[{gatedHi - 1}:0];"
    top := top.push "  end"
  top := top.push "  (* keep *) wire [7:0] uio_out_masked = out_packed[95:88];"
  top := top.push "  (* keep *) wire [7:0] uio_oe_masked  = out_packed[87:80];"
  top := top.push "  assign uo_out  = out_packed[103:96];"
  top := top.push "  assign uio_out = uio_out_masked;"
  top := top.push "  assign uio_oe  = uio_oe_masked;"
  top := top.push "  RM_IHPSG13_1P_256x32_c2_bm_bist u_sram ("
  top := top.push "    .A_CLK(clk),"
  top := top.push "    .A_MEN(out_packed[79]),"
  top := top.push "    .A_WEN(out_packed[78]),"
  top := top.push "    .A_REN(out_packed[77]),"
  top := top.push "    .A_ADDR(out_packed[76:69]),"
  top := top.push "    .A_DIN(out_packed[68:37]),"
  top := top.push "    .A_BM(out_packed[36:5]),"
  top := top.push "    .A_DLY(1'b1),"
  top := top.push "    .A_DOUT(sram_dout),"
  top := top.push "    .A_BIST_CLK(1'b0),"
  top := top.push "    .A_BIST_EN(out_packed[3]),"
  top := top.push "    .A_BIST_MEN(out_packed[2]),"
  top := top.push "    .A_BIST_WEN(out_packed[1]),"
  top := top.push "    .A_BIST_REN(out_packed[0]),"
  top := top.push "    .A_BIST_ADDR(8'd0),"
  top := top.push "    .A_BIST_DIN(32'd0),"
  top := top.push "    .A_BIST_BM(32'd0)"
  top := top.push "  );"
  top := top.push "endmodule"
  top := top.push "/* verilator lint_on DECLFILENAME */"
  parts := parts.push (String.intercalate "\n" top.toList)
  return String.intercalate "\n" parts.toList ++ "\n"

/-- Emit `tt_um_tv0bio_harvard` Verilog-2001 targeting IHP SG13CMOS5L (`sg13cmos5l_lgcp_1`). -/
def emitTv0BioHarvardCmos5lVerilog (useAsyncRst : Bool := true) : String :=
  emitTv0BioHarvardVerilog .ihpSg13cmos5l useAsyncRst

def tv0BioHarvardIhpAsyncVerilog2001    : String := emitTv0BioHarvardVerilog .ihpSg13g2 true
def tv0BioHarvardIhpM8AsyncVerilog2001  : String := emitTv0BioHarvardVerilog .ihpSg13g2 true
def tv0BioHarvardCmos5lAsyncVerilog2001 : String := emitTv0BioHarvardVerilog .ihpSg13cmos5l true
def tv0BioHarvardBehVerilog2001         : String := emitTv0BioHarvardVerilog .behavioral true

end

public section

/-! ## 4. Layout, Well-Formedness, & Modular `W2AG` Soundness Proofs (`<= std3`) -/

set_option maxRecDepth 4096 in
theorem tv0BioHarvard_layout :
    Tv0HarvardSocIn.qtype.size = 50 ∧ Tv0HarvardSocIn.qtype.hasNoPadding = true ∧
    tv0HarvardSocStateTy.size = 1268 ∧ tv0HarvardSocStateTy.hasNoPadding = true ∧
    Tv0HarvardSocOut.qtype.size = 105 ∧ Tv0HarvardSocOut.qtype.hasNoPadding = true ∧
    Tv0HarvardBoundaryOut.qtype.size = 104 ∧ Tv0HarvardBoundaryOut.qtype.hasNoPadding = true ∧
    structFieldBitRange tv0HarvardSocStateTy "wfe" = some (1165, 1268) ∧
    structFieldBitRange tv0HarvardSocStateTy "timer" = some (1097, 1165) ∧
    structFieldBitRange tv0HarvardSocStateTy "rstSyncTop" = some (1095, 1097) ∧
    structFieldBitRange tv0HarvardSocStateTy "core" = some (562, 1095) ∧
    structFieldBitRange tv0HarvardSocStateTy "fbuf" = some (120, 138) ∧
    structFieldBitRange tv0HarvardSocStateTy "extiPend" = some (46, 54) ∧
    structFieldBitRange tv0HarvardSocStateTy "mixed" = some (0, 46) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4800000 in -- preflight: allow-maxhb: PHOAS roundtrip Wf on 12-block SoC
private theorem qTv0BioHarvardSoc_wf_aux (useClkEnMux : Bool) :
    ({ name := "tt_um_tv0bio_harvard"
     , step := fun var fn =>
        bindQFns (qRvcZcbDecomp (var := var) (fn := fn)) fun rvcFn =>
        bindQFns (qFastMulDiv8SlimPre (var := var) (fn := fn)) fun mulPreFn =>
        bindQFns (qTv0CoreHarvardShared (var := var) (fn := fn)) fun coreFn =>
        bindQFns (qFastMulDiv8SlimPost (var := var) (fn := fn)) fun mulPostFn =>
        bindQFns (qQspiHarvard (var := var) (fn := fn)) fun qspiFn =>
        bindQFns (qUartFifo12 (var := var) (fn := fn)) fun uartFn =>
        bindQFns (qIrqSdtrigCtrl (var := var) (fn := fn)) fun irqFn =>
        bindQFns (qPinmuxIoCfg (var := var) (fn := fn)) fun pinmuxFn =>
        bindQFns (qICacheHarvard (var := var) (fn := fn)) fun icacheFn =>
        bindQFns (qTimerWdtOnly (var := var) (fn := fn)) fun timerFn =>
        bindQFns (qWfePatAon (var := var) (fn := fn)) fun wfeFn =>
        bindQFns (qMixedSigHarvard (var := var) (fn := fn)) fun mixedFn =>
        .retFn "tt_um_tv0bio_harvard" "arg" fun arg =>
          qTv0BioHarvardSocBody arg rvcFn mulPreFn coreFn mulPostFn qspiFn uartFn irqFn pinmuxFn
            icacheFn timerFn wfeFn mixedFn useClkEnMux } :
      QSeqModule Tv0HarvardSocIn.qtype tv0HarvardSocStateTy Tv0HarvardSocOut.qtype).Wf := by
  refine ⟨?_, fun _ h => nomatch h⟩
  intro var1 var2 fn1 fn2
  refine QFnsRel.bindClosed qRvcZcbDecomp_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qFastMulDiv8SlimPre_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qTv0CoreHarvardShared_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qFastMulDiv8SlimPost_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qQspiHarvard_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qUartFifo12_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qIrqSdtrigCtrl_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qPinmuxIoCfg_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qICacheHarvard_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qTimerWdtOnly_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qWfePatAon_wf fun _ _ => ?_
  refine QFnsRel.bindClosed qMixedSigHarvard_wf fun _ _ => ?_
  cases useClkEnMux
  · exact QFnsRel.of_roundtrip
      (.cons (.cons (.cons (.cons (.cons (.cons
        (.cons (.cons (.cons (.cons (.cons (.cons .nil))))))))))))
      (.retFn "tt_um_tv0bio_harvard" "arg" fun arg =>
        qTv0BioHarvardSocBody arg 0 1 2 3 4 5 6 7 8 9 10 11 false)
      rfl rfl
  · exact QFnsRel.of_roundtrip
      (.cons (.cons (.cons (.cons (.cons (.cons
        (.cons (.cons (.cons (.cons (.cons (.cons .nil))))))))))))
      (.retFn "tt_um_tv0bio_harvard" "arg" fun arg =>
        qTv0BioHarvardSocBody arg 0 1 2 3 4 5 6 7 8 9 10 11 true)
      rfl rfl

theorem qTv0BioHarvardSoc_wf : qTv0BioHarvardSoc.Wf := qTv0BioHarvardSoc_wf_aux true

/-- **R33 M2 Emit Module Well-Formedness (`<= std3`):** proves fn `12` (`qTv0BioHarvardSocEmit`)
is PHOAS well-formed alongside `tv0BioHarvardEmitPkg_calleesOk`. -/
theorem qTv0BioHarvardSocEmit_wf : qTv0BioHarvardSocEmit.Wf := qTv0BioHarvardSoc_wf_aux false

set_option maxRecDepth 16384 in
private theorem tv0BioHarvardPkg_calleesOk (useClkEnMux : Bool) (socFn : ModWordFn) :
    let pkg : ModWordPkg :=
      { fns :=
          #[ tv0HarvardFnRvc, tv0HarvardFnMulPre, tv0HarvardFnCore, tv0HarvardFnMulPost
           , tv0HarvardFnQspi, tv0HarvardFnUart, tv0HarvardFnIrq, tv0HarvardFnPinmux
           , tv0HarvardFnICache, tv0HarvardFnTimer, tv0HarvardFnWfe, tv0HarvardFnMixed
           , socFn ] }
    CalleesOk pkg 12 tv0BioHarvardSocCallees
      (bindQFns qRvcZcbDecomp fun rvcFn =>
       bindQFns qFastMulDiv8SlimPre fun mulPreFn =>
       bindQFns qTv0CoreHarvardShared fun coreFn =>
       bindQFns qFastMulDiv8SlimPost fun mulPostFn =>
       bindQFns qQspiHarvard fun qspiFn =>
       bindQFns qUartFifo12 fun uartFn =>
       bindQFns qIrqSdtrigCtrl fun irqFn =>
       bindQFns qPinmuxIoCfg fun pinmuxFn =>
       bindQFns qICacheHarvard fun icacheFn =>
       bindQFns qTimerWdtOnly fun timerFn =>
       bindQFns qWfePatAon fun wfeFn =>
       bindQFns qMixedSigHarvard fun mixedFn =>
       .retFn "tt_um_tv0bio_harvard" "arg" fun arg =>
         qTv0BioHarvardSocBody arg rvcFn mulPreFn coreFn mulPostFn qspiFn uartFn irqFn pinmuxFn
           icacheFn timerFn wfeFn mixedFn useClkEnMux) := by
  intro pkg
  have h0 : ∀ v, pkg.evalFnW 0 (QType.bits 16).size RvcOut.qtype.size
      ((QType.bits 16).pack v) = RvcOut.qtype.pack (qRvcZcbDecomp.interp v) :=
    flattenModQFns_sound pkg 0 [] (fun var fn => qRvcZcbDecomp (var := var) (fn := fn))
      rfl qRvcZcbDecomp_wf trivial
  have h1 : ∀ v, pkg.evalFnW 1 MulDiv8State.qtype.size MulAddReqBundle.qtype.size
      (MulDiv8State.qtype.pack v) = MulAddReqBundle.qtype.pack (qFastMulDiv8SlimPre.interp v) :=
    flattenModQFns_sound pkg 1 [] (fun var fn => qFastMulDiv8SlimPre (var := var) (fn := fn))
      rfl qFastMulDiv8SlimPre_wf trivial
  have h2 : ∀ v, pkg.evalFnW 2
      (QType.pair tv0CoreHarvardStateTy (.pair Tv0CoreHarvardIn.qtype CoreMulAddIn.qtype)).size
      (QType.pair tv0CoreHarvardStateTy
        (.pair Tv0CoreHarvardOut.qtype
          (.pair (.bits 36) (.pair .bool
            (.pair (.bits 32) (.pair (.bits 32)
              (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))))))).size
      ((QType.pair tv0CoreHarvardStateTy
        (.pair Tv0CoreHarvardIn.qtype CoreMulAddIn.qtype)).pack v) =
      (QType.pair tv0CoreHarvardStateTy
        (.pair Tv0CoreHarvardOut.qtype
          (.pair (.bits 36) (.pair .bool
            (.pair (.bits 32) (.pair (.bits 32)
              (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))))))).pack
        (qTv0CoreHarvardShared.interp v) :=
    flattenModQFns_sound pkg 2 [] (fun var fn => qTv0CoreHarvardShared (var := var) (fn := fn))
      rfl qTv0CoreHarvardShared_wf trivial
  have h3 : ∀ v, pkg.evalFnW 3 (QType.pair MulDiv8State.qtype MulDivSharedIn.qtype).size
      (QType.pair MulDiv8State.qtype MulDivOut.qtype).size
      ((QType.pair MulDiv8State.qtype MulDivSharedIn.qtype).pack v) =
      (QType.pair MulDiv8State.qtype MulDivOut.qtype).pack (qFastMulDiv8SlimPost.interp v) :=
    flattenModQFns_sound pkg 3 [] (fun var fn => qFastMulDiv8SlimPost (var := var) (fn := fn))
      rfl qFastMulDiv8SlimPost_wf trivial
  have h4 : ∀ v, pkg.evalFnW 4 (QType.pair QspiHarvardState.qtype QspiHarvardIn.qtype).size
      (QType.pair QspiHarvardState.qtype QspiHarvardOut.qtype).size
      ((QType.pair QspiHarvardState.qtype QspiHarvardIn.qtype).pack v) =
      (QType.pair QspiHarvardState.qtype QspiHarvardOut.qtype).pack (qQspiHarvard.interp v) :=
    flattenModQFns_sound pkg 4 [] (fun var fn => qQspiHarvard (var := var) (fn := fn))
      rfl qQspiHarvard_wf trivial
  have h5 : ∀ v, pkg.evalFnW 5 (QType.pair UartFifo12State.qtype UartFifo12In.qtype).size
      (QType.pair UartFifo12State.qtype UartFifo12Out.qtype).size
      ((QType.pair UartFifo12State.qtype UartFifo12In.qtype).pack v) =
      (QType.pair UartFifo12State.qtype UartFifo12Out.qtype).pack (qUartFifo12.interp v) :=
    flattenModQFns_sound pkg 5 [] (fun var fn => qUartFifo12 (var := var) (fn := fn))
      rfl qUartFifo12_wf trivial
  have h6 : ∀ v, pkg.evalFnW 6 (QType.pair IrqSdtrigState.qtype IrqSdtrigIn.qtype).size
      (QType.pair IrqSdtrigState.qtype IrqSdtrigOut.qtype).size
      ((QType.pair IrqSdtrigState.qtype IrqSdtrigIn.qtype).pack v) =
      (QType.pair IrqSdtrigState.qtype IrqSdtrigOut.qtype).pack (qIrqSdtrigCtrl.interp v) :=
    flattenModQFns_sound pkg 6 [] (fun var fn => qIrqSdtrigCtrl (var := var) (fn := fn))
      rfl qIrqSdtrigCtrl_wf trivial
  have h7 : ∀ v, pkg.evalFnW 7 (QType.pair PinmuxState.qtype PinmuxIn.qtype).size
      (QType.pair PinmuxState.qtype PinmuxOut.qtype).size
      ((QType.pair PinmuxState.qtype PinmuxIn.qtype).pack v) =
      (QType.pair PinmuxState.qtype PinmuxOut.qtype).pack (qPinmuxIoCfg.interp v) :=
    flattenModQFns_sound pkg 7 [] (fun var fn => qPinmuxIoCfg (var := var) (fn := fn))
      rfl qPinmuxIoCfg_wf trivial
  have h8 : ∀ v, pkg.evalFnW 8 (QType.pair ICacheHarvardState.qtype ICacheHarvardIn.qtype).size
      (QType.pair ICacheHarvardState.qtype ICacheHarvardOut.qtype).size
      ((QType.pair ICacheHarvardState.qtype ICacheHarvardIn.qtype).pack v) =
      (QType.pair ICacheHarvardState.qtype ICacheHarvardOut.qtype).pack (qICacheHarvard.interp v) :=
    flattenModQFns_sound pkg 8 [] (fun var fn => qICacheHarvard (var := var) (fn := fn))
      rfl qICacheHarvard_wf trivial
  have h9 : ∀ v, pkg.evalFnW 9 (QType.pair TimerWdtOnlyState.qtype TimerWdtOnlyIn.qtype).size
      (QType.pair TimerWdtOnlyState.qtype TimerWdtOnlyOut.qtype).size
      ((QType.pair TimerWdtOnlyState.qtype TimerWdtOnlyIn.qtype).pack v) =
      (QType.pair TimerWdtOnlyState.qtype TimerWdtOnlyOut.qtype).pack (qTimerWdtOnly.interp v) :=
    flattenModQFns_sound pkg 9 [] (fun var fn => qTimerWdtOnly (var := var) (fn := fn))
      rfl qTimerWdtOnly_wf trivial
  have h10 : ∀ v, pkg.evalFnW 10 (QType.pair WfePatState.qtype WfePatIn.qtype).size
      (QType.pair WfePatState.qtype WfePatOut.qtype).size
      ((QType.pair WfePatState.qtype WfePatIn.qtype).pack v) =
      (QType.pair WfePatState.qtype WfePatOut.qtype).pack (qWfePatAon.interp v) :=
    flattenModQFns_sound pkg 10 [] (fun var fn => qWfePatAon (var := var) (fn := fn))
      rfl qWfePatAon_wf trivial
  have h11 : ∀ v, pkg.evalFnW 11 (QType.pair mixedSigStateTy MixedSigIn.qtype).size
      (QType.pair mixedSigStateTy MixedSigOut.qtype).size
      ((QType.pair mixedSigStateTy MixedSigIn.qtype).pack v) =
      (QType.pair mixedSigStateTy MixedSigOut.qtype).pack (qMixedSigHarvard.interp v) :=
    flattenModQFns_sound pkg 11 [] (fun var fn => qMixedSigHarvard (var := var) (fn := fn))
      rfl qMixedSigHarvard_wf trivial
  dsimp only [tv0BioHarvardSocCallees]
  simp only [List.append_assoc]
  refine calleesOk_bindQFns qRvcZcbDecomp_wf _ _ (by decide) ⟨tv0HarvardFnRvc, rfl, rfl, rfl⟩ h0 ?_
  refine calleesOk_bindQFns qFastMulDiv8SlimPre_wf _ _ (by decide)
    ⟨tv0HarvardFnMulPre, rfl, rfl, rfl⟩ h1 ?_
  refine calleesOk_bindQFns qTv0CoreHarvardShared_wf _ _ (by decide)
    ⟨tv0HarvardFnCore, rfl, rfl, rfl⟩ h2 ?_
  refine calleesOk_bindQFns qFastMulDiv8SlimPost_wf _ _ (by decide)
    ⟨tv0HarvardFnMulPost, rfl, rfl, rfl⟩ h3 ?_
  refine calleesOk_bindQFns qQspiHarvard_wf _ _ (by decide) ⟨tv0HarvardFnQspi, rfl, rfl, rfl⟩ h4 ?_
  refine calleesOk_bindQFns qUartFifo12_wf _ _ (by decide) ⟨tv0HarvardFnUart, rfl, rfl, rfl⟩ h5 ?_
  refine calleesOk_bindQFns qIrqSdtrigCtrl_wf _ _ (by decide) ⟨tv0HarvardFnIrq, rfl, rfl, rfl⟩ h6 ?_
  refine calleesOk_bindQFns qPinmuxIoCfg_wf _ _ (by decide)
    ⟨tv0HarvardFnPinmux, rfl, rfl, rfl⟩ h7 ?_
  refine calleesOk_bindQFns qICacheHarvard_wf _ _ (by decide)
    ⟨tv0HarvardFnICache, rfl, rfl, rfl⟩ h8 ?_
  refine calleesOk_bindQFns qTimerWdtOnly_wf _ _ (by decide)
    ⟨tv0HarvardFnTimer, rfl, rfl, rfl⟩ h9 ?_
  refine calleesOk_bindQFns qWfePatAon_wf _ _ (by decide) ⟨tv0HarvardFnWfe, rfl, rfl, rfl⟩ h10 ?_
  refine calleesOk_bindQFns qMixedSigHarvard_wf _ _ (by decide)
    ⟨tv0HarvardFnMixed, rfl, rfl, rfl⟩ h11 ?_
  simp [CalleesOk]

theorem tv0BioHarvardModPkg_calleesOk :
    CalleesOk tv0BioHarvardModPkg 12 tv0BioHarvardSocCallees
      (qTv0BioHarvardSoc.step QType.interp QType.interpFn) :=
  tv0BioHarvardPkg_calleesOk true tv0HarvardFnSoc

/-- **R31 HIGH-3 Emit Package Callee Soundness (`<= std3`):** proves all 12 flattened submodules
inside `tv0BioHarvardEmitPkg` match `qTv0BioHarvardSocEmit.step` identically. -/
theorem tv0BioHarvardEmitPkg_calleesOk :
    CalleesOk tv0BioHarvardEmitPkg 12 tv0BioHarvardSocCallees
      (qTv0BioHarvardSocEmit.step QType.interp QType.interpFn) :=
  tv0BioHarvardPkg_calleesOk false tv0HarvardFnSocEmit

/-! ## 5. Opaque Submodule Projection & Top-Level Safety Theorems (`<= std3`) -/

private theorem bv1_zero_ite_prod {α β : Type} {ce : BitVec 1}
    (hC : ce = 0#1) {a1 b1 : α} {a2 b2 : β} (h2 : a2 = b2) :
    ((if (ce != 0#1) = true then a1 else b1), a2) = (b1, b2) := by
  subst hC; simp [h2]

private theorem bv1_not_ne0_and_zero {s : BitVec 2} (hBusy : s ≠ 0#2) (x : BitVec 1) :
    (BitVec.ofBool (BitVec.ofBool (BitVec.ofBool (s == 0#2) == 0#1) == 0#1) &&& x) = 0#1 := by
  have hNe : (s == 0#2) = false := beq_false_of_ne hBusy
  rw [hNe]; revert x; decide

private theorem core_upd_halt_noop (c : tv0CoreHarvardStateTy.interp) (pc0 : BitVec 20)
    (qr0 x y : BitVec 1) :
    (c.1,
     (if ((0#1 &&& x) != 0#1) = true then pc0 else c.2.1),
     c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1,
     (if ((0#1 &&& x) != 0#1) = true then qr0
      else c.2.2.2.2.2.2.1 &&& BitVec.ofBool ((0#1 &&& y) == 0#1)),
     c.2.2.2.2.2.2.2) = c := by
  rcases c with ⟨r, pc, h, bo, bd, bm, qr, qm, ⟨⟩⟩
  have h0 : ∀ a : BitVec 1, (0#1 &&& a) = 0#1 := by decide
  have h1 : ∀ a : BitVec 1, (a &&& 1#1) = a := by decide
  simp [h0, h1]

private theorem bv1_quiesc_halt (x nw : BitVec 1) (qs : BitVec 4) (ic : BitVec 2)
    (hNw : nw = 0#1) (hQs : qs = 0#4) (hIc : ic = 0#2) :
    (x &&& (((BitVec.ofBool (nw == 0#1)) &&& BitVec.ofBool (qs == 0#4)) &&&
      BitVec.ofBool (ic == 0#2))) = x := by
  subst hNw; subst hQs; subst hIc; revert x; decide

private theorem core_upd_halt_ite (g : Bool) (c g0 : tv0CoreHarvardStateTy.interp)
    (pc0 : BitVec 20) (qr0 a b0 b x y : BitVec 1) (hH : b = 1#1) :
    let act := a &&& (b0 &&& BitVec.ofBool (b == 0#1))
    (if g then
       (c.1, (if ((act &&& x) != 0#1) = true then pc0 else c.2.1),
        c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1,
        (if ((act &&& x) != 0#1) = true then qr0
         else c.2.2.2.2.2.2.1 &&& BitVec.ofBool ((act &&& y) == 0#1)),
        c.2.2.2.2.2.2.2)
     else g0) = (if g then c else g0) := by
  subst hH
  have hAct : (a &&& (b0 &&& BitVec.ofBool ((1#1 : BitVec 1) == 0#1))) = 0#1 := by
    revert a b0; decide
  dsimp only; rw [hAct, core_upd_halt_noop]
  rfl

private theorem ite_core_halt (c : Bool) (a b : tv0CoreHarvardStateTy.interp) :
    (if c then a else b).2.2.1 = if c then a.2.2.1 else b.2.2.1 := by
  cases c <;> rfl

private theorem wfe_rst_ite_one_eq {rs : BitVec 1} (hRs : rs = 1#1)
    (w stw rstLit : WfePatState.qtype.interp) :
    let b := if (rs != 0#1) = true then w else rstLit
    (b.1, b.2.1, b.2.2.1,
     (if (rs != 0#1) = true then w.2.2.2.1 else stw.2.2.2.1),
     b.2.2.2.2.1,
     (if (rs != 0#1) = true then w.2.2.2.2.2.1 else stw.2.2.2.2.2.1),
     b.2.2.2.2.2.2.1,
     (if (rs != 0#1) = true then w.2.2.2.2.2.2.2.1 else stw.2.2.2.2.2.2.2.1),
     b.2.2.2.2.2.2.2.2) = w := by
  subst hRs
  rcases w with ⟨a, b, c, d, e, f, g, h, rest⟩
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- O(1) modular single-step projection keeping all 12 verified submodules opaque (`<= std3`). -/
private theorem qTv0BioHarvardSoc_step_proj (st : tv0HarvardSocStateTy.interp)
    (inp : Tv0HarvardSocIn) :
    ∃ (coreIn : Tv0CoreHarvardIn) (coreMa : CoreMulAddIn) (qspiIn : QspiHarvardIn)
      (pinIn : PinmuxIn) (icIn : ICacheHarvardIn) (wfeIn : WfePatIn),
      let res      := qTv0BioHarvardSoc.stepFn st inp.toQ
      let out      := Tv0HarvardSocOut.ofQ res.2
      let wfeRes   := qWfePatAon.interp (st.1, wfeIn.toQ)
      let coreRes  := qTv0CoreHarvardShared.interp (st.2.2.2.1, (coreIn.toQ, coreMa.toQ))
      let qspiRes  := qQspiHarvard.interp (st.2.2.2.2.2.1, qspiIn.toQ)
      let pinRes   := qPinmuxIoCfg.interp (st.2.2.2.2.2.2.2.2.1, pinIn.toQ)
      let icRes    := qICacheHarvard.interp (st.2.2.2.2.2.2.2.2.2.1, icIn.toQ)
      let clkEn    := (WfePatOut.ofQ wfeRes.2).clkEn
      let rstSyncQ := tv0HRstSyncQ st
      (inp.rst_n = 0#1 → res.1 = tv0HarvardResetState) ∧
      (inp.rst_n = 1#1 → rstSyncQ = 1#1 → res.1.1 = wfeRes.1) ∧
      out.clk_en = (rstSyncQ &&& clkEn) ∧
      out.uo_out = (PinmuxOut.ofQ pinRes.2).uoOut ∧
      out.uio_out = (if (rstSyncQ != 0#1) = true then (PinmuxOut.ofQ pinRes.2).uioOut else 0#8) ∧
      out.uio_oe = (if (rstSyncQ != 0#1) = true then (PinmuxOut.ofQ pinRes.2).uioOe else 0#8) ∧
      out.sram_men = (rstSyncQ &&& (ICacheHarvardOut.ofQ icRes.2).sramMen) ∧
      out.sram_wen = (rstSyncQ &&& (ICacheHarvardOut.ofQ icRes.2).sramWen) ∧
      out.sram_ren = (rstSyncQ &&& (ICacheHarvardOut.ofQ icRes.2).sramRen) ∧
      out.sram_dly = (ICacheHarvardOut.ofQ icRes.2).sramDly ∧
      out.sram_bist_en = (ICacheHarvardOut.ofQ icRes.2).sramBistEn ∧
      out.sram_bist_men = (ICacheHarvardOut.ofQ icRes.2).sramBistMen ∧
      out.sram_bist_wen = (ICacheHarvardOut.ofQ icRes.2).sramBistWen ∧
      out.sram_bist_ren = (ICacheHarvardOut.ofQ icRes.2).sramBistRen ∧
      pinIn.qspiUioOut = (QspiHarvardOut.ofQ qspiRes.2).uioOut ∧
      pinIn.bioOut = (Tv0CoreHarvardOut.ofQ coreRes.2.1).bioOut ∧
      coreIn.rstN = tv0HWarmRstN st inp ∧
      qspiIn.rstN = tv0HWarmRstN st inp ∧
      qspiIn.coldRstN = 1#1 ∧
      pinIn.rstN = 1#1 ∧
      pinIn.ena = inp.ena ∧
      icIn.rstN = tv0HWarmRstN st inp ∧
      icIn.clkEn = clkEn ∧
      wfeIn.rstN = 1#1 ∧
      wfeIn.wdtTripped = (TimerWdtOnlyState.ofQ st.2.1).wdtTripped ∧
      ((TimerWdtOnlyState.ofQ st.2.1).wdtTripped = 0#1 →
        (QspiHarvardState.ofQ st.2.2.2.2.2.1).state = 0#4 →
        (ICacheHarvardState.ofQ st.2.2.2.2.2.2.2.2.2.1).ccState = 0#2 →
        wfeIn.coreHalted = tv0HCoreHalt st) ∧
      (tv0HAdcState st ≠ 0#2 → wfeIn.sleepReq = 0#1) ∧
      (inp.rst_n = 1#1 → tv0HCoreHalt st = 1#1 →
        res.1.2.2.2.1 =
          (if ((rstSyncQ &&& clkEn) != 0#1) = true
           then coreRes.1 else st.2.2.2.1)) ∧
      (inp.rst_n = 1#1 → (rstSyncQ &&& clkEn) = 0#1 → res.1.2.2.2 = st.2.2.2) := by
  rcases inp with ⟨ui, uio, en, rn, sd⟩
  let i0 : Tv0HarvardSocIn :=
    { ui_in := ui, uio_in := uio, ena := en, rst_n := rn, sram_dout := sd }
  have hStepEq : qTv0BioHarvardSoc.stepFn st i0.toQ =
      (qTv0BioHarvardSocBody (st, i0.toQ)
        qRvcZcbDecomp.interp qFastMulDiv8SlimPre.interp qTv0CoreHarvardShared.interp
        qFastMulDiv8SlimPost.interp qQspiHarvard.interp qUartFifo12.interp qIrqSdtrigCtrl.interp
        qPinmuxIoCfg.interp qICacheHarvard.interp qTimerWdtOnly.interp
        qWfePatAon.interp qMixedSigHarvard.interp true).interp := by
    dsimp only [qTv0BioHarvardSoc, QSeqModule.stepFn, qTv0BioHarvardSocStep]
    repeat rw [bindQFns_interp]
    rfl
  rw [hStepEq]
  have hBind :
      ∀ (rvcF : QType.interpFn (.bits 16) RvcOut.qtype)
        (mulPreF : QType.interpFn MulDiv8State.qtype MulAddReqBundle.qtype)
        (coreF : QType.interpFn
                   (.pair tv0CoreHarvardStateTy (.pair Tv0CoreHarvardIn.qtype CoreMulAddIn.qtype))
                   (.pair tv0CoreHarvardStateTy
                     (.pair Tv0CoreHarvardOut.qtype
                       (.pair (.bits 36) (.pair .bool
                         (.pair (.bits 32) (.pair (.bits 32)
                           (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))))))))
        (mulPostF : QType.interpFn (.pair MulDiv8State.qtype MulDivSharedIn.qtype)
                      (.pair MulDiv8State.qtype MulDivOut.qtype))
        (qspiF : QType.interpFn (.pair QspiHarvardState.qtype QspiHarvardIn.qtype)
                   (.pair QspiHarvardState.qtype QspiHarvardOut.qtype))
        (uartF : QType.interpFn (.pair UartFifo12State.qtype UartFifo12In.qtype)
                   (.pair UartFifo12State.qtype UartFifo12Out.qtype))
        (irqF : QType.interpFn (.pair IrqSdtrigState.qtype IrqSdtrigIn.qtype)
                  (.pair IrqSdtrigState.qtype IrqSdtrigOut.qtype))
        (pinF : QType.interpFn (.pair PinmuxState.qtype PinmuxIn.qtype)
                  (.pair PinmuxState.qtype PinmuxOut.qtype))
        (icF : QType.interpFn (.pair ICacheHarvardState.qtype ICacheHarvardIn.qtype)
                 (.pair ICacheHarvardState.qtype ICacheHarvardOut.qtype))
        (tmrF : QType.interpFn (.pair TimerWdtOnlyState.qtype TimerWdtOnlyIn.qtype)
                  (.pair TimerWdtOnlyState.qtype TimerWdtOnlyOut.qtype))
        (wfeF : QType.interpFn (.pair WfePatState.qtype WfePatIn.qtype)
                  (.pair WfePatState.qtype WfePatOut.qtype))
        (mixF : QType.interpFn (.pair mixedSigStateTy MixedSigIn.qtype)
                  (.pair mixedSigStateTy MixedSigOut.qtype)),
      ∃ (cQ : Tv0CoreHarvardIn.qtype.interp) (maQ : CoreMulAddIn.qtype.interp)
        (qQ : QspiHarvardIn.qtype.interp) (pQ : PinmuxIn.qtype.interp)
        (icQ : ICacheHarvardIn.qtype.interp) (wQ : WfePatIn.qtype.interp),
        let inp := ({ ui_in := ui, uio_in := uio, ena := en, rst_n := rn, sram_dout :=
          sd } : Tv0HarvardSocIn)
        let res := (qTv0BioHarvardSocBody (st, inp.toQ)
          rvcF mulPreF coreF mulPostF qspiF uartF irqF pinF icF tmrF wfeF mixF true).interp
        let out := Tv0HarvardSocOut.ofQ res.2
        let wfeRes := wfeF (st.1, wQ)
        let coreRes := coreF (st.2.2.2.1, (cQ, maQ))
        let qspiRes := qspiF (st.2.2.2.2.2.1, qQ)
        let pinRes := pinF (st.2.2.2.2.2.2.2.2.1, pQ)
        let icRes := icF (st.2.2.2.2.2.2.2.2.2.1, icQ)
        let clkEn := (WfePatOut.ofQ wfeRes.2).clkEn
        let rstSyncQ := tv0HRstSyncQ st
        (rn = 0#1 → res.1 = tv0HarvardResetState) ∧
        (rn = 1#1 → rstSyncQ = 1#1 → res.1.1 = wfeRes.1) ∧
        out.clk_en = (rstSyncQ &&& clkEn) ∧
        out.uo_out = (PinmuxOut.ofQ pinRes.2).uoOut ∧
        out.uio_out = (if (rstSyncQ != 0#1) = true then (PinmuxOut.ofQ pinRes.2).uioOut else 0#8) ∧
        out.uio_oe = (if (rstSyncQ != 0#1) = true then (PinmuxOut.ofQ pinRes.2).uioOe else 0#8) ∧
        out.sram_men = (rstSyncQ &&& (ICacheHarvardOut.ofQ icRes.2).sramMen) ∧
        out.sram_wen = (rstSyncQ &&& (ICacheHarvardOut.ofQ icRes.2).sramWen) ∧
        out.sram_ren = (rstSyncQ &&& (ICacheHarvardOut.ofQ icRes.2).sramRen) ∧
        out.sram_dly = (ICacheHarvardOut.ofQ icRes.2).sramDly ∧
        out.sram_bist_en = (ICacheHarvardOut.ofQ icRes.2).sramBistEn ∧
        out.sram_bist_men = (ICacheHarvardOut.ofQ icRes.2).sramBistMen ∧
        out.sram_bist_wen = (ICacheHarvardOut.ofQ icRes.2).sramBistWen ∧
        out.sram_bist_ren = (ICacheHarvardOut.ofQ icRes.2).sramBistRen ∧
        (PinmuxIn.ofQ pQ).qspiUioOut = (QspiHarvardOut.ofQ qspiRes.2).uioOut ∧
        (PinmuxIn.ofQ pQ).bioOut = (Tv0CoreHarvardOut.ofQ coreRes.2.1).bioOut ∧
        (Tv0CoreHarvardIn.ofQ cQ).rstN = tv0HWarmRstN st inp ∧
        (QspiHarvardIn.ofQ qQ).rstN = tv0HWarmRstN st inp ∧
        (QspiHarvardIn.ofQ qQ).coldRstN = 1#1 ∧
        (PinmuxIn.ofQ pQ).rstN = 1#1 ∧
        (PinmuxIn.ofQ pQ).ena = en ∧
        (ICacheHarvardIn.ofQ icQ).rstN = tv0HWarmRstN st inp ∧
        (ICacheHarvardIn.ofQ icQ).clkEn = clkEn ∧
        (WfePatIn.ofQ wQ).rstN = 1#1 ∧
        (WfePatIn.ofQ wQ).wdtTripped = (TimerWdtOnlyState.ofQ st.2.1).wdtTripped ∧
        ((TimerWdtOnlyState.ofQ st.2.1).wdtTripped = 0#1 →
          (QspiHarvardState.ofQ st.2.2.2.2.2.1).state = 0#4 →
          (ICacheHarvardState.ofQ st.2.2.2.2.2.2.2.2.2.1).ccState = 0#2 →
          (WfePatIn.ofQ wQ).coreHalted = tv0HCoreHalt st) ∧
        (tv0HAdcState st ≠ 0#2 → (WfePatIn.ofQ wQ).sleepReq = 0#1) ∧
        (rn = 1#1 → tv0HCoreHalt st = 1#1 →
          res.1.2.2.2.1 =
            (if ((rstSyncQ &&& clkEn) != 0#1) = true
             then coreRes.1 else st.2.2.2.1)) ∧
        (rn = 1#1 → (rstSyncQ &&& clkEn) = 0#1 → res.1.2.2.2 = st.2.2.2) := by
    intro rvcF mulPreF coreF mulPostF qspiF uartF irqF pinF icF tmrF wfeF mixF
    dsimp only [qTv0BioHarvardSocBody, Tv0HarvardSocIn.toQ, Tv0HarvardSocOut.ofQ,
      Tv0HarvardSocOut.toBoundary, Tv0HarvardBoundaryOut.toSramFullPins,
      ICacheHarvardOut.ofQ, ICacheHarvardOut.toSramFullPins,
      PinmuxOut.ofQ, QspiHarvardOut.ofQ, TimerWdtOnlyOut.ofQ, WfePatOut.ofQ,
      Tv0CoreHarvardIn.ofQ, Tv0CoreHarvardOut.ofQ, CoreMulAddIn.ofQ,
      QspiHarvardIn.ofQ, PinmuxIn.ofQ, ICacheHarvardIn.ofQ, WfePatIn.ofQ,
      WfePatState.ofQ, PinmuxState.ofQ, TimerWdtOnlyState.ofQ, QspiHarvardState.ofQ,
      ICacheHarvardState.ofQ, AdcAssistState.ofQ, tv0HRstSyncQ, tv0HCoreHalt, tv0HAdcState,
      tv0HWarmRstN, qSocActiveCpu, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
    refine ⟨_, _, _, _, _, _, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro hR; subst hR; rfl
    · intro hR hRs; subst hR
      dsimp only [QType.structGetAt, QType.structUpdAt, tv0HarvardSocStateTy, WfePatState.qtype,
        QType.default, QType.defaultStruct,
        show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact wfe_rst_ite_one_eq hRs _ _ _
    · intro hNw hQs hIc
      exact bv1_quiesc_halt _ _ _ _ hNw hQs hIc
    · intro hBusy
      exact bv1_not_ne0_and_zero hBusy _
    · intro hR hH; subst hR
      dsimp only [QType.structGetAt, QType.structUpdAt, tv0HarvardSocStateTy,
        tv0CoreHarvardStateTy, QType.default, QType.defaultStruct,
        show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact core_upd_halt_ite _ _ _ _ _ _ _ _ _ _ hH
    · intro hR h0; subst hR
      dsimp only [QType.structGetAt, QType.structUpdAt, tv0HarvardSocStateTy,
        QType.default, QType.defaultStruct,
        show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      repeat apply bv1_zero_ite_prod h0
      rfl
  obtain ⟨cQ, maQ, qQ, pQ, icQ, wQ, h⟩ :=
    hBind qRvcZcbDecomp.interp qFastMulDiv8SlimPre.interp qTv0CoreHarvardShared.interp
      qFastMulDiv8SlimPost.interp qQspiHarvard.interp qUartFifo12.interp qIrqSdtrigCtrl.interp
      qPinmuxIoCfg.interp qICacheHarvard.interp qTimerWdtOnly.interp qWfePatAon.interp
      qMixedSigHarvard.interp
  refine ⟨Tv0CoreHarvardIn.ofQ cQ, CoreMulAddIn.ofQ maQ, QspiHarvardIn.ofQ qQ,
    PinmuxIn.ofQ pQ, ICacheHarvardIn.ofQ icQ, WfePatIn.ofQ wQ, ?_⟩
  simpa [Tv0CoreHarvardIn.toQ_ofQ, CoreMulAddIn.toQ_ofQ, QspiHarvardIn.toQ_ofQ,
    PinmuxIn.toQ_ofQ, ICacheHarvardIn.toQ_ofQ, WfePatIn.toQ_ofQ] using h

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
private theorem bv1_zero_and_soc (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide
private theorem bv1_one_and_not_zero : (1#1 &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)) = 1#1 := by
  decide

/-- **T2a Async-Assert Reset State Clear (`<= std3`, B2):**
`inp.rst_n = 0#1` unconditionally clears the entire `1,249`-FF state to `tv0HarvardResetState`
(matching async `RESET_B = rst_n` on all DFFs and `dlhrq_1` latches), including
`tv0HRstSyncQ nxt = 0#1`. -/
theorem tv0BioHarvard_async_rst_clears_state (st : tv0HarvardSocStateTy.interp)
    (inp : Tv0HarvardSocIn) (hRst : inp.rst_n = 0#1) :
    let nxt := (qTv0BioHarvardSoc.stepFn st inp.toQ).1
    nxt = tv0HarvardResetState ∧ tv0HRstSyncQ nxt = 0#1 := by
  obtain ⟨_, _, _, _, _, _, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  have hEq := h.1 hRst
  exact ⟨hEq, by rw [hEq]; rfl⟩

/-- **T2a Synchronized Reset Safety (`<= std3`, B2):** Whenever `tv0HRstSyncQ st = 0#1`
(entered asynchronously within ~0.35 ns of `rst_n = 0` via `rst_n_sync_q`'s `RESET_B`),
the SoC unconditionally tri-states `uio_oe = 0#8`, clears `uio_out = 0#8`, gates `clk_en = 0#1`,
and suppresses SRAM (`sram_men = 0`, `sram_wen = 0`, `sram_ren = 0`). -/
theorem tv0BioHarvard_rst_releases_uio (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn)
    (hRstSync : tv0HRstSyncQ st = 0#1) :
    let out := Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 ∧
    out.sram_wen = 0#1 ∧ out.sram_ren = 0#1 ∧ out.sram_men = 0#1 ∧ out.clk_en = 0#1 := by
  obtain ⟨_, _, _, _, _, _, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, _, hClk, _, hUioOut, hUioOe, hMen, hWen, hRen, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hUioOe, hRstSync]; rfl
  · rw [hUioOut, hRstSync]; rfl
  · rw [hWen, hRstSync]; exact bv1_zero_and_soc _
  · rw [hRen, hRstSync]; exact bv1_zero_and_soc _
  · rw [hMen, hRstSync]; exact bv1_zero_and_soc _
  · rw [hClk, hRstSync]; exact bv1_zero_and_soc _

/-- **T2b Tile Deselect Safety (`<= std3`):** `ena = 0#1` unconditionally tri-states `uio_oe = 0#8`
and clears `uio_out = 0#8`. -/
theorem tv0BioHarvard_dis_releases_uio (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn)
    (hDis : inp.ena = 0#1) :
    let out := Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 := by
  obtain ⟨_, _, _, pinIn, _, _, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, _, _, _, hUioOut, hUioOe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPinE, _⟩
  have hPin := pinmux_rst_or_dis_releases_uio (PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1) pinIn
    (Or.inr (hPinE.trans hDis))
  dsimp only [pinmuxStep] at hPin
  rw [PinmuxState.toQ_ofQ] at hPin
  dsimp only
  rw [hUioOe, hUioOut, hPin.1, hPin.2]
  exact ⟨by split <;> rfl, by split <;> rfl⟩

/-- **T3 Sticky Fail-Closed `HALT` + Quiescent Clock Gating (`<= std3`, R2 `CRIT-1`):**
Post-reset (`rst_n = 1`, `rstSyncQ = 1`, `rstSync[2] = 1`, no active WDT warm reset), when
`core.halted = 1#1`, core state is preserved verbatim unconditionally, and once QSPI + ICache are
quiescent (`state = 0`, `ccState = 0`), `wfe.clkEnQ` is forced to `0#1`. -/
theorem tv0BioHarvard_halt_absorbing (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn)
    (hRst : inp.rst_n = 1#1)
    (hRstSync : tv0HRstSyncQ st = 1#1)
    (hSync : (WfePatState.ofQ st.1).rstSync.extractLsb' 2 1 = 1#1)
    (hNoWdt : (TimerWdtOnlyState.ofQ st.2.1).wdtTripped = 0#1)
    (hHalt : tv0HCoreHalt st = 1#1) :
    let nxt := (qTv0BioHarvardSoc.stepFn st inp.toQ).1
    nxt.2.2.2.1 = st.2.2.2.1 ∧
    ((QspiHarvardState.ofQ st.2.2.2.2.2.1).state = 0#4 →
      (ICacheHarvardState.ofQ st.2.2.2.2.2.2.2.2.2.1).ccState = 0#2 →
      (WfePatState.ofQ nxt.1).clkEnQ = 0#1) := by
  obtain ⟨coreIn, coreMa, _, _, _, wfeIn, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, hWfeN, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCoreR, _, _, _, _, _, _,
    hWfeR, hWfeW, hWfeH, _, hCoreN, _⟩
  have hCoreR1 : coreIn.rstN = 1#1 := by
    rw [hCoreR, tv0HWarmRstN, hNoWdt]; rfl
  have hH := qTv0CoreHarvardShared_halt_absorbing st.2.2.2.1 coreIn coreMa hCoreR1 hHalt
  constructor
  · rw [hCoreN hRst hHalt, hH.1]; split <;> rfl
  · intro hQs hIc
    have hG := wfePatAon_halt_gates_clk (WfePatState.ofQ st.1) wfeIn hWfeR
      hSync (hWfeW.trans hNoWdt) ((hWfeH hNoWdt hQs hIc).trans hHalt)
    dsimp only [wfePatAonStep] at hG
    rw [WfePatState.toQ_ofQ] at hG
    rw [hWfeN hRst hRstSync]; exact hG

/-- **T4 Stock-QSPI Mode `00` / Safe-Boot Mode `11` Flash Read-Only Structural Invariant
(`<= std3`):**
In Stock QSPI (`bootPort = 0#2`) or SRAM-Free Safe Boot (`bootPort = 3#2`), when `rstSyncQ = 1`,
`ena = 1`, and Flash `CS0#` (`uio_out[0] = 0`) is active, `qspi.isWrite = 0#1` and
`qspi.rawActQ = 0#1` (even during a WDT warm reset!). -/
theorem tv0BioHarvard_flash_read_only (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn)
    (hRstSync : tv0HRstSyncQ st = 1#1) (hEna : inp.ena = 1#1)
    (hMode0 : tv0HBootPort st = 0#2 ∨ tv0HBootPort st = 3#2) :
    let out := Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2
    out.uio_out.extractLsb' 0 1 = 0#1 →
      (QspiHarvardState.ofQ st.2.2.2.2.2.1).isWrite = 0#1 ∧
      (QspiHarvardState.ofQ st.2.2.2.2.2.1).rawActQ = 0#1 := by
  obtain ⟨_, _, qspiIn, pinIn, _, _, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, _, _, _, hUioOut, _, _, _, _, _, _, _, _, _, hPinQo, _, _, _, hQCold, hPinR,
    hPinE, _⟩
  have hPm := pinmux_qspi_mode0_blocks_bio_uio (PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1) pinIn hMode0
  dsimp only [pinmuxStep] at hPm
  rw [PinmuxState.toQ_ofQ] at hPm
  dsimp only
  intro hCs0
  have hUioOut1 : (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2).uio_out =
      (PinmuxOut.ofQ (qPinmuxIoCfg.interp (st.2.2.2.2.2.2.2.2.1, pinIn.toQ)).2).uioOut := by
    rw [hUioOut, hRstSync]; rfl
  have hPmRE := hPm.2.2 hPinR (hPinE.trans hEna)
  rcases bv1_cases (PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1).bootSampled with hB0 | hB1
  · have hOutC1 := hUioOut1.trans (hPmRE.1 (Or.inl hB0)).2
    rw [hOutC1] at hCs0
    exact absurd hCs0 (by decide)
  · rcases bv1_cases (PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1).bootReady with hBr0 | hBr1
    · have hOutC1 := hUioOut1.trans (hPmRE.1 (Or.inr hBr0)).2
      rw [hOutC1] at hCs0
      exact absurd hCs0 (by decide)
    · have hExt0 : ∀ v : BitVec 8, (v.extractLsb' 0 6).extractLsb' 0 1 = v.extractLsb' 0 1 := by
        decide
      have hUioLo6 :
          (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2).uio_out.extractLsb' 0 6 =
          (QspiHarvardOut.ofQ
            (qQspiHarvard.interp (st.2.2.2.2.2.1, qspiIn.toQ)).2).uioOut.extractLsb' 0 6 := by
        rw [hUioOut1, (hPmRE.2 hB1 hBr1).1, hPinQo]
      have hCs0Q :
          (QspiHarvardOut.ofQ
            (qQspiHarvard.interp (st.2.2.2.2.2.1, qspiIn.toQ)).2).uioOut.extractLsb' 0 1 = 0#1 := by
        rw [← hExt0, ← hUioLo6, hExt0]; exact hCs0
      have hQro := qspiHarvard_flash_read_only (QspiHarvardState.ofQ st.2.2.2.2.2.1) qspiIn
      dsimp only [qspiHarvardStep] at hQro
      rw [QspiHarvardState.toQ_ofQ] at hQro
      have hBit0 :
          (QspiHarvardOut.ofQ (qQspiHarvard.interp (st.2.2.2.2.2.1, qspiIn.toQ)).2).flashCsN =
          (QspiHarvardOut.ofQ
            (qQspiHarvard.interp (st.2.2.2.2.2.1, qspiIn.toQ)).2).uioOut.extractLsb' 0 1 := by
        have hB := qspiHarvard_flashCsN_eq_uioOut_bit0
          (QspiHarvardState.ofQ st.2.2.2.2.2.1) qspiIn hQCold
        dsimp only [qspiHarvardStep] at hB
        rw [QspiHarvardState.toQ_ofQ] at hB
        exact hB
      have hRes := hQro (hBit0.trans hCs0Q)
      exact ⟨hRes.1, hRes.2.1⟩

/-- **Foundry SRAM Pin Contract (`<= std3`):** On EVERY clock cycle and across ALL states/inputs,
`qTv0BioHarvardSoc` unconditionally satisfies `IhpSram1pPinsOk` (`A_DLY = 1#1`,
all BIST pins `= 0#1`) and drives `sram_men = out.clk_en` (`A_MEN = icg_clk_en`). -/
theorem tv0BioHarvard_sram_pins_ok (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn) :
    let out := Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2
    IhpSram1pPinsOk out.toBoundary.toSramFullPins ∧ out.sram_men = out.clk_en := by
  obtain ⟨_, _, _, _, icIn, _, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, _, hClk, _, _, _, hMen, _, _, hDly, hBe, hBm, hBw, hBr, _, _, _, _, _, _, _,
    _, hIcClk, _⟩
  have hOk := icacheHarvard_sram_pins_ok (ICacheHarvardState.ofQ st.2.2.2.2.2.2.2.2.2.1) icIn
  dsimp only [icacheHarvardStep, IhpSram1pPinsOk, ICacheHarvardOut.toSramFullPins] at hOk
  rw [ICacheHarvardState.toQ_ofQ] at hOk
  dsimp only [IhpSram1pPinsOk, Tv0HarvardSocOut.toBoundary, Tv0HarvardBoundaryOut.toSramFullPins]
  refine ⟨⟨hDly.trans hOk.1.1, hBe.trans hOk.1.2.1, hBm.trans hOk.1.2.2.1,
      hBw.trans hOk.1.2.2.2.1, hBr.trans hOk.1.2.2.2.2⟩, ?_⟩
  rw [hMen, hOk.2, hIcClk, hClk]

/-- **Dual-Bank Clock-Gating Stutter (`<= std3`):** Outside async reset (`rst_n = 1`), whenever
`out.clk_en = 0#1` (B2 2-cycle reset sync, WFE sleep, tile deselect, or sticky HALT), the entire
`1,076`-FF clock-gated bank freezes bit-for-bit identically while Always-On (`wfe`, `timer`,
`rstSyncTop` = `173` FFs) stays live! -/
theorem tv0BioHarvard_gated_stutters_when_asleep (st : tv0HarvardSocStateTy.interp)
    (inp : Tv0HarvardSocIn) (hRst : inp.rst_n = 1#1)
    (hOff : (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2).clk_en = 0#1) :
    (qTv0BioHarvardSoc.stepFn st inp.toQ).1.2.2.2 = st.2.2.2 := by
  obtain ⟨_, _, _, _, _, _, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, _, hClk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hStut⟩
  exact hStut hRst (hClk.symm.trans hOff)

/-- **Red-Team Fix #1 (SoC-level Startup Contention Safety, `<= std3`):** While `bootSampled = 0#1`
(across reset release before `bootPort` latches `uiSync2[7:6]`), the full `TV0Bio-Harvard` SoC
unconditionally tri-states `uio_oe = 0#8` so `strap 01`/`10` never contend with external peers! -/
theorem tv0BioHarvard_unsampled_boot_tristates_uio (st : tv0HarvardSocStateTy.interp)
    (inp : Tv0HarvardSocIn) (hUnsamp : tv0HBootSampled st = 0#1) :
    (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.stepFn st inp.toQ).2).uio_oe = 0#8 := by
  obtain ⟨_, _, _, pinIn, _, _, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, _, _, _, _, hUioOe, _⟩
  have hPin := pinmux_unsampled_boot_tristates_uio (PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1) pinIn
    hUnsamp
  dsimp only [pinmuxStep] at hPin
  rw [PinmuxState.toQ_ofQ] at hPin
  rw [hUioOe, hPin]; split <;> rfl

/-- **Red-Team Fix #2 (SoC-level `AdcAssist` Sleep Guard, `<= std3`):** Whenever the 1-bit `ΣΔ`
`AdcAssist` conversion window is active (`tv0HAdcState st ≠ 0#2`), `qTv0BioHarvardSoc` suppresses
`wfeIn.sleepReq = 0#1`, preventing WFE clock-gating from freezing feedback mid-window! -/
theorem tv0BioHarvard_adcBusy_blocks_sleep (st : tv0HarvardSocStateTy.interp)
    (inp : Tv0HarvardSocIn) (hRst : inp.rst_n = 1#1) (hRstSync : tv0HRstSyncQ st = 1#1)
    (hBusy : tv0HAdcState st ≠ 0#2) :
    ∃ wfeIn : WfePatIn,
      (qTv0BioHarvardSoc.stepFn st inp.toQ).1.1 = (qWfePatAon.interp (st.1, wfeIn.toQ)).1 ∧
      wfeIn.sleepReq = 0#1 := by
  obtain ⟨_, _, _, _, _, wfeIn, h⟩ := qTv0BioHarvardSoc_step_proj st inp
  rcases h with ⟨_, hWfeN, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hNoSlp, _⟩
  exact ⟨wfeIn, hWfeN hRst hRstSync, hNoSlp hBusy⟩

/-- **Fetch-Buffer Controller Flush Contract (`<= std3`):** `qSocPipeNextBody` synchronously clears
`fbufValid = 0#1` and `fbufPend = 0#1` on warm/cold reset (`warmRstN = 0#1`), on cold `FETCH`
(including vectored M-mode IRQ `fetchTrap`), and on ANY active committing flush (`FENCE.I`, `WFI`,
`MRET`, `EBREAK`, halt, or non-sequential control transfer `nextPc != seqPc`). -/
theorem socPipeNext_flush (p : SocPipeNextIn) :
    let o := socPipeNext p
    (p.warmRstN = 0#1 → o.fbufValid = 0#1 ∧ o.fbufPend = 0#1) ∧
    (p.activeCpu = 1#1 → p.fsm = 0#3 → o.fbufValid = 0#1 ∧ o.fbufPend = 0#1) ∧
    (p.activeCpu = 1#1 → p.fsm ≠ 0#3 → p.fsm ≠ 1#3 →
      p.coreCommit = 1#1 → p.isAnyFlush = 1#1 →
      o.fbufValid = 0#1 ∧ o.fbufPend = 0#1) := by
  rcases p with
    ⟨wr, ac, fsm, is_, iwh, iic, iv, fh16, fv, fp, cws, fh, fi, fval, ihc, qw, ft, iud,
     nsc, srh, swp, cc, iaf, frh, onr, osr, osnh, olh, ohp, opf, imo, iwo, wrp,
     ilo, iso, mil, mis, imm, iur, idt, ips, msr, moff, rsr, isr⟩
  refine ⟨fun hW => ?_, fun hA hF => ?_, fun hA hF0 hF1 hC hFl => ?_⟩
  · subst hW
    dsimp only [socPipeNext, qSocPipeNextBody, QEExpr.interp, QExpr.interp, QBinop.interp,
      QUnop.interp, SocPipeNextIn.toQ, SocPipeNextOut.ofQ, SocPipeNextOut.qtype, QType.default,
      QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte, and_self]
  · subst hA; subst hF
    rcases bv1_cases wr with rfl | rfl <;>
    · dsimp only [socPipeNext, qSocPipeNextBody, QEExpr.interp, QExpr.interp, QBinop.interp,
        QUnop.interp, SocPipeNextIn.toQ, SocPipeNextOut.ofQ, SocPipeNextOut.qtype, QType.default,
        QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [↓reduceIte, Bool.false_eq_true, and_self]
  · subst hA; subst hC; subst hFl
    have hNe0 : (fsm == 0#3) = false := beq_false_of_ne hF0
    have hNe1 : (fsm == 1#3) = false := beq_false_of_ne hF1
    rcases bv1_cases wr with rfl | rfl <;>
    · dsimp only [socPipeNext, qSocPipeNextBody, QEExpr.interp, QExpr.interp, QBinop.interp,
        QUnop.interp, SocPipeNextIn.toQ, SocPipeNextOut.ofQ, SocPipeNextOut.qtype, QType.default,
        QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [hNe0, hNe1, ↓reduceIte, Bool.false_eq_true,
        and_self]

private theorem bv1_or_one_l (x : BitVec 1) : (1#1 ||| x) = 1#1 := by revert x; decide
private theorem bv1_or_one_r (x : BitVec 1) : (x ||| 1#1) = 1#1 := by revert x; decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- O(1) modular fetch-buffer projection binding `pipeIn` explicitly to `(st, inp)` (`<= std3`,
Reviewer 11 `HIGH-1` non-vacuous binding!). -/
private theorem qTv0BioHarvardSoc_fbuf_proj (st : tv0HarvardSocStateTy.interp)
    (inp : Tv0HarvardSocIn) (hR : inp.rst_n = 1#1) :
    ∃ (coreIn : Tv0CoreHarvardIn) (wfeIn : WfePatIn) (pipeIn : SocPipeNextIn),
      let res     := qTv0BioHarvardSoc.stepFn st inp.toQ
      let out     := Tv0HarvardSocOut.ofQ res.2
      let wfeRes  := qWfePatAon.interp (st.1, wfeIn.toQ)
      let coreRes := qTv0CoreHarvardShared.interp (st.2.2.2.1, (coreIn.toQ, (tv0HCoreMa st).toQ))
      let coreOut := Tv0CoreHarvardOut.ofQ coreRes.2.1
      let clkEn   := (WfePatOut.ofQ wfeRes.2).clkEn
      let pOut    := socPipeNext pipeIn
      out.clk_en = (tv0HRstSyncQ st &&& clkEn) ∧
      coreIn.rstN = tv0HWarmRstN st inp ∧
      coreIn.instr = tv0HIrWordFull st ∧
      coreIn.instrValid = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      coreIn.isComp = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      (out.clk_en = 1#1 → tv0HCoreHalt res.1 = coreRes.1.2.2.1) ∧
      pipeIn.warmRstN = tv0HWarmRstN st inp ∧
      pipeIn.activeCpu = tv0HActiveCpu st inp ∧
      pipeIn.fsm = tv0HFsm st ∧
      pipeIn.coreCommit =
        tv0HCommitEff st inp coreOut.memIsLoad coreOut.memIsStore coreRes.2.2.2.2.1
          coreRes.2.2.2.2.2.2.2.1 ∧
      (coreOut.fenceI = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (coreOut.isWfi = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (coreOut.isMret = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (coreOut.isEbreakTrap = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (coreRes.2.2.2.1 = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (tv0HIsCtrlOp st = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (coreRes.1.2.2.1 = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (tv0HAsyncIrqPre st inp = 1#1 → pipeIn.isAnyFlush = 1#1) ∧
      (tv0HQcCfgWr st inp coreOut.memIsLoad coreOut.memIsStore coreRes.2.2.2.2.1
          coreRes.2.2.2.2.2.2.2.1 = 1#1 →
        pipeIn.isAnyFlush = 1#1) ∧
      (out.clk_en = 1#1 →
        (tv0HFbuf res.1).valid = pOut.fbufValid ∧ (tv0HFbuf res.1).pend = pOut.fbufPend) := by
  rcases inp with ⟨ui, uio, en, rn, sd⟩
  dsimp only at hR; subst hR
  let i0 : Tv0HarvardSocIn :=
    { ui_in := ui, uio_in := uio, ena := en, rst_n := 1#1, sram_dout := sd }
  have hStepEq : qTv0BioHarvardSoc.stepFn st i0.toQ =
      (qTv0BioHarvardSocBody (st, i0.toQ)
        qRvcZcbDecomp.interp qFastMulDiv8SlimPre.interp qTv0CoreHarvardShared.interp
        qFastMulDiv8SlimPost.interp qQspiHarvard.interp qUartFifo12.interp qIrqSdtrigCtrl.interp
        qPinmuxIoCfg.interp qICacheHarvard.interp qTimerWdtOnly.interp
        qWfePatAon.interp qMixedSigHarvard.interp true
        (fun e => .ret (.var ((qSocPipeNextBody (var := QType.interp)
          (fn := QType.interpFn) (.var e.interp)).interp)))).interp := by
    dsimp only [qTv0BioHarvardSoc, QSeqModule.stepFn, qTv0BioHarvardSocStep]
    repeat rw [bindQFns_interp]
    rfl
  rw [hStepEq]
  have hBind :
      ∀ (rvcF : QType.interpFn (.bits 16) RvcOut.qtype)
        (mulPreF : QType.interpFn MulDiv8State.qtype MulAddReqBundle.qtype)
        (coreF : QType.interpFn
                   (.pair tv0CoreHarvardStateTy (.pair Tv0CoreHarvardIn.qtype CoreMulAddIn.qtype))
                   (.pair tv0CoreHarvardStateTy
                     (.pair Tv0CoreHarvardOut.qtype
                       (.pair (.bits 36) (.pair .bool
                         (.pair (.bits 32) (.pair (.bits 32)
                           (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))))))))
        (mulPostF : QType.interpFn (.pair MulDiv8State.qtype MulDivSharedIn.qtype)
                      (.pair MulDiv8State.qtype MulDivOut.qtype))
        (qspiF : QType.interpFn (.pair QspiHarvardState.qtype QspiHarvardIn.qtype)
                   (.pair QspiHarvardState.qtype QspiHarvardOut.qtype))
        (uartF : QType.interpFn (.pair UartFifo12State.qtype UartFifo12In.qtype)
                   (.pair UartFifo12State.qtype UartFifo12Out.qtype))
        (irqF : QType.interpFn (.pair IrqSdtrigState.qtype IrqSdtrigIn.qtype)
                  (.pair IrqSdtrigState.qtype IrqSdtrigOut.qtype))
        (pinF : QType.interpFn (.pair PinmuxState.qtype PinmuxIn.qtype)
                  (.pair PinmuxState.qtype PinmuxOut.qtype))
        (icF : QType.interpFn (.pair ICacheHarvardState.qtype ICacheHarvardIn.qtype)
                 (.pair ICacheHarvardState.qtype ICacheHarvardOut.qtype))
        (tmrF : QType.interpFn (.pair TimerWdtOnlyState.qtype TimerWdtOnlyIn.qtype)
                  (.pair TimerWdtOnlyState.qtype TimerWdtOnlyOut.qtype))
        (wfeF : QType.interpFn (.pair WfePatState.qtype WfePatIn.qtype)
                  (.pair WfePatState.qtype WfePatOut.qtype))
        (mixF : QType.interpFn (.pair mixedSigStateTy MixedSigIn.qtype)
                  (.pair mixedSigStateTy MixedSigOut.qtype))
        (pipeF : SocPipeNextIn.qtype.interp → SocPipeNextOut.qtype.interp),
      ∃ (cQ : Tv0CoreHarvardIn.qtype.interp) (wQ : WfePatIn.qtype.interp)
        (pQ : SocPipeNextIn.qtype.interp) (qwaitWrV otherFl : BitVec 1),
        let inp := ({ ui_in := ui, uio_in := uio, ena := en, rst_n := 1#1, sram_dout :=
          sd } : Tv0HarvardSocIn)
        let mp := MulAddReqBundle.ofQ (mulPreF st.2.2.2.2.1)
        let ma : CoreMulAddIn :=
          { mulAddReq := mp.mulAddReq, mulAddA := mp.mulAddA
          , mulAddB := mp.mulAddB, mulAddCin := mp.mulAddCin }
        let res     := (qTv0BioHarvardSocBody (st, inp.toQ)
          rvcF mulPreF coreF mulPostF qspiF uartF irqF pinF icF tmrF wfeF mixF true
          (fun e => .ret (.var (pipeF e.interp)))).interp
        let out     := Tv0HarvardSocOut.ofQ res.2
        let wfeRes  := wfeF (st.1, wQ)
        let coreRes := coreF (st.2.2.2.1, (cQ, ma.toQ))
        let coreOut := Tv0CoreHarvardOut.ofQ coreRes.2.1
        let clkEn   := (WfePatOut.ofQ wfeRes.2).clkEn
        let clkEnEff := tv0HRstSyncQ st &&& clkEn
        let pOut    := SocPipeNextOut.ofQ (pipeF pQ)
        out.clk_en = clkEnEff ∧
        (Tv0CoreHarvardIn.ofQ cQ).rstN = tv0HWarmRstN st inp ∧
        (Tv0CoreHarvardIn.ofQ cQ).instr = tv0HIrWordFull st ∧
        (Tv0CoreHarvardIn.ofQ cQ).instrValid = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
        (Tv0CoreHarvardIn.ofQ cQ).isComp = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
        tv0HCoreHalt res.1 =
          (if (clkEnEff != 0#1) = true then coreRes.1.2.2.1 else st.2.2.2.1.2.2.1) ∧
        res.1.2.2.2.2.2.2.2.2.2.2.1 =
          (if (clkEnEff != 0#1) = true
           then (FetchBufState.mk pOut.fbufHi16 pOut.fbufValid pOut.fbufPend).toQ
           else st.2.2.2.2.2.2.2.2.2.2.1) ∧
        (SocPipeNextIn.ofQ pQ).warmRstN = tv0HWarmRstN st inp ∧
        (SocPipeNextIn.ofQ pQ).activeCpu = tv0HActiveCpu st inp ∧
        (SocPipeNextIn.ofQ pQ).fsm = tv0HFsm st ∧
        (SocPipeNextIn.ofQ pQ).coreCommit =
          tv0HCommitEff st inp coreOut.memIsLoad coreOut.memIsStore coreRes.2.2.2.2.1
            coreRes.2.2.2.2.2.2.2.1 ∧
        (SocPipeNextIn.ofQ pQ).isAnyFlush =
          ((coreRes.2.2.2.1 |||
             (tv0HIsCtrlOp st ||| (coreOut.isMret ||| coreOut.isEbreakTrap))) |||
           (coreOut.fenceI ||| (coreOut.isWfi ||| (coreRes.1.2.2.1 |||
             (qwaitWrV ||| (tv0HAsyncIrqPre st inp |||
               (tv0HQcCfgWr st inp coreOut.memIsLoad coreOut.memIsStore coreRes.2.2.2.2.1
                  coreRes.2.2.2.2.2.2.2.1 |||
                otherFl))))))) := by
    intro rvcF mulPreF coreF mulPostF qspiF uartF irqF pinF icF tmrF wfeF mixF pipeF
    dsimp only [qTv0BioHarvardSocBody, Tv0HarvardSocIn.toQ, Tv0HarvardSocOut.ofQ,
      Tv0CoreHarvardIn.ofQ, Tv0CoreHarvardOut.ofQ, CoreMulAddIn.toQ, MulAddReqBundle.ofQ,
      WfePatOut.ofQ, WfePatState.ofQ, TimerWdtOnlyState.ofQ, QspiHarvardState.ofQ,
      UartFifo12State.ofQ, MulDiv8State.ofQ, IrqSdtrigState.ofQ, PinmuxState.ofQ,
      ICacheHarvardState.ofQ, AdcAssistState.ofQ, FetchBufState.toQ,
      SocPipeNextIn.ofQ, SocPipeNextIn.qtype, SocPipeNextOut.ofQ, SocPipeNextOut.qtype,
      QType.default, QType.defaultStruct, tv0HRstSyncQ, tv0HFsm, tv0HCoreHalt, tv0HAdcState,
      tv0HWarmRstN, tv0HIrWordFull, tv0HActiveCpu, tv0HIsCtrlOp, tv0HCoreCommit, tv0HAsyncIrqPre,
      tv0HSleepBounce, tv0HCommitEff, tv0HQcCfgWr,
      qSocActiveCpu, qSocIsCtrlOp, qSocCoreCommit, qSocAsyncIrqPre, tv0CoreHarvardStateTy,
      show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ite_core_halt _ _ _
  obtain ⟨cQ, wQ, pQ, qwaitWrV, otherFl, hClk, hCr, hCi, hCiv, hCic, hHaltN, hFbQ, hWr,
    hAct, hFsm, hCom, hFlush⟩ :=
    hBind qRvcZcbDecomp.interp qFastMulDiv8SlimPre.interp qTv0CoreHarvardShared.interp
      qFastMulDiv8SlimPost.interp qQspiHarvard.interp qUartFifo12.interp qIrqSdtrigCtrl.interp
      qPinmuxIoCfg.interp qICacheHarvard.interp qTimerWdtOnly.interp qWfePatAon.interp
      qMixedSigHarvard.interp
      (fun q => (qSocPipeNextBody (var := QType.interp) (fn := QType.interpFn) (.var q)).interp)
  refine ⟨Tv0CoreHarvardIn.ofQ cQ, WfePatIn.ofQ wQ, SocPipeNextIn.ofQ pQ, ?_⟩
  rw [Tv0CoreHarvardIn.toQ_ofQ, WfePatIn.toQ_ofQ]
  refine ⟨hClk, hCr, hCi, hCiv, hCic, ?_, hWr, hAct, hFsm, hCom,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hC
    rw [hHaltN, ← hClk, hC]; rfl
  · intro hF; rw [hFlush, hF]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hW; rw [hFlush, hW]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hM; rw [hFlush, hM]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hE; rw [hFlush, hE]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hBr; rw [hFlush, hBr]; simp only [bv1_or_one_l]
  · intro hJ; rw [hFlush, hJ]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hH; rw [hFlush, hH]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hI; rw [hFlush, hI]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hQ; rw [hFlush, hQ]; simp only [bv1_or_one_l, bv1_or_one_r]
  · intro hC
    dsimp only [socPipeNext, tv0HFbuf]
    rw [SocPipeNextIn.toQ_ofQ, hFbQ, ← hClk, hC]
    simp only [show ((1#1 : BitVec 1) != 0#1) = true from rfl, ↓reduceIte,
      FetchBufState.ofQ_toQ, and_self]

theorem tv0BioHarvard_fbuf_coherence_flush (st : tv0HarvardSocStateTy.interp)
    (inp : Tv0HarvardSocIn) :
    let res := qTv0BioHarvardSoc.stepFn st inp.toQ
    let out := Tv0HarvardSocOut.ofQ res.2
    let fbN := tv0HFbuf res.1
    IhpSram1pPinsOk out.toBoundary.toSramFullPins ∧ out.sram_men = out.clk_en ∧
    (inp.rst_n = 0#1 → fbN.valid = 0#1 ∧ fbN.pend = 0#1) ∧
    (inp.rst_n = 1#1 → out.clk_en = 1#1 → tv0HActiveCpu st inp = 1#1 → tv0HFsm st = 0#3 →
      fbN.valid = 0#1 ∧ fbN.pend = 0#1) ∧
    (inp.rst_n = 1#1 →
      ∃ coreIn : Tv0CoreHarvardIn,
        let coreRes := qTv0CoreHarvardShared.interp (st.2.2.2.1, (coreIn.toQ, (tv0HCoreMa st).toQ))
        let coreOut := Tv0CoreHarvardOut.ofQ coreRes.2.1
        coreIn.rstN = tv0HWarmRstN st inp ∧
        coreIn.instr = tv0HIrWordFull st ∧
        coreIn.instrValid = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
        coreIn.isComp = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
        (out.clk_en = 1#1 → tv0HActiveCpu st inp = 1#1 →
          tv0HFsm st ≠ 0#3 → tv0HFsm st ≠ 1#3 →
          tv0HCommitEff st inp coreOut.memIsLoad coreOut.memIsStore coreRes.2.2.2.2.1
            coreRes.2.2.2.2.2.2.2.1 = 1#1 →
          (coreOut.fenceI = 1#1 ∨ coreOut.isWfi = 1#1 ∨ coreOut.isMret = 1#1 ∨
           coreOut.isEbreakTrap = 1#1 ∨ coreRes.2.2.2.1 = 1#1 ∨
           tv0HIsCtrlOp st = 1#1 ∨ tv0HCoreHalt res.1 = 1#1 ∨ tv0HAsyncIrqPre st inp = 1#1 ∨
           tv0HQcCfgWr st inp coreOut.memIsLoad coreOut.memIsStore coreRes.2.2.2.2.1
             coreRes.2.2.2.2.2.2.2.1 = 1#1) →
          fbN.valid = 0#1 ∧ fbN.pend = 0#1)) := by
  have hPins := tv0BioHarvard_sram_pins_ok st inp
  refine ⟨hPins.1, hPins.2, ?_, ?_, ?_⟩
  · intro hR0
    have hEq := (tv0BioHarvard_async_rst_clears_state st inp hR0).1
    dsimp only [tv0HFbuf]; rw [hEq]; exact ⟨rfl, rfl⟩
  · intro hR1 hC hA hF0
    obtain ⟨_, _, pipeIn, _, _, _, _, _, _, _, hAct, hFsm, _, _, _, _, _, _, _, _, _, _, hFb1⟩ :=
      qTv0BioHarvardSoc_fbuf_proj st inp hR1
    have hFl := socPipeNext_flush pipeIn
    have hEq := hFb1 hC
    rw [hEq.1, hEq.2]
    exact hFl.2.1 (hAct.trans hA) (hFsm.trans hF0)
  · intro hR1
    obtain ⟨coreIn, _, pipeIn, _, hCr, hCi, hCiv, hCic, hHaltN, _, hAct, hFsm, hCom,
      hFi, hWfi, hMret, hEbk, hNe, hCtrl, hHalt, hIrq, hQc, hFb1⟩ :=
      qTv0BioHarvardSoc_fbuf_proj st inp hR1
    have hFl := socPipeNext_flush pipeIn
    refine ⟨coreIn, hCr, hCi, hCiv, hCic, fun hC hA hF0 hF1 hCm hDisj => ?_⟩
    have hEq := hFb1 hC
    rw [hEq.1, hEq.2]
    have hFlush1 : pipeIn.isAnyFlush = 1#1 := by
      rcases hDisj with h | h | h | h | h | h | h | h | h
      · exact hFi h
      · exact hWfi h
      · exact hMret h
      · exact hEbk h
      · exact hNe h
      · exact hCtrl h
      · exact hHalt ((hHaltN hC).symm.trans h)
      · exact hIrq h
      · exact hQc h
    exact hFl.2.2 (hAct.trans hA) (by rw [hFsm]; exact hF0) (by rw [hFsm]; exact hF1)
      (hCom.trans hCm) hFlush1

private theorem bv_ofBool_ne0 {w : Nat} (x : BitVec w) :
    BitVec.ofBool (BitVec.ofBool (x == 0#w) == 0#1) = BitVec.ofBool (x != 0#w) := by
  cases h : (x == 0#w) <;> simp [bne, h]

/-- **Pass 5C + Review 5 `HIGH-3` `EXTI_PEND[7:0]` Sticky Freeze & Race-Free W1C Contract
(`<= std3`):**
1. Warm/cold reset (`warmRstN = 0#1`) unconditionally clears `extiPend` to `0#8`.
2. When idle (`cur = 0#8`, `extiWr = 0#1`) and any trigger fires (`trig ≠ 0#8`), latches `trig`.
3. Once nonzero (`cur ≠ 0#8`, `extiWr = 0#1`), FREEZES `cur` unconditionally across arbitrary
   subsequent trigger transitions `trig`.
4. W1C software write (`extiWr = 1#1`) clears written 1-bits (`rem := cur &&& ~~~wdLo8`) when
   `rem ≠ 0#8` or `trig = 0#8`, AND atomically captures a simultaneous `trig ≠ 0#8` when
   `rem = 0#8` (preventing same-cycle W1C event loss!). -/
theorem socExtiNext_freeze_and_w1c (warmRstN extiWr : BitVec 1) (cur trig wdLo8 : BitVec 8) :
    (warmRstN = 0#1 → socExtiNext warmRstN extiWr cur trig wdLo8 = 0#8) ∧
    (warmRstN = 1#1 → extiWr = 0#1 → cur = 0#8 → trig ≠ 0#8 →
      socExtiNext warmRstN extiWr cur trig wdLo8 = trig) ∧
    (warmRstN = 1#1 → extiWr = 0#1 → cur ≠ 0#8 →
      socExtiNext warmRstN extiWr cur trig wdLo8 = cur) ∧
    (warmRstN = 1#1 → extiWr = 1#1 → ((cur &&& ~~~wdLo8) ≠ 0#8 ∨ trig = 0#8) →
      socExtiNext warmRstN extiWr cur trig wdLo8 = (cur &&& ~~~wdLo8)) ∧
    (warmRstN = 1#1 → extiWr = 1#1 → (cur &&& ~~~wdLo8) = 0#8 → trig ≠ 0#8 →
      socExtiNext warmRstN extiWr cur trig wdLo8 = trig) := by
  refine ⟨fun hR => ?_, fun hR hW hC hT => ?_, fun hR hW hC => ?_,
    fun hR hW hKeep => ?_, fun hR hW hRem0 hT => ?_⟩
  · subst hR; rfl
  · subst hR; subst hW; subst hC
    have hNe : (trig == 0#8) = false := beq_false_of_ne hT
    dsimp only [socExtiNext, qSocExtiNext, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
    simp (config := { ground := true }) only [hNe, ↓reduceIte]
  · subst hR; subst hW
    have hEq : (cur == 0#8) = false := beq_false_of_ne hC
    dsimp only [socExtiNext, qSocExtiNext, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
    simp (config := { ground := true }) only [hEq, ↓reduceIte, Bool.false_eq_true,
      show ∀ x : BitVec 1, (0#1 &&& x) = 0#1 by decide,
      show ∀ x : BitVec 1, (0#1 ||| x) = x by decide]
  · subst hR; subst hW
    dsimp only [socExtiNext, qSocExtiNext, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
    rcases hKeep with hRemNe | hT0
    · have hNe : ((cur &&& ~~~wdLo8) == 0#8) = false := beq_false_of_ne hRemNe
      simp (config := { ground := true }) only [hNe, ↓reduceIte, Bool.false_eq_true,
        show ∀ x : BitVec 1, (1#1 ||| x) = 1#1 by decide,
        show ∀ x : BitVec 1, (0#1 &&& x) = 0#1 by decide]
    · subst hT0
      simp (config := { ground := true }) only [↓reduceIte, Bool.false_eq_true,
        show ∀ x : BitVec 1, (1#1 ||| x) = 1#1 by decide,
        show ∀ x : BitVec 1, (x &&& 0#1) = 0#1 by decide]
  · subst hR; subst hW
    have hNe : (trig == 0#8) = false := beq_false_of_ne hT
    dsimp only [socExtiNext, qSocExtiNext, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
    simp (config := { ground := true }) only [hRem0, hNe, ↓reduceIte,
      show ∀ x : BitVec 1, (1#1 ||| x) = 1#1 by decide]

/-- **Pass 5C/5D `qwait` Pin-Wait Modes (`WAIT_UIO_HIGH` on `0xF`), Legacy Compatibility, &
Deadline Escape (`<= std3`):**
1. When `qwReq = 0#1`, never stalls (`0#1`).
2. When `qwMsk[1:0] ≠ 3#2` (all legacy modes `0001`/`0010`/`0100`/`1000`/`1100`), bit-identical to
   legacy timer/UART `qwait`.
3. When `qwReq = 1#1`:
   - `qwMsk = 3#4` (`WAIT_UI/UIO_EDGE`): stalls iff masked edge is absent AND `timerWake = 0`.
   - `qwMsk = 7#4` (`WAIT_UIO_LOW`): stalls iff `(uioLowSync2 &&& extiMask) = 0` & `timerWake = 0`.
   - `qwMsk = 11#4` (`WAIT_UI/UIO_RISE`): stalls iff masked rise is absent AND `timerWake = 0`.
   - `qwMsk = 15#4` (`WAIT_UIO_HIGH`): stalls iff `((~~~uioLowSync2) &&& extiMask) = 0` AND
     `timerWake = 0`.
   - `timerWake = 1#1` unconditionally releases ALL 4 pin-wait modes (`0#1`, zero deadlock!). -/
theorem socQwaitHold_pin_modes_and_compat (qwReq : BitVec 1) (qwMsk : BitVec 4) (cntLo : BitVec 8)
    (uartTxReady uartRxValid : BitVec 1)
    (uiSync2 uiPrev wakePinMask uioLowSync2 extiMask : BitVec 8) (timerWake : BitVec 1) :
    (qwReq = 0#1 →
      socQwaitHold qwReq qwMsk cntLo uartTxReady uartRxValid uiSync2 uiPrev wakePinMask
        uioLowSync2 extiMask timerWake = 0#1) ∧
    (qwMsk.extractLsb' 0 2 ≠ 3#2 →
      socQwaitHold qwReq qwMsk cntLo uartTxReady uartRxValid uiSync2 uiPrev wakePinMask
        uioLowSync2 extiMask timerWake =
      (qwReq &&&
        ((qwMsk.extractLsb' 0 1 &&& BitVec.ofBool (cntLo.extractLsb' 0 4 != 0#4)) |||
         ((qwMsk.extractLsb' 1 1 &&& BitVec.ofBool (cntLo != 0#8)) |||
          ((qwMsk.extractLsb' 2 1 &&& BitVec.ofBool (uartTxReady == 0#1)) |||
           (qwMsk.extractLsb' 3 1 &&& BitVec.ofBool (uartRxValid == 0#1))))))) ∧
    (qwReq = 1#1 → qwMsk = 3#4 →
      socQwaitHold qwReq qwMsk cntLo uartTxReady uartRxValid uiSync2 uiPrev wakePinMask
        uioLowSync2 extiMask timerWake =
      BitVec.ofBool ((BitVec.ofBool (((uiSync2 ^^^ uiPrev) &&& wakePinMask) != 0#8) |||
        timerWake) == 0#1)) ∧
    (qwReq = 1#1 → qwMsk = 7#4 →
      socQwaitHold qwReq qwMsk cntLo uartTxReady uartRxValid uiSync2 uiPrev wakePinMask
        uioLowSync2 extiMask timerWake =
      BitVec.ofBool ((BitVec.ofBool ((uioLowSync2 &&& extiMask) != 0#8) |||
        timerWake) == 0#1)) ∧
    (qwReq = 1#1 → qwMsk = 11#4 →
      socQwaitHold qwReq qwMsk cntLo uartTxReady uartRxValid uiSync2 uiPrev wakePinMask
        uioLowSync2 extiMask timerWake =
      BitVec.ofBool ((BitVec.ofBool (((uiSync2 &&& ~~~uiPrev) &&& wakePinMask) != 0#8) |||
        timerWake) == 0#1)) ∧
    (qwReq = 1#1 → qwMsk = 15#4 →
      socQwaitHold qwReq qwMsk cntLo uartTxReady uartRxValid uiSync2 uiPrev wakePinMask
        uioLowSync2 extiMask timerWake =
      BitVec.ofBool ((BitVec.ofBool (((~~~uioLowSync2) &&& extiMask) != 0#8) |||
        timerWake) == 0#1)) ∧
    (qwMsk.extractLsb' 0 2 = 3#2 → timerWake = 1#1 →
      socQwaitHold qwReq qwMsk cntLo uartTxReady uartRxValid uiSync2 uiPrev wakePinMask
        uioLowSync2 extiMask timerWake = 0#1) := by
  refine ⟨fun h0 => ?_, fun hLeg => ?_, fun h1 hM => ?_, fun h1 hM => ?_, fun h1 hM => ?_,
    fun h1 hM => ?_, fun hPin hTw => ?_⟩
  · subst h0
    dsimp only [socQwaitHold, qSocQwaitHold, QEExpr.interp, QExpr.interp, QBinop.interp,
      QUnop.interp]
    exact bv1_zero_and_soc _
  · have hNe : (qwMsk.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne hLeg
    dsimp only [socQwaitHold, qSocQwaitHold, QEExpr.interp, QExpr.interp, QBinop.interp,
      QUnop.interp]
    simp (config := { ground := true }) only [hNe, bv_ofBool_ne0, ↓reduceIte, Bool.false_eq_true]
  · subst h1; subst hM
    dsimp only [socQwaitHold, qSocQwaitHold, QEExpr.interp, QExpr.interp, QBinop.interp,
      QUnop.interp]
    simp (config := { ground := true }) only [bv_ofBool_ne0, ↓reduceIte,
      show ∀ x : BitVec 1, (1#1 &&& x) = x by decide]
  · subst h1; subst hM
    dsimp only [socQwaitHold, qSocQwaitHold, QEExpr.interp, QExpr.interp, QBinop.interp,
      QUnop.interp]
    simp (config := { ground := true }) only [bv_ofBool_ne0, ↓reduceIte,
      show ∀ x : BitVec 1, (1#1 &&& x) = x by decide]
  · subst h1; subst hM
    dsimp only [socQwaitHold, qSocQwaitHold, QEExpr.interp, QExpr.interp, QBinop.interp,
      QUnop.interp]
    simp (config := { ground := true }) only [bv_ofBool_ne0, ↓reduceIte,
      show ∀ x : BitVec 1, (1#1 &&& x) = x by decide]
  · subst h1; subst hM
    dsimp only [socQwaitHold, qSocQwaitHold, QEExpr.interp, QExpr.interp, QBinop.interp,
      QUnop.interp]
    simp (config := { ground := true }) only [bv_ofBool_ne0, ↓reduceIte,
      show ∀ x : BitVec 1, (1#1 &&& x) = x by decide]
  · subst hTw
    have hm : qwMsk = 3#4 ∨ qwMsk = 7#4 ∨ qwMsk = 11#4 ∨ qwMsk = 15#4 := by
      revert qwMsk hPin; decide
    rcases hm with rfl | rfl | rfl | rfl <;>
    · dsimp only [socQwaitHold, qSocQwaitHold, QEExpr.interp, QExpr.interp, QBinop.interp,
        QUnop.interp]
      simp (config := { ground := true }) only [↓reduceIte, bv1_or_one_r,
        show ∀ x : BitVec 1, (x &&& 0#1) = 0#1 by decide]

#assert_std3 tv0BioHarvard_layout
#assert_std3 qTv0BioHarvardSoc_wf
#assert_std3 qTv0BioHarvardSocEmit_wf
#assert_std3 tv0BioHarvardModPkg_calleesOk
#assert_std3 tv0BioHarvardEmitPkg_calleesOk
#assert_std3 tv0BioHarvard_async_rst_clears_state
#assert_std3 tv0BioHarvard_rst_releases_uio
#assert_std3 tv0BioHarvard_dis_releases_uio
#assert_std3 tv0BioHarvard_unsampled_boot_tristates_uio
#assert_std3 tv0BioHarvard_adcBusy_blocks_sleep
#assert_std3 tv0BioHarvard_halt_absorbing
#assert_std3 tv0BioHarvard_flash_read_only
#assert_std3 tv0BioHarvard_sram_pins_ok
#assert_std3 tv0BioHarvard_gated_stutters_when_asleep
#assert_std3 socPipeNext_flush
#assert_std3 tv0BioHarvard_fbuf_coherence_flush
#assert_std3 socExtiNext_freeze_and_w1c
#assert_std3 socQwaitHold_pin_modes_and_compat

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
