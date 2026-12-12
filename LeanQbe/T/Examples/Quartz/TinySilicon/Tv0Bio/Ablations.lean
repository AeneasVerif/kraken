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
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parameterized Feature-Ablation Suite for `TV0Bio` v2 (`tt_um_leanqbe_tv0bio`)
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Ablations`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) parameterized synthesizable Quartz generator
producing exact Verilog-2001 (`tt_um_leanqbe_tv0bio`, exact 26-pin Tiny Tapeout interface) across
15 systematic feature-ablation and target-tile (`3×2` and `2×2`) configurations:
- Single-feature ablations vs `A0_v2_full` (`1,073` FFs): `A1_no_ibuf`, `A2_ibuf8`, `A3_no_stream`,
  `A4_rvc_comb`, `A5_no_rvc`, `A6_uart_txonly`, `A7_no_uart`, `A8_timer_only`, `A9_no_timer`,
  `A10_no_bio`, `A11_flash_xip_only`.
- Curated multi-feature tile candidates: `B1_3x2_sweetspot`, `B2_3x2_highfmax`,
  `C1_2x2_compact_bio`, `C2_2x2_minimal_rv32e`.

Reuses `qRvcDecomp`, `qTv0Core`, `qQspiCtrl`, `qUart`, and `qTimerWdt` directly whenever enabled,
and substitutes minimal zero-dead-FF Quartz variants (`qTv0CoreNoBio`, `qQspiSimple`,
`qQspiFlashStream`, `qQspiFlashSimple`, `qUartTxOnly`, `qTimerOnly`) when features are ablated.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Ablations

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc

@[expose] public section

/-! ## 1. Ablation Configuration Schema & Variant Hardware Structs -/

inductive UartMode where
  | full
  | txOnly
  | none
  deriving DecidableEq, Repr, Inhabited

inductive TimerMode where
  | full
  | timerOnly
  | none
  deriving DecidableEq, Repr, Inhabited

inductive IbufMode where
  | b16
  | b8
  | none
  deriving DecidableEq, Repr, Inhabited

def ibufModeOf (n : Nat) : IbufMode :=
  if n == 8 then .b16 else if n == 4 then .b8 else .none

structure Tv0AblationCfg where
  name           : String
  iBufHalfwords  : Nat       := 8
  hasStreamFlash : Bool      := true
  regRvcInFetch  : Bool      := true
  hasRvc         : Bool      := true
  uartMode       : UartMode  := .full
  timerMode      : TimerMode := .full
  hasBioLight    : Bool      := true
  hasPsram       : Bool      := true
  deriving DecidableEq, Repr, Inhabited

/-- Pure RV32E(C) core state without BIO-Light (`512` FFs: `15×32` GPRs, `31b` PC, `1b` halted). -/
def tv0CoreNoBioStateTy : QType :=
  .struct "Tv0CoreNoBioState"
    [ ("regs",   .array (.bits 32) 15)
    , ("pcHi",   .bits 31)
    , ("halted", .bool) ]

end

public section

-- Simple QSPI Flash + PSRAM state without streaming (`71` FFs).
quartz_struct! QspiSimpleState where
  state    : BitVec 3
  activeQ  : BitVec 1
  isFlash  : BitVec 1
  isWrite  : BitVec 1
  xferSize : BitVec 2
  sck      : BitVec 1
  bitCnt   : BitVec 6
  addrReg  : BitVec 24
  dataReg  : BitVec 32

-- Flash-XIP-only streaming state (`73` FFs; 23-bit halfword-aligned addr/streamAddr, 16-bit data).
quartz_struct! QspiFlashStreamState where
  state        : BitVec 3
  activeQ      : BitVec 1
  sck          : BitVec 1
  bitCnt       : BitVec 6
  addrRegHi    : BitVec 23
  streamAddrHi : BitVec 23
  dataReg      : BitVec 16

-- Flash-XIP-only non-streaming state (`50` FFs; 23-bit halfword-aligned addr, 16-bit data).
quartz_struct! QspiFlashSimpleState where
  state     : BitVec 3
  activeQ   : BitVec 1
  sck       : BitVec 1
  bitCnt    : BitVec 6
  addrRegHi : BitVec 23
  dataReg   : BitVec 16

-- TX-only 8N1 UART state (`30` FFs; drops 40-FF RX synchronizer/shift/divider).
quartz_struct! UartTxState where
  txBusy  : BitVec 1
  txDiv   : BitVec 16
  txBit   : BitVec 4
  txShift : BitVec 9

-- Uniform combinational view of core architectural metadata.
quartz_struct! CoreSnap where
  pcHi     : BitVec 31
  halted   : BitVec 1
  bioOut   : BitVec 8
  bioDir   : BitVec 8
  qwaitReq : BitVec 1
  qwaitMsk : BitVec 4

-- Instruction loop-cache states (`156` FFs for 16B / 8 halfwords, `89` FFs for 8B / 4 halfwords).
quartz_struct! Ibuf8State where
  ibTag   : BitVec 20
  ibValid : BitVec 8
  ib0     : BitVec 16
  ib1     : BitVec 16
  ib2     : BitVec 16
  ib3     : BitVec 16
  ib4     : BitVec 16
  ib5     : BitVec 16
  ib6     : BitVec 16
  ib7     : BitVec 16

quartz_struct! Ibuf4State where
  ibTag   : BitVec 21
  ibValid : BitVec 4
  ib0     : BitVec 16
  ib1     : BitVec 16
  ib2     : BitVec 16
  ib3     : BitVec 16

quartz_struct! IbufOut where
  hit  : BitVec 1
  data : BitVec 16

-- IR buffer state variants (`34`, `33`, `32` FFs).
quartz_struct! IrFullState where
  irLo     : BitVec 16
  irHi     : BitVec 16
  irIsComp : BitVec 1
  irValid  : BitVec 1

quartz_struct! IrCombState where
  irLo     : BitVec 16
  irHi     : BitVec 16
  irIsComp : BitVec 1

quartz_struct! Ir32State where
  irLo : BitVec 16
  irHi : BitVec 16

quartz_struct! IrView where
  instr32    : BitVec 32
  instrValid : BitVec 1
  isComp     : BitVec 1
  irLo       : BitVec 16

-- Data/MMIO latch state variants (`61`, `34`, `23`, `6` FFs).
quartz_struct! DataFullState where
  dataIsLoad  : BitVec 1
  dataIsFlash : BitVec 1
  dataSize    : BitVec 2
  dataAddr    : BitVec 24
  dataWdata   : BitVec 32
  mmioWe      : BitVec 1

quartz_struct! DataMmioFullState where
  dataIsLoad : BitVec 1
  mmioAddr   : BitVec 5
  mmioWdata  : BitVec 27
  mmioWe     : BitVec 1

quartz_struct! DataMmioUartState where
  dataIsLoad : BitVec 1
  mmioAddr   : BitVec 5
  mmioWdata  : BitVec 16
  mmioWe     : BitVec 1

quartz_struct! DataMmioRdState where
  dataIsLoad : BitVec 1
  mmioAddr   : BitVec 5

-- Peripheral config register state variants (`36`, `20` FFs; `16` FFs uses `.bits 16`).
quartz_struct! CfgFullState where
  uartBaud  : BitVec 16
  pwmEn     : BitVec 1
  pwmPeriod : BitVec 8
  pwmDuty   : BitVec 8
  pwmDead   : BitVec 3

quartz_struct! CfgPwmState where
  pwmEn     : BitVec 1
  pwmPeriod : BitVec 8
  pwmDuty   : BitVec 8
  pwmDead   : BitVec 3

-- Compact control bundle computed once per cycle for updating all SoC latches.
quartz_struct! SocCtrl where
  fsmN         : BitVec 3
  capLo        : BitVec 1
  capHi        : BitVec 1
  capMem       : BitVec 1
  fetchIsComp  : BitVec 1
  fetchLoHalf  : BitVec 16
  fetchHiHalf  : BitVec 16
  fillEn       : BitVec 1
  fillAddr     : BitVec 24
  spiHalfLE    : BitVec 16
  dataIsLoadV  : BitVec 1
  dataIsFlashV : BitVec 1
  dataSizeV    : BitVec 2
  dataAddrV    : BitVec 24
  dataWdataV   : BitVec 32
  mmioWeV      : BitVec 1
  baudCfgWe    : BitVec 1
  pwmCfgWe     : BitVec 1
  baudWdata    : BitVec 16
  pwmWdata     : BitVec 27

end

@[expose] public section

/-! ## 2. Ablated Synthesizable Submodule Builders (`QFns`) -/

def coreNoBioReset : tv0CoreNoBioStateTy.interp :=
  (QVec.ofFn (fun _ : Fin 15 => 0#32), 0#31, 0#1, ())

/-- Pure RV32E(C) core without BIO-Light (`512` FFs; drops `bioOut/Dir/Mask`, `qwaitReq/Msk`,
and `x20..x25` decode/mux logic). -/
def qTv0CoreNoBioBody {var fn}
    (arg : var (.pair tv0CoreNoBioStateTy Tv0CoreIn.qtype))
    (aluFn : fn (.pair (.bits 4) (.pair (.bits 32) (.bits 32))) (.bits 32))
    (brFn  : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) .bool) :
    QEExpr var fn (.pair tv0CoreNoBioStateTy Tv0CoreOut.qtype) :=
  (quartz|
    let st := arg.1
    let inp := arg.2
    let pc := st.pcHi ++ 0#1
    let instr := inp.instr
    let opc := instr[6:0]
    let rd  := instr[11:7]
    let f3  := instr[14:12]
    let rs1 := instr[19:15]
    let rs2 := instr[24:20]
    let f7  := instr[31:25]
    let immI := sext(32, instr[31:20])
    let immS := sext(32, instr[31:25] ++ instr[11:7])
    let immB := sext(32, instr[31] ++ instr[7] ++ instr[30:25] ++ instr[11:8] ++ 0#1)
    let immU := instr[31:12] ++ 0#12
    let immJ := sext(32, instr[31] ++ instr[19:12] ++ instr[20] ++ instr[30:21] ++ 0#1)
    let rs1Idx := rs1[3:0] - 1#4
    let rs2Idx := rs2[3:0] - 1#4
    let v1 := if (rs1 == 0#5) || (rs1[4] == 1#1) then 0#32 else st.regs[rs1Idx]
    let v2 := if (rs2 == 0#5) || (rs2[4] == 1#1) then 0#32 else st.regs[rs2Idx]
    let rdOk  := rd[4] == 0#1
    let rs1Ok := rs1[4] == 0#1
    let rs2Ok := rs2[4] == 0#1
    let isLui    := opc == 55#7
    let isAuipc  := opc == 23#7
    let isJal    := opc == 111#7
    let isJalr   := opc == 103#7
    let isBranch := opc == 99#7
    let isLoad   := opc == 3#7
    let isStore  := opc == 35#7
    let isOpImm  := opc == 19#7
    let isOp     := opc == 51#7
    let isFence  := opc == 15#7
    let aluBit3 :=
      if isOp then f7[5]
      else if isOpImm && (f3 == 5#3) then f7[5]
      else 0#1
    let aluCode := aluBit3 ++ f3
    let aluOpB  := if isOpImm then immI else v2
    let aluRes  := aluFn(aluCode, v1, aluOpB)
    let brCond  := brFn(f3, v1, v2)
    let pcInc     := if inp.isComp then 2#32 else 4#32
    let pcNextSeq := pc + pcInc
    let pcImm     := pc + (if isAuipc then immU else if isJal then immJ else immB)
    let jalrTgt   := (v1 + immI) &&& 0xFFFFFFFE#32
    let memAddr   := v1 + (if isStore then immS else immI)
    let memOff    := memAddr[1:0]
    let memAlOk   :=
      if (f3 == 0#3) || (f3 == 4#3) then true
      else if (f3 == 1#3) || (f3 == 5#3) then (memOff[0] == 0#1)
      else if f3 == 2#3 then (memOff == 0#2)
      else false
    let validLoadF3   := (f3 == 0#3) || (f3 == 1#3) || (f3 == 2#3) || (f3 == 4#3) || (f3 == 5#3)
    let validStoreF3  := (f3 == 0#3) || (f3 == 1#3) || (f3 == 2#3)
    let validBranchF3 := (f3 == 0#3) || (f3 == 1#3) || (f3 == 4#3) || (f3 == 5#3) ||
                         (f3 == 6#3) || (f3 == 7#3)
    let isImmShift := (f3 == 1#3) || (f3 == 5#3)
    let immShiftOk := ((f3 == 1#3) && (f7 == 0#7)) ||
                      ((f3 == 5#3) && ((f7 == 0#7) || (f7 == 32#7)))
    let opF7Ok     := (f7 == 0#7) || ((f7 == 32#7) && ((f3 == 0#3) || (f3 == 5#3)))
    let okLui    := isLui && rdOk
    let okAuipc  := isAuipc && rdOk
    let okJal    := isJal && rdOk && (pcImm[0] == 0#1)
    let okJalr   := isJalr && (f3 == 0#3) && rs1Ok && rdOk && (jalrTgt[0] == 0#1)
    let okBranch := isBranch && validBranchF3 && rs1Ok && rs2Ok &&
                    ((!brCond) || (pcImm[0] == 0#1))
    let okLoad   := isLoad && validLoadF3 && rs1Ok && rdOk && memAlOk
    let okStore  := isStore && validStoreF3 && rs1Ok && rs2Ok && memAlOk
    let okOpImm  := isOpImm && rs1Ok && rdOk && ((!isImmShift) || immShiftOk)
    let okOp     := isOp && rs1Ok && rs2Ok && rdOk && opF7Ok
    let okFence  := isFence && (f3 == 0#3)
    let instrOk  := inp.instrValid &&
      (okLui || okAuipc || okJal || okJalr || okBranch ||
       okLoad || okStore || okOpImm || okOp || okFence)
    let doHalt   := !instrOk
    let ldVal := $(qExtractLoadData (quartz| inp.rdata) (quartz| memOff) (quartz| f3))
    let stPair := $(qAlignStoreData (quartz| v2) (quartz| memOff) (quartz| f3))
    let stWd := stPair.1
    let stWs := stPair.2
    let doWb := instrOk && (okLui || okAuipc || okJal || okJalr || okLoad || okOpImm || okOp)
    let wbVal :=
      if okLui then immU
      else if okAuipc then pcImm
      else if okJal || okJalr then pcNextSeq
      else if okLoad then ldVal
      else aluRes
    let nextPcFull :=
      if okJal then pcImm
      else if okJalr then jalrTgt
      else if okBranch && brCond then pcImm
      else pcNextSeq
    let wrGpr := doWb && rdOk && (rd != 0#5)
    let rdIdx4 := rd[3:0] - 1#4
    let regsUpd := if wrGpr then st.regs[rdIdx4 := wbVal] else st.regs
    let stExec : tv0CoreNoBioStateTy :=
      if doHalt then { st with halted := true }
      else { regs := regsUpd, pcHi := nextPcFull[31:1], halted := false }
    let stNext : tv0CoreNoBioStateTy :=
      if !inp.rstN then const(coreNoBioReset)
      else if (!inp.en) || st.halted then st
      else stExec
    let active := inp.rstN && (!st.halted) && inp.instrValid
    let outIsLoad  := active && okLoad
    let outIsStore := active && okStore
    let out : Tv0CoreOut.qtype :=
      { pc := pc, memIsLoad := outIsLoad, memIsStore := outIsStore
      , memAddr := if outIsLoad || outIsStore then memAddr else 0#32
      , memWdata := if outIsStore then stWd else 0#32
      , memWstrb := if outIsStore then stWs else 0#4
      , memF3 := if outIsLoad || outIsStore then f3 else 0#3
      , halted := st.halted, bioOut := 0#8, bioDir := 0#8
      , qwaitReq := 0#1, qwaitMsk := 0#4 }
    (stNext, out))

def qTv0CoreNoBio {var fn} :
    QFns var fn (.pair tv0CoreNoBioStateTy Tv0CoreIn.qtype)
      (.pair tv0CoreNoBioStateTy Tv0CoreOut.qtype) :=
  .letFn "tv0_alu" "ai" (fun ai =>
      rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2)) fun aluFn =>
  .letFn "tv0_br" "bi" (fun bi =>
      rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2)) fun brFn =>
  .retFn "tv0_core_nobio" "arg" fun arg =>
    qTv0CoreNoBioBody arg aluFn brFn

/-- Simple QSPI Flash + PSRAM controller without Flash streaming (`71` FFs). -/
def qQspiSimple {var fn} :
    QFns var fn (.pair QspiSimpleState.qtype QspiIn.qtype)
      (.pair QspiSimpleState.qtype QspiOut.qtype) :=
  (quartz|
    fn qspi_simple_step (arg) :=
      let (st, inp) := arg
      let reqIsFlash := inp.reqKind == 0#2
      let reqIsPsramRd := inp.reqKind == 1#2
      let reqIsPsramWr := inp.reqKind == 2#2
      let reqStart := inp.reqValid && (reqIsFlash || reqIsPsramRd || reqIsPsramWr)
      let inClocking := (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3)
      let flashCsN :=
        if (!inp.rstN) || st.isWrite || (!st.activeQ) || (!st.isFlash) then 1#1 else 0#1
      let psramCsN :=
        if (!inp.rstN) || (!st.activeQ) || st.isFlash then 1#1 else 0#1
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
      let uioOe := if !inp.rstN then 0#8 else 0x7B#8
      let ready := inp.rstN && (st.state == 0#3)
      let respValid := inp.rstN && (st.state == 4#3)
      let sizeBitsSt :=
        if st.xferSize == 0#2 then 7#6 else if st.xferSize == 1#2 then 15#6 else 31#6
      let wdataInit :=
        if inp.xferSize == 0#2 then (inp.wdata[7:0] ++ 0#24)
        else if inp.xferSize == 1#2 then (inp.wdata[15:0] ++ 0#16)
        else inp.wdata
      let bitDone := st.bitCnt == 0#6
      let stateN :=
        if !inp.rstN then 0#3
        else if st.state == 0#3 then (if reqStart then 1#3 else 0#3)
        else if st.state == 1#3 then (if st.sck && bitDone then 2#3 else 1#3)
        else if st.state == 2#3 then (if st.sck && bitDone then 3#3 else 2#3)
        else if st.state == 3#3 then (if st.sck && bitDone then 4#3 else 3#3)
        else 0#3
      let activeQN :=
        if !inp.rstN then 0#1
        else if st.state == 0#3 then reqStart
        else if (st.state == 1#3) || (st.state == 2#3) then 1#1
        else if st.state == 3#3 then (if st.sck && bitDone then 0#1 else 1#1)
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
        else if (st.state == 0#3) && reqStart then inp.xferSize
        else st.xferSize
      let sckN := if !inp.rstN then 0#1 else if inClocking then (!st.sck) else 0#1
      let bitCntN :=
        if !inp.rstN then 0#6
        else if st.state == 0#3 then (if reqStart then 7#6 else 0#6)
        else if st.state == 1#3 then
          if st.sck then (if bitDone then 23#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 2#3 then
          if st.sck then (if bitDone then sizeBitsSt else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 3#3 then
          if st.sck then (if bitDone then 0#6 else st.bitCnt - 1#6) else st.bitCnt
        else 0#6
      let addrRegN :=
        if !inp.rstN then 0#24
        else if (st.state == 0#3) && reqStart then inp.addr
        else if (st.state == 2#3) && st.sck then (st.addrReg[22:0] ++ 0#1)
        else st.addrReg
      let dataRegN :=
        if !inp.rstN then 0#32
        else if (st.state == 0#3) && reqStart then (if reqIsPsramWr then wdataInit else 0#32)
        else if (st.state == 3#3) && st.sck then
          if st.isWrite then (st.dataReg[30:0] ++ 0#1) else (st.dataReg[30:0] ++ miso)
        else st.dataReg
      let nxt : QspiSimpleState.qtype :=
        { state := stateN, activeQ := activeQN, isFlash := isFlashN, isWrite := isWriteN
        , xferSize := xferSizeN, sck := sckN, bitCnt := bitCntN
        , addrReg := addrRegN, dataReg := dataRegN }
      let out : QspiOut.qtype :=
        { ready := ready, respValid := respValid, rdata := st.dataReg, cmdByte := cmdByte
        , flashCsN := flashCsN, psramCsN := psramCsN, uioOut := uioOut, uioOe := uioOe }
      (nxt, out))

/-- Flash-XIP-only streaming controller (read-only `0x03`, 16-bit halfwords, `73` FFs). -/
def qQspiFlashStream {var fn} :
    QFns var fn (.pair QspiFlashStreamState.qtype QspiIn.qtype)
      (.pair QspiFlashStreamState.qtype QspiOut.qtype) :=
  (quartz|
    fn qspi_flash_stream_step (arg) :=
      let (st, inp) := arg
      let reqStart := inp.reqValid && (inp.reqKind == 0#2)
      let addrHiIn := inp.addr[23:1]
      let streamHit :=
        (st.state == 5#3) && st.activeQ && reqStart && (addrHiIn == st.streamAddrHi)
      let inClocking := (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3)
      let flashCsN := if (!inp.rstN) || (!st.activeQ) then 1#1 else 0#1
      let cmdSh := 0#5 ++ st.bitCnt[2:0]
      let cmdShifted := 0x03#8 >>> cmdSh
      let cmdBit := cmdShifted[0]
      let miso := inp.uioIn[2]
      let bitDone := st.bitCnt == 0#6
      let mosi :=
        if st.state == 1#3 then cmdBit
        else if st.state == 2#3 then (if bitDone then 0#1 else st.addrRegHi[22])
        else 0#1
      let sckOut := if inClocking && inp.rstN then st.sck else 0#1
      let uioOut :=
        ((((((0#1 ++ 1#1) ++ 1#1) ++ 1#1) ++ sckOut) ++ 0#1) ++ mosi) ++ flashCsN
      let uioOe := if !inp.rstN then 0#8 else 0x7B#8
      let ready := inp.rstN && ((st.state == 0#3) || streamHit)
      let respValid := inp.rstN && (st.state == 4#3)
      let stateN :=
        if !inp.rstN then 0#3
        else if st.state == 0#3 then (if reqStart then 1#3 else 0#3)
        else if st.state == 1#3 then (if st.sck && bitDone then 2#3 else 1#3)
        else if st.state == 2#3 then (if st.sck && bitDone then 3#3 else 2#3)
        else if st.state == 3#3 then (if st.sck && bitDone then 4#3 else 3#3)
        else if st.state == 4#3 then (if st.activeQ then 5#3 else 0#3)
        else if st.state == 5#3 then (if streamHit then 3#3 else if reqStart then 0#3 else 5#3)
        else 0#3
      let activeQN :=
        if !inp.rstN then 0#1
        else if st.state == 0#3 then reqStart
        else if (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3) then 1#1
        else if st.state == 4#3 then st.activeQ
        else if st.state == 5#3 then
          (if streamHit then 1#1 else if reqStart then 0#1 else st.activeQ)
        else 0#1
      let sckN := if !inp.rstN then 0#1 else if inClocking then (!st.sck) else 0#1
      let bitCntN :=
        if !inp.rstN then 0#6
        else if st.state == 0#3 then (if reqStart then 7#6 else 0#6)
        else if st.state == 1#3 then
          if st.sck then (if bitDone then 23#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 2#3 then
          if st.sck then (if bitDone then 15#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 3#3 then
          if st.sck then (if bitDone then 0#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 5#3 then (if streamHit then 15#6 else 0#6)
        else 0#6
      let addrRegHiN :=
        if !inp.rstN then 0#23
        else if (st.state == 0#3) && reqStart then addrHiIn
        else if (st.state == 2#3) && st.sck then (st.addrRegHi[21:0] ++ 0#1)
        else st.addrRegHi
      let streamAddrHiN :=
        if !inp.rstN then 0#23
        else if (st.state == 0#3) && reqStart then addrHiIn
        else if (st.state == 3#3) && st.sck && bitDone then (st.streamAddrHi + 1#23)
        else st.streamAddrHi
      let dataRegN :=
        if !inp.rstN then 0#16
        else if ((st.state == 0#3) && reqStart) || streamHit then 0#16
        else if (st.state == 3#3) && st.sck then (st.dataReg[14:0] ++ miso)
        else st.dataReg
      let nxt : QspiFlashStreamState.qtype :=
        { state := stateN, activeQ := activeQN, sck := sckN, bitCnt := bitCntN
        , addrRegHi := addrRegHiN, streamAddrHi := streamAddrHiN, dataReg := dataRegN }
      let out : QspiOut.qtype :=
        { ready := ready, respValid := respValid, rdata := 0#16 ++ st.dataReg
        , cmdByte := 0x03#8, flashCsN := flashCsN, psramCsN := 1#1
        , uioOut := uioOut, uioOe := uioOe }
      (nxt, out))

/-- Minimal Flash-XIP-only controller (read-only `0x03`, 16-bit, no stream, `50` FFs). -/
def qQspiFlashSimple {var fn} :
    QFns var fn (.pair QspiFlashSimpleState.qtype QspiIn.qtype)
      (.pair QspiFlashSimpleState.qtype QspiOut.qtype) :=
  (quartz|
    fn qspi_flash_simple_step (arg) :=
      let (st, inp) := arg
      let reqStart := inp.reqValid && (inp.reqKind == 0#2)
      let addrHiIn := inp.addr[23:1]
      let inClocking := (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3)
      let flashCsN := if (!inp.rstN) || (!st.activeQ) then 1#1 else 0#1
      let cmdSh := 0#5 ++ st.bitCnt[2:0]
      let cmdShifted := 0x03#8 >>> cmdSh
      let cmdBit := cmdShifted[0]
      let miso := inp.uioIn[2]
      let bitDone := st.bitCnt == 0#6
      let mosi :=
        if st.state == 1#3 then cmdBit
        else if st.state == 2#3 then (if bitDone then 0#1 else st.addrRegHi[22])
        else 0#1
      let sckOut := if inClocking && inp.rstN then st.sck else 0#1
      let uioOut :=
        ((((((0#1 ++ 1#1) ++ 1#1) ++ 1#1) ++ sckOut) ++ 0#1) ++ mosi) ++ flashCsN
      let uioOe := if !inp.rstN then 0#8 else 0x7B#8
      let ready := inp.rstN && (st.state == 0#3)
      let respValid := inp.rstN && (st.state == 4#3)
      let stateN :=
        if !inp.rstN then 0#3
        else if st.state == 0#3 then (if reqStart then 1#3 else 0#3)
        else if st.state == 1#3 then (if st.sck && bitDone then 2#3 else 1#3)
        else if st.state == 2#3 then (if st.sck && bitDone then 3#3 else 2#3)
        else if st.state == 3#3 then (if st.sck && bitDone then 4#3 else 3#3)
        else 0#3
      let activeQN :=
        if !inp.rstN then 0#1
        else if st.state == 0#3 then reqStart
        else if (st.state == 1#3) || (st.state == 2#3) then 1#1
        else if st.state == 3#3 then (if st.sck && bitDone then 0#1 else 1#1)
        else 0#1
      let sckN := if !inp.rstN then 0#1 else if inClocking then (!st.sck) else 0#1
      let bitCntN :=
        if !inp.rstN then 0#6
        else if st.state == 0#3 then (if reqStart then 7#6 else 0#6)
        else if st.state == 1#3 then
          if st.sck then (if bitDone then 23#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 2#3 then
          if st.sck then (if bitDone then 15#6 else st.bitCnt - 1#6) else st.bitCnt
        else if st.state == 3#3 then
          if st.sck then (if bitDone then 0#6 else st.bitCnt - 1#6) else st.bitCnt
        else 0#6
      let addrRegHiN :=
        if !inp.rstN then 0#23
        else if (st.state == 0#3) && reqStart then addrHiIn
        else if (st.state == 2#3) && st.sck then (st.addrRegHi[21:0] ++ 0#1)
        else st.addrRegHi
      let dataRegN :=
        if !inp.rstN then 0#16
        else if (st.state == 0#3) && reqStart then 0#16
        else if (st.state == 3#3) && st.sck then (st.dataReg[14:0] ++ miso)
        else st.dataReg
      let nxt : QspiFlashSimpleState.qtype :=
        { state := stateN, activeQ := activeQN, sck := sckN, bitCnt := bitCntN
        , addrRegHi := addrRegHiN, dataReg := dataRegN }
      let out : QspiOut.qtype :=
        { ready := ready, respValid := respValid, rdata := 0#16 ++ st.dataReg
        , cmdByte := 0x03#8, flashCsN := flashCsN, psramCsN := 1#1
        , uioOut := uioOut, uioOe := uioOe }
      (nxt, out))

/-- TX-only 8N1 UART (`30` FFs; drops 40-FF RX synchronizer/shift/divider). -/
def qUartTxOnly {var fn} :
    QFns var fn (.pair UartTxState.qtype UartIn.qtype)
      (.pair UartTxState.qtype UartOut.qtype) :=
  (quartz|
    fn uart_tx_step (arg) :=
      let (st, inp) := arg
      let effDiv := if inp.baudDiv == 0#16 then 1#16 else inp.baudDiv
      let effDivM1 := effDiv - 1#16
      let txPin := if (!inp.rstN) || (!st.txBusy) then 1#1 else st.txShift[0]
      let txBusyOut := inp.rstN && st.txBusy
      let txReadyOut := inp.rstN && (!st.txBusy)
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
      let nxt : UartTxState.qtype :=
        { txBusy := txBusyN, txDiv := txDivN, txBit := txBitN, txShift := txShiftN }
      let out : UartOut.qtype :=
        { txPin := txPin, txBusy := txBusyOut, txReady := txReadyOut
        , rxValid := 0#1, rxData := 0#8 }
      (nxt, out))

/-- Timer-only peripheral (`32` FFs: 32-bit `cycleCnt` only; drops 45-FF WDT + PWM). -/
def qTimerOnly {var fn} :
    QFns var fn (.pair (.bits 32) TimerWdtIn.qtype)
      (.pair (.bits 32) TimerWdtOut.qtype) :=
  (quartz|
    fn timer_only_step (arg) :=
      let (cnt, inp) := arg
      let cntN := if !inp.rstN then 0#32 else cnt + 1#32
      let out : TimerWdtOut.qtype :=
        { cycleCnt := cnt, pwmHi := 0#1, pwmLo := 0#1
        , wdtRstReqN := 1#1, wdtTripped := 0#1, wdtLock := 0#1, safeClamped := 0#1 }
      (cntN, out))

/-! ## 3. Parameterized State Schema & Uniform Sub-Block Glue Helpers -/

def coreStateTy (hasBio : Bool) : QType :=
  if hasBio then tv0CoreStateTy else tv0CoreNoBioStateTy

def qspiStateTy (hasStream hasPsram : Bool) : QType :=
  match hasStream, hasPsram with
  | true,  true  => QspiState.qtype
  | false, true  => QspiSimpleState.qtype
  | true,  false => QspiFlashStreamState.qtype
  | false, false => QspiFlashSimpleState.qtype

def uartStateTy : UartMode → QType
  | .full   => UartState.qtype
  | .txOnly => UartTxState.qtype
  | .none   => .unit

def timerStateTy : TimerMode → QType
  | .full      => TimerWdtState.qtype
  | .timerOnly => .bits 32
  | .none      => .unit

def irStateTy (hasRvc regRvc : Bool) : QType :=
  match hasRvc, regRvc with
  | true,  true  => IrFullState.qtype
  | true,  false => IrCombState.qtype
  | false, _     => Ir32State.qtype

def dataStateTy (hasPsram : Bool) (u : UartMode) (t : TimerMode) : QType :=
  if hasPsram then DataFullState.qtype
  else match t, u with
  | .full, _         => DataMmioFullState.qtype
  | _, .full         => DataMmioUartState.qtype
  | _, .txOnly       => DataMmioUartState.qtype
  | .timerOnly, .none => DataMmioRdState.qtype
  | .none, .none     => .unit

def cfgRegStateTy (u : UartMode) (t : TimerMode) : QType :=
  match u, t with
  | .none, .full => CfgPwmState.qtype
  | .none, _     => .unit
  | _,     .full => CfgFullState.qtype
  | _,     _     => .bits 16

def ibufStateTy : IbufMode → QType
  | .b16  => Ibuf8State.qtype
  | .b8   => Ibuf4State.qtype
  | .none => .unit

/-- Exact zero-padding sequential state `QType` for ablation config `cfg`. -/
def ablStateTy (cfg : Tv0AblationCfg) : QType :=
  .pair (coreStateTy cfg.hasBioLight)
    (.pair (qspiStateTy cfg.hasStreamFlash cfg.hasPsram)
      (.pair (uartStateTy cfg.uartMode)
        (.pair (timerStateTy cfg.timerMode)
          (.pair (.bits 3)
            (.pair (irStateTy cfg.hasRvc cfg.regRvcInFetch)
              (.pair (dataStateTy cfg.hasPsram cfg.uartMode cfg.timerMode)
                (.pair (cfgRegStateTy cfg.uartMode cfg.timerMode)
                  (ibufStateTy (ibufModeOf cfg.iBufHalfwords)))))))))

def qPair {var fn} {a b : QType} (x : QExpr var fn a) (y : QExpr var fn b) :
    QExpr var fn (.pair a b) := .binop .mkPair x y

def qFst {var fn} {a b : QType} (p : QExpr var fn (.pair a b)) : QExpr var fn a :=
  .get (.pairL .hole b) p .tt

def qSnd {var fn} {a b : QType} (p : QExpr var fn (.pair a b)) : QExpr var fn b :=
  .get (.pairR a .hole) p .tt

def coreSnapOf {var fn} (hasBio : Bool)
    (st : QExpr var fn (coreStateTy hasBio)) : QEExpr var fn CoreSnap.qtype :=
  match hasBio with
  | true =>
    (quartz|
      let s := $st
      let snap : CoreSnap.qtype :=
        { pcHi := s.pcHi, halted := s.halted, bioOut := s.bioOut
        , bioDir := s.bioDir, qwaitReq := s.qwaitReq, qwaitMsk := s.qwaitMsk }
      snap)
  | false =>
    (quartz|
      let s := $st
      let snap : CoreSnap.qtype :=
        { pcHi := s.pcHi, halted := s.halted, bioOut := 0#8
        , bioDir := 0#8, qwaitReq := 0#1, qwaitMsk := 0#4 }
      snap)

def ibufLookup {var fn} (m : IbufMode)
    (st : QExpr var fn (ibufStateTy m)) (luAddr : QExpr var fn (.bits 24)) :
    QEExpr var fn IbufOut.qtype :=
  match m with
  | .b16 =>
    (quartz|
      let s := $st
      let a := $luAddr
      let idx := a[3:1]
      let vSh := s.ibValid >>> (0#5 ++ idx)
      let hit := (a[23:4] == s.ibTag) && vSh[0]
      let dat : QType.bits 16 :=
        if idx == 0#3 then s.ib0 else if idx == 1#3 then s.ib1
        else if idx == 2#3 then s.ib2 else if idx == 3#3 then s.ib3
        else if idx == 4#3 then s.ib4 else if idx == 5#3 then s.ib5
        else if idx == 6#3 then s.ib6 else s.ib7
      let o : IbufOut.qtype := { hit := hit, data := dat }
      o)
  | .b8 =>
    (quartz|
      let s := $st
      let a := $luAddr
      let idx := a[2:1]
      let vSh := s.ibValid >>> (0#2 ++ idx)
      let hit := (a[23:3] == s.ibTag) && vSh[0]
      let dat : QType.bits 16 :=
        if idx == 0#2 then s.ib0 else if idx == 1#2 then s.ib1
        else if idx == 2#2 then s.ib2 else s.ib3
      let o : IbufOut.qtype := { hit := hit, data := dat }
      o)
  | .none =>
    (quartz|
      let o : IbufOut.qtype := { hit := 0#1, data := 0#16 }
      o)

def ibufUpdate {var fn} (m : IbufMode)
    (st : QExpr var fn (ibufStateTy m)) (rstN : QExpr var fn .bool)
    (ctrl : QExpr var fn SocCtrl.qtype) : QEExpr var fn (ibufStateTy m) :=
  match m with
  | .b16 =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl
      let fe := c.fillEn; let fa := c.fillAddr; let h := c.spiHalfLE
      let idx := fa[3:1]
      let bit := 1#8 <<< (0#5 ++ idx)
      let same := fa[23:4] == s.ibTag
      let tagN := if !rn then 0#20 else if fe then fa[23:4] else s.ibTag
      let valN :=
        if !rn then 0#8 else if fe then (if same then (s.ibValid ||| bit) else bit) else s.ibValid
      let b0 := if !rn then 0#16 else if fe && (idx == 0#3) then h else s.ib0
      let b1 := if !rn then 0#16 else if fe && (idx == 1#3) then h else s.ib1
      let b2 := if !rn then 0#16 else if fe && (idx == 2#3) then h else s.ib2
      let b3 := if !rn then 0#16 else if fe && (idx == 3#3) then h else s.ib3
      let b4 := if !rn then 0#16 else if fe && (idx == 4#3) then h else s.ib4
      let b5 := if !rn then 0#16 else if fe && (idx == 5#3) then h else s.ib5
      let b6 := if !rn then 0#16 else if fe && (idx == 6#3) then h else s.ib6
      let b7 := if !rn then 0#16 else if fe && (idx == 7#3) then h else s.ib7
      let nxt : Ibuf8State.qtype :=
        { ibTag := tagN, ibValid := valN, ib0 := b0, ib1 := b1, ib2 := b2, ib3 := b3
        , ib4 := b4, ib5 := b5, ib6 := b6, ib7 := b7 }
      nxt)
  | .b8 =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl
      let fe := c.fillEn; let fa := c.fillAddr; let h := c.spiHalfLE
      let idx := fa[2:1]
      let bit := 1#4 <<< (0#2 ++ idx)
      let same := fa[23:3] == s.ibTag
      let tagN := if !rn then 0#21 else if fe then fa[23:3] else s.ibTag
      let valN :=
        if !rn then 0#4 else if fe then (if same then (s.ibValid ||| bit) else bit) else s.ibValid
      let b0 := if !rn then 0#16 else if fe && (idx == 0#2) then h else s.ib0
      let b1 := if !rn then 0#16 else if fe && (idx == 1#2) then h else s.ib1
      let b2 := if !rn then 0#16 else if fe && (idx == 2#2) then h else s.ib2
      let b3 := if !rn then 0#16 else if fe && (idx == 3#2) then h else s.ib3
      let nxt : Ibuf4State.qtype :=
        { ibTag := tagN, ibValid := valN, ib0 := b0, ib1 := b1, ib2 := b2, ib3 := b3 }
      nxt)
  | .none => .ret .tt

def irLoOf {var fn} (hasRvc regRvc : Bool)
    (st : QExpr var fn (irStateTy hasRvc regRvc)) : QExpr var fn (.bits 16) :=
  match hasRvc, regRvc with
  | true,  true  => (quartz| ($st).irLo)
  | true,  false => (quartz| ($st).irLo)
  | false, _     => (quartz| ($st).irLo)

def irViewOf {var fn} (hasRvc regRvc : Bool)
    (st : QExpr var fn (irStateTy hasRvc regRvc))
    (rvcOut : QExpr var fn RvcOut.qtype) : QEExpr var fn IrView.qtype :=
  match hasRvc, regRvc with
  | true, true =>
    (quartz|
      let s := $st
      let v : IrView.qtype :=
        { instr32 := s.irHi ++ s.irLo, instrValid := s.irValid
        , isComp := s.irIsComp, irLo := s.irLo }
      v)
  | true, false =>
    (quartz|
      let s := $st; let r := $rvcOut
      let v : IrView.qtype :=
        { instr32 := if s.irIsComp then r.instr32 else (s.irHi ++ s.irLo)
        , instrValid := if s.irIsComp then r.valid else 1#1
        , isComp := s.irIsComp, irLo := s.irLo }
      v)
  | false, _ =>
    (quartz|
      let s := $st
      let v : IrView.qtype :=
        { instr32 := s.irHi ++ s.irLo, instrValid := 1#1
        , isComp := 0#1, irLo := s.irLo }
      v)

def irUpdate {var fn} (hasRvc regRvc : Bool)
    (st : QExpr var fn (irStateTy hasRvc regRvc)) (rstN : QExpr var fn .bool)
    (ctrl : QExpr var fn SocCtrl.qtype) (rvcOut : QExpr var fn RvcOut.qtype) :
    QEExpr var fn (irStateTy hasRvc regRvc) :=
  match hasRvc, regRvc with
  | true, true =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl; let r := $rvcOut
      let loN :=
        if !rn then 0#16
        else if c.capLo then (if c.fetchIsComp then r.instr32[15:0] else c.fetchLoHalf)
        else s.irLo
      let hiN :=
        if !rn then 0#16
        else if c.capLo then (if c.fetchIsComp then r.instr32[31:16] else s.irHi)
        else if c.capHi then c.fetchHiHalf
        else s.irHi
      let icN := if !rn then 0#1 else if c.capLo then c.fetchIsComp else s.irIsComp
      let ivN :=
        if !rn then 0#1
        else if c.capLo then (if c.fetchIsComp then r.valid else 1#1)
        else s.irValid
      let nxt : IrFullState.qtype :=
        { irLo := loN, irHi := hiN, irIsComp := icN, irValid := ivN }
      nxt)
  | true, false =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl
      let loN := if !rn then 0#16 else if c.capLo then c.fetchLoHalf else s.irLo
      let hiN := if !rn then 0#16 else if c.capHi then c.fetchHiHalf else s.irHi
      let icN := if !rn then 0#1 else if c.capLo then c.fetchIsComp else s.irIsComp
      let nxt : IrCombState.qtype := { irLo := loN, irHi := hiN, irIsComp := icN }
      nxt)
  | false, _ =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl
      let loN := if !rn then 0#16 else if c.capLo then c.fetchLoHalf else s.irLo
      let hiN := if !rn then 0#16 else if c.capHi then c.fetchHiHalf else s.irHi
      let nxt : Ir32State.qtype := { irLo := loN, irHi := hiN }
      nxt)

def dataViewOf {var fn} (hasPsram : Bool) (u : UartMode) (t : TimerMode)
    (st : QExpr var fn (dataStateTy hasPsram u t)) : QEExpr var fn DataFullState.qtype :=
  match hasPsram with
  | true => .ret st
  | false =>
    match t, u with
    | .full, _ =>
      (quartz|
        let s := $st
        let v : DataFullState.qtype :=
          { dataIsLoad := s.dataIsLoad, dataIsFlash := 0#1, dataSize := 0#2
          , dataAddr := 0#19 ++ s.mmioAddr, dataWdata := 0#5 ++ s.mmioWdata
          , mmioWe := s.mmioWe }
        v)
    | .timerOnly, .full | .timerOnly, .txOnly | .none, .full | .none, .txOnly =>
      (quartz|
        let s := $st
        let v : DataFullState.qtype :=
          { dataIsLoad := s.dataIsLoad, dataIsFlash := 0#1, dataSize := 0#2
          , dataAddr := 0#19 ++ s.mmioAddr, dataWdata := 0#16 ++ s.mmioWdata
          , mmioWe := s.mmioWe }
        v)
    | .timerOnly, .none =>
      (quartz|
        let s := $st
        let v : DataFullState.qtype :=
          { dataIsLoad := s.dataIsLoad, dataIsFlash := 0#1, dataSize := 0#2
          , dataAddr := 0#19 ++ s.mmioAddr, dataWdata := 0#32, mmioWe := 0#1 }
        v)
    | .none, .none =>
      (quartz|
        let v : DataFullState.qtype :=
          { dataIsLoad := 0#1, dataIsFlash := 0#1, dataSize := 0#2
          , dataAddr := 0#24, dataWdata := 0#32, mmioWe := 0#1 }
        v)

def dataUpdate {var fn} (hasPsram : Bool) (u : UartMode) (t : TimerMode)
    (st : QExpr var fn (dataStateTy hasPsram u t)) (rstN : QExpr var fn .bool)
    (ctrl : QExpr var fn SocCtrl.qtype) : QEExpr var fn (dataStateTy hasPsram u t) :=
  match hasPsram with
  | true =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl
      let nxt : DataFullState.qtype :=
        { dataIsLoad  := if !rn then 0#1  else if c.capMem then c.dataIsLoadV  else s.dataIsLoad
        , dataIsFlash := if !rn then 0#1  else if c.capMem then c.dataIsFlashV else s.dataIsFlash
        , dataSize    := if !rn then 0#2  else if c.capMem then c.dataSizeV    else s.dataSize
        , dataAddr    := if !rn then 0#24 else if c.capMem then c.dataAddrV    else s.dataAddr
        , dataWdata   := if !rn then 0#32 else if c.capMem then c.dataWdataV   else s.dataWdata
        , mmioWe      := if !rn then 0#1  else if c.capMem then c.mmioWeV      else s.mmioWe }
      nxt)
  | false =>
    match t, u with
    | .full, _ =>
      (quartz|
        let s := $st; let rn := $rstN; let c := $ctrl
        let nxt : DataMmioFullState.qtype :=
          { dataIsLoad := if !rn then 0#1  else if c.capMem then c.dataIsLoadV else s.dataIsLoad
          , mmioAddr   := if !rn then 0#5  else if c.capMem then c.dataAddrV[4:0] else s.mmioAddr
          , mmioWdata  :=
              if !rn then 0#27 else if c.capMem then c.dataWdataV[26:0] else s.mmioWdata
          , mmioWe     := if !rn then 0#1  else if c.capMem then c.mmioWeV else s.mmioWe }
        nxt)
    | .timerOnly, .full | .timerOnly, .txOnly | .none, .full | .none, .txOnly =>
      (quartz|
        let s := $st; let rn := $rstN; let c := $ctrl
        let nxt : DataMmioUartState.qtype :=
          { dataIsLoad := if !rn then 0#1  else if c.capMem then c.dataIsLoadV else s.dataIsLoad
          , mmioAddr   := if !rn then 0#5  else if c.capMem then c.dataAddrV[4:0] else s.mmioAddr
          , mmioWdata  :=
              if !rn then 0#16 else if c.capMem then c.dataWdataV[15:0] else s.mmioWdata
          , mmioWe     := if !rn then 0#1  else if c.capMem then c.mmioWeV else s.mmioWe }
        nxt)
    | .timerOnly, .none =>
      (quartz|
        let s := $st; let rn := $rstN; let c := $ctrl
        let nxt : DataMmioRdState.qtype :=
          { dataIsLoad := if !rn then 0#1 else if c.capMem then c.dataIsLoadV else s.dataIsLoad
          , mmioAddr   := if !rn then 0#5 else if c.capMem then c.dataAddrV[4:0] else s.mmioAddr }
        nxt)
    | .none, .none => .ret .tt

def cfgViewOf {var fn} (u : UartMode) (t : TimerMode)
    (st : QExpr var fn (cfgRegStateTy u t)) : QEExpr var fn CfgFullState.qtype :=
  match u, t with
  | .none, .full =>
    (quartz|
      let s := $st
      let v : CfgFullState.qtype :=
        { uartBaud := 0x0008#16, pwmEn := s.pwmEn, pwmPeriod := s.pwmPeriod
        , pwmDuty := s.pwmDuty, pwmDead := s.pwmDead }
      v)
  | .none, .timerOnly | .none, .none =>
    (quartz|
      let v : CfgFullState.qtype :=
        { uartBaud := 0x0008#16, pwmEn := 0#1, pwmPeriod := 0xFF#8
        , pwmDuty := 0#8, pwmDead := 2#3 }
      v)
  | .full, .full | .txOnly, .full => .ret st
  | .full, .timerOnly | .full, .none | .txOnly, .timerOnly | .txOnly, .none =>
    (quartz|
      let v : CfgFullState.qtype :=
        { uartBaud := $st, pwmEn := 0#1, pwmPeriod := 0xFF#8, pwmDuty := 0#8, pwmDead := 2#3 }
      v)

def cfgUpdate {var fn} (u : UartMode) (t : TimerMode)
    (st : QExpr var fn (cfgRegStateTy u t)) (rstN : QExpr var fn .bool)
    (ctrl : QExpr var fn SocCtrl.qtype) : QEExpr var fn (cfgRegStateTy u t) :=
  match u, t with
  | .none, .full =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl; let w := c.pwmWdata
      let nxt : CfgPwmState.qtype :=
        { pwmEn     := if !rn then 0#1    else if c.pwmCfgWe then w[0]     else s.pwmEn
        , pwmPeriod := if !rn then 0xFF#8 else if c.pwmCfgWe then w[15:8]  else s.pwmPeriod
        , pwmDuty   := if !rn then 0#8    else if c.pwmCfgWe then w[23:16] else s.pwmDuty
        , pwmDead   := if !rn then 2#3    else if c.pwmCfgWe then w[26:24] else s.pwmDead }
      nxt)
  | .none, .timerOnly | .none, .none => .ret .tt
  | .full, .full | .txOnly, .full =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl; let w := c.pwmWdata
      let nxt : CfgFullState.qtype :=
        { uartBaud  := if !rn then 0x0008#16 else if c.baudCfgWe then c.baudWdata else s.uartBaud
        , pwmEn     := if !rn then 0#1       else if c.pwmCfgWe  then w[0]        else s.pwmEn
        , pwmPeriod := if !rn then 0xFF#8    else if c.pwmCfgWe  then w[15:8]     else s.pwmPeriod
        , pwmDuty   := if !rn then 0#8       else if c.pwmCfgWe  then w[23:16]    else s.pwmDuty
        , pwmDead   := if !rn then 2#3       else if c.pwmCfgWe  then w[26:24]    else s.pwmDead }
      nxt)
  | .full, .timerOnly | .full, .none | .txOnly, .timerOnly | .txOnly, .none =>
    (quartz|
      let s := $st; let rn := $rstN; let c := $ctrl
      if !rn then 0x0008#16 else if c.baudCfgWe then c.baudWdata else s)

/-! ## 4. Parameterized Top-Level SoC Step (`qTv0BioSocAbl`) -/

def hasAnyMmio (cfg : Tv0AblationCfg) : Bool :=
  cfg.uartMode != .none || cfg.timerMode != .none

def qTv0BioSocAblBody {var fn} (cfg : Tv0AblationCfg)
    (arg : var (.pair (ablStateTy cfg) Tv0SocIn.qtype))
    (rvcCall : QExpr var fn (.bits 16) → QEExpr var fn RvcOut.qtype)
    (coreFn : fn (.pair (coreStateTy cfg.hasBioLight) Tv0CoreIn.qtype)
                 (.pair (coreStateTy cfg.hasBioLight) Tv0CoreOut.qtype))
    (qspiFn : fn (.pair (qspiStateTy cfg.hasStreamFlash cfg.hasPsram) QspiIn.qtype)
                 (.pair (qspiStateTy cfg.hasStreamFlash cfg.hasPsram) QspiOut.qtype))
    (uartCall : QExpr var fn (uartStateTy cfg.uartMode) → QExpr var fn UartIn.qtype →
                QEExpr var fn (.pair (uartStateTy cfg.uartMode) UartOut.qtype))
    (timerCall : QExpr var fn (timerStateTy cfg.timerMode) → QExpr var fn TimerWdtIn.qtype →
                 QEExpr var fn (.pair (timerStateTy cfg.timerMode) TimerWdtOut.qtype)) :
    QEExpr var fn (.pair (ablStateTy cfg) Tv0SocOut.qtype) :=
  let stE   := qFst (.var arg)
  let inpE  := qSnd (.var arg)
  let stCore  := qFst stE
  let t1      := qSnd stE
  let stQspi  := qFst t1
  let t2      := qSnd t1
  let stUart  := qFst t2
  let t3      := qSnd t2
  let stTimer := qFst t3
  let t4      := qSnd t3
  let stFsm   := qFst t4
  let t5      := qSnd t4
  let stIr    := qFst t5
  let t6      := qSnd t5
  let stData  := qFst t6
  let t7      := qSnd t6
  let stCfg   := qFst t7
  let stIbuf  := qSnd t7
  let rstNE : QExpr var fn .bool := (quartz| ($inpE).rst_n)
  let hasPsramB : QExpr var fn .bool := QExpr.const (BitVec.ofBool cfg.hasPsram)
  let hasRvcB   : QExpr var fn .bool := QExpr.const (BitVec.ofBool cfg.hasRvc)
  let hasMmioB  : QExpr var fn .bool := QExpr.const (BitVec.ofBool (hasAnyMmio cfg))
  let hasBioB   : QExpr var fn .bool := QExpr.const (BitVec.ofBool cfg.hasBioLight)
  .bind "cSnap" (coreSnapOf cfg.hasBioLight stCore) fun cSnapV =>
  .bind "dView" (dataViewOf cfg.hasPsram cfg.uartMode cfg.timerMode stData) fun dViewV =>
  .bind "cfgV" (cfgViewOf cfg.uartMode cfg.timerMode stCfg) fun cfgVV =>
  let periphInE : QEExpr var fn (.pair UartIn.qtype TimerWdtIn.qtype) :=
    (quartz|
      let inp := $inpE; let cs := $(.var cSnapV); let dv := $(.var dViewV); let cv := $(.var cfgVV)
      let fsm := $stFsm
      let run := inp.rst_n && inp.ena
      let inMmio := run && (!cs.halted) && (fsm == 7#3)
      let mmioOff := dv.dataAddr[7:0]
      let doWr := inMmio && dv.mmioWe
      let doRd := inMmio && dv.dataIsLoad
      let uIn : UartIn.qtype :=
        { rstN := inp.rst_n, baudDiv := cv.uartBaud
        , txValid := doWr && (mmioOff == 0x00#8), txData := dv.dataWdata[7:0]
        , rxPin := inp.ui_in[4], rxRead := doRd && (mmioOff == 0x04#8) }
      let tIn : TimerWdtIn.qtype :=
        { rstN := inp.rst_n, faultIn := inp.ui_in[5]
        , wdtCfgWe := doWr && (mmioOff == 0x0C#8), wdtEnIn := dv.dataWdata[0]
        , wdtLockIn := dv.dataWdata[1], wdtWinLoIn := dv.dataWdata[15:8]
        , wdtWinHiIn := dv.dataWdata[23:16], wdtPet := doWr && (mmioOff == 0x10#8)
        , pwmEn := cv.pwmEn, pwmPeriod := cv.pwmPeriod
        , pwmDuty := cv.pwmDuty, pwmDead := cv.pwmDead }
      (uIn, tIn))
  .bind "pIn" periphInE fun pInV =>
  .bind "uRes" (uartCall stUart (qFst (.var pInV))) fun uResV =>
  .bind "tRes" (timerCall stTimer (qSnd (.var pInV))) fun tResV =>
  let uOutE := qSnd (.var uResV)
  let tOutE := qSnd (.var tResV)
  let preQspiE : QEExpr var fn (.pair .bool (.bits 24)) :=
    (quartz|
      let cs := $(.var cSnapV); let uo := $uOutE; let to := $tOutE; let fsm := $stFsm
      let corePc : QType.bits 32 := cs.pcHi ++ 0#1
      let pcPlus2 := corePc + 2#32
      let qwMsk := cs.qwaitMsk
      let qwHold :=
        $hasBioB && cs.qwaitReq &&
        ((qwMsk[0] && (to.cycleCnt[3:0] != 0#4)) ||
         (qwMsk[1] && (to.cycleCnt[7:0] != 0#8)) ||
         (qwMsk[2] && (!uo.txReady)) ||
         (qwMsk[3] && (!uo.rxValid)))
      let luAddr : QType.bits 24 := if fsm == 2#3 then pcPlus2[23:0] else corePc[23:0]
      (qwHold, luAddr))
  .bind "preQ" preQspiE fun preQV =>
  let qwHoldE := qFst (.var preQV)
  let luAddrE := qSnd (.var preQV)
  .bind "ibOut" (ibufLookup (ibufModeOf cfg.iBufHalfwords) stIbuf luAddrE) fun ibOutV =>
  let qspiInE : QEExpr var fn QspiIn.qtype :=
    (quartz|
      let inp := $inpE; let cs := $(.var cSnapV); let dv := $(.var dViewV)
      let fsm := $stFsm; let qw := $qwHoldE; let ib := $(.var ibOutV)
      let run := inp.rst_n && inp.ena
      let corePc : QType.bits 32 := cs.pcHi ++ 0#1
      let pcPlus2 := corePc + 2#32
      let reqLo := run && (!cs.halted) && (!qw) && (fsm == 0#3) && (!ib.hit)
      let reqHi := run && (!cs.halted) && (fsm == 2#3) && (!ib.hit)
      let reqDa := $hasPsramB && run && (!cs.halted) && (fsm == 5#3)
      let qKind :=
        if reqDa then
          (if dv.dataIsLoad then (if dv.dataIsFlash then 0#2 else 1#2) else 2#2)
        else 0#2
      let qSize := if reqDa then (if dv.dataIsLoad then 2#2 else dv.dataSize) else 1#2
      let qAddr := if reqLo then corePc[23:0] else if reqHi then pcPlus2[23:0] else dv.dataAddr
      let qi : QspiIn.qtype :=
        { rstN := inp.rst_n, reqValid := reqLo || reqHi || reqDa, reqKind := qKind
        , xferSize := qSize, addr := qAddr, wdata := dv.dataWdata, uioIn := inp.uio_in }
      qi)
  .bind "qIn" qspiInE fun qInV =>
  .letE "qRes" (.call qspiFn (qPair stQspi (.var qInV))) fun qResV =>
  let qOutE := qSnd (.var qResV)
  let fetchPairE : QEExpr var fn (.pair (.bits 16) (.bits 16)) :=
    (quartz|
      let inp := $inpE; let cs := $(.var cSnapV); let fsm := $stFsm
      let qw := $qwHoldE; let ib := $(.var ibOutV); let qo := $qOutE
      let run := inp.rst_n && inp.ena
      let spiHalfLE : QType.bits 16 := qo.rdata[7:0] ++ qo.rdata[15:8]
      let ibHitLo := run && (!cs.halted) && (!qw) && (fsm == 0#3) && ib.hit
      let ibHitHi := run && (!cs.halted) && (fsm == 2#3) && ib.hit
      let fLo := if ibHitLo then ib.data else spiHalfLE
      let fHi := if ibHitHi then ib.data else spiHalfLE
      (fLo, fHi))
  .bind "fPair" fetchPairE fun fPairV =>
  let fLoE := qFst (.var fPairV)
  let fHiE := qSnd (.var fPairV)
  let rvcArgE : QExpr var fn (.bits 16) :=
    if cfg.regRvcInFetch then fLoE else irLoOf cfg.hasRvc cfg.regRvcInFetch stIr
  .bind "rvcO" (rvcCall rvcArgE) fun rvcOV =>
  .bind "irV" (irViewOf cfg.hasRvc cfg.regRvcInFetch stIr (.var rvcOV)) fun irVV =>
  let coreInE : QEExpr var fn Tv0CoreIn.qtype :=
    (quartz|
      let inp := $inpE; let cs := $(.var cSnapV); let dv := $(.var dViewV); let cv := $(.var cfgVV)
      let fsm := $stFsm; let ir := $(.var irVV)
      let uo := $uOutE; let to := $tOutE; let qo := $qOutE
      let run := inp.rst_n && inp.ena
      let opc := ir.instr32[6:0]
      let isMemOp := (opc == 3#7) || (opc == 35#7)
      let spiWordLE : QType.bits 32 :=
        ((qo.rdata[7:0] ++ qo.rdata[15:8]) ++ qo.rdata[23:16]) ++ qo.rdata[31:24]
      let mmioOff := dv.dataAddr[7:0]
      let pwmCfgWord : QType.bits 32 :=
        ((((0#5 ++ cv.pwmDead) ++ cv.pwmDuty) ++ cv.pwmPeriod) ++ 0#7) ++ cv.pwmEn
      let mmioRdata : QType.bits 32 :=
        if !($hasMmioB) then 0#32
        else if mmioOff == 0x00#8 then (0#30 ++ uo.rxValid) ++ uo.txReady
        else if mmioOff == 0x04#8 then 0#24 ++ uo.rxData
        else if mmioOff == 0x08#8 then to.cycleCnt
        else if mmioOff == 0x0C#8 then
          ((0#29 ++ to.safeClamped) ++ to.wdtLock) ++ to.wdtTripped
        else if mmioOff == 0x14#8 then pwmCfgWord
        else if mmioOff == 0x18#8 then (0#16 ++ cs.bioDir) ++ cs.bioOut
        else 0#32
      let coreRdata := if $hasPsramB && (fsm == 6#3) then spiWordLE else mmioRdata
      let needMemWait := $hasPsramB || $hasMmioB
      let coreEn :=
        run && (!cs.halted) &&
        (((fsm == 4#3) && ((!isMemOp) || (!needMemWait))) ||
         ($hasPsramB && (fsm == 6#3) && qo.respValid) ||
         (needMemWait && (fsm == 7#3)))
      let ci : Tv0CoreIn.qtype :=
        { rstN := inp.rst_n, en := coreEn, instr := ir.instr32, instrValid := ir.instrValid
        , isComp := ir.isComp, rdata := coreRdata, bioIn := inp.ui_in, cycleCnt := to.cycleCnt }
      ci)
  .bind "cIn" coreInE fun cInV =>
  .letE "cRes" (.call coreFn (qPair stCore (.var cInV))) fun cResV =>
  let cOutE := qSnd (.var cResV)
  let ctrlAndOutE : QEExpr var fn (.pair SocCtrl.qtype Tv0SocOut.qtype) :=
    (quartz|
      let inp := $inpE; let cs := $(.var cSnapV); let dv := $(.var dViewV)
      let fsm := $stFsm; let ir := $(.var irVV); let ib := $(.var ibOutV)
      let qw := $qwHoldE; let uo := $uOutE; let to := $tOutE
      let qo := $qOutE; let co := $cOutE
      let run := inp.rst_n && inp.ena
      let corePc : QType.bits 32 := cs.pcHi ++ 0#1
      let pcPlus2 := corePc + 2#32
      let spiHalfLE : QType.bits 16 := qo.rdata[7:0] ++ qo.rdata[15:8]
      let opc := ir.instr32[6:0]
      let isMemOp := (opc == 3#7) || (opc == 35#7)
      let addrHi := co.memAddr[31:24]
      let memValidOp := co.memIsLoad || co.memIsStore
      let memIsMmio := $hasMmioB && (addrHi == 0x02#8)
      let memIsSpiLd := $hasPsramB && co.memIsLoad && ((addrHi == 0x00#8) || (addrHi == 0x01#8))
      let memIsSpiSt := $hasPsramB && co.memIsStore && (addrHi == 0x01#8)
      let memNeedSpi := memIsSpiLd || memIsSpiSt
      let needMemWait := $hasPsramB || $hasMmioB
      let fsmExecNext : QType.bits 3 :=
        if (!isMemOp) || (!needMemWait) then 0#3
        else if !memValidOp then 7#3
        else if memNeedSpi then 5#3
        else 7#3
      let ibIsComp := $hasRvcB && (ib.data[1:0] != 3#2)
      let spiIsComp := $hasRvcB && (spiHalfLE[1:0] != 3#2)
      let fsmN : QType.bits 3 :=
        if !inp.rst_n then 0#3
        else if (!inp.ena) || cs.halted then fsm
        else if fsm == 0#3 then
          if qw then 0#3
          else if ib.hit then (if ibIsComp then 4#3 else 2#3)
          else if qo.ready then 1#3
          else 0#3
        else if fsm == 1#3 then
          if qo.respValid then (if spiIsComp then 4#3 else 2#3) else 1#3
        else if fsm == 2#3 then
          if ib.hit then 4#3 else if qo.ready then 3#3 else 2#3
        else if fsm == 3#3 then (if qo.respValid then 4#3 else 3#3)
        else if fsm == 4#3 then fsmExecNext
        else if $hasPsramB && (fsm == 5#3) then (if qo.ready then 6#3 else 5#3)
        else if $hasPsramB && (fsm == 6#3) then (if qo.respValid then 0#3 else 6#3)
        else 0#3
      let ibHitLo := run && (!cs.halted) && (!qw) && (fsm == 0#3) && ib.hit
      let ibHitHi := run && (!cs.halted) && (fsm == 2#3) && ib.hit
      let fillLo  := run && (!cs.halted) && (fsm == 1#3) && qo.respValid
      let fillHi  := run && (!cs.halted) && (fsm == 3#3) && qo.respValid
      let capLo   := ibHitLo || fillLo
      let capHi   := ibHitHi || fillHi
      let capMem  := needMemWait && run && (!cs.halted) && (fsm == 4#3) && isMemOp
      let fillEn  := fillLo || fillHi
      let fillAddr : QType.bits 24 := if fillLo then corePc[23:0] else pcPlus2[23:0]
      let fLo := $fLoE; let fHi := $fHiE
      let fetchIsComp := $hasRvcB && (fLo[1:0] != 3#2)
      let stSize : QType.bits 2 :=
        if co.memF3 == 0#3 then 0#2 else if co.memF3 == 1#3 then 1#2 else 2#2
      let rawByte : QType.bits 8 :=
        if co.memAddr[1:0] == 0#2 then co.memWdata[7:0]
        else if co.memAddr[1:0] == 1#2 then co.memWdata[15:8]
        else if co.memAddr[1:0] == 2#2 then co.memWdata[23:16]
        else co.memWdata[31:24]
      let rawHalf : QType.bits 16 :=
        if co.memAddr[1] then co.memWdata[31:16] else co.memWdata[15:0]
      let swapHalf : QType.bits 16 := rawHalf[7:0] ++ rawHalf[15:8]
      let swapWord : QType.bits 32 :=
        ((co.memWdata[7:0] ++ co.memWdata[15:8]) ++ co.memWdata[23:16]) ++ co.memWdata[31:24]
      let spiWdataVal : QType.bits 32 :=
        if stSize == 0#2 then (0#24 ++ rawByte)
        else if stSize == 1#2 then (0#16 ++ swapHalf)
        else swapWord
      let dataAddrV : QType.bits 24 :=
        if memNeedSpi && co.memIsLoad then (co.memAddr[23:2] ++ 0#2) else co.memAddr[23:0]
      let dataWdataV : QType.bits 32 := if memNeedSpi then spiWdataVal else co.memWdata
      let inMmio := run && (!cs.halted) && (fsm == 7#3)
      let doWr := inMmio && dv.mmioWe
      let mmioOff := dv.dataAddr[7:0]
      let ctrl : SocCtrl.qtype :=
        { fsmN := fsmN, capLo := capLo, capHi := capHi, capMem := capMem
        , fetchIsComp := fetchIsComp, fetchLoHalf := fLo, fetchHiHalf := fHi
        , fillEn := fillEn, fillAddr := fillAddr, spiHalfLE := spiHalfLE
        , dataIsLoadV := co.memIsLoad, dataIsFlashV := addrHi == 0x00#8
        , dataSizeV := stSize, dataAddrV := dataAddrV, dataWdataV := dataWdataV
        , mmioWeV := co.memIsStore && memIsMmio
        , baudCfgWe := doWr && (mmioOff == 0x04#8)
        , pwmCfgWe := doWr && (mmioOff == 0x14#8)
        , baudWdata := dv.dataWdata[15:0], pwmWdata := dv.dataWdata[26:0] }
      let bioPins : QType.bits 4 := co.bioOut[3:0] &&& co.bioDir[3:0]
      let uoOut : QType.bits 8 :=
        (((co.halted ++ to.pwmLo) ++ to.pwmHi) ++ uo.txPin) ++ bioPins
      let uioOeOut : QType.bits 8 := if !run then 0#8 else qo.uioOe
      let out : Tv0SocOut.qtype :=
        { uo_out := uoOut, uio_out := qo.uioOut, uio_oe := uioOeOut }
      (ctrl, out))
  .bind "cO" ctrlAndOutE fun cOV =>
  let ctrlE := qFst (.var cOV)
  let outE  := qSnd (.var cOV)
  let fsmNE : QExpr var fn (.bits 3) := (quartz| ($ctrlE).fsmN)
  .bind "irN" (irUpdate cfg.hasRvc cfg.regRvcInFetch stIr rstNE ctrlE (.var rvcOV)) fun irNV =>
  .bind "dN" (dataUpdate cfg.hasPsram cfg.uartMode cfg.timerMode stData rstNE ctrlE) fun dNV =>
  .bind "cfgN" (cfgUpdate cfg.uartMode cfg.timerMode stCfg rstNE ctrlE) fun cfgNV =>
  .bind "ibN" (ibufUpdate (ibufModeOf cfg.iBufHalfwords) stIbuf rstNE ctrlE) fun ibNV =>
  let stNext :=
    qPair (qFst (.var cResV))
      (qPair (qFst (.var qResV))
        (qPair (qFst (.var uResV))
          (qPair (qFst (.var tResV))
            (qPair fsmNE
              (qPair (.var irNV)
                (qPair (.var dNV)
                  (qPair (.var cfgNV) (.var ibNV))))))))
  .ret (qPair stNext outE)

/-! ## 5. Closed `QFns`, `ModWordPkg`, & Verilog-2001 Emitter for Any `Tv0AblationCfg` -/

def bindCoreAbl {var fn r} (hasBio : Bool)
    (k : fn (.pair (coreStateTy hasBio) Tv0CoreIn.qtype)
            (.pair (coreStateTy hasBio) Tv0CoreOut.qtype) →
         QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype)) :
    QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype) :=
  match hasBio with
  | true  => bindQFns qTv0Core k
  | false => bindQFns qTv0CoreNoBio k

def bindQspiAbl {var fn r} (hasStream hasPsram : Bool)
    (k : fn (.pair (qspiStateTy hasStream hasPsram) QspiIn.qtype)
            (.pair (qspiStateTy hasStream hasPsram) QspiOut.qtype) →
         QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype)) :
    QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype) :=
  match hasStream, hasPsram with
  | true,  true  => bindQFns qQspiCtrl k
  | false, true  => bindQFns qQspiSimple k
  | true,  false => bindQFns qQspiFlashStream k
  | false, false => bindQFns qQspiFlashSimple k

def bindUartAbl {var fn r} (m : UartMode)
    (k : (QExpr var fn (uartStateTy m) → QExpr var fn UartIn.qtype →
          QEExpr var fn (.pair (uartStateTy m) UartOut.qtype)) →
         QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype)) :
    QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype) :=
  match m with
  | .full => bindQFns qUart fun f => k (fun s i => .ret (.call f (qPair s i)))
  | .txOnly => bindQFns qUartTxOnly fun f => k (fun s i => .ret (.call f (qPair s i)))
  | .none =>
    k fun _ _ =>
      (quartz|
        let o : UartOut.qtype :=
          { txPin := 1#1, txBusy := 0#1, txReady := 0#1, rxValid := 0#1, rxData := 0#8 }
        (0#0, o))

def bindTimerAbl {var fn r} (m : TimerMode)
    (k : (QExpr var fn (timerStateTy m) → QExpr var fn TimerWdtIn.qtype →
          QEExpr var fn (.pair (timerStateTy m) TimerWdtOut.qtype)) →
         QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype)) :
    QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype) :=
  match m with
  | .full => bindQFns qTimerWdt fun f => k (fun s i => .ret (.call f (qPair s i)))
  | .timerOnly => bindQFns qTimerOnly fun f => k (fun s i => .ret (.call f (qPair s i)))
  | .none =>
    k fun _ _ =>
      (quartz|
        let o : TimerWdtOut.qtype :=
          { cycleCnt := 0#32, pwmHi := 0#1, pwmLo := 0#1
          , wdtRstReqN := 1#1, wdtTripped := 0#1, wdtLock := 0#1, safeClamped := 0#1 }
        (0#0, o))

def bindRvcAbl {var fn r} (hasRvc : Bool)
    (k : (QExpr var fn (.bits 16) → QEExpr var fn RvcOut.qtype) →
         QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype)) :
    QFns var fn (.pair (ablStateTy r) Tv0SocIn.qtype) (.pair (ablStateTy r) Tv0SocOut.qtype) :=
  match hasRvc with
  | true  => bindQFns qRvcDecomp fun f => k (fun h => .ret (.call f h))
  | false =>
    k fun _ =>
      (quartz|
        let o : RvcOut.qtype := { valid := 1#1, instr32 := 0#32 }
        o)

/-- Closed modular `QFns` for any `Tv0AblationCfg`. -/
def qTv0BioSocAblStep (cfg : Tv0AblationCfg) {var fn} :
    QFns var fn (.pair (ablStateTy cfg) Tv0SocIn.qtype)
      (.pair (ablStateTy cfg) Tv0SocOut.qtype) :=
  bindRvcAbl cfg.hasRvc fun rvcCall =>
  bindCoreAbl cfg.hasBioLight fun coreFn =>
  bindQspiAbl cfg.hasStreamFlash cfg.hasPsram fun qspiFn =>
  bindUartAbl cfg.uartMode fun uartCall =>
  bindTimerAbl cfg.timerMode fun timerCall =>
  .retFn "tt_um_leanqbe_tv0bio" "arg" fun arg =>
    qTv0BioSocAblBody cfg arg rvcCall coreFn qspiFn uartCall timerCall

/-- Top-level `QSeqModule` for ablation config `cfg`. -/
def qTv0BioSocAbl (cfg : Tv0AblationCfg) :
    QSeqModule Tv0SocIn.qtype (ablStateTy cfg) Tv0SocOut.qtype where
  name := "tt_um_leanqbe_tv0bio"
  initState := .undef (ablStateTy cfg)
  step := fun {_var _fn} => qTv0BioSocAblStep cfg

/-- Build exact `ModWordPkg` (with callee indices matching `qTv0BioSocAblStep cfg`). -/
def ablModPkg (cfg : Tv0AblationCfg) : ModWordPkg := Id.run do
  let mut fns : Array ModWordFn := #[]
  let mut callees : List (Option Nat) := []
  if cfg.hasRvc then
    let idx := fns.size
    fns := fns.push (flattenModQFns [] (fun var fn => qRvcDecomp (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qRvcDecomp (var := var) (fn := fn)) idx
  let coreIdx := fns.size
  if cfg.hasBioLight then
    fns := fns.push (flattenModQFns [] (fun var fn => qTv0Core (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qTv0Core (var := var) (fn := fn)) coreIdx
  else
    fns := fns.push (flattenModQFns [] (fun var fn => qTv0CoreNoBio (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qTv0CoreNoBio (var := var) (fn := fn)) coreIdx
  let qspiIdx := fns.size
  match cfg.hasStreamFlash, cfg.hasPsram with
  | true, true =>
    fns := fns.push (flattenModQFns [] (fun var fn => qQspiCtrl (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qQspiCtrl (var := var) (fn := fn)) qspiIdx
  | false, true =>
    fns := fns.push (flattenModQFns [] (fun var fn => qQspiSimple (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qQspiSimple (var := var) (fn := fn)) qspiIdx
  | true, false =>
    fns := fns.push (flattenModQFns [] (fun var fn => qQspiFlashStream (var := var) (fn := fn)))
    callees := callees ++
      bindCallee (fun var fn => qQspiFlashStream (var := var) (fn := fn)) qspiIdx
  | false, false =>
    fns := fns.push (flattenModQFns [] (fun var fn => qQspiFlashSimple (var := var) (fn := fn)))
    callees := callees ++
      bindCallee (fun var fn => qQspiFlashSimple (var := var) (fn := fn)) qspiIdx
  match cfg.uartMode with
  | .full =>
    let idx := fns.size
    fns := fns.push (flattenModQFns [] (fun var fn => qUart (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qUart (var := var) (fn := fn)) idx
  | .txOnly =>
    let idx := fns.size
    fns := fns.push (flattenModQFns [] (fun var fn => qUartTxOnly (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qUartTxOnly (var := var) (fn := fn)) idx
  | .none => pure ()
  match cfg.timerMode with
  | .full =>
    let idx := fns.size
    fns := fns.push (flattenModQFns [] (fun var fn => qTimerWdt (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qTimerWdt (var := var) (fn := fn)) idx
  | .timerOnly =>
    let idx := fns.size
    fns := fns.push (flattenModQFns [] (fun var fn => qTimerOnly (var := var) (fn := fn)))
    callees := callees ++ bindCallee (fun var fn => qTimerOnly (var := var) (fn := fn)) idx
  | .none => pure ()
  fns := fns.push (flattenModQSeq callees (qTv0BioSocAbl cfg))
  return { fns := fns }

/-- Emit exact synthesizable Verilog-2001 (`tt_um_leanqbe_tv0bio`) for ablation config `cfg`. -/
def emitAblationVerilog (cfg : Tv0AblationCfg) : String :=
  emitModWordPkgSeqVerilog "tt_um_leanqbe_tv0bio" (ablModPkg cfg)
    Tv0SocIn.qtype.size (ablStateTy cfg).size Tv0SocOut.qtype.size
    tv0BioInSlices tv0BioOutSlices

/-! ## 6. Complete 15-Point Ablation Suite & Tile-Target Candidates -/

def cfgA0Full : Tv0AblationCfg :=
  { name := "A0_v2_full" }

def cfgA1NoIbuf : Tv0AblationCfg :=
  { name := "A1_no_ibuf", iBufHalfwords := 0 }

def cfgA2Ibuf8 : Tv0AblationCfg :=
  { name := "A2_ibuf8", iBufHalfwords := 4 }

def cfgA3NoStream : Tv0AblationCfg :=
  { name := "A3_no_stream", hasStreamFlash := false }

def cfgA4RvcComb : Tv0AblationCfg :=
  { name := "A4_rvc_comb", regRvcInFetch := false }

def cfgA5NoRvc : Tv0AblationCfg :=
  { name := "A5_no_rvc", hasRvc := false, regRvcInFetch := false }

def cfgA6UartTxOnly : Tv0AblationCfg :=
  { name := "A6_uart_txonly", uartMode := .txOnly }

def cfgA7NoUart : Tv0AblationCfg :=
  { name := "A7_no_uart", uartMode := .none }

def cfgA8TimerOnly : Tv0AblationCfg :=
  { name := "A8_timer_only", timerMode := .timerOnly }

def cfgA9NoTimer : Tv0AblationCfg :=
  { name := "A9_no_timer", timerMode := .none }

def cfgA10NoBio : Tv0AblationCfg :=
  { name := "A10_no_bio", hasBioLight := false }

def cfgA11FlashXipOnly : Tv0AblationCfg :=
  { name := "A11_flash_xip_only", hasPsram := false }

def cfgB1Sweetspot : Tv0AblationCfg :=
  { name := "B1_3x2_sweetspot", iBufHalfwords := 4, uartMode := .txOnly }

def cfgB2HighFmax : Tv0AblationCfg :=
  { name := "B2_3x2_highfmax", iBufHalfwords := 0, uartMode := .txOnly, timerMode := .timerOnly }

def cfgC1CompactBio : Tv0AblationCfg :=
  { name := "C1_2x2_compact_bio", iBufHalfwords := 0, hasStreamFlash := false
  , hasPsram := false, uartMode := .txOnly, timerMode := .none }

def cfgC2MinimalRv32e : Tv0AblationCfg :=
  { name := "C2_2x2_minimal_rv32e", iBufHalfwords := 0, hasStreamFlash := false
  , hasRvc := false, regRvcInFetch := false, hasBioLight := false
  , hasPsram := false, uartMode := .none, timerMode := .none }

/-- Ordered list of all 15 ablation & multi-feature tile-target configurations. -/
def allAblationCfgs : List Tv0AblationCfg :=
  [ cfgA1NoIbuf, cfgA2Ibuf8, cfgA3NoStream, cfgA4RvcComb, cfgA5NoRvc
  , cfgA6UartTxOnly, cfgA7NoUart, cfgA8TimerOnly, cfgA9NoTimer, cfgA10NoBio
  , cfgA11FlashXipOnly, cfgB1Sweetspot, cfgB2HighFmax, cfgC1CompactBio, cfgC2MinimalRv32e ]

/-! ## 7. Submodule Well-Formedness & Exact FF-Count Sanity Theorems (`<= std3`) -/

theorem qTv0CoreNoBio_wf :
    QFns.Wf (fun var fn => qTv0CoreNoBio (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qQspiSimple_wf :
    QFns.Wf (fun var fn => qQspiSimple (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qQspiFlashStream_wf :
    QFns.Wf (fun var fn => qQspiFlashStream (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qQspiFlashSimple_wf :
    QFns.Wf (fun var fn => qQspiFlashSimple (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qUartTxOnly_wf :
    QFns.Wf (fun var fn => qUartTxOnly (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qTimerOnly_wf :
    QFns.Wf (fun var fn => qTimerOnly (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem ablations_ff_counts :
    (ablStateTy cfgA0Full).size = 1073 ∧
    (ablStateTy cfgA1NoIbuf).size = 917 ∧
    (ablStateTy cfgA2Ibuf8).size = 1006 ∧
    (ablStateTy cfgA3NoStream).size = 1049 ∧
    (ablStateTy cfgA4RvcComb).size = 1072 ∧
    (ablStateTy cfgA5NoRvc).size = 1071 ∧
    (ablStateTy cfgA6UartTxOnly).size = 1033 ∧
    (ablStateTy cfgA7NoUart).size = 987 ∧
    (ablStateTy cfgA8TimerOnly).size = 1008 ∧
    (ablStateTy cfgA9NoTimer).size = 976 ∧
    (ablStateTy cfgA10NoBio).size = 1044 ∧
    (ablStateTy cfgA11FlashXipOnly).size = 1024 ∧
    (ablStateTy cfgB1Sweetspot).size = 966 ∧
    (ablStateTy cfgB2HighFmax).size = 812 ∧
    (ablStateTy cfgC1CompactBio).size = 697 ∧
    (ablStateTy cfgC2MinimalRv32e).size = 597 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ablations_zero_padding :
    allAblationCfgs.all (fun c => (ablStateTy c).hasNoPadding) = true := rfl

#assert_std3 qTv0CoreNoBio_wf
#assert_std3 qQspiSimple_wf
#assert_std3 qQspiFlashStream_wf
#assert_std3 qQspiFlashSimple_wf
#assert_std3 qUartTxOnly_wf
#assert_std3 qTimerOnly_wf
#assert_std3 ablations_ff_counts
#assert_std3 ablations_zero_padding

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Ablations
