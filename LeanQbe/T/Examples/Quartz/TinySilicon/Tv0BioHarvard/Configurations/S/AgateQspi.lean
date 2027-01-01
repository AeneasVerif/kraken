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
# Dual-Mode SPI / Quad-SPI Flash + PSRAM + Raw SPI Controller (`AgateQspi`)

`96`-FF external serial bus controller for Variant A4 (`S`):
- **Pads:** glitch-free registered `uio_out = {CS2#, CS1#, SD3, SD2, SCK, SD1, SD0, CS0#}` with
  `preCs0` turn-around and 4-cycle `desel` gap between chip-select assertions.
- **Performance & Safety:** zero-header `STREAM_HOLD` continuation, zero-pause `dataCommit`
  burst commits, named `aQspiCemOk` `tCEM` watchdog guard, and saturating `clampU(cemCnt + 1)`.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_enum! (width := 4) QspiFsm where
  | idle := 0 | cmd1b := 1 | addr := 2 | mode4b := 3 | dummy4b := 4 | data := 5
  | done := 6 | preCs0 := 7 | desel := 8 | rawHold := 9 | streamHold := 10 | dataCommit := 11
quartz_struct! AgateQspiIn where
  (rstN reqValid reqAbort isBurst32 : BitVec 1) (reqKind : QspiReq) (xferSize : BitVec 2)
  (qspiCfg uioIn : BitVec 8) (addr : BitVec 24) (wdata : BitVec 32)
quartz_struct! AgateQspiState where
  (state : QspiFsm)
  (flashActQ psramActQ rawActQ rawCs2Q rawCpolQ rawCphaQ rxSampQ isWrite useQuad : BitVec 1)
  (xferSize : BitVec 2) (sck sckOutQ cs0ActQ cs1ActQ cs2ActQ divPhase : BitVec 1)
  (cnt : BitVec 5) (isBurst32 : BitVec 1) (wordIdx : BitVec 5) (addrReg : BitVec 24)
  (dataReg : BitVec 32) (cemCnt : BitVec 8)
quartz_struct! AgateQspiOut where (uioOut uioOe : BitVec 8)
end

@[expose] public section
def agateQspiReset : AgateQspiState :=
  { AgateQspiState.ofQ (QType.default _) with state := .desel, cnt := 3#5 }

@[reducible] def aDataCnt (useQuad : ABool) (sz : AB 2) : AB 5 :=
  (agate| match $sz with
    | 0 => if $useQuad then 1#5 else 7 | 1 => if $useQuad then 3#5 else 15
    | _ => if $useQuad then 7#5 else 31)

@[reducible] def aIsClkSt (s : AExpr (.base QspiFsm.qtype)) : ABool :=
  (agate| match $s with
    | QspiFsm.cmd1b | QspiFsm.addr | QspiFsm.mode4b
    | QspiFsm.dummy4b | QspiFsm.data | QspiFsm.dataCommit => true
    | _ => false)

/-- True while PSRAM `tCEM` (`< 127` fast cycles) or Flash hold (`< 255`) window remains open. -/
@[reducible] def aQspiCemOk (psramAct slowDiv : ABool) (cemCnt : AB 8) : ABool :=
  (agate| if $psramAct then (!($slowDiv || (($cemCnt).toNat >= 127))) else ($cemCnt).toNat < 255)

/-- Shared `STREAM_HOLD` continuation match predicate (used by both `AgateQspi` & `AgateSoc`). -/
@[reducible] def aQspiStreamMatch (q : AExpr (.base AgateQspiState.qtype))
    (quadEn slowDiv wantFlash wantPsram : ABool) (addr : AB 24) : ABool :=
  (agate| ($quadEn == ($q).useQuad) && $aQspiCemOk(($q).psramActQ, $slowDiv, ($q).cemCnt) &&
          (($wantFlash && ($q).flashActQ) || ($wantPsram && ($q).psramActQ)) &&
          ($addr == ($q).addrReg))

/-- Unpack big-endian QSPI shift register into `(qspiRdata, qspiDataLoad)` for `AgateSoc`. -/
def aQspiRxUnpack (q : AExpr (.base AgateQspiState.qtype)) :
    AEExpr (.base (.pair (.bits 32) (.bits 32))) :=
  (agate|
    let q := $q; let b := q.dataReg[7:0]; let h := b ++ q.dataReg[15:8]
    let w := $aByteSwap32(q.dataReg)
    let rdata := match q.xferSize with | 0 => zext(32, b) | 1 => zext(32, h) | _ => w
    let dload := match q.xferSize with | 0 => b ++ b ++ b ++ b | 1 => h ++ h | _ => w
    (rdata, dload))

/-- Variant A4 (`S`, `96` FFs) QSPI / Raw-SPI controller. -/
def aQspi : ASeqFns AgateQspiState.qtype AgateQspiIn.qtype AgateQspiOut.qtype :=
  (agate|
    fn simple_qspi_a4_step (arg) :=
      let (st, inp) := arg
      -- 1. `QSPI_CFG` bitfields & incoming request decode
      let quadEn := inp.qspiCfg[0]; let slowDiv := inp.qspiCfg[1]; let rawSpiEn := inp.qspiCfg[2]
      let rawCs2Sel := inp.qspiCfg[3]; let rawCpol := inp.qspiCfg[4]; let rawCpha := inp.qspiCfg[5]
      let rxLate := inp.qspiCfg[6]; let rawCsHold := inp.qspiCfg[7]
      let reqIsFlash := inp.reqKind == QspiReq.flashRd
      let reqIsPsramRd := inp.reqKind == QspiReq.psramRd
      let reqIsPsramWr := inp.reqKind == QspiReq.psramWr
      let reqIsRawSpi := rawSpiEn && (inp.reqKind == QspiReq.rawSpi)
      let reqStart := inp.reqValid && (reqIsFlash || reqIsPsramRd || reqIsPsramWr || reqIsRawSpi)
      let isIdle := st.state == QspiFsm.idle; let isAddr := st.state == QspiFsm.addr
      let isData := st.state == QspiFsm.data; let isDone := st.state == QspiFsm.done
      let isPreCs0 := st.state == QspiFsm.preCs0; let isDesel := st.state == QspiFsm.desel
      let isRawHld := st.state == QspiFsm.rawHold
      let isStreamH := st.state == QspiFsm.streamHold
      let isDataCom := st.state == QspiFsm.dataCommit
      let inClocking := $aIsClkSt(st.state)
      let doAbort := inp.reqAbort && (inClocking || isDone || isPreCs0 || isStreamH) &&
                     (!st.isWrite) && (!st.rawActQ)
      -- 2. Glitch-free registered pads (`uio = {CS2#, CS1#, SD3, SD2, SCK, SD1, SD0, CS0#}`)
      let cmdByte := if st.isWrite && (!st.flashActQ) then (if st.useQuad then 0x38#8 else 0x02)
                     else (if st.useQuad then 0xEB#8 else 0x03)
      let outNib4 := match st.state with | QspiFsm.addr => st.addrReg[23:20]
        | QspiFsm.data => if st.isWrite then st.dataReg[31:28] else 0xF#4 | _ => 0xF#4
      let outBit1 := match st.state with
        | QspiFsm.cmd1b => if st.cnt.toNat < 8 then $aMux8(cmdByte, st.cnt[2:0]) else cmdByte[0]
        | QspiFsm.addr  => st.addrReg[23] | QspiFsm.rawHold => st.dataReg[31]
        | QspiFsm.data  => if st.isWrite then st.dataReg[31] else false | _ => false
      let isQuadOut := (st.state == QspiFsm.mode4b) ||
                       (st.useQuad && (isAddr || (isData && st.isWrite)))
      let isSpi1Out := (st.state == QspiFsm.cmd1b) || isRawHld ||
                       ((!st.useQuad) && (isAddr || (isData && st.isWrite)))
      let isSpi1Rd  := (!st.useQuad) && (!st.isWrite) &&
                       (isData || isDataCom || ((isDone || isStreamH) && st.flashActQ))
      let sd4 := if isQuadOut then outNib4 else 3#2 ++ 0#1 ++ outBit1
      let cs2N := st.cs0ActQ || st.cs1ActQ || (!st.cs2ActQ)
      let cs1N := st.cs0ActQ || (!st.cs1ActQ); let cs0N := st.isWrite || st.rawActQ || (!st.cs0ActQ)
      let uioOut := if !inp.rstN then 0xC1#8
                    else cs2N ++ cs1N ++ sd4[3:2] ++ st.sckOutQ ++ sd4[1:0] ++ cs0N
      let uioOe := if !inp.rstN then 0xC9#8 else if isQuadOut then 0xFF
                   else if isSpi1Out then 0xFB else if isSpi1Rd then 0xF9 else 0xC9
      -- 3. SCK divider, edges, shift counts, & `STREAM_HOLD` guards
      let tickSck := (!slowDiv) || st.divPhase; let risingEdge := inClocking && tickSck && (!st.sck)
      let fallingEdge := inClocking && tickSck && st.sck
      let rawCntSt := $aDataCnt(false, st.xferSize)
      let dataCntSt := $aDataCnt(st.useQuad, st.xferSize)
      let dataCntIn := $aDataCnt(st.useQuad, inp.xferSize)
      let isRawCpha1 := st.rawActQ && st.rawCphaQ
      let burstCont := (!doAbort) && st.isBurst32 && (st.wordIdx != 31) &&
                       (!st.isWrite) && (!st.rawActQ)
      let rawHoldDone := isDone && st.rawActQ && rawCsHold && (!doAbort)
      let psramCemExp := st.psramActQ && (slowDiv || (st.cemCnt.toNat >= 127))
      let streamTmo := !$aQspiCemOk(st.psramActQ, slowDiv, st.cemCnt)
      let canStream := isDone && (!doAbort) && (!st.isWrite) && (!st.rawActQ) &&
        (!st.isBurst32) && (!inp.reqAbort) && (!psramCemExp) &&
        (!(st.psramActQ && (st.addrReg[9:2] == 0xFF) &&
           ((st.xferSize == 2) || (st.addrReg[1] && ((st.xferSize == 1) || st.addrReg[0])))))
      let streamHit := isStreamH && (!doAbort) && reqStart && (!inp.reqAbort) &&
        (!inp.isBurst32) &&
        $aQspiStreamMatch(st, quadEn, slowDiv, reqIsFlash, reqIsPsramRd, inp.addr)
      let enterDesel := doAbort ||
        (isStreamH && (inp.reqAbort || streamTmo || (reqStart && (!streamHit)))) ||
        (isDone && (!burstCont) && (!rawHoldDone) && (!canStream))
      -- 4. Per-state `(stateN, cntN)` transition table (branch-refined `cntN - 1`)
      let bIdleStart := isIdle && reqStart; let cntN := st.cnt.toNat; let cntZero := cntN == 0
      let cntDec := if cntN == 0 then st.cnt else fitU(cntN - 1)
      let bDoneNext := (!enterDesel) && isDone && (!rawHoldDone) && (!canStream)
      let bRise := (!doAbort) && risingEdge; let bFall := (!doAbort) && fallingEdge
      let (shiftNSt, shiftNCnt) := match st.state with
        | QspiFsm.cmd1b   => (QspiFsm.addr, if st.useQuad then 5#5 else 23)
        | QspiFsm.addr    => if st.useQuad && (!st.isWrite) then (QspiFsm.mode4b, 1#5)
                             else (QspiFsm.data, dataCntSt)
        | QspiFsm.mode4b  => (QspiFsm.dummy4b, 3#5) | QspiFsm.dummy4b => (QspiFsm.data, dataCntSt)
        | _ => (if isRawCpha1 then QspiFsm.rawHold
                else if burstCont then QspiFsm.dataCommit else QspiFsm.done,
                if burstCont then dataCntSt else st.cnt)
      let (stateN, cntNext) :=
        if enterDesel then (QspiFsm.desel, 3#5)
        else match st.state with
          | QspiFsm.idle => if !reqStart then (QspiFsm.idle, st.cnt)
            else (if reqIsRawSpi then
                    (if (st.sckOutQ != rawCpol) || st.cs0ActQ || (st.cs1ActQ && rawCs2Sel) ||
                        (st.cs2ActQ && (!rawCs2Sel)) then QspiFsm.preCs0 else QspiFsm.data)
                  else if st.sckOutQ || st.cs1ActQ || st.cs2ActQ then QspiFsm.preCs0
                  else QspiFsm.cmd1b, if reqIsRawSpi then $aDataCnt(false, inp.xferSize) else 7#5)
          | QspiFsm.cmd1b | QspiFsm.addr | QspiFsm.mode4b | QspiFsm.dummy4b | QspiFsm.data =>
            if !bFall then (st.state, st.cnt)
            else if cntZero then (shiftNSt, shiftNCnt) else (st.state, cntDec)
          | QspiFsm.done => if rawHoldDone then (QspiFsm.idle, st.cnt)
                            else if canStream then (QspiFsm.streamHold, st.cnt)
                            else (QspiFsm.data, dataCntSt)
          | QspiFsm.preCs0  => (if st.rawActQ then QspiFsm.data else QspiFsm.cmd1b, st.cnt)
          | QspiFsm.desel   => if cntZero then (QspiFsm.idle, st.cnt) else (QspiFsm.desel, cntDec)
          | QspiFsm.rawHold => (QspiFsm.done, st.cnt)
          | QspiFsm.streamHold =>
            if streamHit then (QspiFsm.data, dataCntIn) else (st.state, st.cnt)
          | QspiFsm.dataCommit => (QspiFsm.data, if bFall && (!cntZero) then cntDec else st.cnt)
          | _ => (st.state, st.cnt)
      -- 5. Next control, shift, & glitch-free CS#/SCK registers
      let clrFlags := enterDesel || rawHoldDone || (isIdle && (!reqStart)) || isDesel
      let (flashActQN, psramActQN, rawCs2QN, rawCphaQN, isWriteN) :=
        if clrFlags then (false, false, false, false, false)
        else if bIdleStart then
          (reqIsFlash, reqIsPsramRd || reqIsPsramWr || (reqIsRawSpi && (!rawCs2Sel)),
           reqIsRawSpi && rawCs2Sel, reqIsRawSpi && rawCpha, reqIsPsramWr || reqIsRawSpi)
        else (st.flashActQ, st.psramActQ, st.rawCs2Q, st.rawCphaQ, st.isWrite)
      let (rawActQN, rawCpolQN) :=
        if rawHoldDone || (isIdle && (!reqStart)) || (isDesel && cntZero) then (false, false)
        else if bIdleStart then (reqIsRawSpi, reqIsRawSpi && rawCpol) else (st.rawActQ, st.rawCpolQ)
      let sckN := if bRise then true
                  else if bFall || enterDesel || isIdle || isPreCs0 || isDesel || isRawHld ||
                          isDone || streamHit then false else st.sck
      let startBurst := (!(reqIsPsramWr || reqIsRawSpi)) && inp.isBurst32
      let rdWrShift := (((bRise && (!rxLate)) || (bFall && rxLate)) && (isData || isDataCom) &&
                        (!st.isWrite)) || (bFall && isData && st.isWrite && (!isRawCpha1))
      let shiftRxQ := isRawHld || (bRise && isData && isRawCpha1 && (st.cnt != rawCntSt))
      let inBit1 := inp.uioIn[2]
      let rxBit1 := if shiftRxQ then st.rxSampQ else if !st.isWrite then inBit1
                    else if st.rawActQ then (if st.rawCphaQ || rxLate then inBit1 else st.rxSampQ)
                    else false
      let csActN := match stateN with
        | QspiFsm.idle | QspiFsm.preCs0 | QspiFsm.desel => false | _ => true
      let rawHoldOk := (stateN == QspiFsm.idle) && rawSpiEn && rawCsHold &&
                       (st.sckOutQ == rawCpol) && (!st.cs0ActQ)
      let cs1ActQN := (rawHoldOk && (!rawCs2Sel) && (!st.cs2ActQ)) ||
                      (csActN && (!flashActQN) && psramActQN && (!(rawActQN && rawCs2QN)))
      let cs2ActQN := (rawHoldOk && rawCs2Sel && (!st.cs1ActQ)) ||
                      (csActN && (!flashActQN) && rawActQN && rawCs2QN)
      let rawPolN := (rawActQN && rawCpolQN) ||
                     ((stateN == QspiFsm.idle) && ((rawSpiEn && rawCpol) ||
                       ((st.cs1ActQ || st.cs2ActQ) && (!cs1ActQN) && (!cs2ActQN) && st.sckOutQ)))
      let stNext :=
        if !inp.rstN then const(agateQspiReset.toQ)
        else { st with
               state := stateN, flashActQ := flashActQN, psramActQ := psramActQN
             , rawActQ := rawActQN, rawCs2Q := rawCs2QN, rawCpolQ := rawCpolQN
             , rawCphaQ := rawCphaQN
             , rxSampQ := if bIdleStart then false
                          else if (bRise && isData && st.rawActQ && (!st.rawCphaQ)) ||
                                  (bFall && isData && isRawCpha1) then inBit1 else st.rxSampQ
             , isWrite := isWriteN
             , useQuad := if bIdleStart then (if reqIsRawSpi then false else quadEn) else st.useQuad
             , xferSize := if bIdleStart || streamHit then inp.xferSize else st.xferSize
             , sck := sckN, sckOutQ := if $aIsClkSt(stateN) then sckN ^^^ rawPolN else rawPolN
             , cs0ActQ := csActN && flashActQN && (!isWriteN) && (!rawActQN)
             , cs1ActQ := cs1ActQN, cs2ActQ := cs2ActQN
             , divPhase := (!enterDesel) && inClocking && slowDiv && (!st.divPhase)
             , cnt := cntNext, isBurst32 := if bIdleStart then startBurst else st.isBurst32
             , wordIdx := if bIdleStart then (if startBurst then inp.addr[6:2] else 0)
                          else if bDoneNext || ((!doAbort) && isDataCom)
                            then wrap(st.wordIdx.toNat + 1) else st.wordIdx
             , addrReg := if bIdleStart then inp.addr
                          else if canStream then
                            wrap(st.addrReg.toNat + (match st.xferSize with
                              | 0 => 1 | 1 => 2 | _ => 4))
                          else if bFall && isAddr then
                            (if st.useQuad then st.addrReg[19:0] ++ st.addrReg[23:20]
                             else st.addrReg[22:0] ++ st.addrReg[23])
                          else st.addrReg
             , dataReg := if bDoneNext || streamHit then 0
                          else if bIdleStart then
                            (if reqIsPsramWr || reqIsRawSpi then $aByteSwap32(inp.wdata) else 0)
                          else if rdWrShift && st.useQuad then st.dataReg[27:0] ++ (if !st.isWrite
                            then inp.uioIn[5] ++ inp.uioIn[4] ++ inp.uioIn[2] ++ inp.uioIn[1]
                            else 0#4)
                          else if shiftRxQ || (rdWrShift && (!st.useQuad))
                            then st.dataReg[30:0] ++ rxBit1 else st.dataReg
             , cemCnt := if enterDesel || isIdle || isPreCs0 || isDesel then 0
                         else if st.psramActQ || (isStreamH && (!streamHit))
                           then clampU(st.cemCnt.toNat + 1) else 0 }
      (stNext, { uioOut := uioOut, uioOe := uioOe }))
end

agate_lower qAgateQspi := aQspi

public section
theorem agateQspi_sizes :
    AgateQspiState.qtype.size = 96 ∧ AgateQspiState.qtype.hasNoPadding = true := ⟨rfl, rfl⟩
#assert_std3 agateQspi_sizes
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
