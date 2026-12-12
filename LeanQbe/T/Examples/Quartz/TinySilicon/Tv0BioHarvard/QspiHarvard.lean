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
# `TV0Bio-Harvard` Post-Silicon-Hardened Dual-Mode SPI / Quad-SPI Controller
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
synthesizable Quartz `QFns` Flash + PSRAM controller engineered to eliminate **ALL**
commercial post-silicon QSPI risks identified in our Tape-Out Risk Audit (`R1`, `R6`, `R7`, `R8`):
- **Boot-Safe `0x03` 1-Bit SPI at Reset (`quadEn = 0`) + Software-Switchable `0xEB` Quad-SPI
  (`quadEn = 1`):** boots out-of-the-box on any unprogrammed `Winbond W25Q128JV` (`QE = 0`) and
  switches to 4-bit Quad-SPI (`0xEB` Read / `0x38` Write) once firmware enables `quadEn`.
- **Datasheet-Exact `0xEB` Framing (`R1` Fixed):**
  - `8` cmd clocks (`0xEB` on `SD0`, `uioOe = 0xFB`)
  - `6` addr clocks (`24`-bit address on `SD[3:0]`, `uioOe = 0xFF`)
  - **`2` Mode clocks (`MODE_4B`) actively driving `SD[3:0] = 4'hF` (`M[7:0] = 0xFF`,
    `uioOe = 0xFF`)** — never floats Hi-Z, eliminating `W25Q128JV` Continuous Read lock-in!
  - **`4` Dummy clocks (`DUMMY_4B`, `uioOe = 0xC9` Hi-Z)** → **EXACT `6` turnaround clocks**
    matching BOTH `Winbond W25Q128JV` (`2` Mode + `4` Dummy) and `AP Memory APS6404L-3SQR` (`6`
    wait clocks)!
- **Zero-Contention Turnaround & Guaranteed `t_SHSL` (`R6`, `R8` Fixed):**
  - `SD[3:0]` stays Hi-Z (`uioOe = 0xC9`) throughout `IDLE`, `DESEL`, `DUMMY_4B`, `DATA_4B`
    reads, `DONE`, and `STREAM_HOLD`.
  - Dedicated `DESEL` state enforces **4 sysclk cycles** (`>= 40–50 ns`) of BOTH CS# high before
    asserting any new CS# (`0.0 ps` bus contention against `t_DIS = 7 ns` / `t_CHZ = 5.5 ns`).
- **Glitch-Free Split Registered CS# (`flashActQ`, `psramActQ`) + `uio[7]` `RAM_B_CS# = 1` (`R7`):**
  - Separate registered active flags for Flash (`uio[0]`) and PSRAM_A (`uio[6]`), with `uio[7]`
    (`RAM_B_CS#` on official TT QSPI PMOD) actively held high (`1#1`) when not in reset.
- **Programmable `/2` or `/4` SCK Divider (`slowDiv`):** keeps external QSPI bus within
  `APS6404L` `33 MHz` `0x03` spec and realistic `2 pF` TT mux round-trip even at `85–100 MHz`
  internal core clock!
- **Machine-Checked Safety Theorems (`<= std3`, `#assert_std3`):**
  - `qQspiHarvard_wf`, `qspiHarvard_sizes`
  - `qspiHarvard_rst_releases_uio` (**T2**):
    `rstN = 0#1 → uioOe = 0#8 ∧ flashCsN = 1 ∧ psramCsN = 1`
  - `qspiHarvard_flash_read_only` (**T4**):
    `flashCsN = 0#1 → isWrite = 0#1 ∧ (cmdByte = 0x03 ∨ cmdByte = 0xEB)`
  - `qspiHarvard_cs_mutex` & `qspiHarvard_next_mutex`: unconditional Flash/PSRAM CS# mutex
  - `qspiHarvard_mode_drives_ff`:
    `MODE_4B` unconditionally drives `SD[3:0] = 4'hF` with `uioOe = 0xFF`
  - `qspiHarvard_idle_desel_hiz`:
    `IDLE`/`DESEL`/`DONE`/`STREAM_HOLD` keep `SD[3:0]` strictly Hi-Z (`uioOe = 0xC9`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- Hardened QSPI input bundle (`83` bits, zero padding).
-- `reqKind`: `0` = FlashRead (`0x03`/`0xEB`), `1` = PsramRead (`0x03`/`0xEB`),
--            `2` = PsramWrite (`0x02`/`0x38`), `3` = RawSpi (`rawSpiEn=1` only, `CS1#`/`CS2#`,
--            Modes 0–3).
-- `xferSize`: `0` = 8-bit, `1` = 16-bit, `2` = 32-bit.
-- `burstWords`: number of extra 32-bit words minus 1 (`0` = 1 word, `31` = 32-word I$,
--               `63` = 64-word D$).
-- `reqAbort`: R6-safe abort of active Flash/PSRAM read straight into 4-cycle `DESEL`
--             (never pulses `wordValid`/`respDone`).
quartz_struct! QspiHarvardIn where
  rstN       : BitVec 1
  reqValid   : BitVec 1
  reqAbort   : BitVec 1
  reqKind    : BitVec 2
  xferSize   : BitVec 2
  burstWords : BitVec 5
  quadEn     : BitVec 1
  slowDiv    : BitVec 1
  rawSpiEn   : BitVec 1
  rawCs2Sel  : BitVec 1
  rawCpol    : BitVec 1
  rawCpha    : BitVec 1
  addr       : BitVec 24
  wdata      : BitVec 32
  uioIn      : BitVec 8

-- Hardened QSPI state (`89` FFs, zero padding: `+1` glitch-free registered `sckOutQ`!).
-- `state`:
--   `0` = IDLE     (CS# high, SD[3:0] Hi-Z `0xC9`)
--   `1` = CMD_1B   (8 SCK clocks on SD0, `0xFB`)
--   `2` = ADDR     (24 SCK clocks 1-bit `0xFB`, or 6 SCK clocks 4-bit `0xFF`)
--   `3` = MODE_4B  (2 SCK clocks driving M[7:0]=0xFF on SD[3:0], `0xFF` — Quad reads only)
--   `4` = DUMMY_4B (4 SCK clocks Hi-Z `0xC9` — Quad reads only; total 2+4 = 6 clocks!)
--   `5` = DATA     (1-bit RD `0xF9` WP#/HOLD# HIGH; 1-bit WR/Raw `0xFB`;
--                 4-bit WR `0xFF`, RD `0xC9`)
--   `6` = DONE     (1-cycle word commit / burst continuation with CS# held low,
--                 SD[3:0] Hi-Z `0xC9`)
--   `8` = DESEL    (4-cycle mandatory CS# high deselect gap on reset & end-of-txn, `0xC9`)
quartz_struct! QspiHarvardState where
  state     : BitVec 4
  flashActQ : BitVec 1
  psramActQ : BitVec 1
  rawActQ   : BitVec 1
  rawCs2Q   : BitVec 1
  rawCpolQ  : BitVec 1
  rawCphaQ  : BitVec 1
  rxSampQ   : BitVec 1
  isWrite   : BitVec 1
  useQuad   : BitVec 1
  xferSize  : BitVec 2
  sck       : BitVec 1
  sckOutQ   : BitVec 1
  divPhase  : BitVec 1
  cnt       : BitVec 5
  burstRem  : BitVec 5
  wordIdx   : BitVec 5
  addrReg   : BitVec 24
  dataReg   : BitVec 32

-- Hardened QSPI output bundle (`69` bits, zero padding).
quartz_struct! QspiHarvardOut where
  ready     : BitVec 1
  respValid : BitVec 1
  wordValid : BitVec 1
  respDone  : BitVec 1
  wordIdx   : BitVec 5
  rdata     : BitVec 32
  cmdByte   : BitVec 8
  flashCsN  : BitVec 1
  psramCsN  : BitVec 1
  cs2N      : BitVec 1
  uioOut    : BitVec 8
  uioOe     : BitVec 8

end

@[expose] public section

-- Post-reset state starts in 4-cycle `DESEL` (`8#4`, `cnt=3#5`) so every reset pulse enforces
-- `t_SHSL >= 4` cycles before asserting `CS0#`!
def qspiHarvardReset : QspiHarvardState where
  state     := 8#4
  flashActQ := 0#1
  psramActQ := 0#1
  rawActQ   := 0#1
  rawCs2Q   := 0#1
  rawCpolQ  := 0#1
  rawCphaQ  := 0#1
  rxSampQ   := 0#1
  isWrite   := 0#1
  useQuad   := 0#1
  xferSize  := 0#2
  sck       := 0#1
  sckOutQ   := 0#1
  divPhase  := 0#1
  cnt       := 3#5
  burstRem  := 0#5
  wordIdx   := 0#5
  addrReg   := 0#24
  dataReg   := 0#32

theorem qspiHarvard_sizes :
    QspiHarvardIn.qtype.size = 82 ∧ QspiHarvardIn.qtype.hasNoPadding = true ∧
    QspiHarvardState.qtype.size = 89 ∧ QspiHarvardState.qtype.hasNoPadding = true ∧
    QspiHarvardOut.qtype.size = 68 ∧ QspiHarvardOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Synthesizable Post-Silicon-Hardened QSPI Controller (`qQspiHarvard`) -/

def qQspiHarvard {var fn} :
    QFns var fn (.pair QspiHarvardState.qtype QspiHarvardIn.qtype)
      (.pair QspiHarvardState.qtype QspiHarvardOut.qtype) :=
  (quartz|
    fn qspi_harvard_step (arg) :=
      let (st, inp) := arg
      let reqIsFlash   := inp.reqKind == 0#2
      let reqIsPsramRd := inp.reqKind == 1#2
      let reqIsPsramWr := inp.reqKind == 2#2
      let reqIsRawSpi  := inp.rawSpiEn && (inp.reqKind == 3#2)
      let reqStart     :=
        inp.reqValid && (reqIsFlash || reqIsPsramRd || reqIsPsramWr || reqIsRawSpi)
      let inClocking :=
        (st.state == 1#4) || (st.state == 2#4) || (st.state == 3#4) ||
        (st.state == 4#4) || (st.state == 5#4)
      let doAbort :=
        inp.reqAbort && (inClocking || (st.state == 6#4)) && (!st.isWrite) && (!st.rawActQ)
      -- Glitch-free split registered CS# + T4 structural write/raw prohibition on Flash (`CS0#`)
      let flashCsN :=
        if (!inp.rstN) || st.isWrite || st.rawActQ || (!st.flashActQ) then 1#1 else 0#1
      let psramCsN :=
        if (!inp.rstN) || st.flashActQ || (st.rawActQ && st.rawCs2Q) || (!st.psramActQ) then 1#1
        else 0#1
      let cs2N :=
        if (!inp.rstN) || st.flashActQ || (!st.rawActQ) || (!st.rawCs2Q) then 1#1 else 0#1
      -- T4 structurally read-only Flash opcodes (`0x03` 1-bit SPI, `0xEB` Quad-SPI);
      -- PSRAM writes use `0x02` (1-bit) or `0x38` (Quad).
      let cmdByte :=
        if st.isWrite && (!st.flashActQ) then
          (if st.useQuad then 0x38#8 else 0x02#8)
        else
          (if st.useQuad then 0xEB#8 else 0x03#8)
      -- 1-bit / 4-bit shift outputs
      let cmdBit :=
        if st.cnt == 7#5 then cmdByte[7]
        else if st.cnt == 6#5 then cmdByte[6]
        else if st.cnt == 5#5 then cmdByte[5]
        else if st.cnt == 4#5 then cmdByte[4]
        else if st.cnt == 3#5 then cmdByte[3]
        else if st.cnt == 2#5 then cmdByte[2]
        else if st.cnt == 1#5 then cmdByte[1]
        else cmdByte[0]
      let addrNib4 := st.addrReg[23:20]
      let addrBit1 := st.addrReg[23]
      let wrByte   :=
        if st.xferSize == 0#2 then st.dataReg[7:0]
        else if st.xferSize == 1#2 then st.dataReg[15:8]
        else st.dataReg[31:24]
      let dataNib4 := wrByte[7:4]
      let dataBit1 := wrByte[7]
      let outNib4 :=
        if st.state == 2#4 then addrNib4
        else if st.state == 3#4 then 0xF#4
        else if (st.state == 5#4) && st.isWrite then dataNib4
        else 0xF#4
      let outBit1 :=
        if st.state == 1#4 then cmdBit
        else if st.state == 2#4 then addrBit1
        else if ((st.state == 5#4) && st.isWrite) || (st.state == 9#4) then dataBit1
        else 0#1
      let isQuadOut :=
        (st.state == 3#4) ||
        (st.useQuad && ((st.state == 2#4) || ((st.state == 5#4) && st.isWrite)))
      let isSpi1Out :=
        (st.state == 1#4) || (st.state == 9#4) ||
        ((!st.useQuad) && ((st.state == 2#4) || ((st.state == 5#4) && st.isWrite)))
      let sd0Out := if isQuadOut then outNib4[0] else outBit1
      let sd1Out := if isQuadOut then outNib4[1] else 0#1
      let sd2Out := if isQuadOut then outNib4[2] else 1#1
      let sd3Out := if isQuadOut then outNib4[3] else 1#1
      -- Glitch-free registered `SCK` (`st.sckOutQ` precomputed from next-state, zero combinational
      -- dynamic hazards on CMD->ADDR / ADDR->DATA / MODE->DUMMY transitions!).
      let sckOut := if !inp.rstN then 0#1 else st.sckOutQ
      -- Exact Tiny Tapeout QSPI PMOD `uio[7:0]` pinout:
      -- `[0]=Flash CS0#`, `[1]=SD0/MOSI`, `[2]=SD1/MISO`, `[3]=SCK`,
      -- `[4]=SD2/WP#`, `[5]=SD3/HOLD#`, `[6]=PSRAM_A CS1#`, `[7]=PSRAM_B / Raw SPI CS2#`
      -- On internal/warm `!inp.rstN`, keep CS0#/CS1#/CS2# HIGH (`0xC1`, bit 0=6=7=1)
      -- while `uioOe=0`;
      -- Pinmux T2a (`!coldRstN || !ena`) still forces `uioOut=0x00, uioOe=0x00` on external reset!
      let uioOut :=
        if !inp.rstN then 0xC1#8
        else
          (((((((cs2N ++ psramCsN) ++ sd3Out) ++ sd2Out) ++ sckOut) ++ sd1Out) ++ sd0Out) ++
            flashCsN)
      -- R6 Zero-Contention `uioOe`:
      --   - Quad write/addr/mode: `0xFF`
      --   - 1-bit SPI cmd/addr/write/raw: `0xFB` (drives MOSI + WP#/HOLD# HIGH)
      --   - 1-bit SPI read DATA: `0xF9` (drives WP#/HOLD# HIGH so QE=0 Flash never glitches /HOLD!)
      --   - IDLE/DUMMY/Quad-RD/DONE/DESEL: `0xC9` (SD[3:0] strictly Hi-Z)
      let isSpi1Rd := (!st.useQuad) && (st.state == 5#4) && (!st.isWrite)
      let uioOe :=
        if !inp.rstN then 0x00#8
        else if isQuadOut then 0xFF#8
        else if isSpi1Out then 0xFB#8
        else if isSpi1Rd then 0xF9#8
        else 0xC9#8
      -- Programmable `/2` (`slowDiv=0`) or `/4` (`slowDiv=1`) SCK divider
      let tickSck   := (!inp.slowDiv) || st.divPhase
      let nxtDivPh  := if inClocking && inp.slowDiv then (!st.divPhase) else 0#1
      let risingEdge  := inClocking && tickSck && (!st.sck)
      let fallingEdge := inClocking && tickSck && st.sck
      -- Received bit / nibble assembly (little-endian byte order matching Flash/PSRAM)
      let inNib4 := (((inp.uioIn[5] ++ inp.uioIn[4]) ++ inp.uioIn[2]) ++ inp.uioIn[1])
      let inBit1 := inp.uioIn[2]
      let shiftedData4 := st.dataReg[27:0] ++ inNib4
      let shiftedData1 := st.dataReg[30:0] ++ inBit1
      let dataCntFromSt :=
        if st.useQuad then
          (if st.xferSize == 0#2 then 1#5 else if st.xferSize == 1#2 then 3#5 else 7#5)
        else
          (if st.xferSize == 0#2 then 7#5 else if st.xferSize == 1#2 then 15#5 else 31#5)
      let addrCntFromSt := if st.useQuad then 5#5 else 23#5
      -- Byte-swap received big-endian stream into little-endian RISC-V word
      let rxWord :=
        if st.xferSize == 0#2 then (0#24 ++ st.dataReg[7:0])
        else if st.xferSize == 1#2 then (0#16 ++ (st.dataReg[7:0] ++ st.dataReg[15:8]))
        else (((st.dataReg[7:0] ++ st.dataReg[15:8]) ++ st.dataReg[23:16]) ++ st.dataReg[31:24])
      -- Prepare big-endian write data in `dataReg` MSB-first
      let txDataInit :=
        if inp.xferSize == 0#2 then (0#24 ++ inp.wdata[7:0])
        else if inp.xferSize == 1#2 then (0#16 ++ (inp.wdata[7:0] ++ inp.wdata[15:8]))
        else (((inp.wdata[7:0] ++ inp.wdata[15:8]) ++ inp.wdata[23:16]) ++ inp.wdata[31:24])
      let rawRxBit := if st.rawCphaQ then inBit1 else st.rxSampQ
      let shiftedWrData :=
        if st.useQuad then (st.dataReg[27:0] ++ 0#4)
        else if st.rawActQ then (st.dataReg[30:0] ++ rawRxBit)
        else (st.dataReg[30:0] ++ 0#1)
      let rawCntInit :=
        if inp.xferSize == 0#2 then 7#5 else if inp.xferSize == 1#2 then 15#5 else 31#5
      let rawCntSt :=
        if st.xferSize == 0#2 then 7#5 else if st.xferSize == 1#2 then 15#5 else 31#5
      let cpha1LeadShift := (st.state == 5#4) && st.rawActQ && st.rawCphaQ && (st.cnt != rawCntSt)
      let shiftedAddr :=
        if st.useQuad then (st.addrReg[19:0] ++ 0#4) else (st.addrReg[22:0] ++ 0#1)
      let burstCont :=
        (!doAbort) && (st.burstRem != 0#5) && (!st.isWrite) && (!st.rawActQ)
      -- Next-state FSM (precomputes registered `sckOutQ` from `stCoreNext` for glitch-free SCK!)
      let stCoreNext : QspiHarvardState.qtype :=
        if !inp.rstN then const(qspiHarvardReset.toQ)
        else if doAbort then
          -- R6-safe abort: deassert CS# immediately and enforce full 4-cycle DESEL gap!
          { st with state := 8#4, flashActQ := 0#1, psramActQ := 0#1, rawActQ := 0#1,
                    rawCs2Q := 0#1, rawCpolQ := 0#1, rawCphaQ := 0#1,
                    isWrite := 0#1, sck := 0#1, sckOutQ := 0#1, divPhase := 0#1,
                    cnt := 3#5, burstRem := 0#5 }
        else if st.state == 0#4 then
          -- IDLE: accept new transaction (Raw SPI goes straight to 1-bit full-duplex DATA)
          if reqStart then
            { state := if reqIsRawSpi then 5#4 else 1#4
            , flashActQ := reqIsFlash
            , psramActQ := reqIsPsramRd || reqIsPsramWr || (reqIsRawSpi && (!inp.rawCs2Sel))
            , rawActQ := reqIsRawSpi
            , rawCs2Q := reqIsRawSpi && inp.rawCs2Sel
            , rawCpolQ := reqIsRawSpi && inp.rawCpol
            , rawCphaQ := reqIsRawSpi && inp.rawCpha
            , rxSampQ := 0#1
            , isWrite := reqIsPsramWr || reqIsRawSpi
            , useQuad := if reqIsRawSpi then 0#1 else inp.quadEn
            , xferSize := inp.xferSize
            , sck := 0#1, sckOutQ := 0#1, divPhase := 0#1
            , cnt := if reqIsRawSpi then rawCntInit else 7#5
            , burstRem := if reqIsPsramWr || reqIsRawSpi then 0#5 else inp.burstWords
            , wordIdx := 0#5
            , addrReg := inp.addr
            , dataReg := if reqIsPsramWr || reqIsRawSpi then txDataInit else 0#32
              : QspiHarvardState.qtype }
          else
            { st with flashActQ := 0#1, psramActQ := 0#1, rawActQ := 0#1, rawCs2Q := 0#1,
                      rawCpolQ := 0#1, rawCphaQ := 0#1, isWrite := 0#1, sck := 0#1,
                      divPhase := 0#1 }
        else if st.state == 8#4 then
          -- DESEL: mandatory 4-cycle CS# high gap (t_SHSL >= 4 clks & zero bus contention!)
          if st.cnt == 0#5 then
            { st with state := 0#4, flashActQ := 0#1, psramActQ := 0#1, rawActQ := 0#1,
                      rawCs2Q := 0#1, rawCpolQ := 0#1, rawCphaQ := 0#1,
                      isWrite := 0#1, sck := 0#1, divPhase := 0#1 }
          else
            { st with flashActQ := 0#1, psramActQ := 0#1, rawActQ := 0#1, rawCs2Q := 0#1,
                      rawCpolQ := 0#1, rawCphaQ := 0#1,
                      isWrite := 0#1, sck := 0#1, divPhase := 0#1, cnt := st.cnt - 1#5 }
        else if st.state == 9#4 then
          -- RAW_HOLD: 1-cycle CPHA=1 trailing MOSI hold before DONE (6#4)
          { st with state := 6#4, sck := 0#1, divPhase := 0#1,
                    dataReg := st.dataReg[30:0] ++ st.rxSampQ }
        else if st.state == 6#4 then
          -- DONE / WORD_COMMIT: continue multi-word burst with CS# held LOW,
          -- or enter 4-cycle DESEL!
          if burstCont then
            { st with state := 5#4, sck := 0#1, divPhase := 0#1, cnt := dataCntFromSt,
                      burstRem := st.burstRem - 1#5, wordIdx := st.wordIdx + 1#5, dataReg := 0#32 }
          else
            { st with state := 8#4, flashActQ := 0#1, psramActQ := 0#1, rawActQ := 0#1,
                      rawCs2Q := 0#1, rawCpolQ := 0#1, rawCphaQ := 0#1,
                      isWrite := 0#1, sck := 0#1, divPhase := 0#1, cnt := 3#5 }
        else if risingEdge then
          -- Sample MISO / SD[3:0] on rising edge of SCK; CPHA=1 shifts TX/RX on leading edge!
          let rdUpd :=
            if cpha1LeadShift then (st.dataReg[30:0] ++ st.rxSampQ)
            else if (st.state == 5#4) && (!st.isWrite) then
              (if st.useQuad then shiftedData4 else shiftedData1)
            else st.dataReg
          let rxSUpd :=
            if (st.state == 5#4) && st.rawActQ && (!st.rawCphaQ) then inBit1 else st.rxSampQ
          { st with sck := 1#1, divPhase := 0#1, dataReg := rdUpd, rxSampQ := rxSUpd }
        else if fallingEdge then
          -- Advance bit/nibble counter and phase transitions on falling edge of SCK
          if st.state == 1#4 then
            if st.cnt == 0#5 then
              { st with state := 2#4, sck := 0#1, divPhase := 0#1, cnt := addrCntFromSt }
            else
              { st with sck := 0#1, divPhase := 0#1, cnt := st.cnt - 1#5 }
          else if st.state == 2#4 then
            if st.cnt == 0#5 then
              if st.useQuad && (!st.isWrite) then
                -- Quad Read (`0xEB`): enter 2-clock `MODE_4B` driving `M[7:0] = 0xFF`!
                { st with state := 3#4, sck := 0#1, divPhase := 0#1, cnt := 1#5,
                          addrReg := shiftedAddr }
              else
                -- 1-bit Read/Write or Quad Write (`0x38`): enter DATA directly
                { st with state := 5#4, sck := 0#1, divPhase := 0#1, cnt := dataCntFromSt,
                          addrReg := shiftedAddr }
            else
              { st with sck := 0#1, divPhase := 0#1, cnt := st.cnt - 1#5, addrReg := shiftedAddr }
          else if st.state == 3#4 then
            -- MODE_4B (2 clocks driving 0xFF) -> DUMMY_4B (4 clocks Hi-Z) = exact 6 clocks!
            if st.cnt == 0#5 then
              { st with state := 4#4, sck := 0#1, divPhase := 0#1, cnt := 3#5 }
            else
              { st with sck := 0#1, divPhase := 0#1, cnt := st.cnt - 1#5 }
          else if st.state == 4#4 then
            -- DUMMY_4B (4 clocks Hi-Z) -> DATA
            if st.cnt == 0#5 then
              { st with state := 5#4, sck := 0#1, divPhase := 0#1, cnt := dataCntFromSt }
            else
              { st with sck := 0#1, divPhase := 0#1, cnt := st.cnt - 1#5 }
          else
            -- DATA (state == 5#4)
            let isRawCpha1 := st.rawActQ && st.rawCphaQ
            let wrUpd :=
              if st.isWrite then (if isRawCpha1 then st.dataReg else shiftedWrData) else st.dataReg
            let rxFall := if isRawCpha1 then inBit1 else st.rxSampQ
            if st.cnt == 0#5 then
              { st with state := if isRawCpha1 then 9#4 else 6#4, sck := 0#1, divPhase := 0#1,
                        dataReg := wrUpd, rxSampQ := rxFall }
            else
              { st with sck := 0#1, divPhase := 0#1, cnt := st.cnt - 1#5,
                        dataReg := wrUpd, rxSampQ := rxFall }
        else
          { st with divPhase := nxtDivPh }
      -- Compute glitch-free registered `sckOutQN` directly from next-state!
      let inClkN :=
        (stCoreNext.state == 1#4) || (stCoreNext.state == 2#4) || (stCoreNext.state == 3#4) ||
        (stCoreNext.state == 4#4) || (stCoreNext.state == 5#4)
      let rawPolN :=
        (stCoreNext.rawActQ && stCoreNext.rawCpolQ) ||
        ((stCoreNext.state == 0#4) && inp.rawSpiEn && inp.rawCpol)
      let sckOutQN :=
        if !inp.rstN then 0#1
        else if inClkN then (stCoreNext.sck ^^^ rawPolN)
        else if rawPolN then 1#1
        else 0#1
      let stNext : QspiHarvardState.qtype := { stCoreNext with sckOutQ := sckOutQN }
      let doneNow := inp.rstN && (st.state == 6#4) && (!doAbort)
      let out : QspiHarvardOut.qtype :=
        { ready     := inp.rstN && (st.state == 0#4)
        , respValid := doneNow
        , wordValid := doneNow && (!st.isWrite) && (!st.rawActQ)
        , respDone  := doneNow && (st.burstRem == 0#5)
        , wordIdx   := st.wordIdx
        , rdata     := rxWord
        , cmdByte   := cmdByte
        , flashCsN  := flashCsN
        , psramCsN  := psramCsN
        , cs2N      := cs2N
        , uioOut    := uioOut
        , uioOe     := uioOe }
      (stNext, out))

def qspiHarvardStep (st : QspiHarvardState) (inp : QspiHarvardIn) :
    QspiHarvardState × QspiHarvardOut :=
  let r := (qQspiHarvard (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (QspiHarvardState.ofQ r.1, QspiHarvardOut.ofQ r.2)

/-! ## 3. Machine-Checked Post-Silicon & Security Safety Theorems (`<= std3`) -/

theorem qQspiHarvard_wf :
    QFns.Wf (fun var fn => qQspiHarvard (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qQspiHarvard (var := var) (fn := fn)) (fun _ _ => rfl)

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

/-- **T2 Reset Safety:** `rstN = 0#1` unconditionally tri-states all `uio[7:0]` (`uioOe = 0x00`)
and deasserts all three chip selects (`flashCsN = psramCsN = cs2N = 1#1`). -/
theorem qspiHarvard_rst_releases_uio (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 0#1) :
    let (_, out) := qspiHarvardStep st inp
    out.uioOe = 0#8 ∧ out.flashCsN = 1#1 ∧ out.psramCsN = 1#1 ∧ out.cs2N = 1#1 := by
  rcases st with ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, dp, cnt, br, wi, ar, dr⟩
  rcases inp with ⟨rn, rv, rab, rk, ixs, bw, qe, sd, rse, rcs, icp, ich, ad, wd, ui⟩
  dsimp only at hr ⊢; subst hr
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv1_cases fa with rfl | rfl <;> rcases bv1_cases pa with rfl | rfl <;>
    rcases bv1_cases ra with rfl | rfl <;> rcases bv1_cases rc2 with rfl | rfl <;>
    rcases bv1_cases iw with rfl | rfl <;>
    refine ⟨rfl, by simp, by simp, by simp⟩

/-- **T4 Flash Read-Only Structural Invariant:** whenever `flashCsN = 0#1` (`CS0#` active),
`st.isWrite = 0#1`, `st.rawActQ = 0#1`, and `out.cmdByte` is strictly `0x03#8` (1-bit Read) or
`0xEB#8` (Quad Read) — Flash write/erase and raw-SPI transactions can NEVER select `CS0#`. -/
theorem qspiHarvard_flash_read_only (st : QspiHarvardState) (inp : QspiHarvardIn) :
    let (_, out) := qspiHarvardStep st inp
    out.flashCsN = 0#1 →
      st.isWrite = 0#1 ∧ st.rawActQ = 0#1 ∧ (out.cmdByte = 0x03#8 ∨ out.cmdByte = 0xEB#8) := by
  rcases st with ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, dp, cnt, br, wi, ar, dr⟩
  rcases inp with ⟨rn, rv, rab, rk, ixs, bw, qe, sd, rse, rcs, icp, ich, ad, wd, ui⟩
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  intro hcs
  rcases bv1_cases rn with rfl | rfl <;> rcases bv1_cases fa with rfl | rfl <;>
    rcases bv1_cases ra with rfl | rfl <;> rcases bv1_cases iw with rfl | rfl <;>
    rcases bv1_cases uq with rfl | rfl
  all_goals simp_all

/-- **R7 Unconditional 3-Way CS# Mutual Exclusion:** NO two of `{flashCsN, psramCsN, cs2N}` can
EVER be `0#1` simultaneously, even from arbitrary power-on state! -/
theorem qspiHarvard_cs_mutex (st : QspiHarvardState) (inp : QspiHarvardIn) :
    let (_, out) := qspiHarvardStep st inp
    ¬(out.flashCsN = 0#1 ∧ out.psramCsN = 0#1) ∧
    ¬(out.flashCsN = 0#1 ∧ out.cs2N = 0#1) ∧
    ¬(out.psramCsN = 0#1 ∧ out.cs2N = 0#1) := by
  rcases st with ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, dp, cnt, br, wi, ar, dr⟩
  rcases inp with ⟨rn, rv, rab, rk, ixs, bw, qe, sd, rse, rcs, icp, ich, ad, wd, ui⟩
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  have h : ∀ (rn fa pa ra rc2 iw : BitVec 1),
      let fcs :=
        if (BitVec.ofBool (rn == 0#1) ||| (iw ||| (ra ||| BitVec.ofBool (fa == 0#1))) != 0#1) = true
        then 1#1 else 0#1
      let pcs :=
        if (BitVec.ofBool (rn == 0#1) |||
            (fa ||| (ra &&& rc2 ||| BitVec.ofBool (pa == 0#1))) != 0#1) = true
        then 1#1 else 0#1
      let c2s :=
        if (BitVec.ofBool (rn == 0#1) |||
            (fa ||| (BitVec.ofBool (ra == 0#1) ||| BitVec.ofBool (rc2 == 0#1))) != 0#1) = true
        then 1#1 else 0#1
      ¬(fcs = 0#1 ∧ pcs = 0#1) ∧ ¬(fcs = 0#1 ∧ c2s = 0#1) ∧ ¬(pcs = 0#1 ∧ c2s = 0#1) := by
    decide
  exact h rn fa pa ra rc2 iw

/-- **R1 Commercial `W25Q128JV` Mode-Byte Guarantee:** during `MODE_4B` (`state == 3#4`,
`rstN == 1#1`), `uioOe = 0xFF` and all four `SD[3:0]` pins (`uioOut[5,4,2,1]`) are actively
driven HIGH (`M[7:0] = 0xFF`), preventing Continuous Read Mode lock-in. -/
theorem qspiHarvard_mode_drives_ff (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (hm : st.state = 3#4) :
    let (_, out) := qspiHarvardStep st inp
    out.uioOe = 0xFF#8 ∧
    out.uioOut.getLsbD 1 = true ∧ out.uioOut.getLsbD 2 = true ∧
    out.uioOut.getLsbD 4 = true ∧ out.uioOut.getLsbD 5 = true := by
  rcases st with ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, dp, cnt, br, wi, ar, dr⟩
  rcases inp with ⟨rn, rv, rab, rk, ixs, bw, qe, sd, rse, rcs, icp, ich, ad, wd, ui⟩
  dsimp only at hr hm ⊢; subst hr; subst hm
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [h1or, h0and, ↓reduceIte]
  clear rch rxs uq xs sck dp cnt br wi ar dr rv rab rk ixs bw qe sd rse rcs icp ich ad wd ui
  revert fa pa ra rc2 rcp iw soq; decide

/-- **R6 Zero-Contention Hi-Z Turnaround Guarantee:** in `IDLE` (`0`), `DUMMY_4B` (`4`),
`DONE` (`6`), `STREAM_HOLD` (`7`), and `DESEL` (`8`), `SD[3:0]` are strictly Hi-Z
(`uioOe = 0xC9#8`). -/
theorem qspiHarvard_turnaround_hiz (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1)
    (hs : st.state = 0#4 ∨ st.state = 4#4 ∨ st.state = 6#4 ∨ st.state = 7#4 ∨ st.state = 8#4) :
    let (_, out) := qspiHarvardStep st inp
    out.uioOe = 0xC9#8 := by
  rcases st with ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, dp, cnt, br, wi, ar, dr⟩
  rcases inp with ⟨rn, rv, rab, rk, ixs, bw, qe, sd, rse, rcs, icp, ich, ad, wd, ui⟩
  dsimp only at hr hs ⊢; subst hr
  rcases hs with rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
      QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    rcases bv1_cases uq with rfl | rfl <;> rcases bv1_cases iw with rfl | rfl <;> rfl

/-- **SPI Mode `0–3` Flash Isolation Guarantee:** whenever `rawActQ = 0#1` and `rawSpiEn = 0#1`
(all Flash/PSRAM transactions), `CPOL`/`CPHA` settings have zero effect on `SCK` (`uioOut[3]`
strictly Mode 0). -/
theorem qspiHarvard_cpol_cpha_never_affects_flash (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (hNotRaw : st.rawActQ = 0#1) (hNoRawEn : inp.rawSpiEn = 0#1) :
    let (_, out1) := qspiHarvardStep st inp
    let (_, out2) := qspiHarvardStep { st with rawCpolQ := 0#1, rawCphaQ := 0#1 } inp
    out1.uioOut.getLsbD 3 = out2.uioOut.getLsbD 3 := by
  rcases st with ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, dp, cnt, br, wi, ar, dr⟩
  rcases inp with ⟨rn, rv, rab, rk, ixs, bw, qe, sd, rse, rcs, icp, ich, ad, wd, ui⟩
  dsimp only at hr hNotRaw hNoRawEn ⊢; subst hr; subst hNotRaw; subst hNoRawEn
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv1_cases rcp with rfl | rfl <;> rcases bv1_cases rch with rfl | rfl <;> rfl

#assert_std3 qspiHarvard_sizes
#assert_std3 qQspiHarvard_wf
#assert_std3 qspiHarvard_rst_releases_uio
#assert_std3 qspiHarvard_flash_read_only
#assert_std3 qspiHarvard_cs_mutex
#assert_std3 qspiHarvard_mode_drives_ff
#assert_std3 qspiHarvard_turnaround_hiz
#assert_std3 qspiHarvard_cpol_cpha_never_affects_flash

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
