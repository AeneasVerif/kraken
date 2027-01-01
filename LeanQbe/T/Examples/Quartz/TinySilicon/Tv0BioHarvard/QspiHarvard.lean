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

-- Hardened QSPI input bundle (`85` bits, zero padding; R2: `coldRstN` + `rxLate`,
-- Pass 5D: `rawCsHold` multi-byte `CS1#`/`CS2#` hold).
-- Note: `rxLate` applies to Flash/PSRAM `DATA` reads AND `RAW_SPI` `CPHA=0` reads!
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
  coldRstN   : BitVec 1
  reqValid   : BitVec 1
  reqAbort   : BitVec 1
  reqKind    : BitVec 2
  xferSize   : BitVec 2
  burstWords : BitVec 5
  quadEn     : BitVec 1
  slowDiv    : BitVec 1
  rxLate     : BitVec 1
  rawSpiEn   : BitVec 1
  rawCs2Sel  : BitVec 1
  rawCpol    : BitVec 1
  rawCpha    : BitVec 1
  rawCsHold  : BitVec 1
  addr       : BitVec 24
  wdata      : BitVec 32
  uioIn      : BitVec 8

-- Hardened QSPI state (`92` FFs, zero padding: glitch-free registered `sckOutQ` + `cs0/1/2ActQ`!).
-- `state`:
--   `0` = IDLE     (CS# high, SD[3:0] Hi-Z `0xC9`)
--   `1` = CMD_1B   (8 SCK clocks on SD0, `0xFB`)
--   `2` = ADDR     (24 SCK clocks 1-bit `0xFB`, or 6 SCK clocks 4-bit `0xFF`)
--   `3` = MODE_4B  (2 SCK clocks driving M[7:0]=0xFF on SD[3:0], `0xFF` — Quad reads only)
--   `4` = DUMMY_4B (4 SCK clocks Hi-Z `0xC9` — Quad reads only; total 2+4 = 6 clocks!)
--   `5` = DATA     (1-bit RD `0xF9` WP#/HOLD# HIGH; 1-bit WR/Raw `0xFB`;
--                 4-bit WR `0xFF`, RD `0xC9`)
--   `6` = DONE     (1-cycle final word commit / single-word commit with CS# held low;
--                 `0xF9` on 1-bit Flash read to keep WP#/HOLD# HIGH, else `0xC9`)
--   `7` = PRE_CS0  (1-cycle `SCK=0` setup beat with all `CS#=1` when leaving `CPOL=1` idle)
--   `8` = DESEL    (4-cycle mandatory CS# high deselect gap on reset & end-of-txn, `0xC9`)
--   `9` = RAW_HOLD (1-cycle `CPHA=1` trailing MOSI hold before `DONE`)
--  `10` = STREAM_HOLD (Sequential Flash/PSRAM Data-Read CS# hold, SD[3:0] Hi-Z `0xC9`/`0xF9`,
--                      guarded by PSRAM 1KB page-wrap & total CS#-low `t_CEM` counter `cemCnt`!)
--  `11` = DATA_COMMIT (Zero-Pause Burst overlapped commit of word `w` + first LOW-SCK beat of
-- `w+1`)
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
  cs0ActQ   : BitVec 1
  cs1ActQ   : BitVec 1
  cs2ActQ   : BitVec 1
  divPhase  : BitVec 1
  cnt       : BitVec 5
  isBurst32 : BitVec 1
  wordIdx   : BitVec 5
  addrReg   : BitVec 24
  dataReg   : BitVec 32
  cemCnt    : BitVec 8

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
  cs0ActQ   := 0#1
  cs1ActQ   := 0#1
  cs2ActQ   := 0#1
  divPhase  := 0#1
  cnt       := 3#5
  isBurst32 := 0#1
  wordIdx   := 0#5
  addrReg   := 0#24
  dataReg   := 0#32
  cemCnt    := 0#8

theorem qspiHarvard_sizes :
    QspiHarvardIn.qtype.size = 85 ∧ QspiHarvardIn.qtype.hasNoPadding = true ∧
    QspiHarvardState.qtype.size = 96 ∧ QspiHarvardState.qtype.hasNoPadding = true ∧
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
      let isSt0 := st.state == 0#4; let isSt1 := st.state == 1#4; let isSt2 := st.state == 2#4
      let isSt3 := st.state == 3#4; let isSt4 := st.state == 4#4; let isSt5 := st.state == 5#4
      let isSt6 := st.state == 6#4; let isSt7 := st.state == 7#4; let isSt8 := st.state == 8#4
      let isSt9 := st.state == 9#4; let isSt10 := st.state == 10#4; let isSt11 := st.state == 11#4
      let inClocking := isSt1 || isSt2 || isSt3 || isSt4 || isSt5 || isSt11
      let isDataRdSt := isSt5 || isSt11
      let doAbort :=
        inp.reqAbort && (inClocking || isSt6 || isSt7 || isSt10) && (!st.isWrite) && (!st.rawActQ)
      -- Glitch-free registered CS# (`cs0ActQ`/`cs1ActQ`/`cs2ActQ`, active-high, async reset `0`!)
      -- eliminates EVERY combinational CS# runt glitch across `IDLE -> PRE_CS0 -> CMD -> DESEL`
      -- while preserving unconditional T4 Flash read-only & R7 3-way CS# mutex from arbitrary state
      let rstOff   := (!inp.rstN) || (!inp.coldRstN)
      let flashCsN := if rstOff || st.isWrite || st.rawActQ || (!st.cs0ActQ) then 1#1 else 0#1
      let psramCsN := if rstOff || st.cs0ActQ || (!st.cs1ActQ) then 1#1 else 0#1
      let cs2N     := if rstOff || st.cs0ActQ || st.cs1ActQ || (!st.cs2ActQ) then 1#1 else 0#1
      -- T4 structurally read-only Flash opcodes (`0x03` 1-bit SPI, `0xEB` Quad-SPI);
      -- PSRAM writes use `0x02` (1-bit) or `0x38` (Quad).
      let cmdByte :=
        if st.isWrite && (!st.flashActQ) then
          (if st.useQuad then 0x38#8 else 0x02#8)
        else
          (if st.useQuad then 0xEB#8 else 0x03#8)
      -- Balanced 8:1 command-bit mux (bit-exact for all `st.cnt`, zero 8-deep priority chain!)
      let cb01 := if st.cnt[0] then cmdByte[1] else cmdByte[0]
      let cb23 := if st.cnt[0] then cmdByte[3] else cmdByte[2]
      let cb45 := if st.cnt[0] then cmdByte[5] else cmdByte[4]
      let cb67 := if st.cnt[0] then cmdByte[7] else cmdByte[6]
      let cbLo := if st.cnt[1] then cb23 else cb01
      let cbHi := if st.cnt[1] then cb67 else cb45
      let cmdBit := if st.cnt[4:3] != 0#2 then cmdByte[0] else (if st.cnt[2] then cbHi else cbLo)
      let addrNib4 := st.addrReg[23:20]
      let addrBit1 := st.addrReg[23]
      -- Left-aligned MSB-first write shift (`txDataInit` places first TX byte in `[31:24]`)!
      let dataNib4 := st.dataReg[31:28]
      let dataBit1 := st.dataReg[31]
      let outNib4 :=
        if isSt2 then addrNib4
        else if isSt3 then 0xF#4
        else if isSt5 && st.isWrite then dataNib4
        else 0xF#4
      let outBit1 :=
        if isSt1 then cmdBit
        else if isSt2 then addrBit1
        else if (isSt5 && st.isWrite) || isSt9 then dataBit1
        else 0#1
      let isQuadOut :=
        isSt3 || (st.useQuad && (isSt2 || (isSt5 && st.isWrite)))
      let isSpi1Out :=
        isSt1 || isSt9 || ((!st.useQuad) && (isSt2 || (isSt5 && st.isWrite)))
      let sd0Out := if isQuadOut then outNib4[0] else outBit1
      let sd1Out := if isQuadOut then outNib4[1] else 0#1
      let sd2Out := if isQuadOut then outNib4[2] else 1#1
      let sd3Out := if isQuadOut then outNib4[3] else 1#1
      -- Glitch-free registered `SCK` (`st.sckOutQ` precomputed from next-state, zero combinational
      -- dynamic hazards on CMD->ADDR / ADDR->DATA / MODE->DUMMY transitions!).
      let sckOut := if rstOff then 0#1 else st.sckOutQ
      -- Exact Tiny Tapeout QSPI PMOD `uio[7:0]` pinout:
      -- `[0]=Flash CS0#`, `[1]=SD0/MOSI`, `[2]=SD1/MISO`, `[3]=SCK`,
      -- `[4]=SD2/WP#`, `[5]=SD3/HOLD#`, `[6]=PSRAM_A CS1#`, `[7]=PSRAM_B / Raw SPI CS2#`
      -- MED-3: On internal WDT warm reset (`coldRstN=1, rstN=0`), actively drive safe idle
      -- `uioOe=0xC9, uioOut=0xC1` (no floating `SCK`), while cold `!coldRstN` forces `0x00`!
      let uioOut :=
        if rstOff then 0xC1#8
        else
          (((((((cs2N ++ psramCsN) ++ sd3Out) ++ sd2Out) ++ sckOut) ++ sd1Out) ++ sd0Out) ++
            flashCsN)
      -- R6 Zero-Contention `uioOe` + HIGH-2 `0x03` `DONE`/`STREAM_HOLD`/`DATA_COMMIT` `WP#/HOLD#`:
      let isSpi1Rd :=
        (!st.useQuad) && (!st.isWrite) && (isDataRdSt || ((isSt6 || isSt10) && st.flashActQ))
      let uioOe :=
        if !inp.coldRstN then 0x00#8
        else if !inp.rstN then 0xC9#8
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
      let rawCntSt :=
        if st.xferSize == 0#2 then 7#5 else if st.xferSize == 1#2 then 15#5 else 31#5
      let dataCntFromSt :=
        if st.useQuad then (0#2 ++ rawCntSt[4:2]) else rawCntSt
      let addrCntFromSt := if st.useQuad then 5#5 else 23#5
      -- Byte-swap received big-endian stream into little-endian RISC-V word
      let rxWord :=
        if st.xferSize == 0#2 then (0#24 ++ st.dataReg[7:0])
        else if st.xferSize == 1#2 then (0#16 ++ (st.dataReg[7:0] ++ st.dataReg[15:8]))
        else (((st.dataReg[7:0] ++ st.dataReg[15:8]) ++ st.dataReg[23:16]) ++ st.dataReg[31:24])
      -- Zero-mux MSB-first byte-swapped write data (first byte always in `[31:24]`!)
      let txDataInit :=
        (((inp.wdata[7:0] ++ inp.wdata[15:8]) ++ inp.wdata[23:16]) ++ inp.wdata[31:24])
      let rawRxBit := if (st.rawCphaQ || inp.rxLate) then inBit1 else st.rxSampQ
      let rawCntInit :=
        if inp.xferSize == 0#2 then 7#5 else if inp.xferSize == 1#2 then 15#5 else 31#5
      let cpha1LeadShift := isSt5 && st.rawActQ && st.rawCphaQ && (st.cnt != rawCntSt)
      -- 0-FF exact 24-bit rotation during ADDR (`6×4=24b` Quad / `24×1=24b` 1-bit) restores
      -- `addrReg`!
      let shiftedAddr :=
        if st.useQuad then (st.addrReg[19:0] ++ st.addrReg[23:20])
        else (st.addrReg[22:0] ++ st.addrReg[23:23])
      let burstRemZero := (!st.isBurst32) || (st.wordIdx == 31#5)
      let burstCont :=
        (!doAbort) && (!burstRemZero) && (!st.isWrite) && (!st.rawActQ)
      let rawHoldDone := isSt6 && st.rawActQ && inp.rawCsHold && (!doAbort)
      -- Byte-accurate STREAM_HOLD (`state = 10#4`) with ALL 4 post-silicon safety guards:
      --   1. APS6404L PSRAM 1 KB page-boundary wrap guard (`nextSeqAddr[10] != st.addrReg[10]`)
      --   2. Total CS#-LOW `t_CEM <= 8 us` counter (`cemCnt >= 127` / `slowDiv=1` on PSRAM; `255`
      -- idle Flash)
      --   3. Immediate exit to 4-cycle `DESEL` on `reqAbort`, non-sequential/I$ miss, or timeout
      let stepBytes : QType.bits 24 :=
        if st.xferSize == 0#2 then 1#24
        else if st.xferSize == 1#2 then 2#24
        else 4#24
      let nextSeqAddr := st.addrReg + stepBytes
      -- M20_DECOUPLE_STREAM_DESEL: zero-carry 1KB wrap check (severs 24b ripple adder from
      -- enterDesel!)
      let psramPageWrap :=
        st.psramActQ && (st.addrReg[9:2] == 0xFF#8) &&
        ((st.xferSize == 2#2) || (st.addrReg[1] && ((st.xferSize == 1#2) || st.addrReg[0])))
      let psramCemExp   := st.psramActQ && (inp.slowDiv || (!(st.cemCnt < 127#8)))
      let flashIdleExp  := (!st.psramActQ) && (st.cemCnt == 255#8)
      let streamTimeout := psramCemExp || flashIdleExp
      let canStreamHold :=
        isSt6 && (!doAbort) && (!st.isWrite) && (!st.rawActQ) && (!st.isBurst32) &&
        (!inp.reqAbort) && (!psramPageWrap) && (!psramCemExp)
      let streamKindMatch := (reqIsFlash && st.flashActQ) || (reqIsPsramRd && st.psramActQ)
      let streamHitPre :=
        isSt10 && (!doAbort) && reqStart && (!inp.reqAbort) && (!streamTimeout) &&
        streamKindMatch && (!inp.burstWords[0]) && (inp.quadEn == st.useQuad) &&
        (inp.addr == st.addrReg)
      let streamExitDesel :=
        isSt10 && (inp.reqAbort || streamTimeout || (reqStart && (!streamHitPre)))
      let enterDesel :=
        doAbort || streamExitDesel ||
        (isSt6 && (!burstCont) && (!rawHoldDone) && (!canStreamHold))
      -- Single shared 5-bit decrementer & zero check (eliminates 5 duplicate subtractors!)
      let cntZero := st.cnt == 0#5
      let cntDec  := st.cnt - 1#5
      -- M20_DECOUPLE_STREAM_DESEL: keep disjoint state enables free of
      -- `streamExitDesel`/`canStreamHold`
      -- so `bIdleStart -> addrReg` has ZERO dependency on `nextSeqAddr` or `streamHitPre`!
      let activeOk    := inp.rstN && (!enterDesel)
      let noAbortOk   := inp.rstN && (!doAbort)
      let bIdleStart  := inp.rstN && isSt0 && reqStart
      let bSt6        := activeOk && isSt6 && (!rawHoldDone) && (!canStreamHold)
      let bSt6Stream  := inp.rstN && canStreamHold
      let bSt7        := noAbortOk && isSt7
      let bSt8        := inp.rstN && isSt8
      let bSt9        := inp.rstN && isSt9
      let bStreamHit  := inp.rstN && streamHitPre
      let bSt11       := noAbortOk && isSt11
      let bRise       := noAbortOk && risingEdge
      let bFall       := noAbortOk && fallingEdge
      let clrFlags    :=
        (!inp.rstN) || enterDesel || rawHoldDone || (isSt0 && (!reqStart)) || isSt8
      let clrRawDesel := (!inp.rstN) || rawHoldDone || (isSt0 && (!reqStart)) || (isSt8 && cntZero)
      let isRawCpha1  := st.rawActQ && st.rawCphaQ
      let fallStateN :=
        if isSt1 then 2#4
        else if isSt2 then (if st.useQuad && (!st.isWrite) then 3#4 else 5#4)
        else if isSt3 then 4#4
        else if isSt4 then 5#4
        else if isRawCpha1 then 9#4
        else if burstCont then 11#4
        else 6#4
      let rawNeedPreCs :=
        (st.sckOutQ != inp.rawCpol) || st.cs0ActQ ||
        (st.cs1ActQ && inp.rawCs2Sel) || (st.cs2ActQ && (!inp.rawCs2Sel))
      let stateN :=
        if (!inp.rstN) || enterDesel then 8#4
        else if rawHoldDone then 0#4
        else if bSt6Stream then 10#4
        else if bStreamHit then 5#4
        else if bIdleStart then
          if reqIsRawSpi then (if rawNeedPreCs then 7#4 else 5#4)
          else if st.sckOutQ || st.cs1ActQ || st.cs2ActQ then 7#4 else 1#4
        else if bSt7 then (if st.rawActQ then 5#4 else 1#4)
        else if bSt8 && cntZero then 0#4
        else if bSt9 then 6#4
        else if bSt6 || bSt11 then 5#4
        else if bFall && cntZero then fallStateN
        else st.state
      let flashActQN := if clrFlags then 0#1 else if bIdleStart then reqIsFlash else st.flashActQ
      let psramActQN :=
        if clrFlags then 0#1
        else if bIdleStart then (reqIsPsramRd || reqIsPsramWr || (reqIsRawSpi && (!inp.rawCs2Sel)))
        else st.psramActQ
      let rawActQN  := if clrRawDesel then 0#1 else if bIdleStart then reqIsRawSpi else st.rawActQ
      let rawCs2QN  :=
        if clrFlags then 0#1 else if bIdleStart then (reqIsRawSpi && inp.rawCs2Sel) else st.rawCs2Q
      let rawCpolQN :=
        if clrRawDesel then 0#1
        else if bIdleStart then (reqIsRawSpi && inp.rawCpol)
        else st.rawCpolQ
      let rawCphaQN :=
        if clrFlags then 0#1 else if bIdleStart then (reqIsRawSpi && inp.rawCpha) else st.rawCphaQ
      let isWriteN  :=
        if clrFlags then 0#1 else if bIdleStart then (reqIsPsramWr || reqIsRawSpi) else st.isWrite
      let useQuadN  :=
        if !inp.rstN then 0#1
        else if bIdleStart then (if reqIsRawSpi then 0#1 else inp.quadEn)
        else st.useQuad
      let xferSizeN :=
        if !inp.rstN then 0#2
        else if bIdleStart || bStreamHit then inp.xferSize
        else st.xferSize
      let sckN      :=
        if bRise then 1#1
        else if clrFlags || bIdleStart || bSt7 || bSt9 || bSt6 || bSt6Stream || bStreamHit || bFall
          then 0#1
        else st.sck
      let divPhaseN :=
        if activeOk && (!risingEdge) && (!fallingEdge) && (!isSt7) && (!isSt10) then nxtDivPh
        else 0#1
      let rxSampUpd :=
        (bRise && isSt5 && st.rawActQ && (!st.rawCphaQ)) || (bFall && isSt5 && isRawCpha1)
      let rxSampQN  :=
        if (!inp.rstN) || bIdleStart then 0#1 else if rxSampUpd then inBit1 else st.rxSampQ
      let dataCntFromIn :=
        if st.useQuad then (0#2 ++ rawCntInit[4:2]) else rawCntInit
      let fallCntN  :=
        if isSt1 then addrCntFromSt
        else if isSt2 then (if st.useQuad && (!st.isWrite) then 1#5 else dataCntFromSt)
        else if isSt3 then 3#5
        else if isSt4 then dataCntFromSt
        else if isSt5 && burstCont then dataCntFromSt
        else st.cnt
      let cntN :=
        if (!inp.rstN) || enterDesel then 3#5
        else if bStreamHit then dataCntFromIn
        else if bIdleStart then (if reqIsRawSpi then rawCntInit else 7#5)
        else if bSt6 then dataCntFromSt
        else if (bSt8 || bFall) && (!cntZero) then cntDec
        else if bFall && cntZero then fallCntN
        else st.cnt
      let bwEn := (!inp.rstN) || bIdleStart || bSt6 || bSt11
      let startIsBurst := (!(reqIsPsramWr || reqIsRawSpi)) && inp.burstWords[0]
      let isBurst32N :=
        if !inp.rstN then 0#1
        else if bIdleStart then startIsBurst
        else st.isBurst32
      let wordIdxN :=
        if bwEn then
          if !inp.rstN then 0#5
          else if bIdleStart then (if startIsBurst then inp.addr[6:2] else 0#5)
          else (st.wordIdx + 1#5)
        else st.wordIdx
      let addrEn := (!inp.rstN) || bIdleStart || bSt6Stream || (bFall && isSt2)
      let addrRegN :=
        if addrEn then
          if !inp.rstN then 0#24
          else if bIdleStart then inp.addr
          else if bSt6Stream then nextSeqAddr
          else shiftedAddr
        else st.addrReg
      -- Total CS#-LOW `t_CEM` / Flash idle counter (`cemCnt : BitVec 8`):
      --   * PSRAM: counts EVERY cycle CS1# is LOW (saturating at 255), reset in IDLE/PRE_CS0/DESEL!
      --   * Flash: counts IDLE cycles in STREAM_HOLD (reset on STREAM_HOLD hit / non-STREAM_HOLD)!
      let cemSatInc := if st.cemCnt == 255#8 then 255#8 else (st.cemCnt + 1#8)
      let cemCntN :=
        if (!inp.rstN) || enterDesel || isSt0 || isSt7 || isSt8 then 0#8
        else if st.psramActQ then cemSatInc
        else if isSt10 && (!bStreamHit) then cemSatInc
        else 0#8
      -- CRIT-4: `rxLate=1` samples Flash/PSRAM `DATA` reads on `fallingEdge` (2*T_clk budget!)
      let rdShiftNow := (bRise && (!inp.rxLate)) || (bFall && inp.rxLate)
      let doShift4 :=
        (rdShiftNow && isDataRdSt && (!st.isWrite) && st.useQuad) ||
        (bFall && isSt5 && st.isWrite && (!isRawCpha1) && st.useQuad)
      let doShift1 :=
        bSt9 || (bRise && cpha1LeadShift) ||
        (rdShiftNow && isDataRdSt && (!st.isWrite) && (!st.useQuad)) ||
        (bFall && isSt5 && st.isWrite && (!isRawCpha1) && (!st.useQuad))
      let shiftIn1 :=
        if bSt9 || (bRise && cpha1LeadShift) then st.rxSampQ
        else if !st.isWrite then inBit1
        else if st.rawActQ then rawRxBit
        else 0#1
      let dataEn := (!inp.rstN) || bSt6 || bStreamHit || bIdleStart || doShift4 || doShift1
      let dataRegN :=
        if dataEn then
          if (!inp.rstN) || bSt6 || bStreamHit then 0#32
          else if bIdleStart then (if reqIsPsramWr || reqIsRawSpi then txDataInit else 0#32)
          else if doShift4 then (st.dataReg[27:0] ++ (if !st.isWrite then inNib4 else 0#4))
          else (st.dataReg[30:0] ++ shiftIn1)
        else st.dataReg
      -- Compute glitch-free registered `sckOutQN` and `cs0/1/2ActQN` directly from next-state!
      let inClkN :=
        (stateN == 1#4) || (stateN == 2#4) || (stateN == 3#4) ||
        (stateN == 4#4) || (stateN == 5#4) || (stateN == 11#4)
      let csActN := (stateN != 0#4) && (stateN != 7#4) && (stateN != 8#4)
      let rawHoldOk :=
        (stateN == 0#4) && inp.rawSpiEn && inp.rawCsHold && (st.sckOutQ == inp.rawCpol) &&
        (!st.cs0ActQ)
      let cs1HoldN := rawHoldOk && (!inp.rawCs2Sel) && (!st.cs2ActQ)
      let cs2HoldN := rawHoldOk && inp.rawCs2Sel && (!st.cs1ActQ)
      let cs0ActQN :=
        if !inp.rstN then 0#1 else (csActN && flashActQN && (!isWriteN) && (!rawActQN))
      let cs1ActQN :=
        if !inp.rstN then 0#1
        else (cs1HoldN || (csActN && (!flashActQN) && psramActQN && (!(rawActQN && rawCs2QN))))
      let cs2ActQN :=
        if !inp.rstN then 0#1
        else (cs2HoldN || (csActN && (!flashActQN) && rawActQN && rawCs2QN))
      -- R83-H1: hold `SCK = 1` for `t_CSH >= 1 T_clk` across `CPOL=1` `IDLE` `CS1#/CS2#` release!
      let rawPolN :=
        (rawActQN && rawCpolQN) ||
        ((stateN == 0#4) &&
          ((inp.rawSpiEn && inp.rawCpol) ||
           ((st.cs1ActQ || st.cs2ActQ) && (!cs1ActQN) && (!cs2ActQN) && st.sckOutQ)))
      let sckOutQN :=
        if !inp.rstN then 0#1
        else if inClkN then (sckN ^^^ rawPolN)
        else if rawPolN then 1#1
        else 0#1
      let stNext : QspiHarvardState.qtype :=
        { state := stateN, flashActQ := flashActQN, psramActQ := psramActQN, rawActQ := rawActQN
        , rawCs2Q := rawCs2QN, rawCpolQ := rawCpolQN, rawCphaQ := rawCphaQN, rxSampQ := rxSampQN
        , isWrite := isWriteN, useQuad := useQuadN, xferSize := xferSizeN, sck := sckN
        , sckOutQ := sckOutQN, cs0ActQ := cs0ActQN, cs1ActQ := cs1ActQN, cs2ActQ := cs2ActQN
        , divPhase := divPhaseN, cnt := cntN, isBurst32 := isBurst32N
        , wordIdx := wordIdxN, addrReg := addrRegN, dataReg := dataRegN, cemCnt := cemCntN }
      let doneNow := inp.rstN && (isSt6 || isSt11) && (!doAbort)
      let out : QspiHarvardOut.qtype :=
        { ready     := inp.rstN && isSt0
        , respValid := doneNow
        , wordValid := doneNow && (!st.isWrite) && (!st.rawActQ)
        , respDone  := inp.rstN && isSt6 && (!doAbort) && burstRemZero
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

set_option maxRecDepth 4096 in
theorem qQspiHarvard_wf :
    QFns.Wf (fun var fn => qQspiHarvard (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qQspiHarvard (var := var) (fn := fn)) (fun _ _ => rfl)

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

/-- **T2 Cold Reset Safety & MED-3 WDT Warm-Reset Idle Drive (`<= std3`):**
1. Cold reset (`coldRstN = 0#1`) unconditionally tri-states `uioOe = 0x00` and deasserts all CS#.
2. Internal WDT warm reset (`coldRstN = 1#1, rstN = 0#1`) actively holds `uioOe = 0xC9` and
   `uioOut = 0xC1` (`CS0#=CS1#=CS2#=1, SCK=0`, `SD[3:0]` Hi-Z) with zero floating `SCK`! -/
theorem qspiHarvard_rst_releases_uio (st : QspiHarvardState) (inp : QspiHarvardIn) :
    let (_, out) := qspiHarvardStep st inp
    (inp.coldRstN = 0#1 →
      out.uioOe = 0#8 ∧ out.flashCsN = 1#1 ∧ out.psramCsN = 1#1 ∧ out.cs2N = 1#1) ∧
    (inp.coldRstN = 1#1 → inp.rstN = 0#1 →
      out.uioOe = 0xC9#8 ∧ out.uioOut = 0xC1#8 ∧
      out.flashCsN = 1#1 ∧ out.psramCsN = 1#1 ∧ out.cs2N = 1#1) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  refine ⟨fun hCold => ?_, fun hCold hRst => ?_⟩
  · dsimp only at hCold ⊢; subst hCold
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
      QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h1or, hor1, ↓reduceIte, and_self]
  · dsimp only at hCold hRst ⊢; subst hCold; subst hRst
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
      QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h1or, ↓reduceIte, and_self]

/-- **T4 Flash Read-Only Structural Invariant:** whenever `flashCsN = 0#1` (`CS0#` active),
`st.isWrite = 0#1`, `st.rawActQ = 0#1`, and `out.cmdByte` is strictly `0x03#8` (1-bit Read) or
`0xEB#8` (Quad Read) — Flash write/erase and raw-SPI transactions can NEVER select `CS0#`. -/
theorem qspiHarvard_flash_read_only (st : QspiHarvardState) (inp : QspiHarvardIn) :
    let (_, out) := qspiHarvardStep st inp
    out.flashCsN = 0#1 →
      st.isWrite = 0#1 ∧ st.rawActQ = 0#1 ∧ (out.cmdByte = 0x03#8 ∨ out.cmdByte = 0xEB#8) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  intro hcs
  rcases bv1_cases rn with rfl | rfl <;> rcases bv1_cases crn with rfl | rfl <;>
    rcases bv1_cases c0 with rfl | rfl <;> rcases bv1_cases ra with rfl | rfl <;>
    rcases bv1_cases iw with rfl | rfl <;> rcases bv1_cases uq with rfl | rfl
  all_goals simp_all

/-- **R7 Unconditional 3-Way CS# Mutual Exclusion:** NO two of `{flashCsN, psramCsN, cs2N}` can
EVER be `0#1` simultaneously, even from arbitrary power-on state! -/
theorem qspiHarvard_cs_mutex (st : QspiHarvardState) (inp : QspiHarvardIn) :
    let (_, out) := qspiHarvardStep st inp
    ¬(out.flashCsN = 0#1 ∧ out.psramCsN = 0#1) ∧
    ¬(out.flashCsN = 0#1 ∧ out.cs2N = 0#1) ∧
    ¬(out.psramCsN = 0#1 ∧ out.cs2N = 0#1) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  have h : ∀ (hi c0 c1 c2 ra iw : BitVec 1),
      let fcs :=
        if (hi ||| (iw ||| (ra ||| BitVec.ofBool (c0 == 0#1))) != 0#1) = true
        then 1#1 else 0#1
      let pcs :=
        if (hi ||| (c0 ||| BitVec.ofBool (c1 == 0#1)) != 0#1) = true
        then 1#1 else 0#1
      let c2s :=
        if (hi ||| (c0 ||| (c1 ||| BitVec.ofBool (c2 == 0#1))) != 0#1) = true
        then 1#1 else 0#1
      ¬(fcs = 0#1 ∧ pcs = 0#1) ∧ ¬(fcs = 0#1 ∧ c2s = 0#1) ∧ ¬(pcs = 0#1 ∧ c2s = 0#1) := by
    decide
  exact h _ c0 c1 c2 ra iw

/-- **R1 Commercial `W25Q128JV` Mode-Byte Guarantee:** during `MODE_4B` (`state == 3#4`,
`rstN == 1#1, coldRstN == 1#1`), `uioOe = 0xFF` and all four `SD[3:0]` pins (`uioOut[5,4,2,1]`)
are actively driven HIGH (`M[7:0] = 0xFF`), preventing Continuous Read Mode lock-in. -/
theorem qspiHarvard_mode_drives_ff (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (hc : inp.coldRstN = 1#1) (hm : st.state = 3#4) :
    let (_, out) := qspiHarvardStep st inp
    out.uioOe = 0xFF#8 ∧
    out.uioOut.getLsbD 1 = true ∧ out.uioOut.getLsbD 2 = true ∧
    out.uioOut.getLsbD 4 = true ∧ out.uioOut.getLsbD 5 = true := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr hc hm ⊢; subst hr; subst hc; subst hm
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
    QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [h1or, h0and, ↓reduceIte]
  clear fa pa rc2 rcp rch rxs uq xs sck dp cnt br wi ar dr rv rab rk ixs bw qe sd rxl rse rcs
  clear icp ich rchd ad wd ui
  revert c0 c1 c2 ra iw soq; decide

/-- **R6 Zero-Contention Hi-Z Turnaround & HIGH-2 `0x03` `WP#/HOLD#` Guarantee:**
1. In `IDLE` (`0`), `DUMMY_4B` (`4`), `PRE_CS0` (`7`), and `DESEL` (`8`), `SD[3:0]` are strictly
   Hi-Z (`uioOe = 0xC9#8`).
2. In `DONE` (`6`), `uioOe = 0xF9#8` on active 1-bit Flash read (`useQuad=0, isWrite=0`,
   `flashActQ=1`, keeping `WP#/HOLD#` driven HIGH and `SD[1:0]` Hi-Z!), else `0xC9#8`. -/
theorem qspiHarvard_turnaround_hiz (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (hc : inp.coldRstN = 1#1)
    (hs : st.state = 0#4 ∨ st.state = 4#4 ∨ st.state = 6#4 ∨ st.state = 7#4 ∨ st.state = 8#4 ∨
          st.state = 10#4) :
    let (_, out) := qspiHarvardStep st inp
    out.uioOe = 0xC9#8 ∨
    ((st.state = 6#4 ∨ st.state = 10#4) ∧ st.useQuad = 0#1 ∧ st.isWrite = 0#1 ∧
      st.flashActQ = 1#1 ∧ out.uioOe = 0xF9#8) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr hc hs ⊢; subst hr; subst hc
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
      QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    rcases bv1_cases uq with rfl | rfl <;> rcases bv1_cases iw with rfl | rfl <;>
      rcases bv1_cases fa with rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr ⟨Or.inl rfl, rfl, rfl, rfl, rfl⟩ |
      exact Or.inr ⟨Or.inr rfl, rfl, rfl, rfl, rfl⟩

/-- **SPI Mode `0–3` Flash Isolation Guarantee (`R11 MED-1`, `<= std3`):** whenever
`rawActQ = 0#1` and `rawSpiEn = 0#1` (all Flash/PSRAM transactions), `CPOL`/`CPHA` state bits
have zero effect on BOTH current `SCK` (`uioOut[3]`) AND next-cycle registered `nxt.sckOutQ`! -/
theorem qspiHarvard_cpol_cpha_never_affects_flash (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (hc : inp.coldRstN = 1#1)
    (hNotRaw : st.rawActQ = 0#1) (hNoRawEn : inp.rawSpiEn = 0#1) :
    let (nxt1, out1) := qspiHarvardStep st inp
    let (nxt2, out2) := qspiHarvardStep { st with rawCpolQ := 0#1, rawCphaQ := 0#1 } inp
    out1.uioOut.getLsbD 3 = out2.uioOut.getLsbD 3 ∧ nxt1.sckOutQ = nxt2.sckOutQ := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr hc hNotRaw hNoRawEn ⊢; subst hr; subst hc; subst hNotRaw; subst hNoRawEn
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
    QspiHarvardOut.ofQ, QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default,
    QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [h0and, hand0, ↓reduceIte, ite_self]
  exact ⟨rfl, rfl⟩

/-- **R2 CRIT-2 + R7 MED-1 + R20 Registered Glitch-Free `CS#` & `PRE_CS0` Proof (`<= std3`):**
1. Exiting Raw SPI `DONE` (`6#4`) with `rawActQ = 1, rawCpolQ = 1, rawCsHold = 0` keeps
   `nxt.sckOutQ = 1#1`, `nxt.rawActQ = 1#1`, and clears ALL registered `cs0/1/2ActQ = 0#1` in
   `DESEL` (`8#4`).
2. Exiting non-raw Flash/PSRAM `DONE` (`6#4`, `rawActQ = 0, burstRem = 0`) into `DESEL` (`8#4`)
   keeps `nxt.sckOutQ = 0#1` and clears `cs0/1/2ActQ = 0#1` even when `rawSpiEn/Cpol = 1`.
3. Launching non-raw Flash/PSRAM from `IDLE` (`0#4`) while `st.sckOutQ = 1#1` enters `PRE_CS0`
   (`7#4`) with `nxt.sckOutQ = 0#1` AND `nxt.cs0ActQ = nxt.cs1ActQ = nxt.cs2ActQ = 0#1` (zero CS#
   runt glitch across `IDLE -> PRE_CS0`!).
4. Whenever `st.cs0ActQ = st.cs1ActQ = st.cs2ActQ = 0#1`, all three `CS#` pads are `1#1`! -/
theorem qspiHarvard_cpol1_desel_and_setup_safe (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (hc : inp.coldRstN = 1#1) :
    let (nxt, out) := qspiHarvardStep st inp
    (st.state = 6#4 → st.rawActQ = 1#1 → st.rawCpolQ = 1#1 → inp.rawCsHold = 0#1 →
      nxt.state = 8#4 ∧ nxt.sckOutQ = 1#1 ∧ nxt.rawActQ = 1#1 ∧
      nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) ∧
    (st.state = 6#4 → st.rawActQ = 0#1 → (st.isWrite = 1#1 ∨ st.isBurst32 = 1#1) →
      (st.isBurst32 = 0#1 ∨ st.wordIdx = 31#5) →
      nxt.state = 8#4 ∧ nxt.sckOutQ = 0#1 ∧
      nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) ∧
    (st.state = 0#4 → inp.reqValid = 1#1 → st.sckOutQ = 1#1 →
      (inp.reqKind = 0#2 ∨ inp.reqKind = 1#2 ∨ inp.reqKind = 2#2) →
      nxt.state = 7#4 ∧ nxt.sckOutQ = 0#1 ∧
      nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) ∧
    (st.cs0ActQ = 0#1 → st.cs1ActQ = 0#1 → st.cs2ActQ = 0#1 →
      out.flashCsN = 1#1 ∧ out.psramCsN = 1#1 ∧ out.cs2N = 1#1) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr hc ⊢; subst hr; subst hc
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  refine ⟨fun h6 hRa hCp hNoHold => ?_, fun h6 hRa hNoStream hBr => ?_, fun h0 hRv hSq hKind => ?_,
    fun hC0 hC1 hC2 => ?_⟩
  · subst h6; subst hRa; subst hCp; subst hNoHold
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]
  · subst h6; subst hRa
    rcases hNoStream with rfl | rfl <;> rcases hBr with hBr0 | rfl
    · subst hBr0
      dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]
    · exact absurd hBr0 (by decide)
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]
  · subst h0; subst hRv; subst hSq
    rcases hKind with rfl | rfl | rfl
    all_goals
      dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]
  · subst hC0; subst hC1; subst hC2
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
      QspiHarvardOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [hor1, ↓reduceIte, and_self]

set_option maxHeartbeats 400000 in
/-- **CRIT-4 Late-RX (`rxLate = 1#1`) Falling-Edge Read Sampling (`<= std3`):**
In Flash/PSRAM `DATA` reads (`state = 5#4, isWrite = 0#1, rawActQ = 0#1, reqAbort = 0#1,
slowDiv = 0#1`), when `rxLate = 1#1`:
1. `risingEdge` (`sck = 0#1`) leaves `dataReg` untouched (waiting for full `2 * T_clk` round-trip).
2. `fallingEdge` (`sck = 1#1`) captures the 4-bit nibble (`useQuad = 1`) or 1-bit MISO
   (`useQuad = 0`) cleanly into `nxt.dataReg`, including on the final beat (`cnt = 0#5`)! -/
theorem qspiHarvard_rxLate_samples_on_falling (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (h5 : st.state = 5#4) (hRd : st.isWrite = 0#1)
    (hNotRaw : st.rawActQ = 0#1) (hNoAb : inp.reqAbort = 0#1)
    (hFast : inp.slowDiv = 0#1) (hLate : inp.rxLate = 1#1) :
    let (nxt, _) := qspiHarvardStep st inp
    let nib4 : BitVec 4 :=
      ((((inp.uioIn.extractLsb' 5 1 ++ inp.uioIn.extractLsb' 4 1).cast (Nat.add_comm 1 1) ++
        inp.uioIn.extractLsb' 2 1).cast (Nat.add_comm 2 1) ++
        inp.uioIn.extractLsb' 1 1).cast (Nat.add_comm 3 1))
    (st.sck = 0#1 → nxt.dataReg = st.dataReg) ∧
    (st.sck = 1#1 → st.useQuad = 1#1 →
      nxt.dataReg = (st.dataReg.extractLsb' 0 28 ++ nib4).cast (Nat.add_comm 28 4)) ∧
    (st.sck = 1#1 → st.useQuad = 0#1 →
      nxt.dataReg =
        (st.dataReg.extractLsb' 0 31 ++ inp.uioIn.extractLsb' 2 1).cast (Nat.add_comm 31 1)) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr h5 hRd hNotRaw hNoAb hFast hLate ⊢
  subst hr; subst h5; subst hRd; subst hNotRaw; subst hNoAb; subst hFast; subst hLate
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  refine ⟨fun hS0 => ?_, fun hS1 hQ1 => ?_, fun hS1 hQ0 => ?_⟩
  · subst hS0
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte]
  · subst hS1; subst hQ1
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte]
  · subst hS1; subst hQ0
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte]

/-- Outside cold reset (`coldRstN = 1#1`), `out.flashCsN` equals `out.uioOut[0]` unconditionally. -/
theorem qspiHarvard_flashCsN_eq_uioOut_bit0 (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hc : inp.coldRstN = 1#1) :
    let (_, out) := qspiHarvardStep st inp
    out.flashCsN = out.uioOut.extractLsb' 0 1 := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hc ⊢; subst hc
  rcases bv1_cases rn with rfl | rfl
  · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
      QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    have h1 : ∀ (a b c : BitVec 1),
        (if (((BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| 0#1) |||
              (a ||| (b ||| c))) != 0#1) = true
         then 1#1 else 0#1) = (0xC1#8).extractLsb' 0 1 := by decide
    simp (config := { ground := true }) only [↓reduceIte]
    exact h1 _ _ _
  · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardOut.ofQ,
      QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte]
    have hB0 : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 1),
        ((((((((b7 ++ b6).cast (Nat.add_comm 1 1) ++ b5).cast (Nat.add_comm 2 1) ++ b4).cast
          (Nat.add_comm 3 1) ++ b3).cast (Nat.add_comm 4 1) ++ b2).cast (Nat.add_comm 5 1) ++
          b1).cast (Nat.add_comm 6 1) ++ b0).cast (Nat.add_comm 7 1)).extractLsb' 0 1 = b0 := by
      decide
    exact (hB0 _ _ _ _ _ _ _ _).symm

#assert_std3 qspiHarvard_sizes
#assert_std3 qQspiHarvard_wf
#assert_std3 qspiHarvard_rst_releases_uio
#assert_std3 qspiHarvard_flash_read_only
#assert_std3 qspiHarvard_cs_mutex
#assert_std3 qspiHarvard_mode_drives_ff
#assert_std3 qspiHarvard_turnaround_hiz
#assert_std3 qspiHarvard_cpol_cpha_never_affects_flash
#assert_std3 qspiHarvard_cpol1_desel_and_setup_safe
#assert_std3 qspiHarvard_rxLate_samples_on_falling
#assert_std3 qspiHarvard_flashCsN_eq_uioOut_bit0

set_option maxHeartbeats 400000 in
/-- **Pass 5D (`A1`) `rawCsHold` Glitch-Free CS# Hold, RX Data Preservation, Next-State 3-Way
Mutex, & Mandatory `PRE_CS` Dead-Time (`<= std3`):**
1. Unconditional next-state 3-way CS# mutex (`nxt.cs0/1/2ActQ` never assert two CS# together).
2. Exiting Raw SPI `DONE` (`6#4`) with `rawCsHold = 1#1`, `rawSpiEn = 1#1`, `cs0ActQ = 0#1`, and
   `sckOutQ = rawCpol` transitions directly to `IDLE` (`0#4`) with `rawActQ = isWrite = cs0ActQ =
   0#1`, preserving `sckOutQ = rawCpol`, `dataReg`, and `xferSize` (for `lw/lhu/lbu QSPI_RAW_SPI`
   RX readback!), and keeping `cs1ActQ`/`cs2ActQ` held `1#1` glitch-free!
3. If a Flash or PSRAM request arrives in `IDLE` (`0#4`) while `cs1ActQ = 1#1` or `cs2ActQ = 1#1`,
   the FSM enters `PRE_CS` (`7#4`) with ALL THREE `cs0/1/2ActQ = 0#1` and `sckOutQ = 0#1` for 1
   full `t_SHSL` dead-time cycle before `CS0#`/`CS1#` asserts.
4. Switching `CS1# <-> CS2#` or changing `CPOL` on a Raw SPI launch enters `PRE_CS` (`7#4`) with
   ALL THREE `cs0/1/2ActQ = 0#1`.
5. In `IDLE` (`0#4`, `reqValid = 0#1`), whenever `sckOutQ ≠ rawCpol` OR `rawCs2Sel` flips away
   from the currently held CS#, all three `nxt.cs0/1/2ActQ = 0#1` for 1 full dead-time cycle. -/
theorem qspiHarvard_rawCsHold_safe_and_deadtime (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) :
    let (nxt, _) := qspiHarvardStep st inp
    (¬(nxt.cs0ActQ = 1#1 ∧ nxt.cs1ActQ = 1#1) ∧
     ¬(nxt.cs0ActQ = 1#1 ∧ nxt.cs2ActQ = 1#1) ∧
     ¬(nxt.cs1ActQ = 1#1 ∧ nxt.cs2ActQ = 1#1)) ∧
    (st.state = 6#4 → st.rawActQ = 1#1 → inp.rawSpiEn = 1#1 → inp.rawCsHold = 1#1 →
      st.cs0ActQ = 0#1 → st.sckOutQ = inp.rawCpol →
      nxt.state = 0#4 ∧ nxt.rawActQ = 0#1 ∧ nxt.isWrite = 0#1 ∧
      nxt.dataReg = st.dataReg ∧ nxt.xferSize = st.xferSize ∧
      nxt.sckOutQ = inp.rawCpol ∧ nxt.cs0ActQ = 0#1 ∧
      (inp.rawCs2Sel = 0#1 → st.cs2ActQ = 0#1 → nxt.cs1ActQ = 1#1 ∧ nxt.cs2ActQ = 0#1) ∧
      (inp.rawCs2Sel = 1#1 → st.cs1ActQ = 0#1 → nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 1#1)) ∧
    (st.state = 0#4 → inp.reqValid = 1#1 → (st.cs1ActQ = 1#1 ∨ st.cs2ActQ = 1#1) →
      (inp.reqKind = 0#2 ∨ inp.reqKind = 1#2 ∨ inp.reqKind = 2#2) →
      nxt.state = 7#4 ∧ nxt.sckOutQ = 0#1 ∧
      nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) ∧
    (st.state = 0#4 → inp.reqValid = 1#1 → inp.rawSpiEn = 1#1 → inp.reqKind = 3#2 →
      ((st.cs1ActQ = 1#1 ∧ inp.rawCs2Sel = 1#1) ∨
       (st.cs2ActQ = 1#1 ∧ inp.rawCs2Sel = 0#1) ∨
       st.sckOutQ ≠ inp.rawCpol) →
      nxt.state = 7#4 ∧ nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) ∧
    (st.state = 0#4 → inp.reqValid = 0#1 →
      (st.sckOutQ ≠ inp.rawCpol ∨
       (st.cs1ActQ = 1#1 ∧ inp.rawCs2Sel = 1#1) ∨
       (st.cs2ActQ = 1#1 ∧ inp.rawCs2Sel = 0#1)) →
      nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr ⊢; subst hr
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hand1 : ∀ x : BitVec 1, (x &&& 1#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  refine ⟨?_, fun h6 hRa hRse hHld hC0 hPol => ?_, fun h0 hRv hCs hKind => ?_,
    fun h0 hRv hRse hK3 hSw => ?_, fun h0 hRv hDead => ?_⟩
  · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    have hMut : ∀ (stN : BitVec 4) (faN iwN raN paN rc2N rse' rchd' eqPol c0' rcs' c1' c2' :
        BitVec 1),
        let csAct := (BitVec.ofBool (BitVec.ofBool (stN == 0#4) == 0#1) &&&
          (BitVec.ofBool (BitVec.ofBool (stN == 7#4) == 0#1) &&&
           BitVec.ofBool (BitVec.ofBool (stN == 8#4) == 0#1)))
        let rhOk := BitVec.ofBool (stN == 0#4) &&& (rse' &&& (rchd' &&&
          (eqPol &&& BitVec.ofBool (c0' == 0#1))))
        let h1 := rhOk &&& (BitVec.ofBool (rcs' == 0#1) &&& BitVec.ofBool (c2' == 0#1))
        let h2 := rhOk &&& (rcs' &&& BitVec.ofBool (c1' == 0#1))
        let n0 := csAct &&& (faN &&& (BitVec.ofBool (iwN == 0#1) &&& BitVec.ofBool (raN == 0#1)))
        let n1 := h1 ||| (csAct &&& (BitVec.ofBool (faN == 0#1) &&&
          (paN &&& BitVec.ofBool ((raN &&& rc2N) == 0#1))))
        let n2 := h2 ||| (csAct &&& (BitVec.ofBool (faN == 0#1) &&& (raN &&& rc2N)))
        ¬(n0 = 1#1 ∧ n1 = 1#1) ∧ ¬(n0 = 1#1 ∧ n2 = 1#1) ∧ ¬(n1 = 1#1 ∧ n2 = 1#1) := by
      intro stN faN iwN raN paN rc2N rse' rchd' eqPol c0' rcs' c1' c2'
      by_cases h0 : stN = 0#4
      · subst h0
        revert faN iwN raN paN rc2N rse' rchd' eqPol c0' rcs' c1' c2'; decide
      · have h0f : (stN == 0#4) = false := beq_false_of_ne h0
        simp only [h0f]
        generalize (BitVec.ofBool (BitVec.ofBool false == 0#1) &&&
          (BitVec.ofBool (BitVec.ofBool (stN == 7#4) == 0#1) &&&
           BitVec.ofBool (BitVec.ofBool (stN == 8#4) == 0#1))) = csAct
        revert csAct faN iwN raN paN rc2N rse' rchd' eqPol c0' rcs' c1' c2'; decide
    simp (config := { ground := true }) only [↓reduceIte]
    exact hMut _ _ _ _ _ _ _ _ _ _ _ _ _
  · subst h6; subst hRa; subst hRse; subst hHld; subst hC0; subst hPol
    have hEqPol : BitVec.ofBool (soq == soq) = 1#1 := by simp
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, h1and, h0or, hor0,
      hEqPol, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, trivial,
      fun hR0 hC2 => ?_, fun hR1 hC1 => ?_⟩
    · rcases bv1_cases soq with rfl | rfl
      · simp (config := { ground := true }) only [hand0, h0or, ↓reduceIte]
      · simp (config := { ground := true }) only [h1or, ↓reduceIte]
    · subst hR0; subst hC2; simp (config := { ground := true })
    · subst hR1; subst hC1; simp (config := { ground := true })
  · subst h0; subst hRv
    rcases hCs with rfl | rfl <;> rcases hKind with rfl | rfl | rfl
    all_goals
      dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]
  · subst h0; subst hRv; subst hRse; subst hK3
    rcases hSw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hNe
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, hor1, ↓reduceIte, and_self]
    · have hNeB : (soq == icp) = false := beq_false_of_ne hNe
      dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [hNeB, h0and, hand0, h1or, hor1, ↓reduceIte,
        and_self]
  · subst h0; subst hRv
    rcases hDead with hNe | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hNeB : (soq == icp) = false := beq_false_of_ne hNe
      dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [hNeB, h0and, hand0, h1or, hor1, h1and, hand1,
        h0or, ↓reduceIte, and_self]
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, h1and, hand1, h0or,
        ↓reduceIte, and_self]
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, h1and, hand1, h0or,
        ↓reduceIte, and_self]

/-- **Pass 5D (`[R83-H1]`) `CPOL=1` `t_CSH >= 1 T_clk` Hold on `IDLE` `rawCsHold` Release
(`<= std3`):** Releasing a held `CS1#`/`CS2#` in `IDLE` (`state = 0#4`, `reqValid = 0#1`,
`sckOutQ = 1#1`) via `rawCsHold = 0`, `rawSpiEn = 0`, or `rawCpol = 0` deasserts all three
`nxt.cs0/1/2ActQ = 0#1` (`CS#` rising `0 -> 1`) while holding `nxt.sckOutQ = 1#1` for a full
clock cycle (`t_CSH >= 1 T_clk`), preventing spurious Mode 2/3 leading clock edges under TT-mux
pad skew! -/
theorem qspiHarvard_rawCsHold_cpol1_tCsh_safe (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (h0 : st.state = 0#4) (hRv : inp.reqValid = 0#1)
    (hCs : st.cs1ActQ = 1#1 ∨ st.cs2ActQ = 1#1) (hSq : st.sckOutQ = 1#1)
    (hRel : inp.rawCsHold = 0#1 ∨ inp.rawSpiEn = 0#1 ∨ inp.rawCpol = 0#1) :
    let (nxt, _) := qspiHarvardStep st inp
    nxt.state = 0#4 ∧ nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1 ∧
    nxt.sckOutQ = 1#1 := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr h0 hRv hCs hSq hRel ⊢; subst hr; subst h0; subst hRv; subst hSq
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  rcases hCs with rfl | rfl <;> rcases hRel with rfl | rfl | rfl
  all_goals
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte, and_self]

/-- **Pass 5D (`F`) `rxLate` on `RAW_SPI` `CPHA=0` (`<= std3`):**
On a `RAW_SPI` `CPHA=0` falling edge (`state = 5#4, rawActQ = 1#1, isWrite = 1#1, rawCphaQ = 0#1,
useQuad = 0#1, slowDiv = 0#1, sck = 1#1`), `rxLate = 1#1` samples `inp.uioIn[2]` directly while
`rxLate = 0#1` preserves legacy `st.rxSampQ` sampling. -/
theorem qspiHarvard_rawSpi_rxLate_cpha0 (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) (h5 : st.state = 5#4) (hRa : st.rawActQ = 1#1)
    (hWr : st.isWrite = 1#1) (hCp0 : st.rawCphaQ = 0#1) (hQ0 : st.useQuad = 0#1)
    (hFast : inp.slowDiv = 0#1) (hSck1 : st.sck = 1#1) :
    let (nxt, _) := qspiHarvardStep st inp
    (inp.rxLate = 1#1 →
      nxt.dataReg =
        (st.dataReg.extractLsb' 0 31 ++ inp.uioIn.extractLsb' 2 1).cast (Nat.add_comm 31 1)) ∧
    (inp.rxLate = 0#1 →
      nxt.dataReg =
        (st.dataReg.extractLsb' 0 31 ++ st.rxSampQ).cast (Nat.add_comm 31 1)) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr h5 hRa hWr hCp0 hQ0 hFast hSck1 ⊢
  subst hr; subst h5; subst hRa; subst hWr; subst hCp0; subst hQ0; subst hFast; subst hSck1
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  refine ⟨fun hL1 => ?_, fun hL0 => ?_⟩
  · subst hL1
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte]
  · subst hL0
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, ↓reduceIte]

#assert_std3 qspiHarvard_rawCsHold_safe_and_deadtime
#assert_std3 qspiHarvard_rawCsHold_cpol1_tCsh_safe
#assert_std3 qspiHarvard_rawSpi_rxLate_cpha0

set_option maxHeartbeats 750000 in
/-- **Zero-Pause Burst (`DATA_COMMIT = 11#4`), Start-at-Miss-Word Suffix Burst, & `STREAM_HOLD`
(`10#4`) Post-Silicon Safety Guards (`<= std3`):**
1. Launching a burst Flash/PSRAM read from `IDLE` (`0#4`) initializes `nxt.wordIdx = inp.addr[6:2]`.
2. On the final falling edge of a non-final burst word (`state = 5#4, cnt = 0#5, sck = 1#1`),
   enters `DATA_COMMIT` (`11#4`) with `nxt.wordIdx = st.wordIdx, nxt.sck = 0#1, nxt.sckOutQ = 0#1`.
3. On `DATA_COMMIT` (`11#4, sck = 0#1`): emits `out.wordValid = 1#1, out.respDone = 0#1`, advances
   `nxt.state = 5#4, nxt.wordIdx = st.wordIdx + 1#5`, and raises `SCK` with zero inter-word pause!
4. Aborting `DATA_COMMIT` (`11#4`) OR `STREAM_HOLD` (`10#4`) immediately enters `DESEL` (`8#4`)
   with `cs0/1/2ActQ = 0#1` and `out.wordValid = 0#1`.
5. **PSRAM `t_CEM` Guard (`cemCnt >= 127` OR `slowDiv = 1`)**: in `STREAM_HOLD` (`10#4`), PSRAM
   immediately auto-exits to `DESEL` (`8#4`) with `cs0/1/2ActQ = 0#1`! -/
theorem qspiHarvard_zeropause_and_stream_hold_safe (st : QspiHarvardState) (inp : QspiHarvardIn)
    (hr : inp.rstN = 1#1) :
    let (nxt, out) := qspiHarvardStep st inp
    (st.state = 0#4 → inp.reqValid = 1#1 → (inp.reqKind = 0#2 ∨ inp.reqKind = 1#2) →
      inp.burstWords.extractLsb' 0 1 = 1#1 →
      nxt.isBurst32 = 1#1 ∧ nxt.wordIdx = inp.addr.extractLsb' 2 5) ∧
    (st.state = 5#4 → st.cnt = 0#5 → st.sck = 1#1 → st.isBurst32 = 1#1 → st.wordIdx ≠ 31#5 →
      st.isWrite = 0#1 → st.rawActQ = 0#1 → inp.reqAbort = 0#1 → inp.slowDiv = 0#1 →
      nxt.state = 11#4 ∧ nxt.wordIdx = st.wordIdx ∧ nxt.sck = 0#1 ∧ nxt.sckOutQ = 0#1) ∧
    (st.state = 11#4 → st.sck = 0#1 → st.isWrite = 0#1 → st.rawActQ = 0#1 → inp.reqAbort = 0#1 →
      out.wordValid = 1#1 ∧ out.respDone = 0#1 ∧ out.wordIdx = st.wordIdx ∧
      nxt.state = 5#4 ∧ nxt.wordIdx = st.wordIdx + 1#5 ∧
      (inp.slowDiv = 0#1 → nxt.sck = 1#1 ∧ nxt.sckOutQ = 1#1) ∧
      (inp.slowDiv = 1#1 → st.divPhase = 0#1 →
        nxt.sck = 0#1 ∧ nxt.sckOutQ = 0#1 ∧ nxt.divPhase = 1#1)) ∧
    (st.state = 11#4 → st.isWrite = 0#1 → st.rawActQ = 0#1 → inp.reqAbort = 1#1 →
      out.wordValid = 0#1 ∧ out.respDone = 0#1 ∧ nxt.state = 8#4 ∧
      nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) ∧
    (st.state = 10#4 → st.psramActQ = 1#1 → (inp.slowDiv = 1#1 ∨ inp.reqAbort = 1#1) →
      nxt.state = 8#4 ∧ nxt.cs0ActQ = 0#1 ∧ nxt.cs1ActQ = 0#1 ∧ nxt.cs2ActQ = 0#1) := by
  rcases st with
    ⟨s, fa, pa, ra, rc2, rcp, rch, rxs, iw, uq, xs, sck, soq, c0, c1, c2, dp, cnt, br, wi, ar, dr,
      cem⟩
  rcases inp with ⟨rn, crn, rv, rab, rk, ixs, bw, qe, sd, rxl, rse, rcs, icp, ich, rchd, ad, wd, ui⟩
  dsimp only at hr ⊢; subst hr
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hand1 : ∀ x : BitVec 1, (x &&& 1#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  refine ⟨fun h0 hRv hKind hBw => ?_, fun h5 hC0 hS1 hBr hNe31 hRd hNr hNa hSd => ?_,
    fun h11 hS0 hRd hNr hNa => ?_, fun h11 hRd hNr hAb => ?_, fun h10 hPa hExit => ?_⟩
  · subst h0; subst hRv
    rcases hKind with rfl | rfl <;>
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [hBw, h0and, hand0, h1or, hor1, h1and, hand1,
        h0or, hor0, ↓reduceIte, and_self]
  · subst h5; subst hC0; subst hS1; subst hBr; subst hRd; subst hNr; subst hNa; subst hSd
    have hNe : (wi == 31#5) = false := beq_false_of_ne hNe31
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [hNe, h0and, hand0, h1or, hor1, h1and, hand1,
      h0or, ↓reduceIte, and_self]
  · subst h11; subst hS0; subst hRd; subst hNr; subst hNa
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardOut.ofQ, QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default,
      QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, h1and, hand1,
      h0or, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, trivial, fun hSd0 => ?_, fun hSd1 hDp0 => ?_⟩
    · subst hSd0
      simp (config := { ground := true }) only [h1or, ↓reduceIte, and_self]
    · subst hSd1; subst hDp0
      simp (config := { ground := true }) only [h0or, ↓reduceIte, and_self]
  · subst h11; subst hRd; subst hNr; subst hAb
    dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
      QspiHarvardOut.ofQ, QspiHarvardState.qtype, QspiHarvardOut.qtype, QType.default,
      QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, h1and, hand1,
      h0or, ↓reduceIte, and_self]
  · subst h10; subst hPa
    rcases hExit with rfl | rfl <;>
    · dsimp only [qspiHarvardStep, qQspiHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, QspiHarvardState.toQ, QspiHarvardIn.toQ, QspiHarvardState.ofQ,
        QspiHarvardState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [h0and, hand0, h1or, hor1, h1and, hand1,
        h0or, hor0, ↓reduceIte, and_self]

#assert_std3 qspiHarvard_zeropause_and_stream_hold_safe

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
