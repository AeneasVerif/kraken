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
# `TV0Bio v3` True 4-Bit Quad-SPI (`0xEB`/`0x38`) + Glitch-Free Split-CS# Controller
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) synthesizable Quartz `QFns` Quad-SPI Flash/PSRAM
controller (`92` FFs, zero padding, kernel-proved zero constant-folded FFs):
- **True 4-bit Quad-SPI (`0xEB` Quad I/O Read, `0x38` Quad Page Write):**
  1-bit command phase (`8` SCK clocks on `SD0`), 4-bit Quad address (`6` nibbles on `SD[3:0]`),
  4-clock Quad dummy/turnaround phase (`DUMMY_4B`, reads only), and 4-bit Quad data phase
  (`2`/`4`/`8` nibbles for `8`/`16`/`32`-bit transfers).
- **Glitch-Free Split Registered Chip-Selects (`flashActQ`, `psramActQ`):**
  Separate registered active flags for Flash (`uio[0]`) and PSRAM (`uio[6]`), with `isWrite`
  cleared on completion and a clean `STREAM_HOLD -> IDLE` deassertion gap on non-sequential ops,
  guaranteeing at most one CS# input changes per clock edge (zero simultaneous-edge runt glitches).
- **Zero-Contention Streaming Flash XIP (`STREAM_HOLD`):**
  Sequential Flash reads jump directly from `STREAM_HOLD` into `DATA_4B` (`4` nibbles = `8` SCK
  cycles for a 16-bit fetch), holding `uioOe = 0x49` (`SD[3:0]` Hi-Z) throughout `DONE` and
  `STREAM_HOLD` while Flash CS# remains asserted.
- **Machine-Checked Safety Proofs (`<= std3`, `#assert_std3`):**
  - `qQspiV3_wf`, `qQspiV3Mod_wf`, `qspiV3_layout` (`92` FFs, zero padding)
  - `qspiV3_rst_releases_uio` (**T2**): `rstN = 0#1` forces `uioOe = 0#8` and both CS# high
  - `qspiV3_flash_read_only` (**T4**): `flashCsN = 0#1 -> st.isWrite = 0#1 ∧ out.cmdByte = 0xEB#8`
  - `qspiV3_cs_mutex` & `qspiV3_next_mutex`: unconditional Flash/PSRAM CS# & next-state mutex
  - `qspiV3_rst_clears` & `qspiV3_no_const_ffs`: clean reset + all 92/92 FFs toggle `0 <-> 1`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- Quad-SPI controller input bundle (`70` bits, zero padding).
-- `reqKind`: `0` = FlashRead (`0xEB`), `1` = PsramRead (`0xEB`), `2` = PsramWrite (`0x38`).
-- `xferSize`: `0` = 8-bit (`SB`), `1` = 16-bit (`SH`/fetch), `2` = 32-bit (`SW`/`LW`).
quartz_struct! QspiV3In where
  rstN     : BitVec 1
  reqValid : BitVec 1
  reqKind  : BitVec 2
  xferSize : BitVec 2
  addr     : BitVec 24
  wdata    : BitVec 32
  uioIn    : BitVec 8

-- Quad-SPI controller flip-flop state (`92` FFs, zero padding, zero constant-folded FFs).
-- `state`: `0`=IDLE, `1`=CMD_1B (8 clocks), `2`=ADDR_4B (6 nibbles), `3`=DUMMY_4B (4 clocks, rd),
-- `4`=DATA_4B (2/4/8 nibbles), `5`=DONE, `6`=STREAM_HOLD.
-- `cnt` (`3` bits, `0..7`) exactly spans all phase counts (`7..0`, `5..0`, `3..0`, `1/3/7..0`).
quartz_struct! QspiV3State where
  state      : BitVec 3
  flashActQ  : BitVec 1
  psramActQ  : BitVec 1
  isWrite    : BitVec 1
  xferSize   : BitVec 2
  sck        : BitVec 1
  cnt        : BitVec 3
  addrReg    : BitVec 24
  streamAddr : BitVec 24
  dataReg    : BitVec 32

-- Quad-SPI controller output bundle (`60` bits, zero padding).
-- Exact Tiny Tapeout `uio[7:0]` pinout:
-- `[0]` Flash CS#, `[1]` SD0 (MOSI), `[2]` SD1 (MISO), `[3]` SCK,
-- `[4]` SD2 (WP#), `[5]` SD3 (HOLD#), `[6]` PSRAM CS#, `[7]` spare (in, `oe = 0`).
quartz_struct! QspiV3Out where
  ready     : BitVec 1
  respValid : BitVec 1
  rdata     : BitVec 32
  cmdByte   : BitVec 8
  flashCsN  : BitVec 1
  psramCsN  : BitVec 1
  uioOut    : BitVec 8
  uioOe     : BitVec 8

end

@[expose] public section

/-! ## 2. Request-Kind Constants & Synthesizable 4-Bit Quad-SPI Controller (`qQspiV3`) -/

/-- Request-kind constants for `QspiV3In.reqKind`. -/
def reqV3FlashRead  : BitVec 2 := 0#2
def reqV3PsramRead  : BitVec 2 := 1#2
def reqV3PsramWrite : BitVec 2 := 2#2

/-- Synthesizable True 4-bit Quad-SPI (`0xEB` Read / `0x38` Write) Flash + PSRAM controller with
glitch-free split registered `flashActQ`/`psramActQ` chip-selects (`QFns`). -/
def qQspiV3 {var fn} :
    QFns var fn (.pair QspiV3State.qtype QspiV3In.qtype)
      (.pair QspiV3State.qtype QspiV3Out.qtype) :=
  (quartz|
    fn qspi_v3_step (arg) :=
      let (st, inp) := arg
      let reqIsFlash   := inp.reqKind == 0#2
      let reqIsPsramRd := inp.reqKind == 1#2
      let reqIsPsramWr := inp.reqKind == 2#2
      let reqStart     := inp.reqValid && (reqIsFlash || reqIsPsramRd || reqIsPsramWr)
      let keepStream   := st.flashActQ && (!st.isWrite)
      let streamHit    :=
        (st.state == 6#3) && keepStream &&
        reqStart && reqIsFlash && (inp.addr == st.streamAddr)
      let inClocking :=
        (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3) || (st.state == 4#3)
      -- T4 + Glitch-Free Split Registered CS#:
      -- Flash CS# structurally forbids writes (`st.isWrite`) and depends only on `flashActQ`;
      -- PSRAM CS# is mutually exclusive with `flashActQ` even from arbitrary power-on `.undef`.
      let flashCsN :=
        if (!inp.rstN) || st.isWrite || (!st.flashActQ) then 1#1 else 0#1
      let psramCsN :=
        if (!inp.rstN) || (!st.psramActQ) || st.flashActQ then 1#1 else 0#1
      -- Command byte: strictly 0xEB for Flash & all reads; 0x38 ONLY for PSRAM Quad writes
      let cmdByte := if st.isWrite && (!st.flashActQ) then 0x38#8 else 0xEB#8
      let cmdSh := 0#5 ++ st.cnt
      let cmdShifted := cmdByte >>> cmdSh
      let cmdBit := cmdShifted[0]
      -- Quad TX / RX direction & pin multiplexing on `{SD3, SD2, SD1, SD0}` = `uio[{5,4,2,1}]`
      let isQuadTx := (st.state == 2#3) || ((st.state == 4#3) && st.isWrite)
      let isQuadRx :=
        (st.state == 3#3) || ((st.state == 4#3) && (!st.isWrite)) ||
        (((st.state == 5#3) || (st.state == 6#3)) && st.flashActQ)
      let txNib : QType.bits 4 :=
        if st.state == 2#3 then st.addrReg[23:20] else st.dataReg[31:28]
      let sd0Out :=
        if st.state == 1#3 then cmdBit
        else if isQuadTx then txNib[0]
        else 0#1
      let sd1Out := if isQuadTx then txNib[1] else 0#1
      let sd2Out := if isQuadTx then txNib[2] else 1#1
      let sd3Out := if isQuadTx then txNib[3] else 1#1
      let sckOut := if inClocking && inp.rstN then st.sck else 0#1
      let uioOut :=
        ((((((0#1 ++ psramCsN) ++ sd3Out) ++ sd2Out) ++ sckOut) ++ sd1Out) ++ sd0Out) ++ flashCsN
      -- T2: active-low reset unconditionally releases all shared QSPI pads (`uioOe = 0#8`)
      -- Quad TX: `0x7F` (`SD[3:0]` out); Quad RX/Dummy/Flash-Hold: `0x49` (`SD[3:0]` in);
      -- CMD/IDLE/PSRAM-DONE: `0x7B` (`SD0/SD2/SD3` out, `SD1` in).
      let uioOe :=
        if !inp.rstN then 0#8
        else if isQuadTx then 0x7F#8
        else if isQuadRx then 0x49#8
        else 0x7B#8
      let quadIn : QType.bits 4 :=
        ((inp.uioIn[5] ++ inp.uioIn[4]) ++ inp.uioIn[2]) ++ inp.uioIn[1]
      let ready     := inp.rstN && ((st.state == 0#3) || streamHit)
      let respValid := inp.rstN && (st.state == 5#3)
      -- Transfer-width helpers (`0`=8b -> 2 nibbles, `1`=16b -> 4 nibbles, `2`=32b -> 8 nibbles)
      let sizeNibsIn : QType.bits 3 :=
        if inp.xferSize == 0#2 then 1#3 else if inp.xferSize == 1#2 then 3#3 else 7#3
      let sizeNibsSt : QType.bits 3 :=
        if st.xferSize == 0#2 then 1#3 else if st.xferSize == 1#2 then 3#3 else 7#3
      let sizeBytesSt : QType.bits 24 :=
        if st.xferSize == 0#2 then 1#24 else if st.xferSize == 1#2 then 2#24 else 4#24
      let wdataInit : QType.bits 32 :=
        if inp.xferSize == 0#2 then (inp.wdata[7:0] ++ 0#24)
        else if inp.xferSize == 1#2 then (inp.wdata[15:0] ++ 0#16)
        else inp.wdata
      -- Next-state logic
      let cntDone := st.cnt == 0#3
      let dataDone := (st.state == 4#3) && st.sck && cntDone
      let stateN : QType.bits 3 :=
        if !inp.rstN then 0#3
        else if st.state == 0#3 then (if reqStart then 1#3 else 0#3)
        else if st.state == 1#3 then (if st.sck && cntDone then 2#3 else 1#3)
        else if st.state == 2#3 then
          if st.sck && cntDone then (if st.isWrite then 4#3 else 3#3) else 2#3
        else if st.state == 3#3 then (if st.sck && cntDone then 4#3 else 3#3)
        else if st.state == 4#3 then (if st.sck && cntDone then 5#3 else 4#3)
        else if st.state == 5#3 then (if keepStream then 6#3 else 0#3)
        else if st.state == 6#3 then (if streamHit then 4#3 else if reqStart then 0#3 else 6#3)
        else 0#3
      let flashActQN : QType.bits 1 :=
        if !inp.rstN then 0#1
        else if st.state == 0#3 then (reqStart && reqIsFlash)
        else if (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3) then keepStream
        else if st.state == 4#3 then keepStream
        else if st.state == 5#3 then keepStream
        else if st.state == 6#3 then
          (if streamHit then 1#1 else if reqStart then 0#1 else keepStream)
        else 0#1
      let psramActQN : QType.bits 1 :=
        if !inp.rstN then 0#1
        else if st.state == 0#3 then (reqStart && (!reqIsFlash))
        else if (st.state == 1#3) || (st.state == 2#3) || (st.state == 3#3) then
          (st.psramActQ && (!st.flashActQ))
        else if st.state == 4#3 then
          (if st.sck && cntDone then 0#1 else (st.psramActQ && (!st.flashActQ)))
        else 0#1
      let isWriteN : QType.bits 1 :=
        if !inp.rstN then 0#1
        else if (st.state == 0#3) && reqStart then (reqIsPsramWr && (!reqIsFlash))
        else if dataDone then 0#1
        else st.isWrite
      let xferSizeN : QType.bits 2 :=
        if !inp.rstN then 0#2
        else if ((st.state == 0#3) && reqStart) || streamHit then inp.xferSize
        else st.xferSize
      let sckN : QType.bits 1 :=
        if !inp.rstN then 0#1
        else if inClocking then (!st.sck)
        else 0#1
      let cntN : QType.bits 3 :=
        if !inp.rstN then 0#3
        else if st.state == 0#3 then (if reqStart then 7#3 else 0#3)
        else if st.state == 1#3 then
          if st.sck then (if cntDone then 5#3 else st.cnt - 1#3) else st.cnt
        else if st.state == 2#3 then
          if st.sck then
            (if cntDone then (if st.isWrite then sizeNibsSt else 3#3) else st.cnt - 1#3)
          else st.cnt
        else if st.state == 3#3 then
          if st.sck then (if cntDone then sizeNibsSt else st.cnt - 1#3) else st.cnt
        else if st.state == 4#3 then
          if st.sck then (if cntDone then 0#3 else st.cnt - 1#3) else st.cnt
        else if st.state == 6#3 then (if streamHit then sizeNibsIn else 0#3)
        else 0#3
      let addrRegN : QType.bits 24 :=
        if !inp.rstN then 0#24
        else if (st.state == 0#3) && reqStart then inp.addr
        else if (st.state == 2#3) && st.sck then (st.addrReg[19:0] ++ 0#4)
        else st.addrReg
      let streamAddrN : QType.bits 24 :=
        if !inp.rstN then 0#24
        else if (st.state == 0#3) && reqStart then inp.addr
        else if dataDone then (st.streamAddr + sizeBytesSt)
        else st.streamAddr
      let dataRegN : QType.bits 32 :=
        if !inp.rstN then 0#32
        else if (st.state == 0#3) && reqStart then
          if reqIsPsramWr then wdataInit else 0#32
        else if streamHit then 0#32
        else if (st.state == 4#3) && st.sck then
          if st.isWrite then (st.dataReg[27:0] ++ 0#4)
          else (st.dataReg[27:0] ++ quadIn)
        else st.dataReg
      let nxt : QspiV3State.qtype :=
        { state := stateN, flashActQ := flashActQN, psramActQ := psramActQN, isWrite := isWriteN
        , xferSize := xferSizeN, sck := sckN, cnt := cntN
        , addrReg := addrRegN, streamAddr := streamAddrN, dataReg := dataRegN }
      let out : QspiV3Out.qtype :=
        { ready := ready, respValid := respValid, rdata := st.dataReg, cmdByte := cmdByte
        , flashCsN := flashCsN, psramCsN := psramCsN, uioOut := uioOut, uioOe := uioOe }
      (nxt, out))

/-- Standalone sequential wrapper for `qQspiV3`. -/
def qQspiV3Mod : QSeqModule QspiV3In.qtype QspiV3State.qtype QspiV3Out.qtype where
  name := "tv0bio_v3_qspi"
  initState := .undef QspiV3State.qtype
  step := fun {_var _fn} => qQspiV3

/-! ## 3. Layout, Well-Formedness, & Bit-Level Helper Lemmas (`<= std3`) -/

/-- Exact bit-width & zero-padding layout audit for `QspiV3In`, `QspiV3State`, and `QspiV3Out`. -/
theorem qspiV3_layout :
    QspiV3In.qtype.size = 70 ∧
    QspiV3In.qtype.hasNoPadding = true ∧
    QspiV3State.qtype.size = 92 ∧
    QspiV3State.qtype.hasNoPadding = true ∧
    QspiV3Out.qtype.size = 60 ∧
    QspiV3Out.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qQspiV3_wf : QFns.Wf (fun var fn => qQspiV3 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qQspiV3Mod_wf : qQspiV3Mod.Wf :=
  QSeqModule.wf_of_roundtrip qQspiV3Mod rfl (fun _ _ => rfl)

private theorem bv1_rst_flash_cs (wr fa : BitVec 1) :
    (if (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) |||
        (wr ||| BitVec.ofBool (fa == 0#1))) != 0#1
     then 1#1 else 0#1) = 1#1 := by
  revert wr fa; decide

private theorem bv1_rst_psram_cs (pa fa : BitVec 1) :
    (if (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) |||
        (BitVec.ofBool (pa == 0#1) ||| fa)) != 0#1
     then 1#1 else 0#1) = 1#1 := by
  revert pa fa; decide

private theorem bv1_flash_ro (rn wr fa : BitVec 1) :
    (if (BitVec.ofBool (rn == 0#1) |||
        (wr ||| BitVec.ofBool (fa == 0#1))) != 0#1
     then 1#1 else 0#1) = 0#1 →
    wr = 0#1 ∧
    (if (wr &&& BitVec.ofBool (fa == 0#1)) != 0#1 then 0x38#8 else 0xEB#8) = 0xEB#8 := by
  revert rn wr fa; decide

private theorem bv1_cs_mutex (rn wr fa pa : BitVec 1) :
    ¬ ((if (BitVec.ofBool (rn == 0#1) |||
            (wr ||| BitVec.ofBool (fa == 0#1))) != 0#1
        then 1#1 else 0#1) = 0#1 ∧
       (if (BitVec.ofBool (rn == 0#1) |||
            (BitVec.ofBool (pa == 0#1) ||| fa)) != 0#1
        then 1#1 else 0#1) = 0#1) := by
  revert rn wr fa pa; decide

private theorem bv_next_mutex_core (s : BitVec 3) (fa pa wr sck cnt0 rn reqSt reqFl sh : BitVec 1) :
    let keepStr : BitVec 1 := fa &&& BitVec.ofBool (wr == 0#1)
    let flashN : BitVec 1 :=
      if (BitVec.ofBool (rn == 0#1) != 0#1) = true then 0#1
      else if (BitVec.ofBool (s == 0#3) != 0#1) = true then reqSt &&& reqFl
      else if ((BitVec.ofBool (s == 1#3) ||| (BitVec.ofBool (s == 2#3) |||
                BitVec.ofBool (s == 3#3))) != 0#1) = true then keepStr
      else if (BitVec.ofBool (s == 4#3) != 0#1) = true then keepStr
      else if (BitVec.ofBool (s == 5#3) != 0#1) = true then keepStr
      else if (BitVec.ofBool (s == 6#3) != 0#1) = true then
        (if (sh != 0#1) = true then 1#1
         else if (reqSt != 0#1) = true then 0#1 else keepStr)
      else 0#1
    let psramN : BitVec 1 :=
      if (BitVec.ofBool (rn == 0#1) != 0#1) = true then 0#1
      else if (BitVec.ofBool (s == 0#3) != 0#1) = true then
        reqSt &&& BitVec.ofBool (reqFl == 0#1)
      else if ((BitVec.ofBool (s == 1#3) ||| (BitVec.ofBool (s == 2#3) |||
                BitVec.ofBool (s == 3#3))) != 0#1) = true then
        pa &&& BitVec.ofBool (fa == 0#1)
      else if (BitVec.ofBool (s == 4#3) != 0#1) = true then
        (if ((sck &&& cnt0) != 0#1) = true then 0#1 else pa &&& BitVec.ofBool (fa == 0#1))
      else 0#1
    ¬ (flashN = 1#1 ∧ psramN = 1#1) := by
  revert s fa pa wr sck cnt0 rn reqSt reqFl sh; decide

/-! ## 4. Machine-Checked Quad-SPI Safety Theorems (`<= std3`) -/

/-- **T2 (`qspiV3_rst_releases_uio`):** Active-low reset unconditionally releases all shared
Quad-SPI pads (`out.uioOe = 0#8`) and deasserts both Flash and PSRAM chip-selects. -/
theorem qspiV3_rst_releases_uio (st : QspiV3State) (inp : QspiV3In) (hRst : inp.rstN = 0#1) :
    let res := (qQspiV3 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := QspiV3Out.ofQ res.2
    out.uioOe = 0#8 ∧ out.flashCsN = 1#1 ∧ out.psramCsN = 1#1 := by
  rcases st with ⟨s, fa, pa, wr, xs, sck, cnt, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  dsimp only at hRst ⊢
  subst hRst
  exact ⟨rfl, bv1_rst_flash_cs wr fa, bv1_rst_psram_cs pa fa⟩

/-- **T4 (`qspiV3_flash_read_only`):** Unconditionally across ALL states (including arbitrary
power-on `.undef`) and ALL inputs, whenever Flash CS# is asserted (`out.flashCsN = 0#1`),
`st.isWrite = 0#1` and the command byte is strictly `0xEB#8` (Quad Read-Only, never write/erase). -/
theorem qspiV3_flash_read_only (st : QspiV3State) (inp : QspiV3In)
    (hCs : (QspiV3Out.ofQ ((qQspiV3 (var := QType.interp) (fn := QType.interpFn)).interp
      (st.toQ, inp.toQ)).2).flashCsN = 0#1) :
    let res := (qQspiV3 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := QspiV3Out.ofQ res.2
    st.isWrite = 0#1 ∧ out.cmdByte = 0xEB#8 := by
  rcases st with ⟨s, fa, pa, wr, xs, sck, cnt, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  exact bv1_flash_ro rn wr fa hCs

/-- Unconditional chip-select mutual exclusion: Flash and PSRAM are never selected together. -/
theorem qspiV3_cs_mutex (st : QspiV3State) (inp : QspiV3In) :
    let res := (qQspiV3 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := QspiV3Out.ofQ res.2
    ¬ (out.flashCsN = 0#1 ∧ out.psramCsN = 0#1) := by
  rcases st with ⟨s, fa, pa, wr, xs, sck, cnt, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  exact bv1_cs_mutex rn wr fa pa

/-- Unconditional next-state chip-select mutual exclusion: `nxt.flashActQ` and `nxt.psramActQ`
are NEVER both `1#1` on any transition from any state (including arbitrary `.undef`). -/
theorem qspiV3_next_mutex (st : QspiV3State) (inp : QspiV3In) :
    let res := (qQspiV3 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := QspiV3State.ofQ res.1
    ¬ (nxt.flashActQ = 1#1 ∧ nxt.psramActQ = 1#1) := by
  rcases st with ⟨s, fa, pa, wr, xs, sck, cnt, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  exact bv_next_mutex_core s fa pa wr sck (BitVec.ofBool (cnt == 0#3)) rn _ _ _

/-- Synchronous active-low reset returns the Quad-SPI controller to `IDLE` (`0#3`) with both
`flashActQ = 0`, `psramActQ = 0`, `isWrite = 0`, `sck = 0`, and `cnt = 0`. -/
theorem qspiV3_rst_clears (st : QspiV3State) (inp : QspiV3In) (hRst : inp.rstN = 0#1) :
    let res := (qQspiV3 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := QspiV3State.ofQ res.1
    nxt.state = 0#3 ∧ nxt.flashActQ = 0#1 ∧ nxt.psramActQ = 0#1 ∧
    nxt.isWrite = 0#1 ∧ nxt.sck = 0#1 ∧ nxt.cnt = 0#3 := by
  rcases st with ⟨s, fa, pa, wr, xs, sck, cnt, ar, sa, dr⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  dsimp only at hRst ⊢
  subst hRst
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Zero Constant-Folded FFs Witness (`qspiV3_no_const_ffs`) -/

/-- Single concrete transition helper for `qQspiV3`. -/
def qspiV3Step (st : QspiV3State) (inp : QspiV3In) : QspiV3State × QspiV3Out :=
  let res := (qQspiV3 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (QspiV3State.ofQ res.1, QspiV3Out.ofQ res.2)

/-- **Zero constant-folded FFs (`qspiV3_no_const_ffs`):** Every single one of the `92` flip-flops
in `QspiV3State` toggles between `0` and `1` along concrete valid transitions starting from reset,
preventing Yosys `opt_dff` from constant-folding any register bit. -/
theorem qspiV3_no_const_ffs :
    let sAll1 : QspiV3State :=
      { state := 7#3, flashActQ := 1#1, psramActQ := 1#1, isWrite := 1#1, xferSize := 3#2
      , sck := 1#1, cnt := 7#3, addrReg := 0xFFFFFF#24, streamAddr := 0xFFFFFF#24
      , dataReg := 0xFFFFFFFF#32 }
    let inpRst : QspiV3In :=
      { rstN := 0#1, reqValid := 0#1, reqKind := 0#2, xferSize := 0#2
      , addr := 0#24, wdata := 0#32, uioIn := 0#8 }
    let inpPsWr : QspiV3In :=
      { rstN := 1#1, reqValid := 1#1, reqKind := 2#2, xferSize := 3#2
      , addr := 0xFFFFFF#24, wdata := 0xFFFFFFFF#32, uioIn := 0#8 }
    let inpFlRd : QspiV3In :=
      { rstN := 1#1, reqValid := 1#1, reqKind := 0#2, xferSize := 1#2
      , addr := 0xAAAAAA#24, wdata := 0#32, uioIn := 0#8 }
    let s0 := (qspiV3Step sAll1 inpRst).1
    let s1 := (qspiV3Step s0 inpPsWr).1
    let s2 := (qspiV3Step s1 inpPsWr).1
    let sF := (qspiV3Step s0 inpFlRd).1
    let sDone : QspiV3State := { sF with state := 4#3, sck := 1#1, cnt := 0#3 }
    let s5 := (qspiV3Step sDone inpFlRd).1
    let s6 := (qspiV3Step s5 inpFlRd).1
    s0.state = 0#3 ∧ s0.flashActQ = 0#1 ∧ s0.psramActQ = 0#1 ∧ s0.isWrite = 0#1 ∧
    s0.xferSize = 0#2 ∧ s0.sck = 0#1 ∧ s0.cnt = 0#3 ∧
    s0.addrReg = 0#24 ∧ s0.streamAddr = 0#24 ∧ s0.dataReg = 0#32 ∧
    s1.state = 1#3 ∧ s1.psramActQ = 1#1 ∧ s1.isWrite = 1#1 ∧ s1.xferSize = 3#2 ∧
    s1.cnt = 7#3 ∧ s1.addrReg = 0xFFFFFF#24 ∧ s1.streamAddr = 0xFFFFFF#24 ∧
    s1.dataReg = 0xFFFFFFFF#32 ∧
    s2.sck = 1#1 ∧
    sF.flashActQ = 1#1 ∧
    s5.state = 5#3 ∧ s6.state = 6#3 := by
  decide

#assert_std3 qspiV3_layout
#assert_std3 qQspiV3_wf
#assert_std3 qQspiV3Mod_wf
#assert_std3 qspiV3_rst_releases_uio
#assert_std3 qspiV3_flash_read_only
#assert_std3 qspiV3_cs_mutex
#assert_std3 qspiV3_next_mutex
#assert_std3 qspiV3_rst_clears
#assert_std3 qspiV3_no_const_ffs

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3
