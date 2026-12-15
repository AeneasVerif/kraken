/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Open-Source `axi2ahb` Bridge Quartz Model (`2,428` FF)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb`)

Cycle-exact, flop-exact (`2,428` FF) modular Quartz specification of `deps/axi2ahb/*.v`
(`axi2ahb.v`, `axi2ahb_cmd.v`, `axi2ahb_ctrl.v`, `axi2ahb_wr_fifo.v`, `axi2ahb_rd_fifo.v`,
`prgen_fifo.v`) from `baochip/baochip-1x` (`oss-sim` @ `40a7b05be`, byte-identical to
`baochip/bio-sim/rtl/axi2ahb/*.v`).

## Exact Flop Accounting (`2,428` FF, matching Yosys `0.65` `axi2ahb_gl.v` 1:1)
- `cmd` (`axi2ahb_cmd`, `46` FF): `read` (`1` ASET), `cmdEmpty` (`1` ASET),
  `cmdId` (`4`), `cmdAddr` (`32`), `cmdLen` (`4`), `cmdSize` (`2`), `cmdRead` (`1`), `cmdErr` (`1`)
  (`44` ARST).
- `ctrl` (`axi2ahb_ctrl`, `47` FF): `cmdCounter` (`5`), `rdataPhase` (`1`), `wdataPhase` (`1`),
  `htrans` (`2`), `hburst` (`3`), `hsize` (`2`), `hwrite` (`1`), `haddr` (`32`) (all `47` ARST).
- `wr` (`axi2ahb_wr_fifo`, `1,074` FF): `burstCnt` (`2` ARST), `dataFifo` (`prgen_fifo #(32, 32)`:
  `32` `dout` + `1` `doutEmpty` ASET + `5` `ptrIn` + `5` `ptrOut` + `31` `fullMask` +
  `31 × 32 = 992` unreset `DFF`), `respFifo` (`1` `respEmpty` ASET + `1` `brespHi` ARST + `4` `bid`
  ARST; `BRESP[0]` is constant `0` because `cmd_resp ∈ {2'b00, 2'b10}`).
- `rd` (`axi2ahb_rd_fifo`, `1,261` FF): `rvalid` (`1` ARST), `burstCnt` (`2` ARST), `dataFifo`
  (`prgen_fifo #(38, 32)`: `38` `dout` + `1` `doutEmpty` ASET + `5` `ptrIn` + `5` `ptrOut` +
  `31` `fullMask` + `31 × 38 = 1,178` unreset `DFF`; `RRESP[0]` is constant `0`).
- Total: `46 + 47 + 1,074 + 1,261 = 2,428` FF (`2,170` unreset `DFF` + `253` `DFF_ARST` +
  `5` `DFF_ASET`).

## Faithfully Modeled RTL Quirks (Mechanically Witnessed)
- **M2 (`axi2Ahb_quirk_m2_ignores_wstrb`):** `WSTRB` is declared and completely ignored.
- **M5 (`axi2Ahb_quirk_m5_resp_full_drops_bvalid`):** `resp_fifo.full` is unconnected; a 2nd
  write completing while `BVALID && !BREADY` silently drops its response. Provably unreachable
  under `axil_cdc`'s 1-outstanding protocol (`axi2Ahb_single_write_txn`).
- **M6 (`axi2Ahb_quirk_m6_cmd_pop_clears_err`):** `cmd_fifo` pops on `ahb_finish` (address phase)
  before `wr_fifo`/`rd_fifo` sample `cmd_err`/`cmd_id` on `ahb_last` (data phase).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. Port & State Schemas (`quartz_struct!`, `2,428` FF Exact) -/

-- Generic 31-slot + 1-output-reg `prgen_fifo #(w, 32)` state (`74 + 31*w`? = `w + 42 + 31*w` FF).
quartz_struct! PrgenFifo32State where
  dout      : BitVec 32
  doutEmpty : BitVec 1
  ptrIn     : BitVec 5
  ptrOut    : BitVec 5
  fullMask  : BitVec 31
  fifo      : QVec (BitVec 32) 31

quartz_struct! PrgenFifo38State where
  dout      : BitVec 38
  doutEmpty : BitVec 1
  ptrIn     : BitVec 5
  ptrOut    : BitVec 5
  fullMask  : BitVec 31
  fifo      : QVec (BitVec 38) 31

-- `axi2ahb_cmd` state (`46` FF: `44` ARST + `2` ASET).
quartz_struct! Axi2AhbCmdState where
  read     : BitVec 1
  cmdEmpty : BitVec 1
  cmdId    : BitVec 4
  cmdAddr  : BitVec 32
  cmdLen   : BitVec 4
  cmdSize  : BitVec 2
  cmdRead  : BitVec 1
  cmdErr   : BitVec 1

-- `axi2ahb_ctrl` state (`47` FF: all `47` ARST).
quartz_struct! Axi2AhbCtrlState where
  cmdCounter : BitVec 5
  rdataPhase : BitVec 1
  wdataPhase : BitVec 1
  htrans     : BitVec 2
  hburst     : BitVec 3
  hsize      : BitVec 2
  hwrite     : BitVec 1
  haddr      : BitVec 32

-- `axi2ahb_wr_fifo` state (`1,074` FF: `992` DFF + `80` ARST + `2` ASET).
quartz_struct! Axi2AhbWrFifoState where
  burstCnt  : BitVec 2
  dataFifo  : PrgenFifo32State
  respEmpty : BitVec 1
  brespHi   : BitVec 1
  bid       : BitVec 4

-- `axi2ahb_rd_fifo` state (`1,261` FF: `1,178` DFF + `82` ARST + `1` ASET).
quartz_struct! Axi2AhbRdFifoState where
  rvalid   : BitVec 1
  burstCnt : BitVec 2
  dataFifo : PrgenFifo38State

-- Complete `axi2ahb` state (`2,428` FF exact).
quartz_struct! Axi2AhbState where
  cmd  : Axi2AhbCmdState
  ctrl : Axi2AhbCtrlState
  wr   : Axi2AhbWrFifoState
  rd   : Axi2AhbRdFifoState

-- Top-level non-clock inputs of `axi2ahb.v` (`165` bits; `+ clk = 166` PI bits in `axi2ahb_gl.v`).
quartz_struct! Axi2AhbIn where
  rst     : BitVec 1
  awid    : BitVec 4
  awaddr  : BitVec 32
  awlen   : BitVec 4
  awsize  : BitVec 2
  awvalid : BitVec 1
  wid     : BitVec 4
  wdata   : BitVec 32
  wstrb   : BitVec 4
  wlast   : BitVec 1
  wvalid  : BitVec 1
  bready  : BitVec 1
  arid    : BitVec 4
  araddr  : BitVec 32
  arlen   : BitVec 4
  arsize  : BitVec 2
  arvalid : BitVec 1
  rready  : BitVec 1
  hrdata  : BitVec 32
  hready  : BitVec 1
  hresp   : BitVec 1

-- Top-level outputs of `axi2ahb.v` (`122` PO bits exact matching `axi2ahb_gl.v`).
quartz_struct! Axi2AhbOut where
  awready : BitVec 1
  wready  : BitVec 1
  bid     : BitVec 4
  bresp   : BitVec 2
  bvalid  : BitVec 1
  arready : BitVec 1
  rid     : BitVec 4
  rdata   : BitVec 32
  rresp   : BitVec 2
  rlast   : BitVec 1
  rvalid  : BitVec 1
  haddr   : BitVec 32
  hburst  : BitVec 3
  hsize   : BitVec 2
  htrans  : BitVec 2
  hwrite  : BitVec 1
  hwdata  : BitVec 32

-- Sub-kernel I/O bundles for modular `use` (`bindQFns`) decomposition.
quartz_struct! PrgenFifo32In where
  rst  : BitVec 1
  push : BitVec 1
  pop  : BitVec 1
  din  : BitVec 32

quartz_struct! PrgenFifo38In where
  rst  : BitVec 1
  push : BitVec 1
  pop  : BitVec 1
  din  : BitVec 38

quartz_struct! Axi2AhbCmdIn where
  rst       : BitVec 1
  awid      : BitVec 4
  awaddr    : BitVec 32
  awlen     : BitVec 4
  awsize    : BitVec 2
  awvalid   : BitVec 1
  arid      : BitVec 4
  araddr    : BitVec 32
  arlen     : BitVec 4
  arsize    : BitVec 2
  arvalid   : BitVec 1
  ahbFinish : BitVec 1

quartz_struct! Axi2AhbCtrlIn where
  rst        : BitVec 1
  hready     : BitVec 1
  rdataReady : BitVec 1
  wdataReady : BitVec 1
  cmdEmpty   : BitVec 1
  cmdRead    : BitVec 1
  cmdAddr    : BitVec 32
  cmdLen     : BitVec 4
  cmdSize    : BitVec 2

quartz_struct! Axi2AhbWrFifoIn where
  rst        : BitVec 1
  wid        : BitVec 4
  wdata      : BitVec 32
  wlast      : BitVec 1
  wvalid     : BitVec 1
  bready     : BitVec 1
  hready     : BitVec 1
  hresp      : BitVec 1
  cmdErr     : BitVec 1
  wdataPhase : BitVec 1
  dataLast   : BitVec 1

quartz_struct! Axi2AhbRdFifoIn where
  rst        : BitVec 1
  rready     : BitVec 1
  hrdata     : BitVec 32
  hready     : BitVec 1
  hresp      : BitVec 1
  cmdId      : BitVec 4
  cmdErr     : BitVec 1
  rdataPhase : BitVec 1
  dataLast   : BitVec 1

/-! ## 2. Modular Quartz Sub-Kernels (`qPrgenFifo*`, `Cmd`, `Ctrl`, `WrFifo`, `RdFifo`) -/

/-- Next-state kernel for `prgen_fifo #(32, 32)` (`1,066` FF). -/
@[expose] def qPrgenFifo32Next :
    QCombModule (.pair PrgenFifo32State.qtype PrgenFifo32In.qtype) PrgenFifo32State.qtype :=
  mkCombE "prgen_fifo_32_32_next" fun arg =>
    (quartz|
      let (st, inp) := arg
      let fifoEmpty := st.fullMask == 0#31
      let regPush   := inp.push && fifoEmpty && (st.doutEmpty || inp.pop)
      let regPop    := inp.pop && fifoEmpty
      let fifoPush  := inp.push && !regPush
      let fifoPop   := inp.pop && !regPop
      -- Yosys `memory_map` priority-mux fallthrough maps unreachable `ptrOut = 31` to slot `30`.
      let rdIdx     := if st.ptrOut == 31#5 then 30#5 else st.ptrOut
      let doutNext :=
        if inp.rst then 0#32
        else if regPush then inp.din
        else if regPop then 0#32
        else if fifoPop then st.fifo[rdIdx]
        else st.dout
      let doutEmptyNext :=
        if inp.rst then 1#1
        else if regPush then 0#1
        else if regPop then 1#1
        else if fifoPop then 0#1
        else st.doutEmpty
      let ptrInNext :=
        if inp.rst then 0#5
        else if fifoPush then (if st.ptrIn == 30#5 then 0#5 else st.ptrIn + 1#5)
        else st.ptrIn
      let ptrOutNext :=
        if inp.rst then 0#5
        else if fifoPop then (if st.ptrOut == 30#5 then 0#5 else st.ptrOut + 1#5)
        else st.ptrOut
      -- Unreset storage array (`prgen_fifo.v:114-116`)
      let fifoNext := if fifoPush then st.fifo[st.ptrIn := inp.din] else st.fifo
      let maskIn   := if fifoPush then (1#31 <<< zext(31, st.ptrIn)) else 0#31
      let maskOut  := if fifoPop then (1#31 <<< zext(31, st.ptrOut)) else 0#31
      let fullMaskNext :=
        if inp.rst then 0#31
        else if fifoPush || fifoPop then ((st.fullMask &&& ~~~maskOut) ||| maskIn)
        else st.fullMask
      { dout := doutNext, doutEmpty := doutEmptyNext
      , ptrIn := ptrInNext, ptrOut := ptrOutNext
      , fullMask := fullMaskNext, fifo := fifoNext : PrgenFifo32State })

/-- Next-state kernel for `prgen_fifo #(38, 32)` (`1,258` FF). -/
@[expose] def qPrgenFifo38Next :
    QCombModule (.pair PrgenFifo38State.qtype PrgenFifo38In.qtype) PrgenFifo38State.qtype :=
  mkCombE "prgen_fifo_38_32_next" fun arg =>
    (quartz|
      let (st, inp) := arg
      let fifoEmpty := st.fullMask == 0#31
      let regPush   := inp.push && fifoEmpty && (st.doutEmpty || inp.pop)
      let regPop    := inp.pop && fifoEmpty
      let fifoPush  := inp.push && !regPush
      let fifoPop   := inp.pop && !regPop
      let rdIdx     := if st.ptrOut == 31#5 then 30#5 else st.ptrOut
      let doutNext :=
        if inp.rst then 0#38
        else if regPush then inp.din
        else if regPop then 0#38
        else if fifoPop then st.fifo[rdIdx]
        else st.dout
      let doutEmptyNext :=
        if inp.rst then 1#1
        else if regPush then 0#1
        else if regPop then 1#1
        else if fifoPop then 0#1
        else st.doutEmpty
      let ptrInNext :=
        if inp.rst then 0#5
        else if fifoPush then (if st.ptrIn == 30#5 then 0#5 else st.ptrIn + 1#5)
        else st.ptrIn
      let ptrOutNext :=
        if inp.rst then 0#5
        else if fifoPop then (if st.ptrOut == 30#5 then 0#5 else st.ptrOut + 1#5)
        else st.ptrOut
      let fifoNext := if fifoPush then st.fifo[st.ptrIn := inp.din] else st.fifo
      let maskIn   := if fifoPush then (1#31 <<< zext(31, st.ptrIn)) else 0#31
      let maskOut  := if fifoPop then (1#31 <<< zext(31, st.ptrOut)) else 0#31
      let fullMaskNext :=
        if inp.rst then 0#31
        else if fifoPush || fifoPop then ((st.fullMask &&& ~~~maskOut) ||| maskIn)
        else st.fullMask
      { dout := doutNext, doutEmpty := doutEmptyNext
      , ptrIn := ptrInNext, ptrOut := ptrOutNext
      , fullMask := fullMaskNext, fifo := fifoNext : PrgenFifo38State })

/-- Next-state kernel for `axi2ahb_cmd` (`46` FF). -/
@[expose] def qAxi2AhbCmdNext :
    QCombModule (.pair Axi2AhbCmdState.qtype Axi2AhbCmdIn.qtype) Axi2AhbCmdState.qtype :=
  mkCombE "axi2ahb_cmd_next" fun arg =>
    (quartz|
      let (st, inp) := arg
      let arReady := st.cmdEmpty && st.read
      let awReady := st.cmdEmpty && !st.read
      let wack    := inp.awvalid && awReady
      let rack    := inp.arvalid && arReady
      let readNext :=
        if inp.rst then 1#1
        else if inp.awvalid && (rack || !inp.arvalid) then 0#1
        else if inp.arvalid && (wack || !inp.awvalid) then 1#1
        else st.read
      let aId    := if st.read then inp.arid    else inp.awid
      let aAddr  := if st.read then inp.araddr  else inp.awaddr
      let aLen   := if st.read then inp.arlen   else inp.awlen
      let aSize  := if st.read then inp.arsize  else inp.awsize
      let aValid := if st.read then inp.arvalid else inp.awvalid
      let aReady := if st.read then arReady     else awReady
      let lenBad := (aLen != 0#4) && (aLen != 3#4) && (aLen != 7#4) && (aLen != 15#4)
      let alBad  :=
        ((aSize == 1#2) && (aAddr[0:0] != 0#1)) ||
        ((aSize == 2#2) && (aAddr[1:0] != 0#2)) ||
        ((aSize == 3#2) && (aAddr[2:0] != 0#3))
      let err     := lenBad || alBad
      let cmdPush := aValid && aReady
      let cmdPop  := inp.ahbFinish
      let regPush := cmdPush && (st.cmdEmpty || cmdPop)
      let regPop  := cmdPop
      { read     := readNext
      , cmdEmpty :=
          if inp.rst then 1#1 else if regPush then 0#1 else if regPop then 1#1 else st.cmdEmpty
      , cmdId :=
          if inp.rst then 0#4 else if regPush then aId else if regPop then 0#4 else st.cmdId
      , cmdAddr :=
          if inp.rst then 0#32 else if regPush then aAddr else if regPop then 0#32 else st.cmdAddr
      , cmdLen :=
          if inp.rst then 0#4 else if regPush then aLen else if regPop then 0#4 else st.cmdLen
      , cmdSize :=
          if inp.rst then 0#2 else if regPush then aSize else if regPop then 0#2 else st.cmdSize
      , cmdRead :=
          if inp.rst then 0#1 else if regPush then st.read else if regPop then 0#1 else st.cmdRead
      , cmdErr :=
          if inp.rst then 0#1 else if regPush then err else if regPop then 0#1 else st.cmdErr
        : Axi2AhbCmdState })

/-- Next-state kernel for `axi2ahb_ctrl` (`47` FF). -/
@[expose] def qAxi2AhbCtrlNext :
    QCombModule (.pair Axi2AhbCtrlState.qtype Axi2AhbCtrlIn.qtype) Axi2AhbCtrlState.qtype :=
  mkCombE "axi2ahb_ctrl_next" fun arg =>
    (quartz|
      let (st, inp) := arg
      let dataReady  := if inp.cmdRead then inp.rdataReady else inp.wdataReady
      let dataPhase  := st.wdataPhase || st.rdataPhase
      let ahbIdle    := st.htrans == 0#2
      let ahbAck     := st.htrans[1:1] && inp.hready
      let ahbLast    := st.cmdCounter == zext(5, inp.cmdLen)
      let ahbAckLast := ahbLast && ahbAck
      let ahbStart   := !inp.cmdEmpty && dataReady && ahbIdle && (inp.hready || !dataPhase)
      let dataLast   := inp.hready && (ahbIdle || (st.htrans == 2#2))
      let stepAmt    :=
        if st.hsize == 0#2 then 1#32
        else if st.hsize == 1#2 then 2#32
        else if st.hsize == 2#2 then 4#32
        else 8#32
      let hburstNext :=
        if inp.rst then 0#3
        else if ahbStart && (inp.cmdLen == 0#4) then 0#3
        else if ahbStart && (inp.cmdLen == 3#4) then 3#3
        else if ahbStart && (inp.cmdLen == 7#4) then 5#3
        else if ahbStart && (inp.cmdLen == 15#4) then 7#3
        else st.hburst
      { cmdCounter :=
          if inp.rst then 0#5
          else if ahbAckLast then 0#5
          else if ahbAck then st.cmdCounter + 1#5
          else st.cmdCounter
      , rdataPhase :=
          if inp.rst then 0#1
          else if ahbAck && !st.hwrite then 1#1
          else if dataLast then 0#1
          else st.rdataPhase
      , wdataPhase :=
          if inp.rst then 0#1
          else if ahbAck && st.hwrite then 1#1
          else if dataLast then 0#1
          else st.wdataPhase
      , htrans :=
          if inp.rst then 0#2
          else if ahbStart then 2#2
          else if ahbAckLast then 0#2
          else if ahbAck then 3#2
          else st.htrans
      , hburst := hburstNext
      , hsize  := if inp.rst then 0#2 else if ahbStart then inp.cmdSize else st.hsize
      , hwrite := if inp.rst then 0#1 else if ahbStart then !inp.cmdRead else st.hwrite
      , haddr  :=
          if inp.rst then 0#32
          else if ahbStart then inp.cmdAddr
          else if ahbAckLast then 0#32
          else if ahbAck then st.haddr + stepAmt
          else st.haddr
        : Axi2AhbCtrlState })

/-- Next-state kernel for `axi2ahb_wr_fifo` (`1,074` FF). -/
@[expose] def qAxi2AhbWrFifoNext :
    QCombModule (.pair Axi2AhbWrFifoState.qtype Axi2AhbWrFifoIn.qtype)
      Axi2AhbWrFifoState.qtype where
  name := "axi2ahb_wr_fifo_next"
  body := fun _ _ =>
    (quartz|
      use fifoStep := qPrgenFifo32Next
      fn step_wr_fifo (arg : .pair Axi2AhbWrFifoState.qtype Axi2AhbWrFifoIn.qtype) :
          Axi2AhbWrFifoState.qtype :=
        let (st, inp) := arg
        let dataFull   := st.dataFifo.fullMask == 0x7FFFFFFF#31
        let burstFull  := st.burstCnt == 3#2
        let wready     := !dataFull && !burstFull
        let dataPush   := inp.wvalid && wready
        let dataPop    := inp.wdataPhase && inp.hready
        let axiLast    := inp.wvalid && wready && inp.wlast
        let ahbLast    := inp.wdataPhase && inp.dataLast
        let burstNext  :=
          if inp.rst then 0#2
          else if axiLast || ahbLast then
            (st.burstCnt + zext(2, axiLast) - zext(2, ahbLast))
          else st.burstCnt
        let dfIn : PrgenFifo32In :=
          { rst := inp.rst, push := dataPush, pop := dataPop, din := inp.wdata }
        let dfNext     := fifoStep((st.dataFifo, dfIn))
        let bvalid     := !st.respEmpty
        let respPush   := ahbLast
        let respPop    := bvalid && inp.bready
        -- Note M5: `respFull = !st.respEmpty` is NOT backpressured; `respPush` drops if full!
        let respRegPush := respPush && (st.respEmpty || respPop)
        let cmdRespHi   := inp.cmdErr || inp.hresp
        { burstCnt  := burstNext
        , dataFifo  := dfNext
        , respEmpty :=
            if inp.rst then 1#1 else if respRegPush then 0#1
            else if respPop then 1#1 else st.respEmpty
        , brespHi   :=
            if inp.rst then 0#1 else if respRegPush then cmdRespHi
            else if respPop then 0#1 else st.brespHi
        , bid       :=
            if inp.rst then 0#4 else if respRegPush then inp.wid
            else if respPop then 0#4 else st.bid
          : Axi2AhbWrFifoState })

/-- Next-state kernel for `axi2ahb_rd_fifo` (`1,261` FF). -/
@[expose] def qAxi2AhbRdFifoNext :
    QCombModule (.pair Axi2AhbRdFifoState.qtype Axi2AhbRdFifoIn.qtype)
      Axi2AhbRdFifoState.qtype where
  name := "axi2ahb_rd_fifo_next"
  body := fun _ _ =>
    (quartz|
      use fifoStep := qPrgenFifo38Next
      fn step_rd_fifo (arg : .pair Axi2AhbRdFifoState.qtype Axi2AhbRdFifoIn.qtype) :
          Axi2AhbRdFifoState.qtype :=
        let (st, inp) := arg
        let dataPush  := inp.rdataPhase && inp.hready
        let dataPop   := st.rvalid && inp.rready
        let rlast     := st.dataFifo.dout[0:0]
        let axiLast   := st.rvalid && inp.rready && rlast
        let ahbLast   := inp.rdataPhase && inp.dataLast
        let cmdRespHi := inp.cmdErr || inp.hresp
        let lo2       := cmdRespHi ++ ahbLast
        let lo6       := inp.cmdId ++ lo2
        let din38     := inp.hrdata ++ lo6
        let dfIn : PrgenFifo38In :=
          { rst := inp.rst, push := dataPush, pop := dataPop, din := din38 }
        let dfNext    := fifoStep((st.dataFifo, dfIn))
        let burstNext :=
          if inp.rst then 0#2
          else if axiLast || ahbLast then
            (st.burstCnt - zext(2, axiLast) + zext(2, ahbLast))
          else st.burstCnt
        let rvalidNext :=
          if inp.rst then 0#1
          else if axiLast then 0#1
          else if st.burstCnt != 0#2 then 1#1
          else 0#1
        { rvalid := rvalidNext, burstCnt := burstNext, dataFifo := dfNext : Axi2AhbRdFifoState })

/-- Top-level sequential Quartz module for `axi2ahb` (`2,428` FF exact). -/
@[expose] def axi2AhbStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair Axi2AhbState.qtype Axi2AhbIn.qtype)
                (.pair Axi2AhbState.qtype Axi2AhbOut.qtype) :=
  (quartz|
    use cmdStep  := qAxi2AhbCmdNext
    use ctrlStep := qAxi2AhbCtrlNext
    use wrStep   := qAxi2AhbWrFifoNext
    use rdStep   := qAxi2AhbRdFifoNext
    fn step_axi2ahb (arg : .pair Axi2AhbState.qtype Axi2AhbIn.qtype) :
        .pair Axi2AhbState.qtype Axi2AhbOut.qtype :=
      let (st, inp) := arg
      -- Shared combinational wires matching `axi2ahb.v:101-231`
      let arReady    := st.cmd.cmdEmpty && st.cmd.read
      let awReady    := st.cmd.cmdEmpty && !st.cmd.read
      let wrDataFull := st.wr.dataFifo.fullMask == 0x7FFFFFFF#31
      let wrBFull    := st.wr.burstCnt == 3#2
      let wready     := !wrDataFull && !wrBFull
      let wdataReady := st.wr.burstCnt != 0#2
      let rdataReady := st.rd.burstCnt < 2#2
      let ahbIdle    := st.ctrl.htrans == 0#2
      let ahbAck     := st.ctrl.htrans[1:1] && inp.hready
      let ahbLast    := st.ctrl.cmdCounter == zext(5, st.cmd.cmdLen)
      let ahbFinish  := ahbLast && ahbAck
      let dataLast   := inp.hready && (ahbIdle || (st.ctrl.htrans == 2#2))
      -- Pure Moore outputs
      let rdDout     := st.rd.dataFifo.dout
      let out : Axi2AhbOut :=
        { awready := awReady
        , wready  := wready
        , bid     := st.wr.bid
        , bresp   := st.wr.brespHi ++ 0#1
        , bvalid  := !st.wr.respEmpty
        , arready := arReady
        , rid     := rdDout[5:2]
        , rdata   := rdDout[37:6]
        , rresp   := rdDout[1:1] ++ 0#1
        , rlast   := rdDout[0:0]
        , rvalid  := st.rd.rvalid
        , haddr   := st.ctrl.haddr
        , hburst  := st.ctrl.hburst
        , hsize   := st.ctrl.hsize
        , htrans  := st.ctrl.htrans
        , hwrite  := st.ctrl.hwrite
        , hwdata  := st.wr.dataFifo.dout }
      let cmdIn : Axi2AhbCmdIn :=
        { rst := inp.rst, awid := inp.awid, awaddr := inp.awaddr, awlen := inp.awlen
        , awsize := inp.awsize, awvalid := inp.awvalid, arid := inp.arid, araddr := inp.araddr
        , arlen := inp.arlen, arsize := inp.arsize, arvalid := inp.arvalid
        , ahbFinish := ahbFinish }
      let ctrlIn : Axi2AhbCtrlIn :=
        { rst := inp.rst, hready := inp.hready, rdataReady := rdataReady, wdataReady := wdataReady
        , cmdEmpty := st.cmd.cmdEmpty, cmdRead := st.cmd.cmdRead, cmdAddr := st.cmd.cmdAddr
        , cmdLen := st.cmd.cmdLen, cmdSize := st.cmd.cmdSize }
      let wrIn : Axi2AhbWrFifoIn :=
        { rst := inp.rst, wid := inp.wid, wdata := inp.wdata, wlast := inp.wlast
        , wvalid := inp.wvalid, bready := inp.bready, hready := inp.hready, hresp := inp.hresp
        , cmdErr := st.cmd.cmdErr, wdataPhase := st.ctrl.wdataPhase, dataLast := dataLast }
      let rdIn : Axi2AhbRdFifoIn :=
        { rst := inp.rst, rready := inp.rready, hrdata := inp.hrdata, hready := inp.hready
        , hresp := inp.hresp, cmdId := st.cmd.cmdId, cmdErr := st.cmd.cmdErr
        , rdataPhase := st.ctrl.rdataPhase, dataLast := dataLast }
      let cmdNext  := cmdStep((st.cmd, cmdIn))
      let ctrlNext := ctrlStep((st.ctrl, ctrlIn))
      let wrNext   := wrStep((st.wr, wrIn))
      let rdNext   := rdStep((st.rd, rdIn))
      ({ cmd := cmdNext, ctrl := ctrlNext, wr := wrNext, rd := rdNext : Axi2AhbState }, out))

/-- Canonical sequential Quartz module for `axi2ahb` (`2,428` FF exact). -/
@[expose] def qAxi2Ahb : QSeqModule Axi2AhbIn.qtype Axi2AhbState.qtype Axi2AhbOut.qtype :=
  mkSeq "axi2ahb" (fun {var fn} => axi2AhbStepFn var fn)

/-- Typed one-cycle step wrapper for `qAxi2Ahb`. -/
@[expose] def stepAxi2Ahb (st : Axi2AhbState) (inp : Axi2AhbIn) : Axi2AhbState × Axi2AhbOut :=
  let r := qAxi2Ahb.stepFn st.toQ inp.toQ
  (Axi2AhbState.ofQ r.1, Axi2AhbOut.ofQ r.2)

/-! ## 3. Exact Layout, Flop Count (`2,428` FF), and Modular `.Wf` Proofs (`<= std3`) -/

theorem axi2Ahb_layout_checks :
    PrgenFifo32State.qtype.size = 1066 ∧
    PrgenFifo38State.qtype.size = 1258 ∧
    Axi2AhbCmdState.qtype.size = 46 ∧
    Axi2AhbCtrlState.qtype.size = 47 ∧
    Axi2AhbWrFifoState.qtype.size = 1074 ∧
    Axi2AhbRdFifoState.qtype.size = 1261 ∧
    Axi2AhbState.qtype.size = 2428 ∧ Axi2AhbState.qtype.hasNoPadding = true ∧
    Axi2AhbState.qtype.wf = true ∧
    Axi2AhbIn.qtype.size = 165 ∧ Axi2AhbIn.qtype.hasNoPadding = true ∧
    Axi2AhbOut.qtype.size = 122 ∧ Axi2AhbOut.qtype.hasNoPadding = true := by
  decide

theorem qPrgenFifo32Next_wf : qPrgenFifo32Next.Wf := by
  intro var1 var2 fn1 fn2; dsimp only [qPrgenFifo32Next, mkCombE]; fast_quartz_wf

theorem qPrgenFifo38Next_wf : qPrgenFifo38Next.Wf := by
  intro var1 var2 fn1 fn2; dsimp only [qPrgenFifo38Next, mkCombE]; fast_quartz_wf

theorem qAxi2AhbCmdNext_wf : qAxi2AhbCmdNext.Wf := by
  intro var1 var2 fn1 fn2; dsimp only [qAxi2AhbCmdNext, mkCombE]; fast_quartz_wf

theorem qAxi2AhbCtrlNext_wf : qAxi2AhbCtrlNext.Wf := by
  intro var1 var2 fn1 fn2; dsimp only [qAxi2AhbCtrlNext, mkCombE]; fast_quartz_wf

theorem qAxi2AhbWrFifoNext_wf : qAxi2AhbWrFifoNext.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qAxi2AhbWrFifoNext]
  refine FastWf.QFnsRel.bindClosed qPrgenFifo32Next_wf fun _ _ => ?_
  fast_quartz_wf

theorem qAxi2AhbRdFifoNext_wf : qAxi2AhbRdFifoNext.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qAxi2AhbRdFifoNext]
  refine FastWf.QFnsRel.bindClosed qPrgenFifo38Next_wf fun _ _ => ?_
  fast_quartz_wf

theorem qAxi2Ahb_wf : qAxi2Ahb.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qAxi2Ahb, mkSeq, axi2AhbStepFn]
  refine FastWf.QFnsRel.bindClosed qAxi2AhbCmdNext_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxi2AhbCtrlNext_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxi2AhbWrFifoNext_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxi2AhbRdFifoNext_wf fun _ _ => ?_
  fast_quartz_wf

/-! ## 4. Clean Functional Specification & Exact Equivalence (`<= std3`) -/

/-- Pure Lean functional step of `prgen_fifo #(32, 32)` (when `fullMask = 0`, `fifo` untouched). -/
@[expose] def prgenFifo32Spec (st : PrgenFifo32State) (inp : PrgenFifo32In) : PrgenFifo32State :=
  let fifoEmpty := st.fullMask == 0#31
  let regPush   := (inp.push == 1#1) && fifoEmpty && ((st.doutEmpty == 1#1) || (inp.pop == 1#1))
  let regPop    := (inp.pop == 1#1) && fifoEmpty
  let fifoPush  := (inp.push == 1#1) && !regPush
  let fifoPop   := (inp.pop == 1#1) && !regPop
  let maskIn    := if fifoPush then (1#31 <<< (st.ptrIn.zeroExtend 31).toNat) else 0#31
  let maskOut   := if fifoPop then (1#31 <<< (st.ptrOut.zeroExtend 31).toNat) else 0#31
  let rdIdx     := if st.ptrOut == 31#5 then 30#5 else st.ptrOut
  { dout :=
      if inp.rst == 1#1 then 0#32
      else if regPush then inp.din
      else if regPop then 0#32
      else if fifoPop then st.fifo.getD 0#32 rdIdx.toNat
      else st.dout
  , doutEmpty :=
      if inp.rst == 1#1 then 1#1
      else if regPush then 0#1
      else if regPop then 1#1
      else if fifoPop then 0#1
      else st.doutEmpty
  , ptrIn :=
      if inp.rst == 1#1 then 0#5
      else if fifoPush then (if st.ptrIn == 30#5 then 0#5 else st.ptrIn + 1#5)
      else st.ptrIn
  , ptrOut :=
      if inp.rst == 1#1 then 0#5
      else if fifoPop then (if st.ptrOut == 30#5 then 0#5 else st.ptrOut + 1#5)
      else st.ptrOut
  , fullMask :=
      if inp.rst == 1#1 then 0#31
      else if fifoPush || fifoPop then ((st.fullMask &&& ~~~maskOut) ||| maskIn)
      else st.fullMask
  , fifo := if fifoPush then st.fifo.set st.ptrIn.toNat inp.din else st.fifo }

/-- Pure Lean functional step of `prgen_fifo #(38, 32)`. -/
@[expose] def prgenFifo38Spec (st : PrgenFifo38State) (inp : PrgenFifo38In) : PrgenFifo38State :=
  let fifoEmpty := st.fullMask == 0#31
  let regPush   := (inp.push == 1#1) && fifoEmpty && ((st.doutEmpty == 1#1) || (inp.pop == 1#1))
  let regPop    := (inp.pop == 1#1) && fifoEmpty
  let fifoPush  := (inp.push == 1#1) && !regPush
  let fifoPop   := (inp.pop == 1#1) && !regPop
  let maskIn    := if fifoPush then (1#31 <<< (st.ptrIn.zeroExtend 31).toNat) else 0#31
  let maskOut   := if fifoPop then (1#31 <<< (st.ptrOut.zeroExtend 31).toNat) else 0#31
  let rdIdx     := if st.ptrOut == 31#5 then 30#5 else st.ptrOut
  { dout :=
      if inp.rst == 1#1 then 0#38
      else if regPush then inp.din
      else if regPop then 0#38
      else if fifoPop then st.fifo.getD 0#38 rdIdx.toNat
      else st.dout
  , doutEmpty :=
      if inp.rst == 1#1 then 1#1
      else if regPush then 0#1
      else if regPop then 1#1
      else if fifoPop then 0#1
      else st.doutEmpty
  , ptrIn :=
      if inp.rst == 1#1 then 0#5
      else if fifoPush then (if st.ptrIn == 30#5 then 0#5 else st.ptrIn + 1#5)
      else st.ptrIn
  , ptrOut :=
      if inp.rst == 1#1 then 0#5
      else if fifoPop then (if st.ptrOut == 30#5 then 0#5 else st.ptrOut + 1#5)
      else st.ptrOut
  , fullMask :=
      if inp.rst == 1#1 then 0#31
      else if fifoPush || fifoPop then ((st.fullMask &&& ~~~maskOut) ||| maskIn)
      else st.fullMask
  , fifo := if fifoPush then st.fifo.set st.ptrIn.toNat inp.din else st.fifo }

/-- Pure Lean functional step of `axi2ahb_cmd`. -/
@[expose] def axi2AhbCmdSpec (st : Axi2AhbCmdState) (inp : Axi2AhbCmdIn) : Axi2AhbCmdState :=
  let rd      := st.read == 1#1
  let arReady := (st.cmdEmpty == 1#1) && rd
  let awReady := (st.cmdEmpty == 1#1) && !rd
  let wack    := (inp.awvalid == 1#1) && awReady
  let rack    := (inp.arvalid == 1#1) && arReady
  let readNext : BitVec 1 :=
    if inp.rst == 1#1 then 1#1
    else if (inp.awvalid == 1#1) && (rack || !(inp.arvalid == 1#1)) then 0#1
    else if (inp.arvalid == 1#1) && (wack || !(inp.awvalid == 1#1)) then 1#1
    else st.read
  let aId    := if rd then inp.arid    else inp.awid
  let aAddr  := if rd then inp.araddr  else inp.awaddr
  let aLen   := if rd then inp.arlen   else inp.awlen
  let aSize  := if rd then inp.arsize  else inp.awsize
  let aValid := if rd then (inp.arvalid == 1#1) else (inp.awvalid == 1#1)
  let aReady := if rd then arReady else awReady
  let lenBad := (aLen != 0#4) && (aLen != 3#4) && (aLen != 7#4) && (aLen != 15#4)
  let alBad  :=
    ((aSize == 1#2) && (aAddr.extractLsb' 0 1 != 0#1)) ||
    ((aSize == 2#2) && (aAddr.extractLsb' 0 2 != 0#2)) ||
    ((aSize == 3#2) && (aAddr.extractLsb' 0 3 != 0#3))
  let err     := lenBad || alBad
  let cmdPush := aValid && aReady
  let cmdPop  := inp.ahbFinish == 1#1
  let regPush := cmdPush && ((st.cmdEmpty == 1#1) || cmdPop)
  { read     := readNext
  , cmdEmpty :=
      if inp.rst == 1#1 then 1#1 else if regPush then 0#1 else if cmdPop then 1#1 else st.cmdEmpty
  , cmdId :=
      if inp.rst == 1#1 then 0#4 else if regPush then aId else if cmdPop then 0#4 else st.cmdId
  , cmdAddr :=
      if inp.rst == 1#1 then 0#32 else if regPush then aAddr
      else if cmdPop then 0#32 else st.cmdAddr
  , cmdLen :=
      if inp.rst == 1#1 then 0#4 else if regPush then aLen else if cmdPop then 0#4 else st.cmdLen
  , cmdSize :=
      if inp.rst == 1#1 then 0#2 else if regPush then aSize else if cmdPop then 0#2 else st.cmdSize
  , cmdRead :=
      if inp.rst == 1#1 then 0#1 else if regPush then st.read
      else if cmdPop then 0#1 else st.cmdRead
  , cmdErr :=
      if inp.rst == 1#1 then 0#1 else if regPush then BitVec.ofBool err
      else if cmdPop then 0#1 else st.cmdErr }

/-- Pure Lean functional step of `axi2ahb_ctrl`. -/
@[expose] def axi2AhbCtrlSpec (st : Axi2AhbCtrlState) (inp : Axi2AhbCtrlIn) : Axi2AhbCtrlState :=
  let dataReady  := if inp.cmdRead == 1#1 then (inp.rdataReady == 1#1) else (inp.wdataReady == 1#1)
  let dataPhase  := (st.wdataPhase == 1#1) || (st.rdataPhase == 1#1)
  let ahbIdle    := st.htrans == 0#2
  let ahbAck     := (st.htrans.extractLsb' 1 1 == 1#1) && (inp.hready == 1#1)
  let ahbLast    := st.cmdCounter == inp.cmdLen.zeroExtend 5
  let ahbAckLast := ahbLast && ahbAck
  let ahbStart   :=
    !(inp.cmdEmpty == 1#1) && dataReady && ahbIdle && ((inp.hready == 1#1) || !dataPhase)
  let dataLast   := (inp.hready == 1#1) && (ahbIdle || (st.htrans == 2#2))
  let stepAmt : BitVec 32 :=
    if st.hsize == 0#2 then 1#32 else if st.hsize == 1#2 then 2#32
    else if st.hsize == 2#2 then 4#32 else 8#32
  { cmdCounter :=
      if inp.rst == 1#1 then 0#5 else if ahbAckLast then 0#5
      else if ahbAck then st.cmdCounter + 1#5 else st.cmdCounter
  , rdataPhase :=
      if inp.rst == 1#1 then 0#1 else if ahbAck && !(st.hwrite == 1#1) then 1#1
      else if dataLast then 0#1 else st.rdataPhase
  , wdataPhase :=
      if inp.rst == 1#1 then 0#1 else if ahbAck && (st.hwrite == 1#1) then 1#1
      else if dataLast then 0#1 else st.wdataPhase
  , htrans :=
      if inp.rst == 1#1 then 0#2 else if ahbStart then 2#2
      else if ahbAckLast then 0#2 else if ahbAck then 3#2 else st.htrans
  , hburst :=
      if inp.rst == 1#1 then 0#3
      else if ahbStart && (inp.cmdLen == 0#4) then 0#3
      else if ahbStart && (inp.cmdLen == 3#4) then 3#3
      else if ahbStart && (inp.cmdLen == 7#4) then 5#3
      else if ahbStart && (inp.cmdLen == 15#4) then 7#3
      else st.hburst
  , hsize  := if inp.rst == 1#1 then 0#2 else if ahbStart then inp.cmdSize else st.hsize
  , hwrite := if inp.rst == 1#1 then 0#1 else if ahbStart then ~~~inp.cmdRead else st.hwrite
  , haddr  :=
      if inp.rst == 1#1 then 0#32 else if ahbStart then inp.cmdAddr
      else if ahbAckLast then 0#32 else if ahbAck then st.haddr + stepAmt else st.haddr }

/-- Pure Lean functional step of `axi2ahb_wr_fifo`. -/
@[expose] def axi2AhbWrFifoSpec (st : Axi2AhbWrFifoState) (inp : Axi2AhbWrFifoIn) :
    Axi2AhbWrFifoState :=
  let dataFull    := st.dataFifo.fullMask == 0x7FFFFFFF#31
  let burstFull   := st.burstCnt == 3#2
  let wready      := !dataFull && !burstFull
  let dataPush    := (inp.wvalid == 1#1) && wready
  let dataPop     := (inp.wdataPhase == 1#1) && (inp.hready == 1#1)
  let axiLast     := (inp.wvalid == 1#1) && wready && (inp.wlast == 1#1)
  let ahbLast     := (inp.wdataPhase == 1#1) && (inp.dataLast == 1#1)
  let dfNext      := prgenFifo32Spec st.dataFifo
    { rst := inp.rst, push := BitVec.ofBool dataPush, pop := BitVec.ofBool dataPop
    , din := inp.wdata }
  let bvalid      := !(st.respEmpty == 1#1)
  let respPop     := bvalid && (inp.bready == 1#1)
  let respRegPush := ahbLast && ((st.respEmpty == 1#1) || respPop)
  let cmdRespHi   := inp.cmdErr ||| inp.hresp
  { burstCnt  :=
      if inp.rst == 1#1 then 0#2
      else if axiLast || ahbLast then
        st.burstCnt + (BitVec.ofBool axiLast).zeroExtend 2 - (BitVec.ofBool ahbLast).zeroExtend 2
      else st.burstCnt
  , dataFifo  := dfNext
  , respEmpty :=
      if inp.rst == 1#1 then 1#1 else if respRegPush then 0#1
      else if respPop then 1#1 else st.respEmpty
  , brespHi   :=
      if inp.rst == 1#1 then 0#1 else if respRegPush then cmdRespHi
      else if respPop then 0#1 else st.brespHi
  , bid       :=
      if inp.rst == 1#1 then 0#4 else if respRegPush then inp.wid
      else if respPop then 0#4 else st.bid }

/-- Pack `(hrdata, cmdId, cmdRespHi, ahbLast)` into a 38-bit `rd_fifo` word. -/
@[expose] def packRdFifoWord (hrdata : BitVec 32) (cmdId : BitVec 4)
    (cmdRespHi ahbLast : BitVec 1) : BitVec 38 :=
  hrdata ++ cmdId ++ cmdRespHi ++ ahbLast

/-- Pure Lean functional step of `axi2ahb_rd_fifo`. -/
@[expose] def axi2AhbRdFifoSpec (st : Axi2AhbRdFifoState) (inp : Axi2AhbRdFifoIn) :
    Axi2AhbRdFifoState :=
  let dataPush  := (inp.rdataPhase == 1#1) && (inp.hready == 1#1)
  let dataPop   := (st.rvalid == 1#1) && (inp.rready == 1#1)
  let rlast     := st.dataFifo.dout.extractLsb' 0 1 == 1#1
  let axiLast   := (st.rvalid == 1#1) && (inp.rready == 1#1) && rlast
  let ahbLast   := (inp.rdataPhase == 1#1) && (inp.dataLast == 1#1)
  let cmdRespHi := inp.cmdErr ||| inp.hresp
  let din38     := packRdFifoWord inp.hrdata inp.cmdId cmdRespHi (BitVec.ofBool ahbLast)
  let dfNext    := prgenFifo38Spec st.dataFifo
    { rst := inp.rst, push := BitVec.ofBool dataPush, pop := BitVec.ofBool dataPop, din := din38 }
  { rvalid :=
      if inp.rst == 1#1 then 0#1 else if axiLast then 0#1
      else if st.burstCnt != 0#2 then 1#1 else 0#1
  , burstCnt :=
      if inp.rst == 1#1 then 0#2
      else if axiLast || ahbLast then
        st.burstCnt - (BitVec.ofBool axiLast).zeroExtend 2 + (BitVec.ofBool ahbLast).zeroExtend 2
      else st.burstCnt
  , dataFifo := dfNext }

/-- Pure Lean Moore output of `axi2ahb`. -/
@[expose] def axi2AhbOutSpec (st : Axi2AhbState) : Axi2AhbOut :=
  let rdDout := st.rd.dataFifo.dout
  { awready := st.cmd.cmdEmpty &&& ~~~st.cmd.read
  , wready  :=
      BitVec.ofBool (!(st.wr.dataFifo.fullMask == 0x7FFFFFFF#31) && !(st.wr.burstCnt == 3#2))
  , bid     := st.wr.bid
  , bresp   := (st.wr.brespHi ++ 0#1).cast (by decide)
  , bvalid  := ~~~st.wr.respEmpty
  , arready := st.cmd.cmdEmpty &&& st.cmd.read
  , rid     := rdDout.extractLsb' 2 4
  , rdata   := rdDout.extractLsb' 6 32
  , rresp   := (rdDout.extractLsb' 1 1 ++ 0#1).cast (by decide)
  , rlast   := rdDout.extractLsb' 0 1
  , rvalid  := st.rd.rvalid
  , haddr   := st.ctrl.haddr
  , hburst  := st.ctrl.hburst
  , hsize   := st.ctrl.hsize
  , htrans  := st.ctrl.htrans
  , hwrite  := st.ctrl.hwrite
  , hwdata  := st.wr.dataFifo.dout }

/-- Pure Lean functional step of `axi2ahb`, proved bit-identical to `stepAxi2Ahb`. -/
@[expose] def axi2AhbSpecStep (st : Axi2AhbState) (inp : Axi2AhbIn) : Axi2AhbState × Axi2AhbOut :=
  let wdataReady := BitVec.ofBool (st.wr.burstCnt != 0#2)
  let rdataReady := BitVec.ofBool (st.rd.burstCnt.ult 2#2)
  let ahbIdle    := st.ctrl.htrans == 0#2
  let ahbAck     := (st.ctrl.htrans.extractLsb' 1 1 == 1#1) && (inp.hready == 1#1)
  let ahbLast    := st.ctrl.cmdCounter == st.cmd.cmdLen.zeroExtend 5
  let ahbFinish  := BitVec.ofBool (ahbLast && ahbAck)
  let dataLast   := BitVec.ofBool ((inp.hready == 1#1) && (ahbIdle || (st.ctrl.htrans == 2#2)))
  let cmdNext := axi2AhbCmdSpec st.cmd
    { rst := inp.rst, awid := inp.awid, awaddr := inp.awaddr, awlen := inp.awlen
    , awsize := inp.awsize, awvalid := inp.awvalid, arid := inp.arid, araddr := inp.araddr
    , arlen := inp.arlen, arsize := inp.arsize, arvalid := inp.arvalid, ahbFinish := ahbFinish }
  let ctrlNext := axi2AhbCtrlSpec st.ctrl
    { rst := inp.rst, hready := inp.hready, rdataReady := rdataReady, wdataReady := wdataReady
    , cmdEmpty := st.cmd.cmdEmpty, cmdRead := st.cmd.cmdRead, cmdAddr := st.cmd.cmdAddr
    , cmdLen := st.cmd.cmdLen, cmdSize := st.cmd.cmdSize }
  let wrNext := axi2AhbWrFifoSpec st.wr
    { rst := inp.rst, wid := inp.wid, wdata := inp.wdata, wlast := inp.wlast
    , wvalid := inp.wvalid, bready := inp.bready, hready := inp.hready, hresp := inp.hresp
    , cmdErr := st.cmd.cmdErr, wdataPhase := st.ctrl.wdataPhase, dataLast := dataLast }
  let rdNext := axi2AhbRdFifoSpec st.rd
    { rst := inp.rst, rready := inp.rready, hrdata := inp.hrdata, hready := inp.hready
    , hresp := inp.hresp, cmdId := st.cmd.cmdId, cmdErr := st.cmd.cmdErr
    , rdataPhase := st.ctrl.rdataPhase, dataLast := dataLast }
  ({ cmd := cmdNext, ctrl := ctrlNext, wr := wrNext, rd := rdNext }, axi2AhbOutSpec st)

-- Shared 1-bit Boolean normalization lemmas (private, zero pub .eq_def impact)
private theorem bv1_ne0_eq1 (x : BitVec 1) : (x != 0#1) = (x == 1#1) := by revert x; decide
private theorem bv1_eq0_eq_not (x : BitVec 1) : (x == 0#1) = !(x == 1#1) := by revert x; decide
private theorem bv1_and_eq1 (a b : BitVec 1) :
    ((a &&& b) == 1#1) = ((a == 1#1) && (b == 1#1)) := by revert a b; decide
private theorem bv1_or_eq1 (a b : BitVec 1) :
    ((a ||| b) == 1#1) = ((a == 1#1) || (b == 1#1)) := by revert a b; decide
private theorem bv1_ofBool_eq1 (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl
private theorem bv1_ofBool_eq0 (b : Bool) : (BitVec.ofBool b == 0#1) = !b := by cases b <;> rfl
private theorem bv1_not_ofBool (b : Bool) : ~~~(BitVec.ofBool b) = BitVec.ofBool (!b) := by
  cases b <;> rfl
private theorem bv1_ofBool_eq1_id (x : BitVec 1) : BitVec.ofBool (x == 1#1) = x := by
  revert x; decide
private theorem bv1_and_ofBool_eq (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a == 1#1) && (b == 1#1)) := by revert a b; decide
private theorem bv1_or_ofBool_eq (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a == 1#1) || (b == 1#1)) := by revert a b; decide
private theorem bv1_not_to_ofBool (x : BitVec 1) : ~~~x = BitVec.ofBool !(x == 1#1) := by
  revert x; decide
private theorem bv2_ne0 (x : BitVec 2) : (x != 0#2) = !(x == 0#2) := by revert x; decide
private theorem bv4_ne (a b : BitVec 4) : (a != b) = !(a == b) := by simp [bne]
private theorem bv3_ne0 (x : BitVec 3) : (x != 0#3) = !(x == 0#3) := by revert x; decide
private theorem bv5_shl_eq (p : BitVec 5) :
    (1#31 <<< p.zeroExtend 31) = (1#31 <<< (p.zeroExtend 31).toNat) := rfl
private theorem qvecMap_id_eq {α : Type} : {n : Nat} → (v : QVec α n) → QVec.qvecMap id v = v
  | 0, .nil => rfl
  | _ + 1, .cons _ tl => congrArg (QVec.cons _) (qvecMap_id_eq tl)

private theorem prgenFifo32_eq_spec (st : PrgenFifo32State) (inp : PrgenFifo32In) :
    PrgenFifo32State.ofQ (qPrgenFifo32Next.eval (st.toQ, inp.toQ)) = prgenFifo32Spec st inp := by
  cases st; cases inp
  dsimp only [QCombModule.eval, qPrgenFifo32Next, mkCombE, prgenFifo32Spec,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct,
    PrgenFifo32State.qtype, PrgenFifo32In.qtype,
    PrgenFifo32State.toQ, PrgenFifo32In.toQ, PrgenFifo32State.ofQ, QVec.set]
  simp only [bv1_ne0_eq1, bv1_eq0_eq_not, bv1_and_eq1, bv1_or_eq1, bv1_ofBool_eq1,
    Bool.and_assoc, Bool.not_and]

private theorem prgenFifo38_eq_spec (st : PrgenFifo38State) (inp : PrgenFifo38In) :
    PrgenFifo38State.ofQ (qPrgenFifo38Next.eval (st.toQ, inp.toQ)) = prgenFifo38Spec st inp := by
  cases st; cases inp
  dsimp only [QCombModule.eval, qPrgenFifo38Next, mkCombE, prgenFifo38Spec,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct,
    PrgenFifo38State.qtype, PrgenFifo38In.qtype,
    PrgenFifo38State.toQ, PrgenFifo38In.toQ, PrgenFifo38State.ofQ, QVec.set]
  simp only [bv1_ne0_eq1, bv1_eq0_eq_not, bv1_and_eq1, bv1_or_eq1, bv1_ofBool_eq1,
    Bool.and_assoc, Bool.not_and]

private theorem axi2AhbCmd_eq_spec (st : Axi2AhbCmdState) (inp : Axi2AhbCmdIn) :
    Axi2AhbCmdState.ofQ (qAxi2AhbCmdNext.eval (st.toQ, inp.toQ)) = axi2AhbCmdSpec st inp := by
  cases st; cases inp
  dsimp only [QCombModule.eval, qAxi2AhbCmdNext, mkCombE, axi2AhbCmdSpec,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Axi2AhbCmdState.qtype, Axi2AhbCmdIn.qtype,
    Axi2AhbCmdState.toQ, Axi2AhbCmdIn.toQ, Axi2AhbCmdState.ofQ]
  simp only [bv1_ne0_eq1, bv1_eq0_eq_not, bv1_and_eq1, bv1_or_eq1, bv1_ofBool_eq1,
    bv2_ne0, bv3_ne0, bv4_ne, Bool.and_assoc, Bool.or_assoc]
  rename_i read cmdEmpty cmdId cmdAddr cmdLen cmdSize cmdRead cmdErr
    rst awid awaddr awlen awsize awvalid arid araddr arlen arsize arvalid ahbFinish
  cases hR : (read == 1#1) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
  · simp only [bv1_and_ofBool_eq, bv1_or_ofBool_eq, bv1_ofBool_eq1, Bool.and_true, Bool.and_false,
      Bool.false_or, Bool.not_not]
  · simp only [bv1_and_ofBool_eq, bv1_or_ofBool_eq, bv1_ofBool_eq1, hR, Bool.and_true,
      Bool.and_false, Bool.false_or, Bool.not_not]

private theorem axi2AhbCtrl_eq_spec (st : Axi2AhbCtrlState) (inp : Axi2AhbCtrlIn) :
    Axi2AhbCtrlState.ofQ (qAxi2AhbCtrlNext.eval (st.toQ, inp.toQ)) = axi2AhbCtrlSpec st inp := by
  cases st; cases inp
  dsimp only [QCombModule.eval, qAxi2AhbCtrlNext, mkCombE, axi2AhbCtrlSpec,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Axi2AhbCtrlState.qtype, Axi2AhbCtrlIn.qtype,
    Axi2AhbCtrlState.toQ, Axi2AhbCtrlIn.toQ, Axi2AhbCtrlState.ofQ]
  simp only [bv1_ne0_eq1, bv1_eq0_eq_not, bv1_and_eq1, bv1_or_eq1, bv1_ofBool_eq1,
    Bool.and_assoc, BitVec.zeroExtend]
  rename_i cmdCounter rdataPhase wdataPhase htrans hburst hsize hwrite haddr
    rst hready rdataReady wdataReady cmdEmpty cmdRead cmdAddr cmdLen cmdSize
  cases hCr : (cmdRead == 1#1) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bv1_not_to_ofBool, hCr, Bool.not_true,
      Bool.not_false]

private theorem axi2AhbWrFifo_eq_spec (st : Axi2AhbWrFifoState) (inp : Axi2AhbWrFifoIn) :
    Axi2AhbWrFifoState.ofQ (qAxi2AhbWrFifoNext.eval (st.toQ, inp.toQ)) =
      axi2AhbWrFifoSpec st inp := by
  cases st; cases inp
  dsimp only [QCombModule.eval, qAxi2AhbWrFifoNext, axi2AhbWrFifoSpec]
  rw [bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Axi2AhbWrFifoState.qtype, Axi2AhbWrFifoIn.qtype, PrgenFifo32State.qtype, PrgenFifo32In.qtype,
    Axi2AhbWrFifoState.toQ, Axi2AhbWrFifoIn.toQ, Axi2AhbWrFifoState.ofQ,
    PrgenFifo32State.toQ, PrgenFifo32In.toQ, BitVec.zeroExtend]
  rename_i burstCnt dataFifo respEmpty brespHi bid
    rst wid wdata wlast wvalid bready hready hresp cmdErr wdataPhase dataLast
  cases dataFifo
  rename_i dfDout dfEmpty dfPin dfPout dfMask dfArr
  dsimp only [PrgenFifo32State.toQ]
  have hSub := prgenFifo32_eq_spec
    { dout := dfDout, doutEmpty := dfEmpty, ptrIn := dfPin, ptrOut := dfPout
    , fullMask := dfMask, fifo := dfArr }
    { rst := rst
    , push := BitVec.ofBool ((wvalid == 1#1) && (!(dfMask == 0x7FFFFFFF#31) && !(burstCnt == 3#2)))
    , pop := BitVec.ofBool ((wdataPhase == 1#1) && (hready == 1#1))
    , din := wdata }
  dsimp only [QCombModule.eval, PrgenFifo32State.toQ, PrgenFifo32In.toQ] at hSub
  simp only [bv1_ne0_eq1, bv1_eq0_eq_not, bv1_or_eq1, bv1_ofBool_eq1,
    bv1_and_ofBool_eq, Bool.and_assoc] at hSub ⊢
  congr 1

private theorem packRdFifoWord_cast_eq (a : BitVec 32) (b : BitVec 4) (c d : BitVec 1) :
    (a ++ (b ++ (c ++ d).cast (Nat.add_comm 1 1)).cast (Nat.add_comm 4 (1 + 1))).cast
      (Nat.add_comm 32 (1 + 1 + 4)) = packRdFifoWord a b c d := by
  unfold packRdFifoWord
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h0 : i < 1
  · have h2 : i < 1 + 1 := by omega
    have h6 : i < 1 + 1 + 4 := by omega
    simp [h0, h2, h6]
  · by_cases h1 : i < 1 + 1
    · have h6 : i < 1 + 1 + 4 := by omega
      have h1' : i - 1 < 1 := by omega
      simp [h0, h1, h6, h1']
    · by_cases h6 : i < 1 + 1 + 4
      · have h1' : ¬(i - 1 < 1) := by omega
        have h4 : i - 1 - 1 < 4 := by omega
        simp [h0, h1, h6, h1', h4, show i - (1 + 1) = i - 1 - 1 by omega]
      · have h1' : ¬(i - 1 < 1) := by omega
        have h4 : ¬(i - 1 - 1 < 4) := by omega
        simp [h0, h6, h1', h4, show i - (1 + 1 + 4) = i - 1 - 1 - 4 by omega]

private theorem axi2AhbRdFifo_eq_spec (st : Axi2AhbRdFifoState) (inp : Axi2AhbRdFifoIn) :
    Axi2AhbRdFifoState.ofQ (qAxi2AhbRdFifoNext.eval (st.toQ, inp.toQ)) =
      axi2AhbRdFifoSpec st inp := by
  cases st; cases inp
  dsimp only [QCombModule.eval, qAxi2AhbRdFifoNext, axi2AhbRdFifoSpec]
  rw [bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Axi2AhbRdFifoState.qtype, Axi2AhbRdFifoIn.qtype, PrgenFifo38State.qtype, PrgenFifo38In.qtype,
    Axi2AhbRdFifoState.toQ, Axi2AhbRdFifoIn.toQ, Axi2AhbRdFifoState.ofQ,
    PrgenFifo38State.toQ, PrgenFifo38In.toQ, BitVec.zeroExtend]
  rename_i rvalid burstCnt dataFifo
    rst rready hrdata hready hresp cmdId cmdErr rdataPhase dataLast
  cases dataFifo
  rename_i dfDout dfEmpty dfPin dfPout dfMask dfArr
  dsimp only [PrgenFifo38State.toQ]
  have hSub := prgenFifo38_eq_spec
    { dout := dfDout, doutEmpty := dfEmpty, ptrIn := dfPin, ptrOut := dfPout
    , fullMask := dfMask, fifo := dfArr }
    { rst := rst
    , push := BitVec.ofBool ((rdataPhase == 1#1) && (hready == 1#1))
    , pop := BitVec.ofBool ((rvalid == 1#1) && (rready == 1#1))
    , din := packRdFifoWord hrdata cmdId (cmdErr ||| hresp)
        (BitVec.ofBool ((rdataPhase == 1#1) && (dataLast == 1#1))) }
  dsimp only [QCombModule.eval, PrgenFifo38State.toQ, PrgenFifo38In.toQ] at hSub
  simp only [bv1_ne0_eq1, bv1_eq0_eq_not, bv1_or_eq1, bv1_ofBool_eq1,
    bv1_and_ofBool_eq, bv2_ne0, Bool.and_assoc, packRdFifoWord_cast_eq] at hSub ⊢
  exact congrArg (Axi2AhbRdFifoState.mk _ _) hSub

/-- Exact bit-for-bit equality between Quartz `stepAxi2Ahb` and `axi2AhbSpecStep`. -/
theorem stepAxi2Ahb_eq_spec (st : Axi2AhbState) (inp : Axi2AhbIn) :
    stepAxi2Ahb st inp = axi2AhbSpecStep st inp := by
  cases st; cases inp
  rename_i cmd ctrl wr rd
    rst awid awaddr awlen awsize awvalid wid wdata wstrb wlast wvalid bready
    arid araddr arlen arsize arvalid rready hrdata hready hresp
  have h1 := axi2AhbCmd_eq_spec cmd
    { rst := rst, awid := awid, awaddr := awaddr, awlen := awlen, awsize := awsize
    , awvalid := awvalid, arid := arid, araddr := araddr, arlen := arlen, arsize := arsize
    , arvalid := arvalid
    , ahbFinish := BitVec.ofBool ((ctrl.cmdCounter == cmd.cmdLen.zeroExtend 5) &&
        ((ctrl.htrans.extractLsb' 1 1 == 1#1) && (hready == 1#1))) }
  have h2 := axi2AhbCtrl_eq_spec ctrl
    { rst := rst, hready := hready
    , rdataReady := BitVec.ofBool (rd.burstCnt.ult 2#2)
    , wdataReady := BitVec.ofBool (!(wr.burstCnt == 0#2))
    , cmdEmpty := cmd.cmdEmpty, cmdRead := cmd.cmdRead, cmdAddr := cmd.cmdAddr
    , cmdLen := cmd.cmdLen, cmdSize := cmd.cmdSize }
  have h3 := axi2AhbWrFifo_eq_spec wr
    { rst := rst, wid := wid, wdata := wdata, wlast := wlast, wvalid := wvalid
    , bready := bready, hready := hready, hresp := hresp, cmdErr := cmd.cmdErr
    , wdataPhase := ctrl.wdataPhase
    , dataLast :=
        BitVec.ofBool ((hready == 1#1) && ((ctrl.htrans == 0#2) || (ctrl.htrans == 2#2))) }
  have h4 := axi2AhbRdFifo_eq_spec rd
    { rst := rst, rready := rready, hrdata := hrdata, hready := hready, hresp := hresp
    , cmdId := cmd.cmdId, cmdErr := cmd.cmdErr, rdataPhase := ctrl.rdataPhase
    , dataLast :=
        BitVec.ofBool ((hready == 1#1) && ((ctrl.htrans == 0#2) || (ctrl.htrans == 2#2))) }
  cases cmd; cases ctrl; cases wr; cases rd
  dsimp only [stepAxi2Ahb, qAxi2Ahb, mkSeq, axi2AhbStepFn, axi2AhbSpecStep, axi2AhbOutSpec,
    QSeqModule.stepFn]
  rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp]
  dsimp only [QCombModule.eval, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QUnop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, Axi2AhbState.qtype, Axi2AhbIn.qtype, Axi2AhbOut.qtype,
    Axi2AhbCmdIn.qtype, Axi2AhbCtrlIn.qtype, Axi2AhbWrFifoIn.qtype, Axi2AhbRdFifoIn.qtype,
    Axi2AhbState.toQ, Axi2AhbIn.toQ, Axi2AhbState.ofQ, Axi2AhbOut.ofQ,
    Axi2AhbCmdState.toQ, Axi2AhbCtrlState.toQ, Axi2AhbWrFifoState.toQ, Axi2AhbRdFifoState.toQ,
    Axi2AhbCmdIn.toQ, Axi2AhbCtrlIn.toQ, Axi2AhbWrFifoIn.toQ, Axi2AhbRdFifoIn.toQ,
    PrgenFifo32State.toQ, PrgenFifo38State.toQ, BitVec.zeroExtend] at h1 h2 h3 h4 ⊢
  simp only [bv1_eq0_eq_not, bv1_ofBool_eq1, bv1_and_ofBool_eq, bv1_or_ofBool_eq,
    bv1_not_to_ofBool, bv2_ne0] at h1 h2 h3 h4 ⊢
  refine Prod.ext ?_ rfl
  dsimp only
  exact congr (congr (congr (congrArg Axi2AhbState.mk h1) h2) h3) h4

/-! ## 5. Idle Invariant, Reset Lemma & 1-Outstanding Single-Beat Theorems (`<= std3`) -/

/-- Quiescent single-outstanding invariant of `axi2ahb` (allows arbitrary `cmd.read ∈ {0, 1}`,
arbitrary `ptrIn`/`ptrOut`, and arbitrary unreset 31-slot `fifo` RAM arrays!). -/
@[expose] def Axi2AhbIdleInv (st : Axi2AhbState) : Prop :=
  st.cmd.cmdEmpty = 1#1 ∧
  st.ctrl.cmdCounter = 0#5 ∧
  st.ctrl.rdataPhase = 0#1 ∧
  st.ctrl.wdataPhase = 0#1 ∧
  st.ctrl.htrans = 0#2 ∧
  st.wr.burstCnt = 0#2 ∧
  st.wr.dataFifo.doutEmpty = 1#1 ∧
  st.wr.dataFifo.fullMask = 0#31 ∧
  st.wr.respEmpty = 1#1 ∧
  st.rd.rvalid = 0#1 ∧
  st.rd.burstCnt = 0#2 ∧
  st.rd.dataFifo.doutEmpty = 1#1 ∧
  st.rd.dataFifo.fullMask = 0#31

/-- **Async/Sync Reset Lemma (`2,428` FF):** one cycle with `rst = 1#1` from ANY state
(including arbitrary unreset `fifo[0..30]` arrays) establishes `Axi2AhbIdleInv` and `read = 1`. -/
theorem axi2Ahb_reset_reaches_idle (st : Axi2AhbState) (inp : Axi2AhbIn)
    (hRst : inp.rst = 1#1) :
    let st' := (stepAxi2Ahb st inp).1
    Axi2AhbIdleInv st' ∧ st'.cmd.read = 1#1 := by
  dsimp only
  rw [stepAxi2Ahb_eq_spec]
  simp only [axi2AhbSpecStep, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, Axi2AhbIdleInv, hRst,
    beq_self_eq_true, ↓reduceIte, and_self]

/-- Construct an `AXILite2AHBAdapter`-wired input (`AWID=ARID=WID=0, AWLEN=ARLEN=0,
AWSIZE=ARSIZE=2'b01, WLAST=1`, matching `deps/soc_oss/axil_ahb_adapter.py:138-188`). -/
@[expose] def axil2AhbIn (awaddr : BitVec 32) (awvalid : BitVec 1)
    (wdata : BitVec 32) (wstrb : BitVec 4) (wvalid bready : BitVec 1)
    (araddr : BitVec 32) (arvalid rready : BitVec 1)
    (hrdata : BitVec 32) (hready hresp : BitVec 1) : Axi2AhbIn :=
  { rst := 0#1, awid := 0#4, awaddr := awaddr, awlen := 0#4, awsize := 1#2, awvalid := awvalid
  , wid := 0#4, wdata := wdata, wstrb := wstrb, wlast := 1#1, wvalid := wvalid, bready := bready
  , arid := 0#4, araddr := araddr, arlen := 0#4, arsize := 1#2, arvalid := arvalid, rready := rready
  , hrdata := hrdata, hready := hready, hresp := hresp }

private theorem step_write_c1 (st1 : Axi2AhbState) (addr wdata : BitVec 32)
    (hCmdE : st1.cmd.cmdEmpty = 0#1) (hCmdAddr : st1.cmd.cmdAddr = addr)
    (hCmdLen : st1.cmd.cmdLen = 0#4) (hCmdSz : st1.cmd.cmdSize = 1#2)
    (hCmdRd : st1.cmd.cmdRead = 0#1) (hCmdErr : st1.cmd.cmdErr = 0#1)
    (hCc : st1.ctrl.cmdCounter = 0#5) (hRp : st1.ctrl.rdataPhase = 0#1)
    (hWp : st1.ctrl.wdataPhase = 0#1) (hHt : st1.ctrl.htrans = 0#2)
    (hWb : st1.wr.burstCnt = 1#2) (hWd : st1.wr.dataFifo.dout = wdata)
    (hWde : st1.wr.dataFifo.doutEmpty = 0#1) (hWfm : st1.wr.dataFifo.fullMask = 0#31)
    (hRe : st1.wr.respEmpty = 1#1)
    (hRv : st1.rd.rvalid = 0#1) (hRb : st1.rd.burstCnt = 0#2)
    (hRde : st1.rd.dataFifo.doutEmpty = 1#1) (hRfm : st1.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st1 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.htrans = 0#2 ∧ r.2.bvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 0#1 ∧ r.1.cmd.cmdLen = 0#4 ∧ r.1.cmd.cmdErr = 0#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 0#1 ∧ r.1.ctrl.wdataPhase = 0#1 ∧
    r.1.ctrl.htrans = 2#2 ∧ r.1.ctrl.hwrite = 1#1 ∧ r.1.ctrl.haddr = addr ∧
    r.1.ctrl.hsize = 1#2 ∧ r.1.wr.burstCnt = 1#2 ∧ r.1.wr.dataFifo.dout = wdata ∧
    r.1.wr.dataFifo.doutEmpty = 0#1 ∧ r.1.wr.dataFifo.fullMask = 0#31 ∧
    r.1.wr.respEmpty = 1#1 ∧ r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 0#2 ∧
    r.1.rd.dataFifo.doutEmpty = 1#1 ∧ r.1.rd.dataFifo.fullMask = 0#31 ∧
    r.1.wr.dataFifo.fifo = st1.wr.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdAddr, hCmdLen, hCmdSz, hCmdRd, hCmdErr, hCc, hRp, hWp, hHt,
    hWb, hWd, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_write_c2 (st2 : Axi2AhbState) (addr wdata : BitVec 32)
    (hCmdE : st2.cmd.cmdEmpty = 0#1) (hCmdLen : st2.cmd.cmdLen = 0#4)
    (hCc : st2.ctrl.cmdCounter = 0#5) (hRp : st2.ctrl.rdataPhase = 0#1)
    (hWp : st2.ctrl.wdataPhase = 0#1) (hHt : st2.ctrl.htrans = 2#2)
    (hHw : st2.ctrl.hwrite = 1#1) (hHa : st2.ctrl.haddr = addr) (hHs : st2.ctrl.hsize = 1#2)
    (hWb : st2.wr.burstCnt = 1#2) (hWd : st2.wr.dataFifo.dout = wdata)
    (hWde : st2.wr.dataFifo.doutEmpty = 0#1) (hWfm : st2.wr.dataFifo.fullMask = 0#31)
    (hRe : st2.wr.respEmpty = 1#1)
    (hRv : st2.rd.rvalid = 0#1) (hRb : st2.rd.burstCnt = 0#2)
    (hRde : st2.rd.dataFifo.doutEmpty = 1#1) (hRfm : st2.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st2 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.htrans = 2#2 ∧ r.2.hwrite = 1#1 ∧ r.2.haddr = addr ∧ r.2.hsize = 1#2 ∧
    r.2.hwdata = wdata ∧ r.2.bvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 1#1 ∧ r.1.cmd.cmdErr = 0#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 0#1 ∧ r.1.ctrl.wdataPhase = 1#1 ∧
    r.1.ctrl.htrans = 0#2 ∧ r.1.wr.burstCnt = 1#2 ∧ r.1.wr.dataFifo.dout = wdata ∧
    r.1.wr.dataFifo.doutEmpty = 0#1 ∧ r.1.wr.dataFifo.fullMask = 0#31 ∧
    r.1.wr.respEmpty = 1#1 ∧ r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 0#2 ∧
    r.1.rd.dataFifo.doutEmpty = 1#1 ∧ r.1.rd.dataFifo.fullMask = 0#31 ∧
    r.1.wr.dataFifo.fifo = st2.wr.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdLen, hCc, hRp, hWp, hHt, hHw, hHa, hHs,
    hWb, hWd, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_write_wait (st : Axi2AhbState) (wdata : BitVec 32)
    (hCmdE : st.cmd.cmdEmpty = 1#1) (hCmdErr : st.cmd.cmdErr = 0#1)
    (hCc : st.ctrl.cmdCounter = 0#5) (hRp : st.ctrl.rdataPhase = 0#1)
    (hWp : st.ctrl.wdataPhase = 1#1) (hHt : st.ctrl.htrans = 0#2)
    (hWb : st.wr.burstCnt = 1#2) (hWd : st.wr.dataFifo.dout = wdata)
    (hWde : st.wr.dataFifo.doutEmpty = 0#1) (hWfm : st.wr.dataFifo.fullMask = 0#31)
    (hRe : st.wr.respEmpty = 1#1)
    (hRv : st.rd.rvalid = 0#1) (hRb : st.rd.burstCnt = 0#2)
    (hRde : st.rd.dataFifo.doutEmpty = 1#1) (hRfm : st.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 0#1 0#1)
    r.2.htrans = 0#2 ∧ r.2.hwdata = wdata ∧ r.2.bvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 1#1 ∧ r.1.cmd.cmdErr = 0#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 0#1 ∧ r.1.ctrl.wdataPhase = 1#1 ∧
    r.1.ctrl.htrans = 0#2 ∧ r.1.wr.burstCnt = 1#2 ∧ r.1.wr.dataFifo.dout = wdata ∧
    r.1.wr.dataFifo.doutEmpty = 0#1 ∧ r.1.wr.dataFifo.fullMask = 0#31 ∧
    r.1.wr.respEmpty = 1#1 ∧ r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 0#2 ∧
    r.1.rd.dataFifo.doutEmpty = 1#1 ∧ r.1.rd.dataFifo.fullMask = 0#31 ∧
    r.1.wr.dataFifo.fifo = st.wr.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdErr, hCc, hRp, hWp, hHt, hWb, hWd, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_write_done (st5 : Axi2AhbState) (wdata : BitVec 32)
    (hCmdE : st5.cmd.cmdEmpty = 1#1) (hCmdErr : st5.cmd.cmdErr = 0#1)
    (hCc : st5.ctrl.cmdCounter = 0#5) (hRp : st5.ctrl.rdataPhase = 0#1)
    (hWp : st5.ctrl.wdataPhase = 1#1) (hHt : st5.ctrl.htrans = 0#2)
    (hWb : st5.wr.burstCnt = 1#2) (hWd : st5.wr.dataFifo.dout = wdata)
    (hWde : st5.wr.dataFifo.doutEmpty = 0#1) (hWfm : st5.wr.dataFifo.fullMask = 0#31)
    (hRe : st5.wr.respEmpty = 1#1)
    (hRv : st5.rd.rvalid = 0#1) (hRb : st5.rd.burstCnt = 0#2)
    (hRde : st5.rd.dataFifo.doutEmpty = 1#1) (hRfm : st5.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st5 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.htrans = 0#2 ∧ r.2.hwdata = wdata ∧ r.2.bvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 1#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 0#1 ∧ r.1.ctrl.wdataPhase = 0#1 ∧
    r.1.ctrl.htrans = 0#2 ∧ r.1.wr.burstCnt = 0#2 ∧
    r.1.wr.dataFifo.doutEmpty = 1#1 ∧ r.1.wr.dataFifo.fullMask = 0#31 ∧
    r.1.wr.respEmpty = 0#1 ∧ r.1.wr.brespHi = 0#1 ∧
    r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 0#2 ∧
    r.1.rd.dataFifo.doutEmpty = 1#1 ∧ r.1.rd.dataFifo.fullMask = 0#31 ∧
    r.1.wr.dataFifo.fifo = st5.wr.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdErr, hCc, hRp, hWp, hHt, hWb, hWd, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_write_bresp (st6 : Axi2AhbState)
    (hCmdE : st6.cmd.cmdEmpty = 1#1)
    (hCc : st6.ctrl.cmdCounter = 0#5) (hRp : st6.ctrl.rdataPhase = 0#1)
    (hWp : st6.ctrl.wdataPhase = 0#1) (hHt : st6.ctrl.htrans = 0#2)
    (hWb : st6.wr.burstCnt = 0#2)
    (hWde : st6.wr.dataFifo.doutEmpty = 1#1) (hWfm : st6.wr.dataFifo.fullMask = 0#31)
    (hRe : st6.wr.respEmpty = 0#1) (hBr : st6.wr.brespHi = 0#1)
    (hRv : st6.rd.rvalid = 0#1) (hRb : st6.rd.burstCnt = 0#2)
    (hRde : st6.rd.dataFifo.doutEmpty = 1#1) (hRfm : st6.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st6 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.bvalid = 1#1 ∧ r.2.bresp = 0#2 ∧ r.2.htrans = 0#2 ∧
    Axi2AhbIdleInv r.1 ∧ r.1.wr.dataFifo.fifo = st6.wr.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn, Axi2AhbIdleInv,
    hCmdE, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hBr, hRv, hRb, hRde, hRfm]

/-- Common `axi2ahb` post-`AW+W`-latched 6-cycle write execution against a 2-wait AHB slave
(`HREADY = 1, 1, 0, 0, 1, 1`, matching `AHB2APB`). Shared between `read = 0` and `read = 1`! -/
theorem axi2Ahb_write_body_6cyc (st1 : Axi2AhbState)
    (addr wdata : BitVec 32)
    (hCmdE : st1.cmd.cmdEmpty = 0#1) (hCmdAddr : st1.cmd.cmdAddr = addr)
    (hCmdLen : st1.cmd.cmdLen = 0#4) (hCmdSz : st1.cmd.cmdSize = 1#2)
    (hCmdRd : st1.cmd.cmdRead = 0#1) (hCmdErr : st1.cmd.cmdErr = 0#1)
    (hCc : st1.ctrl.cmdCounter = 0#5) (hRp : st1.ctrl.rdataPhase = 0#1)
    (hWp : st1.ctrl.wdataPhase = 0#1) (hHt : st1.ctrl.htrans = 0#2)
    (hWb : st1.wr.burstCnt = 1#2) (hWd : st1.wr.dataFifo.dout = wdata)
    (hWde : st1.wr.dataFifo.doutEmpty = 0#1) (hWfm : st1.wr.dataFifo.fullMask = 0#31)
    (hRe : st1.wr.respEmpty = 1#1)
    (hRv : st1.rd.rvalid = 0#1) (hRb : st1.rd.burstCnt = 0#2)
    (hRde : st1.rd.dataFifo.doutEmpty = 1#1) (hRfm : st1.rd.dataFifo.fullMask = 0#31) :
    let idleRdy  := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let idleWait := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 0#1 0#1
    let r1 := stepAxi2Ahb st1 idleRdy
    let r2 := stepAxi2Ahb r1.1 idleRdy
    let r3 := stepAxi2Ahb r2.1 idleWait
    let r4 := stepAxi2Ahb r3.1 idleWait
    let r5 := stepAxi2Ahb r4.1 idleRdy
    let r6 := stepAxi2Ahb r5.1 idleRdy
    r1.2.htrans = 0#2 ∧ r1.2.bvalid = 0#1 ∧
    r2.2.htrans = 2#2 ∧ r2.2.hwrite = 1#1 ∧ r2.2.haddr = addr ∧ r2.2.hsize = 1#2 ∧
    r2.2.hwdata = wdata ∧ r2.2.bvalid = 0#1 ∧
    r3.2.htrans = 0#2 ∧ r3.2.hwdata = wdata ∧ r3.2.bvalid = 0#1 ∧
    r4.2.htrans = 0#2 ∧ r4.2.hwdata = wdata ∧ r4.2.bvalid = 0#1 ∧
    r5.2.htrans = 0#2 ∧ r5.2.hwdata = wdata ∧ r5.2.bvalid = 0#1 ∧
    r4.1.wr.respEmpty = 1#1 ∧
    r6.2.bvalid = 1#1 ∧ r6.2.bresp = 0#2 ∧ r6.2.htrans = 0#2 ∧
    Axi2AhbIdleInv r6.1 ∧ r6.1.wr.dataFifo.fifo = st1.wr.dataFifo.fifo := by
  intro idleRdy idleWait r1 r2 r3 r4 r5 r6
  have ⟨o1a, o1b, c1, c2, _c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
        c16, c17, c18, c19, cf1⟩ :=
    step_write_c1 st1 addr wdata hCmdE hCmdAddr hCmdLen hCmdSz hCmdRd hCmdErr
      hCc hRp hWp hHt hWb hWd hWde hWfm hRe hRv hRb hRde hRfm
  have ⟨o2a, o2b, o2c, o2d, o2e, o2f, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11,
        d12, d13, d14, d15, cf2⟩ :=
    step_write_c2 r1.1 addr wdata c1 c2 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
  have ⟨o3a, o3b, o3c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, cf3⟩ :=
    step_write_wait r2.1 wdata d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
  have ⟨o4a, o4b, o4c, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, cf4⟩ :=
    step_write_wait r3.1 wdata e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  have ⟨o5a, o5b, o5c, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, cf5⟩ :=
    step_write_done r4.1 wdata f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  have ⟨o6a, o6b, o6c, hIdle, cf6⟩ :=
    step_write_bresp r5.1 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14
  exact ⟨o1a, o1b, o2a, o2b, o2c, o2d, o2e, o2f, o3a, o3b, o3c, o4a, o4b, o4c,
    o5a, o5b, o5c, f11, o6a, o6b, o6c, hIdle,
    cf6.trans (cf5.trans (cf4.trans (cf3.trans (cf2.trans cf1))))⟩

/-- **1-Outstanding Aligned Single-Beat Write (`read = 0`, 7 cycles):**
Accepts `AW+W` on Cycle 0 (`awready = 1, wready = 1`), emits exact single AHB `NONSEQ` write
on Cycle 2, holds `HWDATA = wdata` across the 2 wait cycles (`HREADY = 0, 0`) and completion cycle
(`HREADY = 1`), asserts `BVALID = 1, BRESP = 0` strictly on Cycle 6 (NEVER early!), keeps
`respEmpty = 1` (`M5` safe) and `fifo` arrays untouched, and returns to `Axi2AhbIdleInv`. -/
theorem axi2Ahb_single_write_from_read0 (st0 : Axi2AhbState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4)
    (hInv : Axi2AhbIdleInv st0) (hRd0 : st0.cmd.read = 0#1)
    (hAl : addr.extractLsb' 0 1 = 0#1) :
    let idleRdy  := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let idleWait := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 0#1 0#1
    let wrIn := axil2AhbIn addr 1#1 wdata wstrb 1#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let r0 := stepAxi2Ahb st0 wrIn
    let r1 := stepAxi2Ahb r0.1 idleRdy
    let r2 := stepAxi2Ahb r1.1 idleRdy
    let r3 := stepAxi2Ahb r2.1 idleWait
    let r4 := stepAxi2Ahb r3.1 idleWait
    let r5 := stepAxi2Ahb r4.1 idleRdy
    let r6 := stepAxi2Ahb r5.1 idleRdy
    r0.2.awready = 1#1 ∧ r0.2.wready = 1#1 ∧ r0.2.htrans = 0#2 ∧ r0.2.bvalid = 0#1 ∧
    r1.2.htrans = 0#2 ∧ r1.2.bvalid = 0#1 ∧
    r2.2.htrans = 2#2 ∧ r2.2.hwrite = 1#1 ∧ r2.2.haddr = addr ∧ r2.2.hsize = 1#2 ∧
    r2.2.hwdata = wdata ∧ r2.2.bvalid = 0#1 ∧
    r3.2.htrans = 0#2 ∧ r3.2.hwdata = wdata ∧ r3.2.bvalid = 0#1 ∧
    r4.2.htrans = 0#2 ∧ r4.2.hwdata = wdata ∧ r4.2.bvalid = 0#1 ∧
    r5.2.htrans = 0#2 ∧ r5.2.hwdata = wdata ∧ r5.2.bvalid = 0#1 ∧
    r4.1.wr.respEmpty = 1#1 ∧
    r6.2.bvalid = 1#1 ∧ r6.2.bresp = 0#2 ∧ r6.2.htrans = 0#2 ∧
    Axi2AhbIdleInv r6.1 ∧ r6.1.wr.dataFifo.fifo = st0.wr.dataFifo.fifo := by
  rcases hInv with ⟨hCe, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm⟩
  intro idleRdy idleWait wrIn r0
  have hStep0 :
      r0.2.awready = 1#1 ∧ r0.2.wready = 1#1 ∧ r0.2.htrans = 0#2 ∧ r0.2.bvalid = 0#1 ∧
      r0.1.cmd.cmdEmpty = 0#1 ∧ r0.1.cmd.cmdAddr = addr ∧ r0.1.cmd.cmdLen = 0#4 ∧
      r0.1.cmd.cmdSize = 1#2 ∧ r0.1.cmd.cmdRead = 0#1 ∧ r0.1.cmd.cmdErr = 0#1 ∧
      r0.1.ctrl.cmdCounter = 0#5 ∧ r0.1.ctrl.rdataPhase = 0#1 ∧ r0.1.ctrl.wdataPhase = 0#1 ∧
      r0.1.ctrl.htrans = 0#2 ∧ r0.1.wr.burstCnt = 1#2 ∧ r0.1.wr.dataFifo.dout = wdata ∧
      r0.1.wr.dataFifo.doutEmpty = 0#1 ∧ r0.1.wr.dataFifo.fullMask = 0#31 ∧
      r0.1.wr.respEmpty = 1#1 ∧ r0.1.rd.rvalid = 0#1 ∧ r0.1.rd.burstCnt = 0#2 ∧
      r0.1.rd.dataFifo.doutEmpty = 1#1 ∧ r0.1.rd.dataFifo.fullMask = 0#31 ∧
      r0.1.wr.dataFifo.fifo = st0.wr.dataFifo.fifo := by
    dsimp only [r0, wrIn]; rw [stepAxi2Ahb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
      hCe, hRd0, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm, hAl]
  rcases hStep0 with ⟨ho0, ho1, ho2, ho3, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
    s11, s12, s13, s14, s15, s16, s17, s18, s19, sFifo⟩
  have hBody := axi2Ahb_write_body_6cyc r0.1 addr wdata
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19
  rw [sFifo] at hBody
  exact ⟨ho0, ho1, ho2, ho3, hBody⟩

/-- **1-Outstanding Aligned Single-Beat Write (`read = 1`, post-reset first write, 8 cycles):**
On Cycle 0 (`awvalid = 1, wvalid = 1`), `W` is accepted (`wready = 1`) while `awready = 0` flips
`read := 0#1`; on Cycle 1 (`awvalid = 1, wvalid = 0`), `AW` is accepted (`awready = 1`); Cycles
2..7 then execute the exact 6-cycle `axi2Ahb_write_body_6cyc` write transaction! -/
theorem axi2Ahb_single_write_from_read1 (st0 : Axi2AhbState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4)
    (hInv : Axi2AhbIdleInv st0) (hRd1 : st0.cmd.read = 1#1)
    (hAl : addr.extractLsb' 0 1 = 0#1) :
    let idleRdy  := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let idleWait := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 0#1 0#1
    let wrInA := axil2AhbIn addr 1#1 wdata wstrb 1#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let wrIn0 := axil2AhbIn addr 1#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let rA := stepAxi2Ahb st0 wrInA
    let r0 := stepAxi2Ahb rA.1 wrIn0
    let r1 := stepAxi2Ahb r0.1 idleRdy
    let r2 := stepAxi2Ahb r1.1 idleRdy
    let r3 := stepAxi2Ahb r2.1 idleWait
    let r4 := stepAxi2Ahb r3.1 idleWait
    let r5 := stepAxi2Ahb r4.1 idleRdy
    let r6 := stepAxi2Ahb r5.1 idleRdy
    rA.2.awready = 0#1 ∧ rA.2.wready = 1#1 ∧ rA.2.htrans = 0#2 ∧ rA.2.bvalid = 0#1 ∧
    r0.2.awready = 1#1 ∧ r0.2.htrans = 0#2 ∧ r0.2.bvalid = 0#1 ∧
    r1.2.htrans = 0#2 ∧ r1.2.bvalid = 0#1 ∧
    r2.2.htrans = 2#2 ∧ r2.2.hwrite = 1#1 ∧ r2.2.haddr = addr ∧ r2.2.hsize = 1#2 ∧
    r2.2.hwdata = wdata ∧ r2.2.bvalid = 0#1 ∧
    r3.2.htrans = 0#2 ∧ r3.2.hwdata = wdata ∧ r3.2.bvalid = 0#1 ∧
    r4.2.htrans = 0#2 ∧ r4.2.hwdata = wdata ∧ r4.2.bvalid = 0#1 ∧
    r5.2.htrans = 0#2 ∧ r5.2.hwdata = wdata ∧ r5.2.bvalid = 0#1 ∧
    r4.1.wr.respEmpty = 1#1 ∧
    r6.2.bvalid = 1#1 ∧ r6.2.bresp = 0#2 ∧ r6.2.htrans = 0#2 ∧
    Axi2AhbIdleInv r6.1 ∧ r6.1.wr.dataFifo.fifo = st0.wr.dataFifo.fifo := by
  rcases hInv with ⟨hCe, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm⟩
  intro idleRdy idleWait wrInA wrIn0 rA r0
  have hStepA :
      rA.2.awready = 0#1 ∧ rA.2.wready = 1#1 ∧ rA.2.htrans = 0#2 ∧ rA.2.bvalid = 0#1 ∧
      rA.1.cmd.read = 0#1 ∧ rA.1.cmd.cmdEmpty = 1#1 ∧
      rA.1.ctrl.cmdCounter = 0#5 ∧ rA.1.ctrl.rdataPhase = 0#1 ∧ rA.1.ctrl.wdataPhase = 0#1 ∧
      rA.1.ctrl.htrans = 0#2 ∧ rA.1.wr.burstCnt = 1#2 ∧ rA.1.wr.dataFifo.dout = wdata ∧
      rA.1.wr.dataFifo.doutEmpty = 0#1 ∧ rA.1.wr.dataFifo.fullMask = 0#31 ∧
      rA.1.wr.respEmpty = 1#1 ∧ rA.1.rd.rvalid = 0#1 ∧ rA.1.rd.burstCnt = 0#2 ∧
      rA.1.rd.dataFifo.doutEmpty = 1#1 ∧ rA.1.rd.dataFifo.fullMask = 0#31 ∧
      rA.1.wr.dataFifo.fifo = st0.wr.dataFifo.fifo := by
    dsimp only [rA, wrInA]; rw [stepAxi2Ahb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
      hCe, hRd1, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]
  rcases hStepA with ⟨ha0, ha1, ha2, ha3, aRd, aCe, aCc, aRp, aWp, aHt, aWb, aWd, aWde, aWfm,
    aRe, aRv, aRb, aRde, aRfm, aFifo⟩
  have hStep0 :
      r0.2.awready = 1#1 ∧ r0.2.htrans = 0#2 ∧ r0.2.bvalid = 0#1 ∧
      r0.1.cmd.cmdEmpty = 0#1 ∧ r0.1.cmd.cmdAddr = addr ∧ r0.1.cmd.cmdLen = 0#4 ∧
      r0.1.cmd.cmdSize = 1#2 ∧ r0.1.cmd.cmdRead = 0#1 ∧ r0.1.cmd.cmdErr = 0#1 ∧
      r0.1.ctrl.cmdCounter = 0#5 ∧ r0.1.ctrl.rdataPhase = 0#1 ∧ r0.1.ctrl.wdataPhase = 0#1 ∧
      r0.1.ctrl.htrans = 0#2 ∧ r0.1.wr.burstCnt = 1#2 ∧ r0.1.wr.dataFifo.dout = wdata ∧
      r0.1.wr.dataFifo.doutEmpty = 0#1 ∧ r0.1.wr.dataFifo.fullMask = 0#31 ∧
      r0.1.wr.respEmpty = 1#1 ∧ r0.1.rd.rvalid = 0#1 ∧ r0.1.rd.burstCnt = 0#2 ∧
      r0.1.rd.dataFifo.doutEmpty = 1#1 ∧ r0.1.rd.dataFifo.fullMask = 0#31 ∧
      r0.1.wr.dataFifo.fifo = st0.wr.dataFifo.fifo := by
    dsimp only [r0, wrIn0]; rw [stepAxi2Ahb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
      aRd, aCe, aCc, aRp, aWp, aHt, aWb, aWd, aWde, aWfm, aRe, aRv, aRb, aRde, aRfm, aFifo, hAl]
  rcases hStep0 with ⟨ho0, ho1, ho2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
    s11, s12, s13, s14, s15, s16, s17, s18, s19, sFifo⟩
  have hBody := axi2Ahb_write_body_6cyc r0.1 addr wdata
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19
  rw [sFifo] at hBody
  exact ⟨ha0, ha1, ha2, ha3, ho0, ho1, ho2, hBody⟩

private theorem step_read_c1 (st1 : Axi2AhbState) (addr : BitVec 32)
    (hCmdE : st1.cmd.cmdEmpty = 0#1) (hCmdAddr : st1.cmd.cmdAddr = addr)
    (hCmdLen : st1.cmd.cmdLen = 0#4) (hCmdSz : st1.cmd.cmdSize = 1#2)
    (hCmdRd : st1.cmd.cmdRead = 1#1) (hCmdErr : st1.cmd.cmdErr = 0#1)
    (hCc : st1.ctrl.cmdCounter = 0#5) (hRp : st1.ctrl.rdataPhase = 0#1)
    (hWp : st1.ctrl.wdataPhase = 0#1) (hHt : st1.ctrl.htrans = 0#2)
    (hWb : st1.wr.burstCnt = 0#2) (hWde : st1.wr.dataFifo.doutEmpty = 1#1)
    (hWfm : st1.wr.dataFifo.fullMask = 0#31) (hRe : st1.wr.respEmpty = 1#1)
    (hRv : st1.rd.rvalid = 0#1) (hRb : st1.rd.burstCnt = 0#2)
    (hRde : st1.rd.dataFifo.doutEmpty = 1#1) (hRfm : st1.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st1 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.htrans = 0#2 ∧ r.2.rvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 0#1 ∧ r.1.cmd.cmdLen = 0#4 ∧ r.1.cmd.cmdErr = 0#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 0#1 ∧ r.1.ctrl.wdataPhase = 0#1 ∧
    r.1.ctrl.htrans = 2#2 ∧ r.1.ctrl.hwrite = 0#1 ∧ r.1.ctrl.haddr = addr ∧
    r.1.ctrl.hsize = 1#2 ∧ r.1.wr.burstCnt = 0#2 ∧ r.1.wr.dataFifo.doutEmpty = 1#1 ∧
    r.1.wr.dataFifo.fullMask = 0#31 ∧ r.1.wr.respEmpty = 1#1 ∧
    r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 0#2 ∧ r.1.rd.dataFifo.doutEmpty = 1#1 ∧
    r.1.rd.dataFifo.fullMask = 0#31 ∧ r.1.rd.dataFifo.fifo = st1.rd.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdAddr, hCmdLen, hCmdSz, hCmdRd, hCmdErr, hCc, hRp, hWp, hHt,
    hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_read_c2 (st2 : Axi2AhbState) (addr : BitVec 32)
    (hCmdE : st2.cmd.cmdEmpty = 0#1) (hCmdLen : st2.cmd.cmdLen = 0#4)
    (hCc : st2.ctrl.cmdCounter = 0#5) (hRp : st2.ctrl.rdataPhase = 0#1)
    (hWp : st2.ctrl.wdataPhase = 0#1) (hHt : st2.ctrl.htrans = 2#2)
    (hHw : st2.ctrl.hwrite = 0#1) (hHa : st2.ctrl.haddr = addr) (hHs : st2.ctrl.hsize = 1#2)
    (hWb : st2.wr.burstCnt = 0#2) (hWde : st2.wr.dataFifo.doutEmpty = 1#1)
    (hWfm : st2.wr.dataFifo.fullMask = 0#31) (hRe : st2.wr.respEmpty = 1#1)
    (hRv : st2.rd.rvalid = 0#1) (hRb : st2.rd.burstCnt = 0#2)
    (hRde : st2.rd.dataFifo.doutEmpty = 1#1) (hRfm : st2.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st2 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.htrans = 2#2 ∧ r.2.hwrite = 0#1 ∧ r.2.haddr = addr ∧ r.2.hsize = 1#2 ∧
    r.2.rvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 1#1 ∧ r.1.cmd.cmdId = 0#4 ∧ r.1.cmd.cmdErr = 0#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 1#1 ∧ r.1.ctrl.wdataPhase = 0#1 ∧
    r.1.ctrl.htrans = 0#2 ∧ r.1.wr.burstCnt = 0#2 ∧ r.1.wr.dataFifo.doutEmpty = 1#1 ∧
    r.1.wr.dataFifo.fullMask = 0#31 ∧ r.1.wr.respEmpty = 1#1 ∧
    r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 0#2 ∧ r.1.rd.dataFifo.doutEmpty = 1#1 ∧
    r.1.rd.dataFifo.fullMask = 0#31 ∧ r.1.rd.dataFifo.fifo = st2.rd.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdLen, hCc, hRp, hWp, hHt, hHw, hHa, hHs,
    hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_read_wait (st : Axi2AhbState)
    (hCmdE : st.cmd.cmdEmpty = 1#1) (hCmdId : st.cmd.cmdId = 0#4) (hCmdErr : st.cmd.cmdErr = 0#1)
    (hCc : st.ctrl.cmdCounter = 0#5) (hRp : st.ctrl.rdataPhase = 1#1)
    (hWp : st.ctrl.wdataPhase = 0#1) (hHt : st.ctrl.htrans = 0#2)
    (hWb : st.wr.burstCnt = 0#2) (hWde : st.wr.dataFifo.doutEmpty = 1#1)
    (hWfm : st.wr.dataFifo.fullMask = 0#31) (hRe : st.wr.respEmpty = 1#1)
    (hRv : st.rd.rvalid = 0#1) (hRb : st.rd.burstCnt = 0#2)
    (hRde : st.rd.dataFifo.doutEmpty = 1#1) (hRfm : st.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 0#1 0#1)
    r.2.htrans = 0#2 ∧ r.2.rvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 1#1 ∧ r.1.cmd.cmdId = 0#4 ∧ r.1.cmd.cmdErr = 0#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 1#1 ∧ r.1.ctrl.wdataPhase = 0#1 ∧
    r.1.ctrl.htrans = 0#2 ∧ r.1.wr.burstCnt = 0#2 ∧ r.1.wr.dataFifo.doutEmpty = 1#1 ∧
    r.1.wr.dataFifo.fullMask = 0#31 ∧ r.1.wr.respEmpty = 1#1 ∧
    r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 0#2 ∧ r.1.rd.dataFifo.doutEmpty = 1#1 ∧
    r.1.rd.dataFifo.fullMask = 0#31 ∧ r.1.rd.dataFifo.fifo = st.rd.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdId, hCmdErr, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_read_capture (st5 : Axi2AhbState) (hrdataVal : BitVec 32)
    (hCmdE : st5.cmd.cmdEmpty = 1#1) (hCmdId : st5.cmd.cmdId = 0#4) (hCmdErr : st5.cmd.cmdErr = 0#1)
    (hCc : st5.ctrl.cmdCounter = 0#5) (hRp : st5.ctrl.rdataPhase = 1#1)
    (hWp : st5.ctrl.wdataPhase = 0#1) (hHt : st5.ctrl.htrans = 0#2)
    (hWb : st5.wr.burstCnt = 0#2) (hWde : st5.wr.dataFifo.doutEmpty = 1#1)
    (hWfm : st5.wr.dataFifo.fullMask = 0#31) (hRe : st5.wr.respEmpty = 1#1)
    (hRv : st5.rd.rvalid = 0#1) (hRb : st5.rd.burstCnt = 0#2)
    (hRde : st5.rd.dataFifo.doutEmpty = 1#1) (hRfm : st5.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st5 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 hrdataVal 1#1 0#1)
    r.2.htrans = 0#2 ∧ r.2.rvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 1#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 0#1 ∧ r.1.ctrl.wdataPhase = 0#1 ∧
    r.1.ctrl.htrans = 0#2 ∧ r.1.wr.burstCnt = 0#2 ∧ r.1.wr.dataFifo.doutEmpty = 1#1 ∧
    r.1.wr.dataFifo.fullMask = 0#31 ∧ r.1.wr.respEmpty = 1#1 ∧
    r.1.rd.rvalid = 0#1 ∧ r.1.rd.burstCnt = 1#2 ∧
    r.1.rd.dataFifo.dout = packRdFifoWord hrdataVal 0#4 0#1 1#1 ∧
    r.1.rd.dataFifo.doutEmpty = 0#1 ∧ r.1.rd.dataFifo.fullMask = 0#31 ∧
    r.1.rd.dataFifo.fifo = st5.rd.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCmdId, hCmdErr, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

private theorem step_read_rvalid_rise (st6 : Axi2AhbState) (hrdataVal : BitVec 32)
    (hCmdE : st6.cmd.cmdEmpty = 1#1)
    (hCc : st6.ctrl.cmdCounter = 0#5) (hRp : st6.ctrl.rdataPhase = 0#1)
    (hWp : st6.ctrl.wdataPhase = 0#1) (hHt : st6.ctrl.htrans = 0#2)
    (hWb : st6.wr.burstCnt = 0#2) (hWde : st6.wr.dataFifo.doutEmpty = 1#1)
    (hWfm : st6.wr.dataFifo.fullMask = 0#31) (hRe : st6.wr.respEmpty = 1#1)
    (hRv : st6.rd.rvalid = 0#1) (hRb : st6.rd.burstCnt = 1#2)
    (hRd : st6.rd.dataFifo.dout = packRdFifoWord hrdataVal 0#4 0#1 1#1)
    (hRde : st6.rd.dataFifo.doutEmpty = 0#1) (hRfm : st6.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st6 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.htrans = 0#2 ∧ r.2.rvalid = 0#1 ∧
    r.1.cmd.cmdEmpty = 1#1 ∧
    r.1.ctrl.cmdCounter = 0#5 ∧ r.1.ctrl.rdataPhase = 0#1 ∧ r.1.ctrl.wdataPhase = 0#1 ∧
    r.1.ctrl.htrans = 0#2 ∧ r.1.wr.burstCnt = 0#2 ∧ r.1.wr.dataFifo.doutEmpty = 1#1 ∧
    r.1.wr.dataFifo.fullMask = 0#31 ∧ r.1.wr.respEmpty = 1#1 ∧
    r.1.rd.rvalid = 1#1 ∧ r.1.rd.burstCnt = 1#2 ∧
    r.1.rd.dataFifo.dout = packRdFifoWord hrdataVal 0#4 0#1 1#1 ∧
    r.1.rd.dataFifo.doutEmpty = 0#1 ∧ r.1.rd.dataFifo.fullMask = 0#31 ∧
    r.1.rd.dataFifo.fifo = st6.rd.dataFifo.fifo := by
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
    hCmdE, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRd, hRde, hRfm]

private theorem step_read_deliver (st7 : Axi2AhbState) (hrdataVal : BitVec 32)
    (hCmdE : st7.cmd.cmdEmpty = 1#1)
    (hCc : st7.ctrl.cmdCounter = 0#5) (hRp : st7.ctrl.rdataPhase = 0#1)
    (hWp : st7.ctrl.wdataPhase = 0#1) (hHt : st7.ctrl.htrans = 0#2)
    (hWb : st7.wr.burstCnt = 0#2) (hWde : st7.wr.dataFifo.doutEmpty = 1#1)
    (hWfm : st7.wr.dataFifo.fullMask = 0#31) (hRe : st7.wr.respEmpty = 1#1)
    (hRv : st7.rd.rvalid = 1#1) (hRb : st7.rd.burstCnt = 1#2)
    (hRd : st7.rd.dataFifo.dout = packRdFifoWord hrdataVal 0#4 0#1 1#1)
    (hRde : st7.rd.dataFifo.doutEmpty = 0#1) (hRfm : st7.rd.dataFifo.fullMask = 0#31) :
    let r := stepAxi2Ahb st7 (axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1)
    r.2.rvalid = 1#1 ∧ r.2.rdata = hrdataVal ∧ r.2.rresp = 0#2 ∧ r.2.rlast = 1#1 ∧
    r.2.htrans = 0#2 ∧ Axi2AhbIdleInv r.1 ∧ r.1.rd.dataFifo.fifo = st7.rd.dataFifo.fifo := by
  have hPackRdata : (packRdFifoWord hrdataVal 0#4 0#1 1#1).extractLsb' 6 32 = hrdataVal := by
    unfold packRdFifoWord
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    have h1 : ¬(6 + i < 1) := by omega
    have h2 : ¬(6 + i - 1 < 1) := by omega
    have h3 : ¬(6 + i - 1 - 1 < 4) := by omega
    simp only [h1, h2, h3, ↓reduceIte, show 6 + i - 1 - 1 - 4 = i by omega]
  have hPackRresp : (packRdFifoWord hrdataVal 0#4 0#1 1#1).extractLsb' 1 1 = 0#1 := by
    unfold packRdFifoWord
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.add_zero,
      show (0 < 1) = true by decide, decide_true, Bool.true_and,
      show ¬(1 < 1) by omega, ↓reduceIte, show 1 - 1 = 0 by omega,
      show (0#1).getLsbD 0 = false by decide]
  have hPackRlast : (packRdFifoWord hrdataVal 0#4 0#1 1#1).extractLsb' 0 1 = 1#1 := by
    unfold packRdFifoWord
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.add_zero,
      show (0 < 1) = true by decide, decide_true, Bool.true_and, ↓reduceIte,
      show (1#1).getLsbD 0 = true by decide]
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn, Axi2AhbIdleInv,
    hCmdE, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRd, hRde, hRfm,
    hPackRdata, hPackRresp, hPackRlast]

/-- Common `axi2ahb` post-`AR`-latched 7-cycle read execution against a 2-wait AHB slave
(`HREADY = 1, 1, 0, 0, 1, 1, 1`, matching `AHB2APB`). Shared between `read = 1` and `read = 0`! -/
theorem axi2Ahb_read_body_7cyc (st1 : Axi2AhbState)
    (addr hrdataVal : BitVec 32)
    (hCmdE : st1.cmd.cmdEmpty = 0#1) (hCmdAddr : st1.cmd.cmdAddr = addr)
    (hCmdLen : st1.cmd.cmdLen = 0#4) (hCmdSz : st1.cmd.cmdSize = 1#2)
    (hCmdRd : st1.cmd.cmdRead = 1#1) (hCmdErr : st1.cmd.cmdErr = 0#1)
    (hCc : st1.ctrl.cmdCounter = 0#5) (hRp : st1.ctrl.rdataPhase = 0#1)
    (hWp : st1.ctrl.wdataPhase = 0#1) (hHt : st1.ctrl.htrans = 0#2)
    (hWb : st1.wr.burstCnt = 0#2) (hWde : st1.wr.dataFifo.doutEmpty = 1#1)
    (hWfm : st1.wr.dataFifo.fullMask = 0#31) (hRe : st1.wr.respEmpty = 1#1)
    (hRv : st1.rd.rvalid = 0#1) (hRb : st1.rd.burstCnt = 0#2)
    (hRde : st1.rd.dataFifo.doutEmpty = 1#1) (hRfm : st1.rd.dataFifo.fullMask = 0#31) :
    let idleRdy  := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let idleWait := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 0#1 0#1
    let rdDataIn := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 hrdataVal 1#1 0#1
    let r1 := stepAxi2Ahb st1 idleRdy
    let r2 := stepAxi2Ahb r1.1 idleRdy
    let r3 := stepAxi2Ahb r2.1 idleWait
    let r4 := stepAxi2Ahb r3.1 idleWait
    let r5 := stepAxi2Ahb r4.1 rdDataIn
    let r6 := stepAxi2Ahb r5.1 idleRdy
    let r7 := stepAxi2Ahb r6.1 idleRdy
    r1.2.htrans = 0#2 ∧ r1.2.rvalid = 0#1 ∧
    r2.2.htrans = 2#2 ∧ r2.2.hwrite = 0#1 ∧ r2.2.haddr = addr ∧ r2.2.hsize = 1#2 ∧
    r2.2.rvalid = 0#1 ∧
    r3.2.htrans = 0#2 ∧ r3.2.rvalid = 0#1 ∧
    r4.2.htrans = 0#2 ∧ r4.2.rvalid = 0#1 ∧
    r5.2.htrans = 0#2 ∧ r5.2.rvalid = 0#1 ∧
    r6.2.htrans = 0#2 ∧ r6.2.rvalid = 0#1 ∧
    r7.2.rvalid = 1#1 ∧ r7.2.rdata = hrdataVal ∧ r7.2.rresp = 0#2 ∧ r7.2.rlast = 1#1 ∧
    r7.2.htrans = 0#2 ∧
    Axi2AhbIdleInv r7.1 ∧ r7.1.rd.dataFifo.fifo = st1.rd.dataFifo.fifo := by
  intro idleRdy idleWait rdDataIn r1 r2 r3 r4 r5 r6 r7
  have ⟨o1a, o1b, c1, c2, _c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
        c16, c17, c18, cf1⟩ :=
    step_read_c1 st1 addr hCmdE hCmdAddr hCmdLen hCmdSz hCmdRd hCmdErr
      hCc hRp hWp hHt hWb hWde hWfm hRe hRv hRb hRde hRfm
  have ⟨o2a, o2b, o2c, o2d, o2e, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12,
        d13, d14, d15, cf2⟩ :=
    step_read_c2 r1.1 addr c1 c2 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
  have ⟨o3a, o3b, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, cf3⟩ :=
    step_read_wait r2.1 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
  have ⟨o4a, o4b, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, cf4⟩ :=
    step_read_wait r3.1 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  have ⟨o5a, o5b, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, cf5⟩ :=
    step_read_capture r4.1 hrdataVal f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  have ⟨o6a, o6b, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, cf6⟩ :=
    step_read_rvalid_rise r5.1 hrdataVal g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14
  have ⟨o7a, o7b, o7c, o7d, o7e, hIdle, cf7⟩ :=
    step_read_deliver r6.1 hrdataVal j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  exact ⟨o1a, o1b, o2a, o2b, o2c, o2d, o2e, o3a, o3b, o4a, o4b, o5a, o5b, o6a, o6b,
    o7a, o7b, o7c, o7d, o7e, hIdle,
    cf7.trans (cf6.trans (cf5.trans (cf4.trans (cf3.trans (cf2.trans cf1)))))⟩

/-- **1-Outstanding Aligned Single-Beat Read (`read = 1`, 8 cycles):**
Accepts `AR` on Cycle 0 (`arready = 1`), emits exact single AHB `NONSEQ` read on Cycle 2, waits
across 2 wait cycles (`HREADY = 0, 0`), captures `hrdataVal` on Cycle 5 (`HREADY = 1`), asserts
`RVALID = 1, RDATA = hrdataVal, RRESP = 0, RLAST = 1` on Cycle 7, and returns to `Axi2AhbIdleInv`
with `rd.dataFifo.fifo` completely untouched! -/
theorem axi2Ahb_single_read_from_read1 (st0 : Axi2AhbState)
    (addr hrdataVal : BitVec 32)
    (hInv : Axi2AhbIdleInv st0) (hRd1 : st0.cmd.read = 1#1)
    (hAl : addr.extractLsb' 0 1 = 0#1) :
    let idleRdy  := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 1#1 0#1
    let idleWait := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 0#32 0#1 0#1
    let rdDataIn := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 0#32 0#1 1#1 hrdataVal 1#1 0#1
    let rdIn := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 addr 1#1 1#1 0#32 1#1 0#1
    let r0 := stepAxi2Ahb st0 rdIn
    let r1 := stepAxi2Ahb r0.1 idleRdy
    let r2 := stepAxi2Ahb r1.1 idleRdy
    let r3 := stepAxi2Ahb r2.1 idleWait
    let r4 := stepAxi2Ahb r3.1 idleWait
    let r5 := stepAxi2Ahb r4.1 rdDataIn
    let r6 := stepAxi2Ahb r5.1 idleRdy
    let r7 := stepAxi2Ahb r6.1 idleRdy
    r0.2.arready = 1#1 ∧ r0.2.htrans = 0#2 ∧ r0.2.rvalid = 0#1 ∧
    r1.2.htrans = 0#2 ∧ r1.2.rvalid = 0#1 ∧
    r2.2.htrans = 2#2 ∧ r2.2.hwrite = 0#1 ∧ r2.2.haddr = addr ∧ r2.2.hsize = 1#2 ∧
    r2.2.rvalid = 0#1 ∧
    r3.2.htrans = 0#2 ∧ r3.2.rvalid = 0#1 ∧
    r4.2.htrans = 0#2 ∧ r4.2.rvalid = 0#1 ∧
    r5.2.htrans = 0#2 ∧ r5.2.rvalid = 0#1 ∧
    r6.2.htrans = 0#2 ∧ r6.2.rvalid = 0#1 ∧
    r7.2.rvalid = 1#1 ∧ r7.2.rdata = hrdataVal ∧ r7.2.rresp = 0#2 ∧ r7.2.rlast = 1#1 ∧
    r7.2.htrans = 0#2 ∧
    Axi2AhbIdleInv r7.1 ∧ r7.1.rd.dataFifo.fifo = st0.rd.dataFifo.fifo := by
  rcases hInv with ⟨hCe, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm⟩
  intro idleRdy idleWait rdDataIn rdIn r0
  have hStep0 :
      r0.2.arready = 1#1 ∧ r0.2.htrans = 0#2 ∧ r0.2.rvalid = 0#1 ∧
      r0.1.cmd.cmdEmpty = 0#1 ∧ r0.1.cmd.cmdAddr = addr ∧ r0.1.cmd.cmdLen = 0#4 ∧
      r0.1.cmd.cmdSize = 1#2 ∧ r0.1.cmd.cmdRead = 1#1 ∧ r0.1.cmd.cmdErr = 0#1 ∧
      r0.1.ctrl.cmdCounter = 0#5 ∧ r0.1.ctrl.rdataPhase = 0#1 ∧ r0.1.ctrl.wdataPhase = 0#1 ∧
      r0.1.ctrl.htrans = 0#2 ∧ r0.1.wr.burstCnt = 0#2 ∧ r0.1.wr.dataFifo.doutEmpty = 1#1 ∧
      r0.1.wr.dataFifo.fullMask = 0#31 ∧ r0.1.wr.respEmpty = 1#1 ∧
      r0.1.rd.rvalid = 0#1 ∧ r0.1.rd.burstCnt = 0#2 ∧ r0.1.rd.dataFifo.doutEmpty = 1#1 ∧
      r0.1.rd.dataFifo.fullMask = 0#31 ∧ r0.1.rd.dataFifo.fifo = st0.rd.dataFifo.fifo := by
    dsimp only [r0, rdIn]; rw [stepAxi2Ahb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn,
      hCe, hRd1, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm, hAl]
  rcases hStep0 with ⟨ho0, ho1, ho2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
    s11, s12, s13, s14, s15, s16, s17, s18, sFifo⟩
  have hBody := axi2Ahb_read_body_7cyc r0.1 addr hrdataVal
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18
  rw [sFifo] at hBody
  exact ⟨ho0, ho1, ho2, hBody⟩

/-- **1-Outstanding Aligned Single-Beat Read (`read = 0`, arb-flip cycle):**
Cycle 0 flips `read := 1#1` (`arready = 0`, preserving `Axi2AhbIdleInv`), after which
`axi2Ahb_single_read_from_read1` executes the 8-cycle read transaction! -/
theorem axi2Ahb_single_read_flip_from_read0 (st0 : Axi2AhbState)
    (addr : BitVec 32)
    (hInv : Axi2AhbIdleInv st0) (hRd0 : st0.cmd.read = 0#1) :
    let rdIn := axil2AhbIn 0#32 0#1 0#32 0#4 0#1 1#1 addr 1#1 1#1 0#32 1#1 0#1
    let (stA, outA) := stepAxi2Ahb st0 rdIn
    outA.arready = 0#1 ∧ outA.htrans = 0#2 ∧ outA.rvalid = 0#1 ∧
    Axi2AhbIdleInv stA ∧ stA.cmd.read = 1#1 ∧ stA.rd.dataFifo.fifo = st0.rd.dataFifo.fifo := by
  rcases hInv with ⟨hCe, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm⟩
  dsimp only; rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, axil2AhbIn, Axi2AhbIdleInv,
    hCe, hRd0, hCc, hRp, hWp, hHt, hWb, hWde, hWfm, hRe, hRv, hRb, hRde, hRfm]

/-! ## 6. Mechanical Quirk Witness Theorems (`M2`, `M5`, `M6`) (`<= std3`) -/

/-- **Quirk M2 Witness (`deps/axi2ahb/axi2ahb_wr_fifo.v:46`):**
`axi2ahb` completely ignores `WSTRB` — next state and outputs are bit-identical for ANY two
byte-strobe masks `s1, s2 : BitVec 4`. -/
theorem axi2Ahb_quirk_m2_ignores_wstrb (st : Axi2AhbState) (inp : Axi2AhbIn) (s1 s2 : BitVec 4) :
    stepAxi2Ahb st { inp with wstrb := s1 } = stepAxi2Ahb st { inp with wstrb := s2 } := by
  rw [stepAxi2Ahb_eq_spec, stepAxi2Ahb_eq_spec]
  rfl

/-- **Quirk M5 Witness (`deps/axi2ahb/axi2ahb_wr_fifo.v:121-131`):**
If `resp_fifo` is already full (`st.wr.respEmpty = 0#1`) and `BREADY = 0#1` when a second AHB
write finishes (`wdataPhase = 1, hready = 1, htrans = IDLE`), `axi2ahb_wr_fifo` silently drops
the second write response (leaving `respEmpty = 0`, `brespHi` and `bid` unchanged!). -/
theorem axi2Ahb_quirk_m5_resp_full_drops_bvalid (st : Axi2AhbState) (inp : Axi2AhbIn)
    (hRst : inp.rst = 0#1) (hFull : st.wr.respEmpty = 0#1) (hNoBready : inp.bready = 0#1)
    (hWdp : st.ctrl.wdataPhase = 1#1) (hHrdy : inp.hready = 1#1) (hIdle : st.ctrl.htrans = 0#2) :
    let st' := (stepAxi2Ahb st inp).1
    st'.wr.respEmpty = 0#1 ∧ st'.wr.brespHi = st.wr.brespHi ∧ st'.wr.bid = st.wr.bid := by
  dsimp only
  rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbWrFifoSpec, hRst, hFull, hNoBready, hWdp, hHrdy, hIdle]

/-- **Quirk M6 Witness (`deps/axi2ahb/axi2ahb_cmd.v:143`):**
When `ahb_finish` fires in the AHB address phase (`htrans = NONSEQ, hready = 1`,
`cmdCounter = cmdLen`) with no simultaneous push (`awvalid = 0, arvalid = 0`), `cmd_fifo` pops
immediately and clears `cmdErr := 0#1` BEFORE the AHB data phase samples `cmdErr`! -/
theorem axi2Ahb_quirk_m6_cmd_pop_clears_err (st : Axi2AhbState) (inp : Axi2AhbIn)
    (hRst : inp.rst = 0#1) (hNoAw : inp.awvalid = 0#1) (hNoAr : inp.arvalid = 0#1)
    (hNonseq : st.ctrl.htrans = 2#2) (hHrdy : inp.hready = 1#1)
    (hLast : st.ctrl.cmdCounter = st.cmd.cmdLen.zeroExtend 5) :
    let st' := (stepAxi2Ahb st inp).1
    st'.cmd.cmdEmpty = 1#1 ∧ st'.cmd.cmdErr = 0#1 ∧ st'.cmd.cmdId = 0#4 := by
  dsimp only
  rw [stepAxi2Ahb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbCmdSpec, hRst, hNoAw, hNoAr, hNonseq, hHrdy, hLast]

end

/-! ## 7. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb.qAxi2Ahb_wf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qAxi2Ahb_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb.axi2Ahb_single_write_from_read0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axi2Ahb_single_write_from_read0

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb.axi2Ahb_single_read_from_read1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axi2Ahb_single_read_from_read1

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb.axi2Ahb_quirk_m2_ignores_wstrb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axi2Ahb_quirk_m2_ignores_wstrb

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
