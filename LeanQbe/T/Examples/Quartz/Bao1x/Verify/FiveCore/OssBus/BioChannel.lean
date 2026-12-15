/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x OSS BIO Channel (`axil_cdc` → `axi2ahb` → `AHB2APB`)

Exact two-clock Quartz composition of a single open-source BIO channel in `baochip-1x`
(`oss-sim` @ `40a7b05be`, `verilate/bao_common.py` + `deps/soc_oss/bio_bdma_adapter.py`):
`axil_cdc` (`clkmode = 2'b00`, `sys_clk` → `p_clk`) → `axi2ahb` (`AXILite2AHBAdapter`) →
`AHB2APB` (`deps/soc_oss/apb.py`, parameterized by `base : BitVec 24`).

### Exact Flop Accounting (`2,842` Compositional vs `2,607` Yosys-Specialized Netlist)
- **Compositional `qBioChannel base` (`BioChanState`, `2,842` FF):**
  `qAxilCdc` (`330` FF) + `qAxi2Ahb` (`2,428` FF) + `qAhb2Apb base` (`84` FF) = `2,842` FF.
- **Yosys `0.65` synthesized `oss_bio_chan_gl.v` (`OssBioChanState`, `2,607` FF exact):**
  - `sys_clk` domain: `129` FF (`65` wr + `64` rd).
  - `p_clk` domain: `2,478` FF (`65` cdc.wr + `64` cdc.rd + `28` cmd + `35` ctrl + `1,070` wr +
    `1,133` rd + `83` ahb2apb).
  - Exact `235`-FF constant/dead elimination (`72` CDC + `162` `axi2ahb` + `1` `AHB2APB`)
    documented via `projBioChanToNetlist` and `BioChanDeadBitsInv`.

### Verification Summary (`<= std3`)
1. Exact flop accounting (`2,842` compositional, `2,607` netlist, `235` constant/dead FFs).
2. Modular `.Wf` certificates (`qAxi2AhbOut_wf`, `qBioChannel_wf`) and exact `stepBioChannel_split`.
3. `A4 BioResetOK` reachability (`bioChannel_reset_reaches_inv`) from arbitrary unreset RAM/syncs.
4. Direct 9-port address-map bridge to `AmbaBus.decodeBioPort` (`bioPort_ahb2ApbInRange`).
5. Trace-level CDC safety & payload stability (`bioChannel_cdc_trace_safety`).
6. Coupled `p_clk` bridge (`axi2ahb` + `AHB2APB`) write/read theorems (`pBridge_write_from_read0`,
   `pBridge_write_from_read1`, `pBridge_read_from_read1`, `pBridge_read_from_read0`) proving
   **exact single APB ACCESS** and **zero early `BVALID`** (`BVALID` rises strictly after APB
   ACCESS completes).
7. Full two-clock single-channel AXI4-Lite → BIO APB refinement theorems
   (`bioChannel_write_refines_apb`, `bioChannel_read_refines_apb`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb

public section

/-! ## 1. Compositional (`2,842` FF) and Netlist-Exact (`2,607` FF) Schemas -/

quartz_struct! BioChanTicks where
  tick_sys_clk : BitVec 1
  tick_p_clk   : BitVec 1

quartz_struct! BioChanIn where
  ticks   : BioChanTicks
  sys_rst : BitVec 1
  p_rst   : BitVec 1
  s       : AxilReq
  prdata  : BitVec 32
  pready  : BitVec 1
  pslverr : BitVec 1

quartz_struct! BioChanOut where
  s       : AxilRsp
  paddr   : BitVec 12
  psel    : BitVec 1
  penable : BitVec 1
  pwdata  : BitVec 32
  pwrite  : BitVec 1
  pstrb   : BitVec 4
  pactive : BitVec 1

-- Compositional `qBioChannel` state: `330` (`axil_cdc`) + `2,428` (`axi2ahb`) + `84` (`AHB2APB`)
-- = `2,842` FF (`hasNoPadding = true`).
quartz_struct! BioChanState where
  cdc : AxilCdcState
  a2a : Axi2AhbState
  apb : Ahb2ApbState

-- Exact Yosys 0.65 netlist-specialized state schema matching `oss_bio_chan_gl.v` (`2,607` FF).
quartz_struct! OssCdcWrDomState where
  state     : BitVec 2
  flag      : BitVec 1
  flagSync1 : BitVec 1
  flagSync2 : BitVec 1
  awaddr24  : BitVec 24
  awvalid   : BitVec 1
  wdata     : BitVec 32
  wvalid    : BitVec 1
  brespHi   : BitVec 1
  bvalid    : BitVec 1
quartz_struct! OssCdcRdDomState where
  state     : BitVec 2
  flag      : BitVec 1
  flagSync1 : BitVec 1
  flagSync2 : BitVec 1
  araddr24  : BitVec 24
  arvalid   : BitVec 1
  rdata     : BitVec 32
  rrespHi   : BitVec 1
  rvalid    : BitVec 1
quartz_struct! OssBioChanSysDomState where
  wr : OssCdcWrDomState
  rd : OssCdcRdDomState
quartz_struct! OssAxi2AhbCmdState where
  read      : BitVec 1
  cmdEmpty  : BitVec 1
  cmdAddr23 : BitVec 23
  cmdSize0  : BitVec 1
  cmdRead   : BitVec 1
  cmdErr    : BitVec 1
quartz_struct! OssAxi2AhbCtrlState where
  cmdCounter : BitVec 5
  rdataPhase : BitVec 1
  wdataPhase : BitVec 1
  htrans     : BitVec 2
  hwrite     : BitVec 1
  haddr24    : BitVec 24
  hsize0     : BitVec 1
quartz_struct! OssAxi2AhbWrState where
  burstCnt  : BitVec 2
  dataFifo  : PrgenFifo32State
  respEmpty : BitVec 1
  brespHi   : BitVec 1
quartz_struct! OssPrgenFifo34State where
  dout      : BitVec 34
  doutEmpty : BitVec 1
  ptrIn     : BitVec 5
  ptrOut    : BitVec 5
  fullMask  : BitVec 31
  fifo      : QVec (BitVec 34) 31
quartz_struct! OssAxi2AhbRdState where
  rvalid   : BitVec 1
  burstCnt : BitVec 2
  dataFifo : OssPrgenFifo34State
quartz_struct! OssAhb2ApbState where
  fsm     : BitVec 2
  paddr   : BitVec 12
  penable : BitVec 1
  psel    : BitVec 1
  pstrb2  : BitVec 2
  pwdata  : BitVec 32
  pwrite  : BitVec 1
  rdata   : BitVec 32
quartz_struct! OssBioChanPDomState where
  cdcWr   : OssCdcWrDomState
  cdcRd   : OssCdcRdDomState
  cmd     : OssAxi2AhbCmdState
  ctrl    : OssAxi2AhbCtrlState
  wr      : OssAxi2AhbWrState
  rd      : OssAxi2AhbRdState
  ahb2apb : OssAhb2ApbState
quartz_struct! OssBioChanState where
  sysDom : OssBioChanSysDomState
  pDom   : OssBioChanPDomState

/-- Exact flop accounting matching `oss_bio_chan_gl.v` (`2,607` FF = `129` `sys_clk` + `2,478`
`p_clk`) and compositional `qBioChannel` (`2,842` FF, difference = `235` constant/dead FFs). -/
theorem bioChannel_flop_accounting :
    BioChanState.qtype.size = 2842 ∧ BioChanState.qtype.hasNoPadding = true ∧
    BioChanState.qtype.wf = true ∧
    BioChanIn.qtype.hasNoPadding = true ∧ BioChanOut.qtype.hasNoPadding = true ∧
    OssBioChanSysDomState.qtype.size = 129 ∧
    OssBioChanPDomState.qtype.size = 2478 ∧
    OssBioChanState.qtype.size = 2607 ∧
    OssBioChanState.qtype.size = ossBioChanSynthPin.flopCount ∧
    OssBioChanState.qtype.hasNoPadding = true ∧ OssBioChanState.qtype.wf = true ∧
    BioChanState.qtype.size - OssBioChanState.qtype.size = 235 := by
  decide

/-- Strip the constant-0 4-bit `RID` field `[5:2]` from a 38-bit `rd_fifo` entry. -/
@[expose] def packRd38To34 (w : BitVec 38) : BitVec 34 :=
  (w.extractLsb' 6 32 ++ w.extractLsb' 0 2).cast (by decide)

/-- Map a function elementwise across a `QVec`. -/
@[expose] def qVecMap {α β : Type} (f : α → β) : {n : Nat} → QVec α n → QVec β n
  | 0, .nil => .nil
  | _ + 1, .cons h t => .cons (f h) (qVecMap f t)

/-- Explicit state projection from compositional `BioChanState` (`2,842` FF) to the exact
Yosys `0.65` synthesized flop vector `OssBioChanState` (`2,607` FF). -/
@[expose] def projBioChanToNetlist (st : BioChanState) : OssBioChanState :=
  let ws := st.cdc.wr.sDom; let wm := st.cdc.wr.mDom
  let rs := st.cdc.rd.sDom; let rm := st.cdc.rd.mDom
  { sysDom :=
      { wr :=
          { state := ws.s_state_reg, flag := ws.s_flag_reg
          , flagSync1 := ws.m_flag_sync_reg_1, flagSync2 := ws.m_flag_sync_reg_2
          , awaddr24 := ws.s_axil_awaddr_reg.extractLsb' 0 24, awvalid := ws.s_axil_awvalid_reg
          , wdata := ws.s_axil_wdata_reg, wvalid := ws.s_axil_wvalid_reg
          , brespHi := ws.s_axil_bresp_reg.extractLsb' 1 1, bvalid := ws.s_axil_bvalid_reg }
      , rd :=
          { state := rs.s_state_reg, flag := rs.s_flag_reg
          , flagSync1 := rs.m_flag_sync_reg_1, flagSync2 := rs.m_flag_sync_reg_2
          , araddr24 := rs.s_axil_araddr_reg.extractLsb' 0 24, arvalid := rs.s_axil_arvalid_reg
          , rdata := rs.s_axil_rdata_reg, rrespHi := rs.s_axil_rresp_reg.extractLsb' 1 1
          , rvalid := rs.s_axil_rvalid_reg } }
  , pDom :=
      { cdcWr :=
          { state := wm.m_state_reg, flag := wm.m_flag_reg
          , flagSync1 := wm.s_flag_sync_reg_1, flagSync2 := wm.s_flag_sync_reg_2
          , awaddr24 := wm.m_axil_awaddr_reg.extractLsb' 0 24, awvalid := wm.m_axil_awvalid_reg
          , wdata := wm.m_axil_wdata_reg, wvalid := wm.m_axil_wvalid_reg
          , brespHi := wm.m_axil_bresp_reg.extractLsb' 1 1, bvalid := wm.m_axil_bvalid_reg }
      , cdcRd :=
          { state := rm.m_state_reg, flag := rm.m_flag_reg
          , flagSync1 := rm.s_flag_sync_reg_1, flagSync2 := rm.s_flag_sync_reg_2
          , araddr24 := rm.m_axil_araddr_reg.extractLsb' 0 24, arvalid := rm.m_axil_arvalid_reg
          , rdata := rm.m_axil_rdata_reg, rrespHi := rm.m_axil_rresp_reg.extractLsb' 1 1
          , rvalid := rm.m_axil_rvalid_reg }
      , cmd :=
          { read := st.a2a.cmd.read, cmdEmpty := st.a2a.cmd.cmdEmpty
          , cmdAddr23 := st.a2a.cmd.cmdAddr.extractLsb' 1 23
          , cmdSize0 := st.a2a.cmd.cmdSize.extractLsb' 0 1
          , cmdRead := st.a2a.cmd.cmdRead, cmdErr := st.a2a.cmd.cmdErr }
      , ctrl :=
          { cmdCounter := st.a2a.ctrl.cmdCounter, rdataPhase := st.a2a.ctrl.rdataPhase
          , wdataPhase := st.a2a.ctrl.wdataPhase, htrans := st.a2a.ctrl.htrans
          , hwrite := st.a2a.ctrl.hwrite, haddr24 := st.a2a.ctrl.haddr.extractLsb' 0 24
          , hsize0 := st.a2a.ctrl.hsize.extractLsb' 0 1 }
      , wr :=
          { burstCnt := st.a2a.wr.burstCnt, dataFifo := st.a2a.wr.dataFifo
          , respEmpty := st.a2a.wr.respEmpty, brespHi := st.a2a.wr.brespHi }
      , rd :=
          { rvalid := st.a2a.rd.rvalid, burstCnt := st.a2a.rd.burstCnt
          , dataFifo :=
              { dout := packRd38To34 st.a2a.rd.dataFifo.dout
              , doutEmpty := st.a2a.rd.dataFifo.doutEmpty
              , ptrIn := st.a2a.rd.dataFifo.ptrIn, ptrOut := st.a2a.rd.dataFifo.ptrOut
              , fullMask := st.a2a.rd.dataFifo.fullMask
              , fifo := qVecMap packRd38To34 st.a2a.rd.dataFifo.fifo } }
      , ahb2apb :=
          { fsm := st.apb.fsm, paddr := st.apb.paddr, penable := st.apb.penable
          , psel := st.apb.psel, pstrb2 := st.apb.pstrbLo.extractLsb' 0 2
          , pwdata := st.apb.pwdata, pwrite := st.apb.pwrite, rdata := st.apb.rdata } } }

/-- Constant/dead-bit invariant capturing the exact `235` FFs eliminated by Yosys `0.65` in
`oss_bio_chan_gl.v` (`clkmode = 0`, `prot = 0`, `resp[0] = 0`, `ID/LEN = 0`, `hsize[1] = 0`,
`pstrb[3:2] = 0` from M1). -/
@[expose] def BioChanDeadBitsInv (st : BioChanState) : Prop :=
  CdcWr.ClkModeSettled 0#2 st.cdc.wr ∧ CdcRd.ClkModeSettled 0#2 st.cdc.rd ∧
  st.cdc.wr.sDom.s_axil_awprot_reg = 0#3 ∧ st.cdc.wr.mDom.m_axil_awprot_reg = 0#3 ∧
  st.cdc.rd.sDom.s_axil_arprot_reg = 0#3 ∧ st.cdc.rd.mDom.m_axil_arprot_reg = 0#3 ∧
  st.cdc.wr.sDom.s_axil_bresp_reg.extractLsb' 0 1 = 0#1 ∧
  st.cdc.wr.mDom.m_axil_bresp_reg.extractLsb' 0 1 = 0#1 ∧
  st.cdc.rd.sDom.s_axil_rresp_reg.extractLsb' 0 1 = 0#1 ∧
  st.cdc.rd.mDom.m_axil_rresp_reg.extractLsb' 0 1 = 0#1 ∧
  st.a2a.cmd.cmdId = 0#4 ∧ st.a2a.cmd.cmdLen = 0#4 ∧
  st.a2a.cmd.cmdSize.extractLsb' 1 1 = 0#1 ∧
  st.a2a.cmd.cmdAddr.extractLsb' 0 1 = st.a2a.cmd.cmdErr ∧
  st.a2a.ctrl.hburst = 0#3 ∧ st.a2a.ctrl.hsize.extractLsb' 1 1 = 0#1 ∧
  st.a2a.wr.bid = 0#4 ∧ st.apb.pstrbLo.extractLsb' 2 1 = 0#1

/-! ## 2. Compositional Quartz Module `qBioChannel` & `.Wf` (`<= std3`) -/

/-- Pure Moore output combinational kernel for `axi2ahb`. -/
@[expose] def qAxi2AhbOut : QCombModule Axi2AhbState.qtype Axi2AhbOut.qtype :=
  mkCombE "axi2ahb_out" fun st =>
    (quartz|
      let arReady    := st.cmd.cmdEmpty && st.cmd.read
      let awReady    := st.cmd.cmdEmpty && !st.cmd.read
      let wrDataFull := st.wr.dataFifo.fullMask == 0x7FFFFFFF#31
      let wrBFull    := st.wr.burstCnt == 3#2
      let wready     := !wrDataFull && !wrBFull
      let rdDout     := st.rd.dataFifo.dout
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
      , hwdata  := st.wr.dataFifo.dout : Axi2AhbOut })

theorem qAxi2AhbOut_wf : qAxi2AhbOut.Wf := by
  intro var1 var2 fn1 fn2; dsimp only [qAxi2AhbOut, mkCombE]; fast_quartz_wf

/-- Step function for `qBioChannel base` wiring `qAxilCdc` (`clkmode = 0#2`), `qAxi2Ahb`
(`AXILite2AHBAdapter`), and `qAhb2Apb base` with independent `tick_sys_clk`/`tick_p_clk`. -/
@[expose] def bioChanStepFn (base : BitVec 24) (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair BioChanState.qtype BioChanIn.qtype)
                (.pair BioChanState.qtype BioChanOut.qtype) :=
  let apbMod := qAhb2Apb base
  (quartz|
    use cdcOutFn := qAxilCdcOut
    use a2aOutFn := qAxi2AhbOut
    use cdcFn    := qAxilCdc
    use a2aFn    := qAxi2Ahb
    use apbFn    := apbMod
    fn step_bio_chan (arg : .pair BioChanState.qtype BioChanIn.qtype) :
        .pair BioChanState.qtype BioChanOut.qtype :=
      let (st, inp) := arg
      let cdcO0 := cdcOutFn(st.cdc)
      let a2aO0 := a2aOutFn(st.a2a)
      let apbIsAddr := st.apb.fsm == 0#2
      let apbResp   := if apbIsAddr then 0#1 else inp.pslverr
      let cdcIn : AxilCdcIn :=
        { ticks   := { tick_s_clk := inp.ticks.tick_sys_clk, tick_m_clk := inp.ticks.tick_p_clk }
        , clkmode := 0#2
        , s :=
            { s_rst := inp.sys_rst
            , s :=
                { aw := { addr := inp.s.aw.addr, prot := 0#3, valid := inp.s.aw.valid }
                , w := inp.s.w, bready := inp.s.bready
                , ar := { addr := inp.s.ar.addr, prot := 0#3, valid := inp.s.ar.valid }
                , rready := inp.s.rready } }
        , m :=
            { m_rst := inp.p_rst
            , m :=
                { awready := a2aO0.awready, wready := a2aO0.wready
                , b := { resp := a2aO0.bresp, valid := a2aO0.bvalid }
                , arready := a2aO0.arready
                , r := { data := a2aO0.rdata, resp := a2aO0.rresp, valid := a2aO0.rvalid } } } }
      let tkP := inp.ticks.tick_p_clk
      let a2aIn : Axi2AhbIn :=
        { rst := inp.p_rst, awid := 0#4, awaddr := cdcO0.m.aw.addr, awlen := 0#4, awsize := 1#2
        , awvalid := if tkP then cdcO0.m.aw.valid else 0#1
        , wid := 0#4, wdata := cdcO0.m.w.data, wstrb := cdcO0.m.w.strb, wlast := 1#1
        , wvalid := if tkP then cdcO0.m.w.valid else 0#1
        , bready := cdcO0.m.bready, arid := 0#4, araddr := cdcO0.m.ar.addr, arlen := 0#4
        , arsize := 1#2, arvalid := if tkP then cdcO0.m.ar.valid else 0#1
        , rready := cdcO0.m.rready, hrdata := st.apb.rdata
        , hready := if tkP then apbIsAddr else 0#1, hresp := apbResp }
      let apbIn : Ahb2ApbIn :=
        { rst := inp.p_rst, addr := a2aO0.haddr, burst := a2aO0.hburst, mastlock := 0#1
        , prot := 0#4, size := zext(3, a2aO0.hsize), trans := a2aO0.htrans
        , wdata := a2aO0.hwdata, write := a2aO0.hwrite, sel := 0#1
        , prdata := inp.prdata, pready := inp.pready, pslverr := inp.pslverr }
      let (cdcNext, cdcOut) := cdcFn((st.cdc, cdcIn))
      let (a2aRaw, _a2aOut) := a2aFn((st.a2a, a2aIn))
      let (apbRaw, apbOut)  := apbFn((st.apb, apbIn))
      let a2aNext := if tkP || inp.p_rst then a2aRaw else st.a2a
      let apbNext := if tkP then apbRaw else st.apb
      let out : BioChanOut :=
        { s := cdcOut.s, paddr := apbOut.paddr, psel := apbOut.psel, penable := apbOut.penable
        , pwdata := apbOut.pwdata, pwrite := apbOut.pwrite, pstrb := apbOut.pstrb
        , pactive := apbOut.pactive }
      ({ cdc := cdcNext, a2a := a2aNext, apb := apbNext : BioChanState }, out))

/-- Canonical compositional Quartz sequential module for an OSS BIO channel (`2,842` FF). -/
@[expose] def qBioChannel (base : BitVec 24) :
    QSeqModule BioChanIn.qtype BioChanState.qtype BioChanOut.qtype :=
  mkSeq "oss_bio_chan" (fun {var fn} => bioChanStepFn base var fn)

theorem qBioChannel_wf (base : BitVec 24) : (qBioChannel base).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qBioChannel, mkSeq, bioChanStepFn]
  refine FastWf.QFnsRel.bindClosed qAxilCdcOut_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxi2AhbOut_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxilCdc_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxi2Ahb_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed (qAhb2Apb_wf base).1 fun _ _ => ?_
  fast_quartz_wf

/-- Typed one-cycle step wrapper for `qBioChannel base`. -/
@[expose] def stepBioChannel (base : BitVec 24) (st : BioChanState) (inp : BioChanIn) :
    BioChanState × BioChanOut :=
  let r := (qBioChannel base).stepFn st.toQ inp.toQ
  (BioChanState.ofQ r.1, BioChanOut.ofQ r.2)

/-- Typed state at cycle `n` along a `BioChanIn` trace. -/
@[expose] def bioChanStateAt (base : BitVec 24) (s0 : BioChanState) (tr : Nat → BioChanIn) :
    Nat → BioChanState
  | 0 => s0
  | n + 1 => (stepBioChannel base (bioChanStateAt base s0 tr n) (tr n)).1

/-- Typed output at cycle `n` along a `BioChanIn` trace. -/
@[expose] def bioChanOutAt (base : BitVec 24) (s0 : BioChanState) (tr : Nat → BioChanIn)
    (n : Nat) : BioChanOut :=
  (stepBioChannel base (bioChanStateAt base s0 tr n) (tr n)).2

/-! ## 3. Exact Step Split, `A4` Reset, 9-Port Address Bridge & CDC Trace Safety -/

/-- Exact `AxilCdcIn` wired into `qAxilCdc` on a cycle of `qBioChannel`. -/
@[expose] def bioChanCdcIn (st : BioChanState) (inp : BioChanIn) : AxilCdcIn :=
  let a2aO0 := axi2AhbOutSpec st.a2a
  { ticks   := { tick_s_clk := inp.ticks.tick_sys_clk, tick_m_clk := inp.ticks.tick_p_clk }
  , clkmode := 0#2
  , s :=
      { s_rst := inp.sys_rst
      , s :=
          { aw := { addr := inp.s.aw.addr, prot := 0#3, valid := inp.s.aw.valid }
          , w := inp.s.w, bready := inp.s.bready
          , ar := { addr := inp.s.ar.addr, prot := 0#3, valid := inp.s.ar.valid }
          , rready := inp.s.rready } }
  , m :=
      { m_rst := inp.p_rst
      , m :=
          { awready := a2aO0.awready, wready := a2aO0.wready
          , b := { resp := a2aO0.bresp, valid := a2aO0.bvalid }
          , arready := a2aO0.arready
          , r := { data := a2aO0.rdata, resp := a2aO0.rresp, valid := a2aO0.rvalid } } } }

/-- Exact `Axi2AhbIn` wired into `qAxi2Ahb` on a cycle of `qBioChannel`. -/
@[expose] def bioChanA2aIn (st : BioChanState) (inp : BioChanIn) : Axi2AhbIn :=
  let cdcO0 := cdcOut st.cdc
  let tkP := inp.ticks.tick_p_clk == 1#1
  let apbIsAddr := st.apb.fsm == 0#2
  { rst := inp.p_rst, awid := 0#4, awaddr := cdcO0.m.aw.addr, awlen := 0#4, awsize := 1#2
  , awvalid := if tkP then cdcO0.m.aw.valid else 0#1
  , wid := 0#4, wdata := cdcO0.m.w.data, wstrb := cdcO0.m.w.strb, wlast := 1#1
  , wvalid := if tkP then cdcO0.m.w.valid else 0#1
  , bready := cdcO0.m.bready, arid := 0#4, araddr := cdcO0.m.ar.addr, arlen := 0#4
  , arsize := 1#2, arvalid := if tkP then cdcO0.m.ar.valid else 0#1
  , rready := cdcO0.m.rready, hrdata := st.apb.rdata
  , hready := if tkP then BitVec.ofBool apbIsAddr else 0#1
  , hresp := if apbIsAddr then 0#1 else inp.pslverr }

/-- Exact `Ahb2ApbIn` wired into `qAhb2Apb` on a cycle of `qBioChannel`. -/
@[expose] def bioChanApbIn (st : BioChanState) (inp : BioChanIn) : Ahb2ApbIn :=
  let a2aO0 := axi2AhbOutSpec st.a2a
  { rst := inp.p_rst, addr := a2aO0.haddr, burst := a2aO0.hburst, mastlock := 0#1
  , prot := 0#4, size := a2aO0.hsize.zeroExtend 3, trans := a2aO0.htrans
  , wdata := a2aO0.hwdata, write := a2aO0.hwrite, sel := 0#1
  , prdata := inp.prdata, pready := inp.pready, pslverr := inp.pslverr }
private theorem bv1_ne0_eq1 (x : BitVec 1) : (x != 0#1) = (x == 1#1) := by revert x; decide
private theorem bv1_or_eq1 (a b : BitVec 1) :
    ((a ||| b) == 1#1) = ((a == 1#1) || (b == 1#1)) := by revert a b; decide
private theorem bv1_and_ofBool (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a == 1#1) && (b == 1#1)) := by revert a b; decide
private theorem bv1_eq0_not (x : BitVec 1) : (x == 0#1) = !(x == 1#1) := by revert x; decide
private theorem bv1_ofBool_eq1 (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl
private theorem bv1_not_to_ofBool (x : BitVec 1) : BitVec.ofBool (x == 0#1) = ~~~x := by
  revert x; decide
private theorem bv1_not_eq1 (x : BitVec 1) : ((~~~x) == 1#1) = !(x == 1#1) := by revert x; decide
private theorem bv1_ofBool_not_eq1 (x : BitVec 1) : BitVec.ofBool (!(x == 1#1)) = ~~~x := by
  revert x; decide
private theorem qAxilCdcOut_eq (st : AxilCdcState) :
    AxilCdcOut.ofQ (qAxilCdcOut.eval st.toQ) = cdcOut st := by
  cases st with | mk wr rd =>
  cases wr; cases rd
  dsimp only [QCombModule.eval, qAxilCdcOut, mkCombE, axilCdcMooreOut, axilCdcWrMooreOut,
    axilCdcRdMooreOut, cdcOut, cdcOutOf, wrOut, rdOut,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    AxilCdcState.qtype, AxilCdcWrState.qtype, AxilCdcRdState.qtype,
    AxilCdcWrSDomState.qtype, AxilCdcWrMDomState.qtype,
    AxilCdcRdSDomState.qtype, AxilCdcRdMDomState.qtype,
    AxilCdcOut.qtype, AxilCdcWrOut.qtype, AxilCdcRdOut.qtype,
    AxilReq.qtype, AxilRsp.qtype, AxilWrReq.qtype, AxilWrRsp.qtype,
    AxilRdReq.qtype, AxilRdRsp.qtype, AxilAddr.qtype, AxilW.qtype, AxilB.qtype, AxilR.qtype,
    AxilCdcState.toQ, AxilCdcWrState.toQ, AxilCdcRdState.toQ,
    AxilCdcWrSDomState.toQ, AxilCdcWrMDomState.toQ, AxilCdcRdSDomState.toQ, AxilCdcRdMDomState.toQ,
    AxilCdcOut.ofQ, AxilReq.ofQ, AxilRsp.ofQ, AxilAddr.ofQ, AxilW.ofQ, AxilB.ofQ, AxilR.ofQ]
  simp only [bv1_not_to_ofBool]
private theorem qAxi2AhbOut_eq (st : Axi2AhbState) :
    Axi2AhbOut.ofQ (qAxi2AhbOut.eval st.toQ) = axi2AhbOutSpec st := by
  cases st with | mk cmd ctrl wr rd =>
  cases cmd; cases ctrl
  cases wr with | mk bc df re bh bid =>
  cases df
  cases rd with | mk rv rbc rdf =>
  cases rdf
  dsimp only [QCombModule.eval, qAxi2AhbOut, mkCombE, axi2AhbOutSpec,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Axi2AhbState.qtype, Axi2AhbCmdState.qtype, Axi2AhbCtrlState.qtype,
    Axi2AhbWrFifoState.qtype, Axi2AhbRdFifoState.qtype, PrgenFifo32State.qtype,
    PrgenFifo38State.qtype, Axi2AhbOut.qtype,
    Axi2AhbState.toQ, Axi2AhbCmdState.toQ, Axi2AhbCtrlState.toQ,
    Axi2AhbWrFifoState.toQ, Axi2AhbRdFifoState.toQ, PrgenFifo32State.toQ, PrgenFifo38State.toQ,
    Axi2AhbOut.ofQ]
  simp only [bv1_eq0_not, bv1_ofBool_eq1, bv1_and_ofBool, bv1_not_eq1, bv1_ofBool_not_eq1]

/-- **Exact 3-module decomposition of `stepBioChannel`:** decomposes one step of `qBioChannel base`
identically into `stepCdc`, `stepAxi2Ahb`, and `stepAhb2Apb base` without unfolding any sub-FSM. -/
theorem stepBioChannel_split (base : BitVec 24) (st : BioChanState) (inp : BioChanIn) :
    let cdcR := stepCdc st.cdc (bioChanCdcIn st inp)
    let a2aR := stepAxi2Ahb st.a2a (bioChanA2aIn st inp)
    let apbR := stepAhb2Apb base st.apb (bioChanApbIn st inp)
    stepBioChannel base st inp =
      ({ cdc := cdcR.1
       , a2a := if (inp.ticks.tick_p_clk == 1#1) || (inp.p_rst == 1#1) then a2aR.1 else st.a2a
       , apb := if inp.ticks.tick_p_clk == 1#1 then apbR.1 else st.apb },
       { s := cdcR.2.s, paddr := apbR.2.paddr, psel := apbR.2.psel, penable := apbR.2.penable
       , pwdata := apbR.2.pwdata, pwrite := apbR.2.pwrite, pstrb := apbR.2.pstrb
       , pactive := apbR.2.pactive }) := by
  cases st with | mk cdc a2a apb =>
  cases inp with | mk ticks sysRst pRst sReq prdata pready pslverr =>
  cases ticks with | mk tkSys tkP =>
  cases sReq with | mk aw w bready ar rready =>
  cases aw; cases w; cases ar; cases apb
  have hCdcO : (qAxilCdcOut.body QType.interp QType.interpFn).interp cdc.toQ =
      (cdcOut cdc).toQ := by
    change qAxilCdcOut.eval cdc.toQ = (cdcOut cdc).toQ
    rw [← qAxilCdcOut_eq cdc, AxilCdcOut.toQ_ofQ]
  have hA2aO : (qAxi2AhbOut.body QType.interp QType.interpFn).interp a2a.toQ =
      (axi2AhbOutSpec a2a).toQ := by
    change qAxi2AhbOut.eval a2a.toQ = (axi2AhbOutSpec a2a).toQ
    rw [← qAxi2AhbOut_eq a2a, Axi2AhbOut.toQ_ofQ]
  dsimp only [stepBioChannel, stepCdc, stepAxi2Ahb, stepAhb2Apb, qBioChannel, mkSeq, bioChanStepFn,
    QSeqModule.stepFn]
  rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    BioChanState.qtype, BioChanIn.qtype, BioChanTicks.qtype, BioChanOut.qtype,
    BioChanState.toQ, BioChanIn.toQ, BioChanTicks.toQ, BioChanState.ofQ, BioChanOut.ofQ]
  rw [hCdcO, hA2aO]
  generalize (qAxilCdc.step QType.interp QType.interpFn).interp = fCdc
  generalize (qAxi2Ahb.step QType.interp QType.interpFn).interp = fA2a
  generalize ((qAhb2Apb base).step QType.interp QType.interpFn).interp = fApb
  dsimp only [bioChanCdcIn, bioChanA2aIn, bioChanApbIn,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    AxilCdcIn.qtype, AxilCdcTicks.qtype, AxilCdcSIn.qtype, AxilCdcMIn.qtype,
    AxilCdcOut.qtype, AxilReq.qtype, AxilRsp.qtype, AxilAddr.qtype, AxilW.qtype,
    AxilB.qtype, AxilR.qtype, Axi2AhbIn.qtype, Axi2AhbOut.qtype, Ahb2ApbIn.qtype,
    Ahb2ApbOut.qtype, Ahb2ApbState.qtype,
    AxilCdcIn.toQ, AxilCdcTicks.toQ, AxilCdcSIn.toQ, AxilCdcMIn.toQ, AxilCdcOut.toQ,
    AxilReq.toQ, AxilRsp.toQ, AxilAddr.toQ, AxilW.toQ, AxilB.toQ, AxilR.toQ,
    Axi2AhbIn.toQ, Axi2AhbOut.toQ, Ahb2ApbIn.toQ, Ahb2ApbState.toQ,
    AxilCdcOut.ofQ, AxilRsp.ofQ, AxilB.ofQ, AxilR.ofQ, Ahb2ApbOut.ofQ,
    Ahb2ApbState.ofQ, BitVec.zeroExtend]
  simp only [bv1_ne0_eq1, bv1_or_eq1, bv1_ofBool_eq1]
  cases h1 : (tkP == 1#1) <;> cases h2 : (pRst == 1#1) <;>
    simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Axi2AhbState.ofQ_toQ]
  all_goals rfl

/-- Quiescent idle invariant of the full `2,842`-FF `qBioChannel`. -/
@[expose] def BioChanIdleInv (st : BioChanState) : Prop :=
  CdcInv 0#2 st.cdc (.idle none) (.idle none) ∧
  Axi2AhbIdleInv st.a2a ∧
  st.apb.fsm = 0#2 ∧ st.apb.psel = 0#1 ∧ st.apb.penable = 0#1

/-- **A4 (`BioResetOK`) Reachability (`2,842` FF):**
From ANY arbitrary state `st0` (arbitrary unreset `fifo[0..30]` arrays, arbitrary CDC syncs,
arbitrary `AHB2APB` regs), holding `sys_rst = 1, p_rst = 1` across 3 ticks (`tick_sys = 1,
tick_p = 1`) reaches `BioChanIdleInv st3`, `st3.a2a.cmd.read = 1#1`, `st3.apb = ahb2ApbResetState`,
and `BioChanDeadBitsInv st3`. -/
theorem bioChannel_reset_reaches_inv (base : BitVec 24) (st0 : BioChanState)
    (sReq : AxilReq) (prdata : BitVec 32) (pready pslverr : BitVec 1) :
    let rstIn : BioChanIn :=
      { ticks := { tick_sys_clk := 1#1, tick_p_clk := 1#1 }
      , sys_rst := 1#1, p_rst := 1#1, s := sReq
      , prdata := prdata, pready := pready, pslverr := pslverr }
    let r1 := stepBioChannel base st0 rstIn
    let r2 := stepBioChannel base r1.1 rstIn
    let r3 := stepBioChannel base r2.1 rstIn
    BioChanIdleInv r3.1 ∧ r3.1.a2a.cmd.read = 1#1 ∧
    r3.1.apb = ahb2ApbResetState ∧ BioChanDeadBitsInv r3.1 := by
  intro rstIn r1 r2 r3
  have h3 := stepBioChannel_split base r2.1 rstIn
  have hA2a3 := axi2Ahb_reset_reaches_idle r2.1.a2a (bioChanA2aIn r2.1 rstIn) rfl
  have hApb3 := ahb2Apb_reset_step base r2.1.apb (bioChanApbIn r2.1 rstIn) rfl
  have hR3a2a : r3.1.a2a = (stepAxi2Ahb r2.1.a2a (bioChanA2aIn r2.1 rstIn)).1 := by
    dsimp only [r3]; rw [h3]; rfl
  have hR3apb : r3.1.apb = ahb2ApbResetState := by dsimp only [r3]; rw [h3]; exact hApb3
  let sReq0 : AxilReq :=
    { aw := { addr := sReq.aw.addr, prot := 0#3, valid := sReq.aw.valid }
    , w := sReq.w, bready := sReq.bready
    , ar := { addr := sReq.ar.addr, prot := 0#3, valid := sReq.ar.valid }, rready := sReq.rready }
  let mRsp0 : AxilRsp :=
    { awready := 0#1, wready := 0#1, b := { resp := 0#2, valid := 0#1 }
    , arready := 0#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
  let cdcRst : AxilCdcIn :=
    { ticks := { tick_s_clk := 1#1, tick_m_clk := 1#1 }, clkmode := 0#2
    , s := { s_rst := 1#1, s := sReq0 }, m := { m_rst := 1#1, m := mRsp0 } }
  have hCdcStepRst : ∀ (s : BioChanState),
      (stepBioChannel base s rstIn).1.cdc = (stepCdc s.cdc cdcRst).1 := fun s => by
    rw [stepBioChannel_split]; dsimp only [bioChanCdcIn, rstIn, cdcRst, sReq0]
    rw [stepCdc_split, stepCdc_split]
    simp only [stepCdcWr_spec, stepCdcRd_spec, cdcWrInOf, cdcRdInOf, wrSNext, wrMNext,
      rdSNext, rdMNext, beq_self_eq_true, ↓reduceIte]
  have hCdc3Eq : r3.1.cdc =
      (stepCdc (stepCdc (stepCdc st0.cdc cdcRst).1 cdcRst).1 cdcRst).1 := by
    dsimp only [r3, r2, r1]; rw [hCdcStepRst, hCdcStepRst, hCdcStepRst]
  have hCdcInv := (cdc_reset_reaches_inv st0.cdc 0#2 sReq0 mRsp0).1
  rw [← hCdc3Eq] at hCdcInv
  have hDeadCdc :
      r3.1.cdc.wr.sDom.s_axil_awprot_reg = 0#3 ∧ r3.1.cdc.wr.mDom.m_axil_awprot_reg = 0#3 ∧
      r3.1.cdc.rd.sDom.s_axil_arprot_reg = 0#3 ∧ r3.1.cdc.rd.mDom.m_axil_arprot_reg = 0#3 ∧
      r3.1.cdc.wr.sDom.s_axil_bresp_reg.extractLsb' 0 1 = 0#1 ∧
      r3.1.cdc.wr.mDom.m_axil_bresp_reg.extractLsb' 0 1 = 0#1 ∧
      r3.1.cdc.rd.sDom.s_axil_rresp_reg.extractLsb' 0 1 = 0#1 ∧
      r3.1.cdc.rd.mDom.m_axil_rresp_reg.extractLsb' 0 1 = 0#1 := by
    rw [hCdc3Eq]
    dsimp only [cdcRst]
    rw [stepCdc_split]; simp only [stepCdcWr_spec, stepCdcRd_spec, cdcWrInOf, cdcRdInOf,
      wrSNext, wrMNext, rdSNext, rdMNext, beq_self_eq_true, ↓reduceIte]
    decide
  have hDeadA2a :
      r3.1.a2a.cmd.cmdId = 0#4 ∧ r3.1.a2a.cmd.cmdLen = 0#4 ∧
      r3.1.a2a.cmd.cmdSize.extractLsb' 1 1 = 0#1 ∧
      r3.1.a2a.cmd.cmdAddr.extractLsb' 0 1 = r3.1.a2a.cmd.cmdErr ∧
      r3.1.a2a.ctrl.hburst = 0#3 ∧ r3.1.a2a.ctrl.hsize.extractLsb' 1 1 = 0#1 ∧
      r3.1.a2a.wr.bid = 0#4 := by
    rw [hR3a2a, stepAxi2Ahb_eq_spec]
    dsimp only [rstIn]
    simp only [axi2AhbSpecStep, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      bioChanA2aIn, beq_self_eq_true, ↓reduceIte]
    decide
  refine ⟨⟨hCdcInv, ?_, ?_, ?_, ?_⟩, ?_, hR3apb, ?_⟩
  · rw [hR3a2a]; exact hA2a3.1
  · rw [hR3apb]; rfl
  · rw [hR3apb]; rfl
  · rw [hR3apb]; rfl
  · rw [hR3a2a]; exact hA2a3.2
  · exact ⟨hCdcInv.1.1, hCdcInv.2.1, hDeadCdc.1, hDeadCdc.2.1, hDeadCdc.2.2.1, hDeadCdc.2.2.2.1,
      hDeadCdc.2.2.2.2.1, hDeadCdc.2.2.2.2.2.1, hDeadCdc.2.2.2.2.2.2.1, hDeadCdc.2.2.2.2.2.2.2,
      hDeadA2a.1, hDeadA2a.2.1, hDeadA2a.2.2.1, hDeadA2a.2.2.2.1, hDeadA2a.2.2.2.2.1,
      hDeadA2a.2.2.2.2.2.1, hDeadA2a.2.2.2.2.2.2, by rw [hR3apb]; decide⟩

/-- Lower 24-bit `AHB2APB` base address for each of the 9 BIO APB ports in `AmbaBus.BioPort`
(`0x124000`, `0x125000..0x128000`, `0x129000..0x12C000`). -/
@[expose] def bioPortBase24 : BioPort → BitVec 24
  | .sfr    => 0x124000#24
  | .imem c => 0x125000#24 + BitVec.ofNat 24 (0x1000 * c.val)
  | .fifo p => 0x129000#24 + BitVec.ofNat 24 (0x1000 * p.val)

/-- **Exact 9-Port Address Bridge to `AmbaBus.decodeBioPort`:**
Every 32-bit BIO address decoded by `AmbaBus.decodeBioPort` to `(port, off)` satisfies
`ahb2ApbInRange (bioPortBase24 port) addr = true` and `addr[11:0] = off`.
(Honest M7 note: `AHB2APB` masks `addr & 0x00FF_FFFF`, so upper-byte isolation `addr[31:24] = 0x50`
relies on upstream `pxbar` decoding.) -/
theorem bioPort_ahb2ApbInRange (addr : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) :
    ahb2ApbInRange (bioPortBase24 port) addr = true ∧ addr.extractLsb' 0 12 = off := by
  have hHi24 : (addr.extractLsb' 0 24).toNat =
      (addr.extractLsb' 16 16).toNat % 256 * 2 ^ 16 +
      (addr.extractLsb' 12 4).toNat * 2 ^ 12 + (addr.extractLsb' 0 12).toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := addr.isLt
    omega
  unfold decodeBioPort at hDec
  by_cases h16 : (addr.extractLsb' 16 16 == 0x5012#16) = true
  · simp only [h16, ↓reduceIte] at hDec
    have h16Nat : (addr.extractLsb' 16 16).toNat = 0x5012 := by
      have := congrArg BitVec.toNat (eq_of_beq h16); exact this
    have hOffLt : (addr.extractLsb' 0 12).toNat < 0x1000 := (addr.extractLsb' 0 12).isLt
    generalize hSl : addr.extractLsb' 12 4 = sl at hDec hHi24
    rcases sl with ⟨⟨n, hn⟩⟩
    have hSlNat : (BitVec.ofFin ⟨n, hn⟩).toNat = n := rfl
    rw [hSlNat, h16Nat] at hHi24
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 13, _ | 14, _ | 15, _ => simp at hDec
    | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
      have hDec' : some (_, addr.extractLsb' 0 12) = some (port, off) := hDec
      simp only [Option.some.injEq, Prod.mk.injEq] at hDec'
      rcases hDec' with ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      unfold ahb2ApbInRange bioPortBase24
      simp only [Bool.and_eq_true, BitVec.ule, BitVec.ult, decide_eq_true_eq,
        BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · simp [h16] at hDec

/-- **Trace-Level CDC Safety & Payload Stability lifted to `qBioChannel`:**
Along ANY arbitrary `(tick_sys_clk, tick_p_clk)` trace whose embedded CDC steps satisfy
`CdcStepOk 0#2`, `qBioChannel.cdc` satisfies exact 5-channel FIFO prefix safety and cross-domain
payload stability (`Bio.Arch.Axil.Cdc.cdc_trace_safety` + `cdc_payload_stable_on_sample`). -/
theorem bioChannel_cdc_trace_safety (base : BitVec 24) (s0 : BioChanState)
    (tr : Nat → BioChanIn)
    (hInit : CdcInv 0#2 s0.cdc (.idle none) (.idle none))
    (hOk : ∀ t,
      CdcStepOk 0#2 (bioChanStateAt base s0 tr t).cdc
        (bioChanCdcIn (bioChanStateAt base s0 tr t) (tr t))) (n : Nat) :
    let cTr := fun k => bioChanCdcIn (bioChanStateAt base s0 tr k) (tr k)
    let wTr := fun k => cdcWrInOf (cTr k)
    let rTr := fun k => cdcRdInOf (cTr k)
    let wPh := wrPhaseAt 0#2 s0.cdc.wr wTr (.idle none) n
    let rPh := rdPhaseAt 0#2 s0.cdc.rd rTr (.idle none) n
    CdcInv 0#2 (bioChanStateAt base s0 tr n).cdc wPh rPh ∧
    CdcWr.eventHist sAwEvent s0.cdc.wr wTr n =
      CdcWr.eventHist mAwEvent s0.cdc.wr wTr n ++ wPh.pendingAw ∧
    CdcWr.eventHist sWEvent s0.cdc.wr wTr n =
      CdcWr.eventHist mWEvent s0.cdc.wr wTr n ++ wPh.pendingW ∧
    CdcWr.eventHist mBEvent s0.cdc.wr wTr n =
      CdcWr.eventHist sBEvent s0.cdc.wr wTr n ++ wPh.pendingB ∧
    CdcRd.eventHist sArEvent s0.cdc.rd rTr n =
      CdcRd.eventHist mArEvent s0.cdc.rd rTr n ++ rPh.pendingReq ∧
    CdcRd.eventHist mREvent s0.cdc.rd rTr n =
      CdcRd.eventHist sREvent s0.cdc.rd rTr n ++ rPh.pendingRsp := by
  intro cTr wTr rTr wPh rPh
  have hProj : ∀ k, (bioChanStateAt base s0 tr k).cdc = cdcStateAt s0.cdc cTr k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      dsimp only [bioChanStateAt, cdcStateAt]
      rw [stepBioChannel_split]
      dsimp only [cTr]
      rw [ih]
  have hOk' : ∀ t, CdcStepOk 0#2 (cdcStateAt s0.cdc cTr t) (cTr t) := fun t => by
    have := hOk t; rwa [hProj t] at this
  have hSafe := cdc_trace_safety 0#2 s0.cdc cTr hInit hOk' n
  rw [hProj n]
  exact hSafe

/-! ## 4. Coupled `p_clk` Bridge (`axi2ahb` + `AHB2APB`) Exact Write & Read Refinement -/

/-- Exact coupled `p_clk` step of `axi2ahb` + `AHB2APB` (`p_rst = 0, pready = 1, pslverr = 0`). -/
@[expose] def stepPBridge (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (prdata : BitVec 32) :
    Axi2AhbState × Ahb2ApbState × Axi2AhbOut × Ahb2ApbOut :=
  let a2aO0 := axi2AhbOutSpec stA
  let apbIsAddr := stP.fsm == 0#2
  let a2aIn : Axi2AhbIn :=
    { rst := 0#1, awid := 0#4, awaddr := mReq.aw.addr, awlen := 0#4, awsize := 1#2
    , awvalid := mReq.aw.valid, wid := 0#4, wdata := mReq.w.data, wstrb := mReq.w.strb
    , wlast := 1#1, wvalid := mReq.w.valid, bready := mReq.bready, arid := 0#4
    , araddr := mReq.ar.addr, arlen := 0#4, arsize := 1#2, arvalid := mReq.ar.valid
    , rready := mReq.rready, hrdata := stP.rdata
    , hready := BitVec.ofBool apbIsAddr, hresp := 0#1 }
  let apbIn : Ahb2ApbIn :=
    { rst := 0#1, addr := a2aO0.haddr, burst := a2aO0.hburst, mastlock := 0#1, prot := 0#4
    , size := a2aO0.hsize.zeroExtend 3, trans := a2aO0.htrans, wdata := a2aO0.hwdata
    , write := a2aO0.hwrite, sel := 0#1, prdata := prdata, pready := 1#1, pslverr := 0#1 }
  let a2aR := stepAxi2Ahb stA a2aIn
  let apbR := stepAhb2Apb base stP apbIn
  (a2aR.1, apbR.1, a2aR.2, apbR.2)

/-- On any `p_clk` tick (`tick_p_clk = 1, p_rst = 0, pready = 1, pslverr = 0`), `qBioChannel`
advances `(a2a, apb)` identically to `stepPBridge`. -/
theorem stepBioChannel_pTick_eq_pBridge (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hTkP : inp.ticks.tick_p_clk = 1#1) (hRst : inp.p_rst = 0#1)
    (hPrdy : inp.pready = 1#1) (hPerr : inp.pslverr = 0#1) :
    let r := stepBioChannel base st inp
    let pb := stepPBridge base st.a2a st.apb (cdcOut st.cdc).m inp.prdata
    r.1.a2a = pb.1 ∧ r.1.apb = pb.2.1 ∧
    r.2.paddr = pb.2.2.2.paddr ∧ r.2.psel = pb.2.2.2.psel ∧ r.2.penable = pb.2.2.2.penable ∧
    r.2.pwdata = pb.2.2.2.pwdata ∧ r.2.pwrite = pb.2.2.2.pwrite ∧
    r.2.pstrb = pb.2.2.2.pstrb ∧ r.2.pactive = pb.2.2.2.pactive := by
  dsimp only; rw [stepBioChannel_split]
  have hA2aEq : bioChanA2aIn st inp =
      { rst := 0#1, awid := 0#4, awaddr := (cdcOut st.cdc).m.aw.addr, awlen := 0#4, awsize := 1#2
      , awvalid := (cdcOut st.cdc).m.aw.valid, wid := 0#4, wdata := (cdcOut st.cdc).m.w.data
      , wstrb := (cdcOut st.cdc).m.w.strb, wlast := 1#1, wvalid := (cdcOut st.cdc).m.w.valid
      , bready := (cdcOut st.cdc).m.bready, arid := 0#4, araddr := (cdcOut st.cdc).m.ar.addr
      , arlen := 0#4, arsize := 1#2, arvalid := (cdcOut st.cdc).m.ar.valid
      , rready := (cdcOut st.cdc).m.rready, hrdata := st.apb.rdata
      , hready := BitVec.ofBool (st.apb.fsm == 0#2), hresp := 0#1 } := by
    simp only [bioChanA2aIn, hTkP, hRst, hPerr, beq_self_eq_true, ↓reduceIte, ite_self]
  have hApbEq : bioChanApbIn st inp =
      { rst := 0#1, addr := (axi2AhbOutSpec st.a2a).haddr, burst := (axi2AhbOutSpec st.a2a).hburst
      , mastlock := 0#1, prot := 0#4, size := (axi2AhbOutSpec st.a2a).hsize.zeroExtend 3
      , trans := (axi2AhbOutSpec st.a2a).htrans, wdata := (axi2AhbOutSpec st.a2a).hwdata
      , write := (axi2AhbOutSpec st.a2a).hwrite, sel := 0#1
      , prdata := inp.prdata, pready := 1#1, pslverr := 0#1 } := by
    simp only [bioChanApbIn, hRst, hPrdy, hPerr]
  simp only [stepPBridge, hTkP, hRst, beq_self_eq_true, Bool.true_or, ↓reduceIte, hA2aEq, hApbEq,
    and_self]

/-- Quiescent `AHB2APB` idle predicate. -/
@[expose] def ApbIdle (stP : Ahb2ApbState) : Prop :=
  stP.fsm = 0#2 ∧ stP.psel = 0#1 ∧ stP.penable = 0#1

/-- Common quiet `axi2ahb` invariant held throughout a single-beat write body. -/
@[expose] def WrQuiet (stA : Axi2AhbState) : Prop :=
  stA.ctrl.cmdCounter = 0#5 ∧ stA.ctrl.rdataPhase = 0#1 ∧
  stA.wr.dataFifo.fullMask = 0#31 ∧ stA.rd.rvalid = 0#1 ∧
  stA.rd.burstCnt = 0#2 ∧ stA.rd.dataFifo.doutEmpty = 1#1 ∧ stA.rd.dataFifo.fullMask = 0#31

/-- Common quiet `axi2ahb` invariant held throughout a single-beat read body. -/
@[expose] def RdQuiet (stA : Axi2AhbState) : Prop :=
  stA.ctrl.cmdCounter = 0#5 ∧ stA.ctrl.wdataPhase = 0#1 ∧
  stA.wr.burstCnt = 0#2 ∧ stA.wr.dataFifo.doutEmpty = 1#1 ∧
  stA.wr.dataFifo.fullMask = 0#31 ∧ stA.wr.respEmpty = 1#1 ∧ stA.rd.dataFifo.fullMask = 0#31

/-- Entry state for the 6-cycle coupled `pBridge` write body (after `AW+W` acceptance). -/
@[expose] def WrBodyStart (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (addr wdata : BitVec 32) : Prop :=
  stA.cmd.cmdEmpty = 0#1 ∧ stA.cmd.cmdAddr = addr ∧ stA.cmd.cmdLen = 0#4 ∧
  stA.cmd.cmdSize = 1#2 ∧ stA.cmd.cmdRead = 0#1 ∧ stA.cmd.cmdErr = 0#1 ∧
  stA.ctrl.wdataPhase = 0#1 ∧ stA.ctrl.htrans = 0#2 ∧
  stA.wr.burstCnt = 1#2 ∧ stA.wr.dataFifo.dout = wdata ∧ stA.wr.dataFifo.doutEmpty = 0#1 ∧
  stA.wr.respEmpty = 1#1 ∧ WrQuiet stA ∧ ApbIdle stP

/-- Entry state for the 7-cycle coupled `pBridge` read body (after `AR` acceptance). -/
@[expose] def RdBodyStart (stA : Axi2AhbState) (stP : Ahb2ApbState) (addr : BitVec 32) : Prop :=
  stA.cmd.cmdEmpty = 0#1 ∧ stA.cmd.cmdAddr = addr ∧ stA.cmd.cmdLen = 0#4 ∧
  stA.cmd.cmdSize = 1#2 ∧ stA.cmd.cmdRead = 1#1 ∧ stA.cmd.cmdErr = 0#1 ∧
  stA.ctrl.rdataPhase = 0#1 ∧ stA.ctrl.htrans = 0#2 ∧
  stA.rd.rvalid = 0#1 ∧ stA.rd.burstCnt = 0#2 ∧ stA.rd.dataFifo.doutEmpty = 1#1 ∧
  RdQuiet stA ∧ ApbIdle stP

/-- Quiescent `pBridge` step preserves `Axi2AhbIdleInv`, `cmd.read`, and `ApbIdle`,
emitting `bvalid = 0, rvalid = 0, psel = 0, penable = 0`. -/
theorem pBridge_idle_step (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (prdata : BitVec 32)
    (hInv : Axi2AhbIdleInv stA) (hApb : ApbIdle stP)
    (hNoAw : mReq.aw.valid = 0#1) (hNoW : mReq.w.valid = 0#1) (hNoAr : mReq.ar.valid = 0#1) :
    let pb := stepPBridge base stA stP mReq prdata
    Axi2AhbIdleInv pb.1 ∧ pb.1.cmd.read = stA.cmd.read ∧ ApbIdle pb.2.1 ∧
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧
    pb.2.2.2.psel = 0#1 ∧ pb.2.2.2.penable = 0#1 := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hApb with ⟨hF, hPs, hPe⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, Axi2AhbIdleInv,
    ApbIdle, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hF, hPs, hPe, hNoAw, hNoW, hNoAr]

-- Compact 1-cycle coupled write body lemmas (6 cycles)
private theorem pb_wr_1 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr wdata pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : WrBodyStart stA stP addr wdata) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    pb.1.cmd.cmdEmpty = 0#1 ∧ pb.1.cmd.cmdLen = 0#4 ∧ pb.1.ctrl.wdataPhase = 0#1 ∧
    pb.1.ctrl.htrans = 2#2 ∧ pb.1.ctrl.hwrite = 1#1 ∧ pb.1.ctrl.haddr = addr ∧
    pb.1.ctrl.hsize = 1#2 ∧ pb.1.wr.burstCnt = 1#2 ∧ pb.1.wr.dataFifo.dout = wdata ∧
    pb.1.wr.dataFifo.doutEmpty = 0#1 ∧ pb.1.wr.respEmpty = 1#1 ∧
    WrQuiet pb.1 ∧ ApbIdle pb.2.1 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
    ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrQuiet, ApbIdle,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
    q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]
private theorem pb_wr_2 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr wdata pr : BitVec 32) (hRange : ahb2ApbInRange base addr = true)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 0#1 ∧ stA.cmd.cmdLen = 0#4 ∧ stA.ctrl.wdataPhase = 0#1 ∧
      stA.ctrl.htrans = 2#2 ∧ stA.ctrl.hwrite = 1#1 ∧ stA.ctrl.haddr = addr ∧
      stA.ctrl.hsize = 1#2 ∧ stA.wr.burstCnt = 1#2 ∧ stA.wr.dataFifo.dout = wdata ∧
      stA.wr.dataFifo.doutEmpty = 0#1 ∧ stA.wr.respEmpty = 1#1 ∧ WrQuiet stA ∧ ApbIdle stP) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.cmd.cmdErr = 0#1 ∧ pb.1.ctrl.wdataPhase = 1#1 ∧
    pb.1.ctrl.htrans = 0#2 ∧ pb.1.wr.burstCnt = 1#2 ∧ pb.1.wr.dataFifo.dout = wdata ∧
    pb.1.wr.dataFifo.doutEmpty = 0#1 ∧ pb.1.wr.respEmpty = 1#1 ∧ WrQuiet pb.1 ∧
    pb.2.1.fsm = 2#2 ∧ pb.2.1.psel = 1#1 ∧ pb.2.1.penable = 0#1 ∧
    pb.2.1.pwrite = 1#1 ∧ pb.2.1.paddr = addr.extractLsb' 0 12 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrQuiet, hRange,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]
private theorem pb_wr_3 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr wdata pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.cmd.cmdErr = 0#1 ∧ stA.ctrl.wdataPhase = 1#1 ∧
      stA.ctrl.htrans = 0#2 ∧ stA.wr.burstCnt = 1#2 ∧ stA.wr.dataFifo.dout = wdata ∧
      stA.wr.dataFifo.doutEmpty = 0#1 ∧ stA.wr.respEmpty = 1#1 ∧ WrQuiet stA ∧
      stP.fsm = 2#2 ∧ stP.psel = 1#1 ∧ stP.penable = 0#1 ∧
      stP.pwrite = 1#1 ∧ stP.paddr = addr.extractLsb' 0 12) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.psel = 1#1 ∧
    pb.2.2.2.penable = 0#1 ∧ pb.2.2.2.pwrite = 1#1 ∧ pb.2.2.2.paddr = addr.extractLsb' 0 12 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.cmd.cmdErr = 0#1 ∧ pb.1.ctrl.wdataPhase = 1#1 ∧
    pb.1.ctrl.htrans = 0#2 ∧ pb.1.wr.burstCnt = 1#2 ∧ pb.1.wr.dataFifo.dout = wdata ∧
    pb.1.wr.dataFifo.doutEmpty = 0#1 ∧ pb.1.wr.respEmpty = 1#1 ∧ WrQuiet pb.1 ∧
    pb.2.1.fsm = 3#2 ∧ pb.2.1.psel = 1#1 ∧ pb.2.1.penable = 1#1 ∧
    pb.2.1.pwrite = 1#1 ∧ pb.2.1.paddr = addr.extractLsb' 0 12 ∧ pb.2.1.pwdata = wdata := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, ⟨q1, q2, q3, q4, q5, q6, q7⟩,
    p1, p2, p3, p4, p5⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrQuiet,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3, p4, p5]
private theorem pb_wr_4 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr wdata pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.cmd.cmdErr = 0#1 ∧ stA.ctrl.wdataPhase = 1#1 ∧
      stA.ctrl.htrans = 0#2 ∧ stA.wr.burstCnt = 1#2 ∧ stA.wr.dataFifo.dout = wdata ∧
      stA.wr.dataFifo.doutEmpty = 0#1 ∧ stA.wr.respEmpty = 1#1 ∧ WrQuiet stA ∧
      stP.fsm = 3#2 ∧ stP.psel = 1#1 ∧ stP.penable = 1#1 ∧
      stP.pwrite = 1#1 ∧ stP.paddr = addr.extractLsb' 0 12 ∧ stP.pwdata = wdata) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.psel = 1#1 ∧
    pb.2.2.2.penable = 1#1 ∧ pb.2.2.2.pwrite = 1#1 ∧
    pb.2.2.2.paddr = addr.extractLsb' 0 12 ∧ pb.2.2.2.pwdata = wdata ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.cmd.cmdErr = 0#1 ∧ pb.1.ctrl.wdataPhase = 1#1 ∧
    pb.1.ctrl.htrans = 0#2 ∧ pb.1.wr.burstCnt = 1#2 ∧ pb.1.wr.dataFifo.doutEmpty = 0#1 ∧
    pb.1.wr.respEmpty = 1#1 ∧ WrQuiet pb.1 ∧ ApbIdle pb.2.1 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, ⟨q1, q2, q3, q4, q5, q6, q7⟩,
    p1, p2, p3, p4, p5, p6⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrQuiet, ApbIdle,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, q1, q2, q3, q4, q5, q6, q7,
    p1, p2, p3, p4, p5, p6]
private theorem pb_wr_5 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.cmd.cmdErr = 0#1 ∧ stA.ctrl.wdataPhase = 1#1 ∧
      stA.ctrl.htrans = 0#2 ∧ stA.wr.burstCnt = 1#2 ∧ stA.wr.dataFifo.doutEmpty = 0#1 ∧
      stA.wr.respEmpty = 1#1 ∧ WrQuiet stA ∧ ApbIdle stP) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.ctrl.wdataPhase = 0#1 ∧ pb.1.ctrl.htrans = 0#2 ∧
    pb.1.wr.burstCnt = 0#2 ∧ pb.1.wr.dataFifo.doutEmpty = 1#1 ∧
    pb.1.wr.respEmpty = 0#1 ∧ pb.1.wr.brespHi = 0#1 ∧ WrQuiet pb.1 ∧ ApbIdle pb.2.1 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrQuiet, ApbIdle,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]
private theorem pb_wr_6 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hBrdy : mReq.bready = 1#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.ctrl.wdataPhase = 0#1 ∧ stA.ctrl.htrans = 0#2 ∧
      stA.wr.burstCnt = 0#2 ∧ stA.wr.dataFifo.doutEmpty = 1#1 ∧
      stA.wr.respEmpty = 0#1 ∧ stA.wr.brespHi = 0#1 ∧ WrQuiet stA ∧ ApbIdle stP) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 1#1 ∧ pb.2.2.1.bresp = 0#2 ∧ pb.2.2.1.rvalid = 0#1 ∧
    pb.2.2.2.psel = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧ Axi2AhbIdleInv pb.1 ∧ ApbIdle pb.2.1 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, Axi2AhbIdleInv,
    ApbIdle, h1, h2, h3, hBrdy, s1, s2, s3, s4, s5, s6, s7, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]

/-- **Coupled `p_clk` Bridge (`axi2ahb` + `AHB2APB`) Exact Write Body (6 cycles):**
Executes **EXACTLY ONE** APB write ACCESS cycle (`pb4`), with `bvalid = 0` strictly through
Cycle 5, and asserts `bvalid = 1, bresp = 0` ONLY on Cycle 6! -/
theorem pBridge_write_body_6cyc (base : BitVec 24) (stA1 : Axi2AhbState) (stP1 : Ahb2ApbState)
    (mReq : AxilReq) (addr wdata : BitVec 32) (pr1 pr2 pr3 pr4 pr5 pr6 : BitVec 32)
    (hRange : ahb2ApbInRange base addr = true)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hBrdy : mReq.bready = 1#1) (hStart : WrBodyStart stA1 stP1 addr wdata) :
    let pb1 := stepPBridge base stA1 stP1 mReq pr1
    let pb2 := stepPBridge base pb1.1 pb1.2.1 mReq pr2
    let pb3 := stepPBridge base pb2.1 pb2.2.1 mReq pr3
    let pb4 := stepPBridge base pb3.1 pb3.2.1 mReq pr4
    let pb5 := stepPBridge base pb4.1 pb4.2.1 mReq pr5
    let pb6 := stepPBridge base pb5.1 pb5.2.1 mReq pr6
    pb1.2.2.1.bvalid = 0#1 ∧ pb1.2.2.1.rvalid = 0#1 ∧ pb1.2.2.2.penable = 0#1 ∧
    pb2.2.2.1.bvalid = 0#1 ∧ pb2.2.2.1.rvalid = 0#1 ∧ pb2.2.2.2.penable = 0#1 ∧
    pb3.2.2.1.bvalid = 0#1 ∧ pb3.2.2.1.rvalid = 0#1 ∧ pb3.2.2.2.psel = 1#1 ∧
    pb3.2.2.2.penable = 0#1 ∧ pb3.2.2.2.pwrite = 1#1 ∧ pb3.2.2.2.paddr = addr.extractLsb' 0 12 ∧
    pb4.2.2.1.bvalid = 0#1 ∧ pb4.2.2.1.rvalid = 0#1 ∧ pb4.2.2.2.psel = 1#1 ∧
    pb4.2.2.2.penable = 1#1 ∧ pb4.2.2.2.pwrite = 1#1 ∧
    pb4.2.2.2.paddr = addr.extractLsb' 0 12 ∧ pb4.2.2.2.pwdata = wdata ∧
    pb5.2.2.1.bvalid = 0#1 ∧ pb5.2.2.1.rvalid = 0#1 ∧ pb5.2.2.2.penable = 0#1 ∧
    pb6.2.2.1.bvalid = 1#1 ∧ pb6.2.2.1.bresp = 0#2 ∧ pb6.2.2.1.rvalid = 0#1 ∧
    pb6.2.2.2.psel = 0#1 ∧ pb6.2.2.2.penable = 0#1 ∧ Axi2AhbIdleInv pb6.1 ∧ ApbIdle pb6.2.1 := by
  intro pb1 pb2 pb3 pb4 pb5 pb6
  have ⟨o1b, o1r, o1e, h1⟩ := pb_wr_1 base stA1 stP1 mReq addr wdata pr1 hNo hStart
  have ⟨o2b, o2r, o2e, h2⟩ := pb_wr_2 base pb1.1 pb1.2.1 mReq addr wdata pr2 hRange hNo h1
  have ⟨o3b, o3r, o3s, o3e, o3w, o3a, h3⟩ := pb_wr_3 base pb2.1 pb2.2.1 mReq addr wdata pr3 hNo h2
  have ⟨o4b, o4r, o4s, o4e, o4w, o4a, o4d, h4⟩ :=
    pb_wr_4 base pb3.1 pb3.2.1 mReq addr wdata pr4 hNo h3
  have ⟨o5b, o5r, o5e, h5⟩ := pb_wr_5 base pb4.1 pb4.2.1 mReq pr5 hNo h4
  have ⟨o6b, o6br, o6r, o6s, o6e, hI, hP⟩ := pb_wr_6 base pb5.1 pb5.2.1 mReq pr6 hNo hBrdy h5
  exact ⟨o1b, o1r, o1e, o2b, o2r, o2e, o3b, o3r, o3s, o3e, o3w, o3a,
    o4b, o4r, o4s, o4e, o4w, o4a, o4d, o5b, o5r, o5e, o6b, o6br, o6r, o6s, o6e, hI, hP⟩

-- Compact 1-cycle coupled read body lemmas (7 cycles)
private theorem pb_rd_1 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : RdBodyStart stA stP addr) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    pb.1.cmd.cmdEmpty = 0#1 ∧ pb.1.cmd.cmdLen = 0#4 ∧ pb.1.ctrl.rdataPhase = 0#1 ∧
    pb.1.ctrl.htrans = 2#2 ∧ pb.1.ctrl.hwrite = 0#1 ∧ pb.1.ctrl.haddr = addr ∧
    pb.1.ctrl.hsize = 1#2 ∧ pb.1.rd.rvalid = 0#1 ∧ pb.1.rd.burstCnt = 0#2 ∧
    pb.1.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet pb.1 ∧ ApbIdle pb.2.1 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdQuiet, ApbIdle,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]
private theorem pb_rd_2 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr pr : BitVec 32) (hRange : ahb2ApbInRange base addr = true)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 0#1 ∧ stA.cmd.cmdLen = 0#4 ∧ stA.ctrl.rdataPhase = 0#1 ∧
      stA.ctrl.htrans = 2#2 ∧ stA.ctrl.hwrite = 0#1 ∧ stA.ctrl.haddr = addr ∧
      stA.ctrl.hsize = 1#2 ∧ stA.rd.rvalid = 0#1 ∧ stA.rd.burstCnt = 0#2 ∧
      stA.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet stA ∧ ApbIdle stP) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.cmd.cmdId = 0#4 ∧ pb.1.cmd.cmdErr = 0#1 ∧
    pb.1.ctrl.rdataPhase = 1#1 ∧ pb.1.ctrl.htrans = 0#2 ∧ pb.1.rd.rvalid = 0#1 ∧
    pb.1.rd.burstCnt = 0#2 ∧ pb.1.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet pb.1 ∧
    pb.2.1.fsm = 1#2 ∧ pb.2.1.psel = 1#1 ∧ pb.2.1.penable = 0#1 ∧
    pb.2.1.pwrite = 0#1 ∧ pb.2.1.paddr = addr.extractLsb' 0 12 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
    ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdQuiet, hRange,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]
private theorem pb_rd_3 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.cmd.cmdId = 0#4 ∧ stA.cmd.cmdErr = 0#1 ∧
      stA.ctrl.rdataPhase = 1#1 ∧ stA.ctrl.htrans = 0#2 ∧ stA.rd.rvalid = 0#1 ∧
      stA.rd.burstCnt = 0#2 ∧ stA.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet stA ∧
      stP.fsm = 1#2 ∧ stP.psel = 1#1 ∧ stP.penable = 0#1 ∧
      stP.pwrite = 0#1 ∧ stP.paddr = addr.extractLsb' 0 12) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.psel = 1#1 ∧
    pb.2.2.2.penable = 0#1 ∧ pb.2.2.2.pwrite = 0#1 ∧ pb.2.2.2.paddr = addr.extractLsb' 0 12 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.cmd.cmdId = 0#4 ∧ pb.1.cmd.cmdErr = 0#1 ∧
    pb.1.ctrl.rdataPhase = 1#1 ∧ pb.1.ctrl.htrans = 0#2 ∧ pb.1.rd.rvalid = 0#1 ∧
    pb.1.rd.burstCnt = 0#2 ∧ pb.1.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet pb.1 ∧
    pb.2.1.fsm = 1#2 ∧ pb.2.1.psel = 1#1 ∧ pb.2.1.penable = 1#1 ∧
    pb.2.1.pwrite = 0#1 ∧ pb.2.1.paddr = addr.extractLsb' 0 12 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, ⟨q1, q2, q3, q4, q5, q6, q7⟩,
    p1, p2, p3, p4, p5⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdQuiet,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3, p4, p5]
private theorem pb_rd_4 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (addr prdataVal : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.cmd.cmdId = 0#4 ∧ stA.cmd.cmdErr = 0#1 ∧
      stA.ctrl.rdataPhase = 1#1 ∧ stA.ctrl.htrans = 0#2 ∧ stA.rd.rvalid = 0#1 ∧
      stA.rd.burstCnt = 0#2 ∧ stA.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet stA ∧
      stP.fsm = 1#2 ∧ stP.psel = 1#1 ∧ stP.penable = 1#1 ∧
      stP.pwrite = 0#1 ∧ stP.paddr = addr.extractLsb' 0 12) :
    let pb := stepPBridge base stA stP mReq prdataVal
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.psel = 1#1 ∧
    pb.2.2.2.penable = 1#1 ∧ pb.2.2.2.pwrite = 0#1 ∧ pb.2.2.2.paddr = addr.extractLsb' 0 12 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.cmd.cmdId = 0#4 ∧ pb.1.cmd.cmdErr = 0#1 ∧
    pb.1.ctrl.rdataPhase = 1#1 ∧ pb.1.ctrl.htrans = 0#2 ∧ pb.1.rd.rvalid = 0#1 ∧
    pb.1.rd.burstCnt = 0#2 ∧ pb.1.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet pb.1 ∧
    pb.2.1.fsm = 0#2 ∧ pb.2.1.penable = 0#1 ∧ pb.2.1.rdata = prdataVal := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, ⟨q1, q2, q3, q4, q5, q6, q7⟩,
    p1, p2, p3, p4, p5⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdQuiet,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3, p4, p5]
private theorem pb_rd_5 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (prdataVal pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.cmd.cmdId = 0#4 ∧ stA.cmd.cmdErr = 0#1 ∧
      stA.ctrl.rdataPhase = 1#1 ∧ stA.ctrl.htrans = 0#2 ∧ stA.rd.rvalid = 0#1 ∧
      stA.rd.burstCnt = 0#2 ∧ stA.rd.dataFifo.doutEmpty = 1#1 ∧ RdQuiet stA ∧
      stP.fsm = 0#2 ∧ stP.penable = 0#1 ∧ stP.rdata = prdataVal) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.ctrl.rdataPhase = 0#1 ∧ pb.1.ctrl.htrans = 0#2 ∧
    pb.1.rd.rvalid = 0#1 ∧ pb.1.rd.burstCnt = 1#2 ∧
    pb.1.rd.dataFifo.dout = packRdFifoWord prdataVal 0#4 0#1 1#1 ∧
    pb.1.rd.dataFifo.doutEmpty = 0#1 ∧ RdQuiet pb.1 ∧ ApbIdle pb.2.1 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, s8, ⟨q1, q2, q3, q4, q5, q6, q7⟩, p1, p2, p3⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdQuiet, ApbIdle,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, s8, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]
private theorem pb_rd_6 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (prdataVal pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.ctrl.rdataPhase = 0#1 ∧ stA.ctrl.htrans = 0#2 ∧
      stA.rd.rvalid = 0#1 ∧ stA.rd.burstCnt = 1#2 ∧
      stA.rd.dataFifo.dout = packRdFifoWord prdataVal 0#4 0#1 1#1 ∧
      stA.rd.dataFifo.doutEmpty = 0#1 ∧ RdQuiet stA ∧ ApbIdle stP) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    pb.1.cmd.cmdEmpty = 1#1 ∧ pb.1.ctrl.rdataPhase = 0#1 ∧ pb.1.ctrl.htrans = 0#2 ∧
    pb.1.rd.rvalid = 1#1 ∧ pb.1.rd.burstCnt = 1#2 ∧
    pb.1.rd.dataFifo.dout = packRdFifoWord prdataVal 0#4 0#1 1#1 ∧
    pb.1.rd.dataFifo.doutEmpty = 0#1 ∧ RdQuiet pb.1 ∧ ApbIdle pb.2.1 := by
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdQuiet, ApbIdle,
    h1, h2, h3, s1, s2, s3, s4, s5, s6, s7, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3]
private theorem pb_rd_7 (base : BitVec 24) (stA : Axi2AhbState) (stP : Ahb2ApbState)
    (mReq : AxilReq) (prdataVal pr : BitVec 32)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hRrdy : mReq.rready = 1#1)
    (hS : stA.cmd.cmdEmpty = 1#1 ∧ stA.ctrl.rdataPhase = 0#1 ∧ stA.ctrl.htrans = 0#2 ∧
      stA.rd.rvalid = 1#1 ∧ stA.rd.burstCnt = 1#2 ∧
      stA.rd.dataFifo.dout = packRdFifoWord prdataVal 0#4 0#1 1#1 ∧
      stA.rd.dataFifo.doutEmpty = 0#1 ∧ RdQuiet stA ∧ ApbIdle stP) :
    let pb := stepPBridge base stA stP mReq pr
    pb.2.2.1.bvalid = 0#1 ∧ pb.2.2.1.rvalid = 1#1 ∧ pb.2.2.1.rdata = prdataVal ∧
    pb.2.2.1.rresp = 0#2 ∧ pb.2.2.2.psel = 0#1 ∧ pb.2.2.2.penable = 0#1 ∧
    Axi2AhbIdleInv pb.1 ∧ ApbIdle pb.2.1 := by
  have hPackRdata : (packRdFifoWord prdataVal 0#4 0#1 1#1).extractLsb' 6 32 = prdataVal := by
    unfold packRdFifoWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    have h1 : ¬(6 + i < 1) := by omega
    have h2 : ¬(6 + i - 1 < 1) := by omega
    have h3 : ¬(6 + i - 1 - 1 < 4) := by omega
    simp only [h1, h2, h3, ↓reduceIte, show 6 + i - 1 - 1 - 4 = i by omega]
  have hPackRresp : (packRdFifoWord prdataVal 0#4 0#1 1#1).extractLsb' 1 1 = 0#1 := by
    unfold packRdFifoWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.add_zero,
      show (0 < 1) = true by decide, decide_true, Bool.true_and, show ¬(1 < 1) by omega,
      ↓reduceIte, show 1 - 1 = 0 by omega, show (0#1).getLsbD 0 = false by decide]
  have hPackRlast : (packRdFifoWord prdataVal 0#4 0#1 1#1).extractLsb' 0 1 = 1#1 := by
    unfold packRdFifoWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.add_zero,
      show (0 < 1) = true by decide, decide_true, Bool.true_and, ↓reduceIte,
      show (1#1).getLsbD 0 = true by decide]
  rcases hNo with ⟨h1, h2, h3⟩
  rcases hS with ⟨s1, s2, s3, s4, s5, s6, s7, ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨p1, p2, p3⟩⟩
  dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
  simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
    axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, Axi2AhbIdleInv,
    ApbIdle, h1, h2, h3, hRrdy, s1, s2, s3, s4, s5, s6, s7, q1, q2, q3, q4, q5, q6, q7,
    p1, p2, p3, hPackRdata, hPackRresp, hPackRlast]

/-- **Coupled `p_clk` Bridge (`axi2ahb` + `AHB2APB`) Exact Read Body (7 cycles):**
Executes **EXACTLY ONE** APB read ACCESS cycle (`pb4`, sampling `prdataVal`), survives quirk M3
without re-asserting `penable`, and returns `rvalid = 1, rdata = prdataVal, rresp = 0` on C7! -/
theorem pBridge_read_body_7cyc (base : BitVec 24) (stA1 : Axi2AhbState) (stP1 : Ahb2ApbState)
    (mReq : AxilReq) (addr prdataVal : BitVec 32) (pr1 pr2 pr3 pr5 pr6 pr7 : BitVec 32)
    (hRange : ahb2ApbInRange base addr = true)
    (hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1)
    (hRrdy : mReq.rready = 1#1) (hStart : RdBodyStart stA1 stP1 addr) :
    let pb1 := stepPBridge base stA1 stP1 mReq pr1
    let pb2 := stepPBridge base pb1.1 pb1.2.1 mReq pr2
    let pb3 := stepPBridge base pb2.1 pb2.2.1 mReq pr3
    let pb4 := stepPBridge base pb3.1 pb3.2.1 mReq prdataVal
    let pb5 := stepPBridge base pb4.1 pb4.2.1 mReq pr5
    let pb6 := stepPBridge base pb5.1 pb5.2.1 mReq pr6
    let pb7 := stepPBridge base pb6.1 pb6.2.1 mReq pr7
    pb1.2.2.1.bvalid = 0#1 ∧ pb1.2.2.1.rvalid = 0#1 ∧ pb1.2.2.2.penable = 0#1 ∧
    pb2.2.2.1.bvalid = 0#1 ∧ pb2.2.2.1.rvalid = 0#1 ∧ pb2.2.2.2.penable = 0#1 ∧
    pb3.2.2.1.bvalid = 0#1 ∧ pb3.2.2.1.rvalid = 0#1 ∧ pb3.2.2.2.psel = 1#1 ∧
    pb3.2.2.2.penable = 0#1 ∧ pb3.2.2.2.pwrite = 0#1 ∧ pb3.2.2.2.paddr = addr.extractLsb' 0 12 ∧
    pb4.2.2.1.bvalid = 0#1 ∧ pb4.2.2.1.rvalid = 0#1 ∧ pb4.2.2.2.psel = 1#1 ∧
    pb4.2.2.2.penable = 1#1 ∧ pb4.2.2.2.pwrite = 0#1 ∧ pb4.2.2.2.paddr = addr.extractLsb' 0 12 ∧
    pb5.2.2.1.bvalid = 0#1 ∧ pb5.2.2.1.rvalid = 0#1 ∧ pb5.2.2.2.penable = 0#1 ∧
    pb6.2.2.1.bvalid = 0#1 ∧ pb6.2.2.1.rvalid = 0#1 ∧ pb6.2.2.2.penable = 0#1 ∧
    pb7.2.2.1.bvalid = 0#1 ∧ pb7.2.2.1.rvalid = 1#1 ∧ pb7.2.2.1.rdata = prdataVal ∧
    pb7.2.2.1.rresp = 0#2 ∧ pb7.2.2.2.psel = 0#1 ∧ pb7.2.2.2.penable = 0#1 ∧
    Axi2AhbIdleInv pb7.1 ∧ ApbIdle pb7.2.1 := by
  intro pb1 pb2 pb3 pb4 pb5 pb6 pb7
  have ⟨o1b, o1r, o1e, h1⟩ := pb_rd_1 base stA1 stP1 mReq addr pr1 hNo hStart
  have ⟨o2b, o2r, o2e, h2⟩ := pb_rd_2 base pb1.1 pb1.2.1 mReq addr pr2 hRange hNo h1
  have ⟨o3b, o3r, o3s, o3e, o3w, o3a, h3⟩ := pb_rd_3 base pb2.1 pb2.2.1 mReq addr pr3 hNo h2
  have ⟨o4b, o4r, o4s, o4e, o4w, o4a, h4⟩ :=
    pb_rd_4 base pb3.1 pb3.2.1 mReq addr prdataVal hNo h3
  have ⟨o5b, o5r, o5e, h5⟩ := pb_rd_5 base pb4.1 pb4.2.1 mReq prdataVal pr5 hNo h4
  have ⟨o6b, o6r, o6e, h6⟩ := pb_rd_6 base pb5.1 pb5.2.1 mReq prdataVal pr6 hNo h5
  have ⟨o7b, o7r, o7d, o7rr, o7s, o7e, hI, hP⟩ :=
    pb_rd_7 base pb6.1 pb6.2.1 mReq prdataVal pr7 hNo hRrdy h6
  exact ⟨o1b, o1r, o1e, o2b, o2r, o2e, o3b, o3r, o3s, o3e, o3w, o3a,
    o4b, o4r, o4s, o4e, o4w, o4a, o5b, o5r, o5e, o6b, o6r, o6e,
    o7b, o7r, o7d, o7rr, o7s, o7e, hI, hP⟩

/-! ## 5. Full Two-Clock Single-Channel AXI4-Lite → BIO APB Refinement (`<= std3`) -/

/-- Execute a finite sequence of two-clock inputs on `qBioChannel base`. -/
@[expose] def runBioChan (base : BitVec 24) (st : BioChanState) :
    List BioChanIn → BioChanState × List BioChanOut
  | [] => (st, [])
  | inp :: rest =>
    let r := stepBioChannel base st inp
    let rr := runBioChan base r.1 rest
    (rr.1, r.2 :: rr.2)
theorem runBioChan_append (base : BitVec 24) (st : BioChanState) (l1 l2 : List BioChanIn) :
    runBioChan base st (l1 ++ l2) =
      let r1 := runBioChan base st l1
      let r2 := runBioChan base r1.1 l2
      (r2.1, r1.2 ++ r2.2) := by
  induction l1 generalizing st with
  | nil => rfl
  | cons inp rest ih => dsimp only [List.cons_append, runBioChan]; rw [ih]
theorem runBioChan_cons_eq (base : BitVec 24) (st : BioChanState)
    (inp : BioChanIn) (rest : List BioChanIn) :
    runBioChan base st (inp :: rest) =
      ((runBioChan base (stepBioChannel base st inp).1 rest).1,
       (stepBioChannel base st inp).2 ::
         (runBioChan base (stepBioChannel base st inp).1 rest).2) := rfl
theorem runBioChan_nil_eq (base : BitVec 24) (st : BioChanState) :
    runBioChan base st [] = (st, []) := rfl
theorem runBioChan_singleton (base : BitVec 24) (st : BioChanState) (inp : BioChanIn) :
    runBioChan base st [inp] =
      let r := stepBioChannel base st inp; (r.1, [r.2]) := rfl
theorem runBioChan_pair (base : BitVec 24) (st : BioChanState) (i1 i2 : BioChanIn) :
    runBioChan base st [i1, i2] =
      let r1 := stepBioChannel base st i1
      let r2 := stepBioChannel base r1.1 i2
      (r2.1, [r1.2, r2.2]) := rfl
private theorem runBioChan_chain4 (base : BitVec 24) (st0 : BioChanState)
    (l1 l2 l3 l4 : List BioChanIn)
    (P : BioChanState × List BioChanOut → BioChanState × List BioChanOut → Prop)
    (h : ∀ r1, r1 = runBioChan base st0 l1 →
         ∀ r2, r2 = runBioChan base r1.1 l2 →
         ∀ r3, r3 = runBioChan base r2.1 l3 →
         ∀ r4, r4 = runBioChan base r3.1 l4 →
         P (r3.1, (r1.2 ++ r2.2) ++ r3.2) r4) :
    let rPre  := runBioChan base st0 ((l1 ++ l2) ++ l3)
    let rPost := runBioChan base rPre.1 l4
    P rPre rPost := by
  dsimp only
  rw [runBioChan_append, runBioChan_append]
  exact h _ rfl _ rfl _ rfl _ rfl

/-- APB ACCESS phase predicate (`PSEL = 1 ∧ PENABLE = 1`). -/
@[expose] def isApbAccess (o : BioChanOut) : Bool :=
  (o.psel == 1#1) && (o.penable == 1#1)

/-- Extract `(PWRITE, PADDR, PWDATA)` for every APB ACCESS cycle along an output trace. -/
@[expose] def apbAccessEvents (outs : List BioChanOut) :
    List (BitVec 1 × BitVec 12 × BitVec 32) :=
  (outs.filter isApbAccess).map (fun o => (o.pwrite, o.paddr, o.pwdata))

/-- Extract `(PWRITE, PADDR)` for every APB ACCESS cycle along an output trace. -/
@[expose] def apbAccessAddrEvents (outs : List BioChanOut) :
    List (BitVec 1 × BitVec 12) :=
  (outs.filter isApbAccess).map (fun o => (o.pwrite, o.paddr))
private theorem isApbAccess_of_penable0 {o : BioChanOut} (h : o.penable = 0#1) :
    isApbAccess o = false := by simp [isApbAccess, h]
private theorem isApbAccess_of_eq1 {o : BioChanOut} (hs : o.psel = 1#1) (he : o.penable = 1#1) :
    isApbAccess o = true := by simp [isApbAccess, hs, he]

/-- Constructors for `sys_clk`-only and `p_clk`-only ticks (`pready = 1, pslverr = 0`). -/
@[expose] def bioSysTickIn (sReq : AxilReq) : BioChanIn :=
  { ticks := { tick_sys_clk := 1#1, tick_p_clk := 0#1 }, sys_rst := 0#1, p_rst := 0#1
  , s := sReq, prdata := 0#32, pready := 1#1, pslverr := 0#1 }

@[expose] def bioPTickIn (prdata : BitVec 32) : BioChanIn :=
  { ticks := { tick_sys_clk := 0#1, tick_p_clk := 1#1 }, sys_rst := 0#1, p_rst := 0#1
  , s := { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
         , w := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 0#1
         , ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 0#1 }
  , prdata := prdata, pready := 1#1, pslverr := 0#1 }
@[expose] def axilIdleReq (bready rready : BitVec 1) : AxilReq :=
  { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
  , w := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := bready
  , ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := rready }
@[expose] def axilWrReq (addr wdata : BitVec 32) (wstrb : BitVec 4) : AxilReq :=
  { aw := { addr := addr, prot := 0#3, valid := 1#1 }
  , w := { data := wdata, strb := wstrb, valid := 1#1 }, bready := 1#1
  , ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 0#1 }
@[expose] def axilRdReq (addr : BitVec 32) : AxilReq :=
  { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
  , w := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 0#1
  , ar := { addr := addr, prot := 0#3, valid := 1#1 }, rready := 1#1 }
@[expose] def bioWrIdleS : BioChanIn := bioSysTickIn (axilIdleReq 1#1 0#1)
@[expose] def bioRdIdleS : BioChanIn := bioSysTickIn (axilIdleReq 0#1 1#1)

-- Named canonical schedule blocks (prevent kernel defEq unfolding across `runBioChan`)
@[expose] def bioWrLaunchIns (addr wdata : BitVec 32) (wstrb : BitVec 4) : List BioChanIn :=
  [bioSysTickIn (axilWrReq addr wdata wstrb), bioWrIdleS,
   bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]
@[expose] def bioWrBodyIns : List BioChanIn :=
  [bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32,
   bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]
@[expose] def bioWrFinIns : List BioChanIn :=
  [bioPTickIn 0#32, bioWrIdleS, bioWrIdleS, bioWrIdleS, bioWrIdleS,
   bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32, bioWrIdleS, bioWrIdleS, bioWrIdleS]
@[expose] def bioRdLaunchIns (addr : BitVec 32) : List BioChanIn :=
  [bioSysTickIn (axilRdReq addr), bioRdIdleS, bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]
@[expose] def bioRdBodyIns (prdataVal : BitVec 32) : List BioChanIn :=
  [bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn prdataVal,
   bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]
@[expose] def bioRdFinIns : List BioChanIn :=
  [bioPTickIn 0#32, bioRdIdleS, bioRdIdleS, bioRdIdleS, bioRdIdleS,
   bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32, bioRdIdleS, bioRdIdleS, bioRdIdleS]
private theorem bio_cdcWr_step_eq (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (ph ph' : WrPhase) (hInv : CdcWrInv 0#2 st.cdc.wr ph)
    (hOk : WrStepOk 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)))
    (hEq : nextWrPhase 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)) ph = ph') :
    CdcWrInv 0#2 (stepBioChannel base st inp).1.cdc.wr ph' := by
  rw [stepBioChannel_split]; dsimp only; rw [stepCdc_split, ← hEq]
  exact cdcWrInv_step 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)) ph hInv hOk
private theorem bio_cdcRd_step_eq (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (ph ph' : RdPhase) (hInv : CdcRdInv 0#2 st.cdc.rd ph)
    (hOk : RdStepOk 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)))
    (hEq : nextRdPhase 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)) ph = ph') :
    CdcRdInv 0#2 (stepBioChannel base st inp).1.cdc.rd ph' := by
  rw [stepBioChannel_split]; dsimp only; rw [stepCdc_split, ← hEq]
  exact cdcRdInv_step 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)) ph hInv hOk
private theorem bio_sysTick_props (base : BitVec 24) (st : BioChanState) (sReq : AxilReq) :
    let r := stepBioChannel base st (bioSysTickIn sReq)
    let cdcI := bioChanCdcIn st (bioSysTickIn sReq)
    r.1.cdc.wr.sDom = wrSNext 1#1 0#2 (cdcWrInOf cdcI).s st.cdc.wr.sDom st.cdc.wr.mDom ∧
    r.1.cdc.wr.mDom = st.cdc.wr.mDom ∧
    r.1.cdc.rd.sDom = rdSNext 1#1 0#2 (cdcRdInOf cdcI).s st.cdc.rd.sDom st.cdc.rd.mDom ∧
    r.1.cdc.rd.mDom = st.cdc.rd.mDom ∧
    r.1.a2a = st.a2a ∧ r.1.apb = st.apb ∧
    r.2.s = (cdcOut st.cdc).s ∧ r.2.psel = st.apb.psel ∧ r.2.penable = st.apb.penable := by
  dsimp only; rw [stepBioChannel_split]
  dsimp only [bioSysTickIn, bioChanCdcIn, bioChanApbIn]
  rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec, stepAhb2Apb_eq_spec]
  simp only [cdcWrInOf, cdcRdInOf, cdcOut, cdcOutOf, wrMNext, rdMNext, ahb2ApbSpecStep,
    show (0#1 == 1#1) = false by decide, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    and_self]
private theorem bio_pTick_props (base : BitVec 24) (st : BioChanState) (prdata : BitVec 32) :
    let r := stepBioChannel base st (bioPTickIn prdata)
    let cdcI := bioChanCdcIn st (bioPTickIn prdata)
    let pb := stepPBridge base st.a2a st.apb (cdcOut st.cdc).m prdata
    r.1.cdc.wr.sDom = st.cdc.wr.sDom ∧
    r.1.cdc.wr.mDom = wrMNext 1#1 0#2 (cdcWrInOf cdcI).m st.cdc.wr.sDom st.cdc.wr.mDom ∧
    r.1.cdc.rd.sDom = st.cdc.rd.sDom ∧
    r.1.cdc.rd.mDom = rdMNext 1#1 0#2 (cdcRdInOf cdcI).m st.cdc.rd.sDom st.cdc.rd.mDom ∧
    r.1.a2a = pb.1 ∧ r.1.apb = pb.2.1 ∧ r.2.s = (cdcOut st.cdc).s ∧
    r.2.paddr = pb.2.2.2.paddr ∧ r.2.psel = pb.2.2.2.psel ∧ r.2.penable = pb.2.2.2.penable ∧
    r.2.pwdata = pb.2.2.2.pwdata ∧ r.2.pwrite = pb.2.2.2.pwrite := by
  dsimp only
  have hPb := stepBioChannel_pTick_eq_pBridge base st (bioPTickIn prdata) rfl rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_, hPb.1, hPb.2.1, ?_,
    hPb.2.2.1, hPb.2.2.2.1, hPb.2.2.2.2.1, hPb.2.2.2.2.2.1, hPb.2.2.2.2.2.2.1⟩
  all_goals rw [stepBioChannel_split]; dsimp only [bioPTickIn, bioChanCdcIn]
  all_goals rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec]
  all_goals simp only [cdcWrInOf, cdcRdInOf, cdcOut, cdcOutOf, wrSNext, rdSNext,
    show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
private theorem cdcWr_stepOk_of_bv0 (st : BioChanState) (inp : BioChanIn)
    (hSR : inp.sys_rst = 0#1) (hPR : inp.p_rst = 0#1)
    (hBv0 : (axi2AhbOutSpec st.a2a).bvalid = 0#1) :
    WrStepOk 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)) :=
  ⟨hSR, hPR, rfl, fun h => by dsimp only [cdcWrInOf, bioChanCdcIn] at h; rw [hBv0] at h; cases h⟩
private theorem cdcRd_stepOk_of_rv0 (st : BioChanState) (inp : BioChanIn)
    (hSR : inp.sys_rst = 0#1) (hPR : inp.p_rst = 0#1)
    (hRv0 : (axi2AhbOutSpec st.a2a).rvalid = 0#1) :
    RdStepOk 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)) :=
  ⟨hSR, hPR, rfl, fun _ _ => hRv0⟩
private theorem a2a_idle_bv_rv0 {a : Axi2AhbState} (h : Axi2AhbIdleInv a) :
    (axi2AhbOutSpec a).bvalid = 0#1 ∧ (axi2AhbOutSpec a).rvalid = 0#1 := by
  dsimp only [axi2AhbOutSpec]; rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1]; decide
private theorem cdcRd_idle_stay (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hSR : inp.sys_rst = 0#1) (hPR : inp.p_rst = 0#1) (hNoAr : inp.s.ar.valid = 0#1)
    (hInv : CdcRdInv 0#2 st.cdc.rd (.idle none)) (hRv0 : (axi2AhbOutSpec st.a2a).rvalid = 0#1) :
    CdcRdInv 0#2 (stepBioChannel base st inp).1.cdc.rd (.idle none) :=
  bio_cdcRd_step_eq base st inp (.idle none) (.idle none) hInv
    (cdcRd_stepOk_of_rv0 st inp hSR hPR hRv0)
    (by dsimp only [nextRdPhase, cdcRdInOf, bioChanCdcIn]
        simp only [hNoAr, show (0#1 == 1#1) = false by decide, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte])
private theorem cdcWr_idle_stay (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hSR : inp.sys_rst = 0#1) (hPR : inp.p_rst = 0#1)
    (hNoAw : inp.s.aw.valid = 0#1) (hNoW : inp.s.w.valid = 0#1)
    (hInv : CdcWrInv 0#2 st.cdc.wr (.idle none)) (hBv0 : (axi2AhbOutSpec st.a2a).bvalid = 0#1) :
    CdcWrInv 0#2 (stepBioChannel base st inp).1.cdc.wr (.idle none) :=
  bio_cdcWr_step_eq base st inp (.idle none) (.idle none) hInv
    (cdcWr_stepOk_of_bv0 st inp hSR hPR hBv0)
    (by dsimp only [nextWrPhase, cdcWrInOf, bioChanCdcIn]
        simp only [hNoAw, hNoW, show (0#1 == 1#1) = false by decide, Bool.false_eq_true,
          ↓reduceIte, ite_self])
private theorem wr_step_s (base : BitVec 24) (s : BioChanState) (sReq : AxilReq)
    (ph ph' : WrPhase) (hNoAr : sReq.ar.valid = 0#1) (hW : CdcWrInv 0#2 s.cdc.wr ph)
    (hR : CdcRdInv 0#2 s.cdc.rd (.idle none)) (hA : Axi2AhbIdleInv s.a2a) (hP : ApbIdle s.apb)
    (hEq : nextWrPhase 0#2 s.cdc.wr (cdcWrInOf (bioChanCdcIn s (bioSysTickIn sReq))) ph = ph') :
    let r := stepBioChannel base s (bioSysTickIn sReq)
    CdcWrInv 0#2 r.1.cdc.wr ph' ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    r.1.a2a = s.a2a ∧ r.1.apb = s.apb ∧ r.2.s.b = (wrOut s.cdc.wr).s.b ∧
    isApbAccess r.2 = false := by
  have hs := bio_sysTick_props base s sReq
  exact ⟨bio_cdcWr_step_eq base s (bioSysTickIn sReq) ph ph' hW
      (cdcWr_stepOk_of_bv0 s _ rfl rfl (a2a_idle_bv_rv0 hA).1) hEq,
    cdcRd_idle_stay base s (bioSysTickIn sReq) rfl rfl hNoAr hR (a2a_idle_bv_rv0 hA).2,
    hs.2.2.2.2.1, hs.2.2.2.2.2.1, by rw [hs.2.2.2.2.2.2.1]; rfl,
    isApbAccess_of_penable0 (hs.2.2.2.2.2.2.2.2.trans hP.2.2)⟩
private theorem wr_step_p (base : BitVec 24) (s : BioChanState) (ph ph' : WrPhase)
    (hW : CdcWrInv 0#2 s.cdc.wr ph) (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hA : Axi2AhbIdleInv s.a2a) (hP : ApbIdle s.apb)
    (hAw : s.cdc.wr.mDom.m_axil_awvalid_reg = 0#1) (hWv : s.cdc.wr.mDom.m_axil_wvalid_reg = 0#1)
    (hEq : nextWrPhase 0#2 s.cdc.wr (cdcWrInOf (bioChanCdcIn s (bioPTickIn 0#32))) ph = ph') :
    let r := stepBioChannel base s (bioPTickIn 0#32)
    CdcWrInv 0#2 r.1.cdc.wr ph' ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    Axi2AhbIdleInv r.1.a2a ∧ r.1.a2a.cmd.read = s.a2a.cmd.read ∧ ApbIdle r.1.apb ∧
    r.2.s.b = (wrOut s.cdc.wr).s.b ∧ isApbAccess r.2 = false := by
  have hp := bio_pTick_props base s 0#32
  have hpb := pBridge_idle_step base s.a2a s.apb (cdcOut s.cdc).m 0#32
    hA hP hAw hWv hR.2.2.2.2.2.2.2.1
  exact ⟨bio_cdcWr_step_eq base s (bioPTickIn 0#32) ph ph' hW
      (cdcWr_stepOk_of_bv0 s _ rfl rfl (a2a_idle_bv_rv0 hA).1) hEq,
    cdcRd_idle_stay base s (bioPTickIn 0#32) rfl rfl rfl hR (a2a_idle_bv_rv0 hA).2,
    hp.2.2.2.2.1 ▸ hpb.1, by rw [hp.2.2.2.2.1]; exact hpb.2.1, hp.2.2.2.2.2.1 ▸ hpb.2.2.1,
    by rw [hp.2.2.2.2.2.2.1]; rfl,
    isApbAccess_of_penable0 (hp.2.2.2.2.2.2.2.2.2.1.trans hpb.2.2.2.2.2.2)⟩
private theorem rd_step_s (base : BitVec 24) (s : BioChanState) (sReq : AxilReq)
    (ph ph' : RdPhase) (hNoAw : sReq.aw.valid = 0#1) (hNoW : sReq.w.valid = 0#1)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd ph)
    (hA : Axi2AhbIdleInv s.a2a) (hP : ApbIdle s.apb)
    (hEq : nextRdPhase 0#2 s.cdc.rd (cdcRdInOf (bioChanCdcIn s (bioSysTickIn sReq))) ph = ph') :
    let r := stepBioChannel base s (bioSysTickIn sReq)
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd ph' ∧
    r.1.a2a = s.a2a ∧ r.1.apb = s.apb ∧ r.2.s.r = (rdOut s.cdc.rd).s.r ∧
    isApbAccess r.2 = false := by
  have hs := bio_sysTick_props base s sReq
  exact ⟨cdcWr_idle_stay base s (bioSysTickIn sReq) rfl rfl hNoAw hNoW hW (a2a_idle_bv_rv0 hA).1,
    bio_cdcRd_step_eq base s (bioSysTickIn sReq) ph ph' hR
      (cdcRd_stepOk_of_rv0 s _ rfl rfl (a2a_idle_bv_rv0 hA).2) hEq,
    hs.2.2.2.2.1, hs.2.2.2.2.2.1, by rw [hs.2.2.2.2.2.2.1]; rfl,
    isApbAccess_of_penable0 (hs.2.2.2.2.2.2.2.2.trans hP.2.2)⟩
private theorem rd_step_p (base : BitVec 24) (s : BioChanState) (ph ph' : RdPhase)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd ph)
    (hA : Axi2AhbIdleInv s.a2a) (hP : ApbIdle s.apb)
    (hAr : s.cdc.rd.mDom.m_axil_arvalid_reg = 0#1)
    (hEq : nextRdPhase 0#2 s.cdc.rd (cdcRdInOf (bioChanCdcIn s (bioPTickIn 0#32))) ph = ph') :
    let r := stepBioChannel base s (bioPTickIn 0#32)
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd ph' ∧
    Axi2AhbIdleInv r.1.a2a ∧ r.1.a2a.cmd.read = s.a2a.cmd.read ∧ ApbIdle r.1.apb ∧
    r.2.s.r = (rdOut s.cdc.rd).s.r ∧ isApbAccess r.2 = false := by
  have hp := bio_pTick_props base s 0#32
  have hpb := pBridge_idle_step base s.a2a s.apb (cdcOut s.cdc).m 0#32
    hA hP hW.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.1 hAr
  exact ⟨cdcWr_idle_stay base s (bioPTickIn 0#32) rfl rfl rfl rfl hW (a2a_idle_bv_rv0 hA).1,
    bio_cdcRd_step_eq base s (bioPTickIn 0#32) ph ph' hR
      (cdcRd_stepOk_of_rv0 s _ rfl rfl (a2a_idle_bv_rv0 hA).2) hEq,
    hp.2.2.2.2.1 ▸ hpb.1, by rw [hp.2.2.2.2.1]; exact hpb.2.1, hp.2.2.2.2.2.1 ▸ hpb.2.2.1,
    by rw [hp.2.2.2.2.2.2.1]; rfl,
    isApbAccess_of_penable0 (hp.2.2.2.2.2.2.2.2.2.1.trans hpb.2.2.2.2.2.2)⟩

-- Write Phase 1+2 (`bioWrLaunchIns`): `idle none → mActive (some addr) (some wdata)`
private theorem bio_wr_launch (base : BitVec 24) (st0 : BioChanState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) (hInv : BioChanIdleInv st0) :
    let res := runBioChan base st0 (bioWrLaunchIns addr wdata wstrb)
    CdcWrInv 0#2 res.1.cdc.wr (.mActive (some (addr, 0#3)) (some (wdata, wstrb))) ∧
    CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧ Axi2AhbIdleInv res.1.a2a ∧
    res.1.a2a.cmd.read = st0.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    (∀ o ∈ res.2, o.s.b.valid = 0#1 ∧ isApbAccess o = false) := by
  rcases hInv with ⟨⟨hWr0, hRd0⟩, hA2a0, hF0, hPs0, hPe0⟩
  have hP0i : ApbIdle st0.apb := ⟨hF0, hPs0, hPe0⟩
  dsimp only [bioWrLaunchIns, bioWrIdleS]
  rw [runBioChan_cons_eq]
  generalize hr0 : stepBioChannel base st0 (bioSysTickIn (axilWrReq addr wdata wstrb)) = r0
  have ⟨hWr0', hRd0', hA0, hP0, hB0, hAcc0⟩ := wr_step_s base st0 (axilWrReq addr wdata wstrb)
    (.idle none) (.captured addr 0#3 wdata wstrb) rfl hWr0 hRd0 hA2a0 hP0i
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, axilWrReq])
  rw [hr0] at hWr0' hRd0' hA0 hP0 hB0 hAcc0
  rw [runBioChan_cons_eq]
  generalize hr1 : stepBioChannel base r0.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r1
  have ⟨hWr1', hRd1', hA1, hP1, hB1, hAcc1⟩ := wr_step_s base r0.1 (axilIdleReq 1#1 0#1)
    (.captured addr 0#3 wdata wstrb) (.reqProp addr 0#3 wdata wstrb) rfl hWr0' hRd0'
    (hA0 ▸ hA2a0) (hP0 ▸ hP0i)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, axilIdleReq])
  rw [hr1] at hWr1' hRd1' hA1 hP1 hB1 hAcc1
  have hS1 : r1.1.cdc.wr.mDom.s_flag_sync_reg_1 = 0#1 ∧
      r1.1.cdc.wr.mDom.s_flag_sync_reg_2 = 0#1 := by
    have h1 := (bio_sysTick_props base r0.1 (axilIdleReq 1#1 0#1)).2.1
    have h0 := (bio_sysTick_props base st0 (axilWrReq addr wdata wstrb)).2.1
    rw [hr1] at h1; rw [hr0] at h0; rw [h1, h0]; exact hWr0.2.2.2.2.2.2.2.2.2.2.1.1 rfl
  rw [runBioChan_cons_eq]; generalize hr2 : stepBioChannel base r1.1 (bioPTickIn 0#32) = r2
  have ⟨hWr2', hRd2', hA2, hA2rd, hP2, hB2, hAcc2⟩ := wr_step_p base r1.1
    (.reqProp addr 0#3 wdata wstrb) (.reqProp addr 0#3 wdata wstrb) hWr1' hRd1'
    (hA1 ▸ hA0 ▸ hA2a0) ((hP1.trans hP0) ▸ hP0i) hWr1'.2.2.2.2.2.2.2.2.2.2.2.2.1
    hWr1'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, CdcWr.syncTap, hS1.2])
  rw [hr2] at hWr2' hRd2' hA2 hA2rd hP2 hB2 hAcc2
  have hS2 : r2.1.cdc.wr.mDom.s_flag_sync_reg_1 = 1#1 ∧
      r2.1.cdc.wr.mDom.s_flag_sync_reg_2 = 0#1 := by
    have h := (bio_pTick_props base r1.1 0#32).2.1; rw [hr2] at h; rw [h]
    simp [wrMNext, hWr1'.2.2.1, hS1.1]
  rw [runBioChan_cons_eq]; generalize hr3 : stepBioChannel base r2.1 (bioPTickIn 0#32) = r3
  have ⟨hWr3', hRd3', hA3, hA3rd, hP3, hB3, hAcc3⟩ := wr_step_p base r2.1
    (.reqProp addr 0#3 wdata wstrb) (.reqProp addr 0#3 wdata wstrb) hWr2' hRd2' hA2 hP2
    hWr2'.2.2.2.2.2.2.2.2.2.2.2.2.1 hWr2'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, CdcWr.syncTap, hS2.2])
  rw [hr3] at hWr3' hRd3' hA3 hA3rd hP3 hB3 hAcc3
  have hS3 : r3.1.cdc.wr.mDom.s_flag_sync_reg_2 = 1#1 := by
    have h := (bio_pTick_props base r2.1 0#32).2.1; rw [hr3] at h; rw [h]; simp [wrMNext, hS2.1]
  rw [runBioChan_cons_eq]; generalize hr4 : stepBioChannel base r3.1 (bioPTickIn 0#32) = r4
  rw [runBioChan_nil_eq]; dsimp only
  have ⟨hWr4', hRd4', hA4, hA4rd, hP4, hB4, hAcc4⟩ := wr_step_p base r3.1
    (.reqProp addr 0#3 wdata wstrb) (.mActive (some (addr, 0#3)) (some (wdata, wstrb)))
    hWr3' hRd3' hA3 hP3 hWr3'.2.2.2.2.2.2.2.2.2.2.2.2.1 hWr3'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, CdcWr.syncTap, hS3])
  rw [hr4] at hWr4' hRd4' hA4 hA4rd hP4 hB4 hAcc4
  refine ⟨hWr4', hRd4', hA4, by rw [hA4rd, hA3rd, hA2rd, hA1, hA0], hP4, ?_⟩
  intro o ho; simp only [List.mem_cons] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | hNil
  · exact ⟨by rw [hB0]; exact hWr0.2.2.2.2.2.1, hAcc0⟩
  · exact ⟨by rw [hB1]; exact hWr0'.2.2.2.2.2.2.2.2.2.1, hAcc1⟩
  · exact ⟨by rw [hB2]; exact hWr1'.2.2.2.2.2.2.2.2.2.1, hAcc2⟩
  · exact ⟨by rw [hB3]; exact hWr2'.2.2.2.2.2.2.2.2.2.1, hAcc3⟩
  · exact ⟨by rw [hB4]; exact hWr3'.2.2.2.2.2.2.2.2.2.1, hAcc4⟩
  · cases hNil

-- Write Phase 4 (`bioWrFinIns`): delivers `s.b.valid = 1, s.b.resp = 0` and returns to idle!
private theorem bio_wr_finish (base : BitVec 24) (st0 : BioChanState)
    (hWr0 : CdcWrInv 0#2 st0.cdc.wr (.mBGot 0#2))
    (hRd0 : CdcRdInv 0#2 st0.cdc.rd (.idle none))
    (hA2a0 : Axi2AhbIdleInv st0.a2a) (hApb0 : ApbIdle st0.apb) :
    let res := runBioChan base st0 bioWrFinIns
    BioChanIdleInv res.1 ∧
    (∃ o ∈ res.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
    (∀ o ∈ res.2, isApbAccess o = false) := by
  dsimp only [bioWrFinIns, bioWrIdleS]
  rw [runBioChan_cons_eq]; generalize hr0 : stepBioChannel base st0 (bioPTickIn 0#32) = r0
  have ⟨hw0, p0r, p0a, _, p0p, _, p0acc⟩ := wr_step_p base st0 (.mBGot 0#2) (.rspProp 0#2)
    hWr0 hRd0 hA2a0 hApb0 hWr0.2.2.2.2.2.2.2.2.1 hWr0.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn])
  rw [hr0] at hw0 p0r p0a p0p p0acc
  have hms0 : r0.1.cdc.wr.sDom.m_flag_sync_reg_1 = 0#1 ∧
      r0.1.cdc.wr.sDom.m_flag_sync_reg_2 = 0#1 := by
    have h := (bio_pTick_props base st0 0#32).1; rw [hr0] at h; rw [h]
    exact hWr0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  rw [runBioChan_cons_eq]
  generalize hr1 : stepBioChannel base r0.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r1
  have ⟨hw1, s1r, s1a, s1p, _, s1acc⟩ := wr_step_s base r0.1 (axilIdleReq 1#1 0#1) (.rspProp 0#2)
    (.rspProp 0#2) rfl hw0 p0r p0a p0p
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, CdcWr.syncTap, hms0.2])
  rw [hr1] at hw1 s1r s1a s1p s1acc
  have hms1 : r1.1.cdc.wr.sDom.m_flag_sync_reg_1 = 1#1 ∧
      r1.1.cdc.wr.sDom.m_flag_sync_reg_2 = 0#1 := by
    have h := (bio_sysTick_props base r0.1 (axilIdleReq 1#1 0#1)).1; rw [hr1] at h; rw [h]
    simp [wrSNext, hw0.2.2.2.2.2.2.2.1, hms0.1]
  rw [runBioChan_cons_eq]
  generalize hr2 : stepBioChannel base r1.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r2
  have ⟨hw2, s2r, s2a, s2p, _, s2acc⟩ := wr_step_s base r1.1 (axilIdleReq 1#1 0#1) (.rspProp 0#2)
    (.rspProp 0#2) rfl hw1 s1r (s1a ▸ p0a) (s1p ▸ p0p)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, CdcWr.syncTap, hms1.2])
  rw [hr2] at hw2 s2r s2a s2p s2acc
  have hms2 : r2.1.cdc.wr.sDom.m_flag_sync_reg_2 = 1#1 := by
    have h := (bio_sysTick_props base r1.1 (axilIdleReq 1#1 0#1)).1; rw [hr2] at h; rw [h]
    simp [wrSNext, hms1.1]
  rw [runBioChan_cons_eq]
  generalize hr3 : stepBioChannel base r2.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r3
  have ⟨hw3, s3r, s3a, s3p, _, s3acc⟩ := wr_step_s base r2.1 (axilIdleReq 1#1 0#1) (.rspProp 0#2)
    (.reqClr (some 0#2)) rfl hw2 s2r (s2a ▸ s1a ▸ p0a) (s2p ▸ s1p ▸ p0p)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, CdcWr.syncTap, hms2])
  rw [hr3] at hw3 s3r s3a s3p s3acc
  rw [runBioChan_cons_eq]
  generalize hr4 : stepBioChannel base r3.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r4
  have ⟨hw4, s4r, s4a, s4p, s4b, s4acc⟩ := wr_step_s base r3.1 (axilIdleReq 1#1 0#1)
    (.reqClr (some 0#2)) (.reqClr none) rfl hw3 s3r (s3a ▸ s2a ▸ s1a ▸ p0a)
    (s3p ▸ s2p ▸ s1p ▸ p0p)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, axilIdleReq])
  rw [hr4] at hw4 s4r s4a s4p s4b s4acc
  have hss4 : r4.1.cdc.wr.mDom.s_flag_sync_reg_1 = 1#1 ∧
      r4.1.cdc.wr.mDom.s_flag_sync_reg_2 = 1#1 := by
    have h4 := (bio_sysTick_props base r3.1 (axilIdleReq 1#1 0#1)).2.1; rw [hr4] at h4
    have h3 := (bio_sysTick_props base r2.1 (axilIdleReq 1#1 0#1)).2.1; rw [hr3] at h3
    have h2 := (bio_sysTick_props base r1.1 (axilIdleReq 1#1 0#1)).2.1; rw [hr2] at h2
    have h1 := (bio_sysTick_props base r0.1 (axilIdleReq 1#1 0#1)).2.1; rw [hr1] at h1
    rw [h4, h3, h2, h1]; exact hw0.2.2.2.2.2.2.2.2.2.2.2.2.1.1 rfl
  rw [runBioChan_cons_eq]; generalize hr5 : stepBioChannel base r4.1 (bioPTickIn 0#32) = r5
  have ⟨hw5, p5r, p5a, _, p5p, _, p5acc⟩ := wr_step_p base r4.1 (.reqClr none) (.reqClr none)
    hw4 s4r (s4a ▸ s3a ▸ s2a ▸ s1a ▸ p0a) ((s4p.trans (s3p.trans (s2p.trans s1p))) ▸ p0p)
    hw4.2.2.2.2.2.2.2.2.1 hw4.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, CdcWr.syncTap, hss4.2])
  rw [hr5] at hw5 p5r p5a p5p p5acc
  have hss5 : r5.1.cdc.wr.mDom.s_flag_sync_reg_1 = 0#1 ∧
      r5.1.cdc.wr.mDom.s_flag_sync_reg_2 = 1#1 := by
    have h := (bio_pTick_props base r4.1 0#32).2.1; rw [hr5] at h; rw [h]
    simp [wrMNext, hw4.2.2.1, hss4.1]
  rw [runBioChan_cons_eq]; generalize hr6 : stepBioChannel base r5.1 (bioPTickIn 0#32) = r6
  have ⟨hw6, p6r, p6a, _, p6p, _, p6acc⟩ := wr_step_p base r5.1 (.reqClr none) (.reqClr none)
    hw5 p5r p5a p5p hw5.2.2.2.2.2.2.2.2.1 hw5.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, CdcWr.syncTap, hss5.2])
  rw [hr6] at hw6 p6r p6a p6p p6acc
  have hss6 : r6.1.cdc.wr.mDom.s_flag_sync_reg_2 = 0#1 := by
    have h := (bio_pTick_props base r5.1 0#32).2.1; rw [hr6] at h; rw [h]; simp [wrMNext, hss5.1]
  rw [runBioChan_cons_eq]; generalize hr7 : stepBioChannel base r6.1 (bioPTickIn 0#32) = r7
  have ⟨hw7, p7r, p7a, _, p7p, _, p7acc⟩ := wr_step_p base r6.1 (.reqClr none) (.rspClr none)
    hw6 p6r p6a p6p hw6.2.2.2.2.2.2.2.2.1 hw6.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, CdcWr.syncTap, hss6])
  rw [hr7] at hw7 p7r p7a p7p p7acc
  have hms7 : r7.1.cdc.wr.sDom.m_flag_sync_reg_1 = 1#1 ∧
      r7.1.cdc.wr.sDom.m_flag_sync_reg_2 = 1#1 := by
    have h7 := (bio_pTick_props base r6.1 0#32).1; have h6 := (bio_pTick_props base r5.1 0#32).1
    have h5 := (bio_pTick_props base r4.1 0#32).1
    rw [hr7] at h7; rw [hr6] at h6; rw [hr5] at h5; rw [h7, h6, h5]
    exact hw4.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  rw [runBioChan_cons_eq]
  generalize hr8 : stepBioChannel base r7.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r8
  have ⟨hw8, s8r, s8a, s8p, _, s8acc⟩ := wr_step_s base r7.1 (axilIdleReq 1#1 0#1) (.rspClr none)
    (.rspClr none) rfl hw7 p7r p7a p7p
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, CdcWr.syncTap, hms7.2])
  rw [hr8] at hw8 s8r s8a s8p s8acc
  have hms8 : r8.1.cdc.wr.sDom.m_flag_sync_reg_1 = 0#1 ∧
      r8.1.cdc.wr.sDom.m_flag_sync_reg_2 = 1#1 := by
    have h := (bio_sysTick_props base r7.1 (axilIdleReq 1#1 0#1)).1; rw [hr8] at h; rw [h]
    simp [wrSNext, hw7.2.2.2.2.2.2.2.1, hms7.1]
  rw [runBioChan_cons_eq]
  generalize hr9 : stepBioChannel base r8.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r9
  have ⟨hw9, s9r, s9a, s9p, _, s9acc⟩ := wr_step_s base r8.1 (axilIdleReq 1#1 0#1) (.rspClr none)
    (.rspClr none) rfl hw8 s8r (s8a ▸ p7a) (s8p ▸ p7p)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, CdcWr.syncTap, hms8.2])
  rw [hr9] at hw9 s9r s9a s9p s9acc
  have hms9 : r9.1.cdc.wr.sDom.m_flag_sync_reg_2 = 0#1 := by
    have h := (bio_sysTick_props base r8.1 (axilIdleReq 1#1 0#1)).1; rw [hr9] at h; rw [h]
    simp [wrSNext, hms8.1]
  rw [runBioChan_cons_eq]
  generalize hr10 : stepBioChannel base r9.1 (bioSysTickIn (axilIdleReq 1#1 0#1)) = r10
  rw [runBioChan_nil_eq]; dsimp only
  have ⟨hw10, s10r, s10a, s10p, _, s10acc⟩ := wr_step_s base r9.1 (axilIdleReq 1#1 0#1)
    (.rspClr none) (.idle none) rfl hw9 s9r (s9a ▸ s8a ▸ p7a) (s9p ▸ s8p ▸ p7p)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioSysTickIn, CdcWr.syncTap, hms9])
  rw [hr10] at hw10 s10r s10a s10p s10acc
  have hP10 : ApbIdle r10.1.apb := (s10p.trans (s9p.trans s8p)) ▸ p7p
  refine ⟨⟨⟨hw10, s10r⟩, s10a ▸ s9a ▸ s8a ▸ p7a, hP10.1, hP10.2.1, hP10.2.2⟩,
    ⟨r4.2, by simp only [List.mem_cons, true_or, or_true], by rw [s4b]; exact hw3.2.2.2.2.2.1⟩, ?_⟩
  intro o ho; simp only [List.mem_cons] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hNil <;>
    first | assumption | cases hNil
private theorem bio_wr_keep_mActive (base : BitVec 24) (s : BioChanState)
    (hW : CdcWrInv 0#2 s.cdc.wr (.mActive none none)) (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hBv0 : (axi2AhbOutSpec s.a2a).bvalid = 0#1) (hRv0 : (axi2AhbOutSpec s.a2a).rvalid = 0#1) :
    let r := stepBioChannel base s (bioPTickIn 0#32)
    CdcWrInv 0#2 r.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    (cdcOut r.1.cdc).m = (cdcOut s.cdc).m ∧ r.2.s.b.valid = 0#1 := by
  have hp := bio_pTick_props base s 0#32
  have hW' := bio_cdcWr_step_eq base s (bioPTickIn 0#32) (.mActive none none) (.mActive none none)
    hW (cdcWr_stepOk_of_bv0 s _ rfl rfl hBv0)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, hBv0])
  have hR' := cdcRd_idle_stay base s (bioPTickIn 0#32) rfl rfl rfl hR hRv0
  have hMEq : (cdcOut (stepBioChannel base s (bioPTickIn 0#32)).1.cdc).m = (cdcOut s.cdc).m := by
    dsimp only [cdcOut, cdcOutOf, wrOut, rdOut]; rw [hp.2.1, hp.2.2.2.1]
    rcases hW with ⟨⟨_, _, wcm3, wcm4⟩, _, wsFl, _, _, _, wmSt, wmFl, hmAw, hmW, wmBv, wSH, _⟩
    rcases hR with ⟨⟨_, _, rcm3, rcm4⟩, _, rsFl, _, _, rmSt, rmFl, rmAr, rmR, rSL, _⟩
    have ⟨ws1, ws2⟩ := wSH.1 rfl; have ⟨rs1, rs2⟩ := rSL.1 rfl
    dsimp only [MAwMatches, MWMatches] at hmAw hmW
    simp [wrMNext, rdMNext, CdcRd.syncTap, cdcWrInOf, cdcRdInOf, bioChanCdcIn, bioPTickIn,
      wcm3, wcm4, wsFl, wmSt, wmFl, hmAw, hmW, wmBv, ws1, ws2, hBv0,
      rcm3, rcm4, rsFl, rmSt, rmFl, rmAr, rmR, rs1, rs2]
  exact ⟨hW', hR', hMEq, by rw [hp.2.2.2.2.2.2.1]; exact hW.2.2.2.2.2.1⟩
private theorem bio_wr_body_step (base : BitVec 24) (s : BioChanState)
    (stA : Axi2AhbState) (stP : Ahb2ApbState) (mReq : AxilReq)
    (hL : s.a2a = stA ∧ s.apb = stP ∧ (cdcOut s.cdc).m = mReq)
    (hW : CdcWrInv 0#2 s.cdc.wr (.mActive none none)) (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hBv : (stepPBridge base stA stP mReq 0#32).2.2.1.bvalid = 0#1)
    (hRv : (stepPBridge base stA stP mReq 0#32).2.2.1.rvalid = 0#1) :
    let r := stepBioChannel base s (bioPTickIn 0#32)
    let pb := stepPBridge base stA stP mReq 0#32
    CdcWrInv 0#2 r.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    (r.1.a2a = pb.1 ∧ r.1.apb = pb.2.1 ∧ (cdcOut r.1.cdc).m = mReq) ∧
    r.2.s.b.valid = 0#1 ∧ r.2.paddr = pb.2.2.2.paddr ∧ r.2.psel = pb.2.2.2.psel ∧
    r.2.penable = pb.2.2.2.penable ∧ r.2.pwdata = pb.2.2.2.pwdata ∧
    r.2.pwrite = pb.2.2.2.pwrite := by
  have hp := bio_pTick_props base s 0#32
  have hPb : stepPBridge base s.a2a s.apb (cdcOut s.cdc).m 0#32 =
      stepPBridge base stA stP mReq 0#32 := by rw [hL.1, hL.2.1, hL.2.2]
  have hOutEq : (axi2AhbOutSpec s.a2a).bvalid = 0#1 ∧ (axi2AhbOutSpec s.a2a).rvalid = 0#1 := by
    rw [hL.1]
    have hEq : (stepPBridge base stA stP mReq 0#32).2.2.1 = axi2AhbOutSpec stA := by
      dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact ⟨hEq ▸ hBv, hEq ▸ hRv⟩
  have hk := bio_wr_keep_mActive base s hW hR hOutEq.1 hOutEq.2
  exact ⟨hk.1, hk.2.1,
    ⟨hp.2.2.2.2.1.trans (congrArg Prod.fst hPb),
     hp.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb), hk.2.2.1.trans hL.2.2⟩,
    hk.2.2.2,
    hp.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.paddr) hPb),
    hp.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.psel) hPb),
    hp.2.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.penable) hPb),
    hp.2.2.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.pwdata) hPb),
    hp.2.2.2.2.2.2.2.2.2.2.2.trans (congrArg (fun x => x.2.2.2.pwrite) hPb)⟩
private theorem bio_wr_exec_body6 (base : BitVec 24) (st1 : BioChanState)
    (addr wdata : BitVec 32) (hRange : ahb2ApbInRange base addr = true)
    (hWr1 : CdcWrInv 0#2 st1.cdc.wr (.mActive none none))
    (hRd1 : CdcRdInv 0#2 st1.cdc.rd (.idle none))
    (hStart : WrBodyStart st1.a2a st1.apb addr wdata) :
    let res := runBioChan base st1 bioWrBodyIns
    CdcWrInv 0#2 res.1.cdc.wr (.mBGot 0#2) ∧ CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧
    Axi2AhbIdleInv res.1.a2a ∧ ApbIdle res.1.apb ∧
    apbAccessEvents res.2 = [(1#1, addr.extractLsb' 0 12, wdata)] ∧
    (∀ o ∈ res.2, o.s.b.valid = 0#1) := by
  dsimp only [bioWrBodyIns]
  let mReq := (cdcOut st1.cdc).m
  have hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1 :=
    ⟨hWr1.2.2.2.2.2.2.2.2.1, hWr1.2.2.2.2.2.2.2.2.2.1, hRd1.2.2.2.2.2.2.2.1⟩
  have hBrdy : mReq.bready = 1#1 := by
    dsimp only [mReq, cdcOut, cdcOutOf, wrOut]; rw [hWr1.2.2.2.2.2.2.2.2.2.2.1]; decide
  have hBody := pBridge_write_body_6cyc base st1.a2a st1.apb mReq addr wdata
    0#32 0#32 0#32 0#32 0#32 0#32 hRange hNo hBrdy hStart
  let pb1 := stepPBridge base st1.a2a st1.apb mReq 0#32
  let pb2 := stepPBridge base pb1.1 pb1.2.1 mReq 0#32
  let pb3 := stepPBridge base pb2.1 pb2.2.1 mReq 0#32
  let pb4 := stepPBridge base pb3.1 pb3.2.1 mReq 0#32
  let pb5 := stepPBridge base pb4.1 pb4.2.1 mReq 0#32
  let pb6 := stepPBridge base pb5.1 pb5.2.1 mReq 0#32
  rcases hBody with ⟨b1v, b1r, b1e, b2v, b2r, b2e, b3v, b3r, _, b3e, _, _, b4v, b4r, b4s, b4e,
    b4w, b4a, b4d, b5v, b5r, b5e, b6v, b6br, b6r, _, b6e, hIdle6, hP6⟩
  rw [runBioChan_cons_eq]; generalize hr1 : stepBioChannel base st1 (bioPTickIn 0#32) = r1
  have ⟨w1, rd1, hL1, bv1, _, _, e1, _, _⟩ :=
    bio_wr_body_step base st1 st1.a2a st1.apb mReq ⟨rfl, rfl, rfl⟩ hWr1 hRd1 b1v b1r
  rw [hr1] at w1 rd1 hL1 bv1 e1
  rw [runBioChan_cons_eq]; generalize hr2 : stepBioChannel base r1.1 (bioPTickIn 0#32) = r2
  have ⟨w2, rd2, hL2, bv2, _, _, e2, _, _⟩ :=
    bio_wr_body_step base r1.1 pb1.1 pb1.2.1 mReq hL1 w1 rd1 b2v b2r
  rw [hr2] at w2 rd2 hL2 bv2 e2
  rw [runBioChan_cons_eq]; generalize hr3 : stepBioChannel base r2.1 (bioPTickIn 0#32) = r3
  have ⟨w3, rd3, hL3, bv3, _, _, e3, _, _⟩ :=
    bio_wr_body_step base r2.1 pb2.1 pb2.2.1 mReq hL2 w2 rd2 b3v b3r
  rw [hr3] at w3 rd3 hL3 bv3 e3
  rw [runBioChan_cons_eq]; generalize hr4 : stepBioChannel base r3.1 (bioPTickIn 0#32) = r4
  have ⟨w4, rd4, hL4, bv4, pa4, ps4, e4, pd4, pw4⟩ :=
    bio_wr_body_step base r3.1 pb3.1 pb3.2.1 mReq hL3 w3 rd3 b4v b4r
  rw [hr4] at w4 rd4 hL4 bv4 pa4 ps4 e4 pd4 pw4
  rw [runBioChan_cons_eq]; generalize hr5 : stepBioChannel base r4.1 (bioPTickIn 0#32) = r5
  have ⟨w5, rd5, hL5, bv5, _, _, e5, _, _⟩ :=
    bio_wr_body_step base r4.1 pb4.1 pb4.2.1 mReq hL4 w4 rd4 b5v b5r
  rw [hr5] at w5 rd5 hL5 bv5 e5
  rw [runBioChan_cons_eq]; generalize hr6 : stepBioChannel base r5.1 (bioPTickIn 0#32) = r6
  rw [runBioChan_nil_eq]; dsimp only
  have hp6 := bio_pTick_props base r5.1 0#32; rw [hr6] at hp6
  have hPb6 : stepPBridge base r5.1.a2a r5.1.apb (cdcOut r5.1.cdc).m 0#32 = pb6 := by
    rw [hL5.1, hL5.2.1, hL5.2.2]
  have hBv6 : (axi2AhbOutSpec r5.1.a2a).bvalid = 1#1 ∧
      (axi2AhbOutSpec r5.1.a2a).bresp = 0#2 ∧ (axi2AhbOutSpec r5.1.a2a).rvalid = 0#1 := by
    rw [hL5.1]
    have hEq : pb6.2.2.1 = axi2AhbOutSpec pb5.1 := by
      dsimp only [pb6, stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact ⟨hEq ▸ b6v, hEq ▸ b6br, hEq ▸ b6r⟩
  have hWr6 : CdcWrInv 0#2 r6.1.cdc.wr (.mBGot 0#2) := by
    have hOk6 : WrStepOk 0#2 r5.1.cdc.wr (cdcWrInOf (bioChanCdcIn r5.1 (bioPTickIn 0#32))) :=
      ⟨rfl, rfl, rfl, fun _ =>
        ⟨w5.2.2.2.2.2.2.1,
         (fun h => by rw [w5.2.2.2.2.2.2.2.2.1] at h; cases h),
         (fun h => by rw [w5.2.2.2.2.2.2.2.2.2.1] at h; cases h)⟩⟩
    have h := bio_cdcWr_step_eq base r5.1 (bioPTickIn 0#32) (.mActive none none) (.mBGot 0#2)
      w5 hOk6 (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, hBv6.1, hBv6.2.1])
    rwa [hr6] at h
  have hRd6 := cdcRd_idle_stay base r5.1 (bioPTickIn 0#32) rfl rfl rfl rd5 hBv6.2.2
  rw [hr6] at hRd6
  have ha1 := isApbAccess_of_penable0 (e1.trans b1e)
  have ha2 := isApbAccess_of_penable0 (e2.trans b2e)
  have ha3 := isApbAccess_of_penable0 (e3.trans b3e)
  have ha4 := isApbAccess_of_eq1 (ps4.trans b4s) (e4.trans b4e)
  have ha5 := isApbAccess_of_penable0 (e5.trans b5e)
  have ha6 := isApbAccess_of_penable0
    (hp6.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.2.2.2.penable) hPb6).trans b6e))
  have hEv4 : (r4.2.pwrite, r4.2.paddr, r4.2.pwdata) = (1#1, addr.extractLsb' 0 12, wdata) :=
    Prod.ext (pw4.trans b4w) (Prod.ext (pa4.trans b4a) (pd4.trans b4d))
  refine ⟨hWr6, hRd6, (hp6.2.2.2.2.1.trans (congrArg Prod.fst hPb6)) ▸ hIdle6,
    (hp6.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb6)) ▸ hP6,
    by simp [apbAccessEvents, ha1, ha2, ha3, ha4, ha5, ha6, hEv4], ?_⟩
  intro o ho; simp only [List.mem_cons] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | hNil <;>
    first | exact bv1 | exact bv2 | exact bv3 | exact bv4 | exact bv5 |
      (rw [hp6.2.2.2.2.2.2.1]; exact w5.2.2.2.2.2.1) | cases hNil
private theorem bio_wr_accept_rd0 (base : BitVec 24) (st : BioChanState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) (hAl : addr.extractLsb' 0 1 = 0#1)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.mActive (some (addr, 0#3)) (some (wdata, wstrb))))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.idle none))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd0 : st.a2a.cmd.read = 0#1) (hP : ApbIdle st.apb) :
    let r := stepBioChannel base st (bioPTickIn 0#32)
    CdcWrInv 0#2 r.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    WrBodyStart r.1.a2a r.1.apb addr wdata ∧ r.2.s.b.valid = 0#1 ∧ isApbAccess r.2 = false := by
  have hp := bio_pTick_props base st 0#32
  rcases hA2a with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hP with ⟨hF, hPs, hPe⟩
  have hOut : (axi2AhbOutSpec st.a2a).awready = 1#1 ∧ (axi2AhbOutSpec st.a2a).wready = 1#1 ∧
      (axi2AhbOutSpec st.a2a).bvalid = 0#1 ∧ (axi2AhbOutSpec st.a2a).rvalid = 0#1 := by
    simp [axi2AhbOutSpec, h1, hRd0, h8, h6, h9, h10]
  have hWr' := bio_cdcWr_step_eq base st (bioPTickIn 0#32)
    (.mActive (some (addr, 0#3)) (some (wdata, wstrb))) (.mActive none none)
    hWr (cdcWr_stepOk_of_bv0 st _ rfl rfl hOut.2.2.1)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, hOut.1, hOut.2.1, hOut.2.2.1])
  have hRd' := cdcRd_idle_stay base st (bioPTickIn 0#32) rfl rfl rfl hRd hOut.2.2.2
  have ⟨hmAwv, hmAwa, _⟩ := hWr.2.2.2.2.2.2.2.2.1
  have ⟨hmWv, hmWd, _⟩ := hWr.2.2.2.2.2.2.2.2.2.1
  have hStep : WrBodyStart (stepBioChannel base st (bioPTickIn 0#32)).1.a2a
      (stepBioChannel base st (bioPTickIn 0#32)).1.apb addr wdata ∧
      (stepBioChannel base st (bioPTickIn 0#32)).2.penable = 0#1 := by
    rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrBodyStart, WrQuiet,
      ApbIdle, h1, hRd0, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hF, hPs, hPe, hmAwv, hmAwa, hmWv, hmWd, hRd.2.2.2.2.2.2.2.1, hAl]
  exact ⟨hWr', hRd', hStep.1, by rw [hp.2.2.2.2.2.2.1]; exact hWr.2.2.2.2.2.1,
    isApbAccess_of_penable0 hStep.2⟩
private theorem bio_wr_accept_rd1 (base : BitVec 24) (st : BioChanState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) (hAl : addr.extractLsb' 0 1 = 0#1)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.mActive (some (addr, 0#3)) (some (wdata, wstrb))))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.idle none))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd1 : st.a2a.cmd.read = 1#1) (hP : ApbIdle st.apb) :
    let rA := stepBioChannel base st (bioPTickIn 0#32)
    let rB := stepBioChannel base rA.1 (bioPTickIn 0#32)
    CdcWrInv 0#2 rB.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 rB.1.cdc.rd (.idle none) ∧
    WrBodyStart rB.1.a2a rB.1.apb addr wdata ∧
    rA.2.s.b.valid = 0#1 ∧ isApbAccess rA.2 = false ∧
    rB.2.s.b.valid = 0#1 ∧ isApbAccess rB.2 = false := by
  intro rA rB
  have hpA := bio_pTick_props base st 0#32
  rcases hA2a with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hP with ⟨hF, hPs, hPe⟩
  have hOutA : (axi2AhbOutSpec st.a2a).awready = 0#1 ∧ (axi2AhbOutSpec st.a2a).wready = 1#1 ∧
      (axi2AhbOutSpec st.a2a).bvalid = 0#1 ∧ (axi2AhbOutSpec st.a2a).rvalid = 0#1 := by
    simp [axi2AhbOutSpec, h1, hRd1, h8, h6, h9, h10]
  have hWrA := bio_cdcWr_step_eq base st (bioPTickIn 0#32)
    (.mActive (some (addr, 0#3)) (some (wdata, wstrb))) (.mActive (some (addr, 0#3)) none)
    hWr (cdcWr_stepOk_of_bv0 st _ rfl rfl hOutA.2.2.1)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, hOutA.1, hOutA.2.1, hOutA.2.2.1])
  have hRdA := cdcRd_idle_stay base st (bioPTickIn 0#32) rfl rfl rfl hRd hOutA.2.2.2
  have ⟨hmAwv, _, _⟩ := hWr.2.2.2.2.2.2.2.2.1
  have ⟨hmWv, hmWd, _⟩ := hWr.2.2.2.2.2.2.2.2.2.1
  have hStepA : rA.1.a2a.cmd.read = 0#1 ∧ rA.1.a2a.cmd.cmdEmpty = 1#1 ∧
      rA.1.a2a.ctrl.wdataPhase = 0#1 ∧ rA.1.a2a.ctrl.htrans = 0#2 ∧
      rA.1.a2a.wr.burstCnt = 1#2 ∧ rA.1.a2a.wr.dataFifo.dout = wdata ∧
      rA.1.a2a.wr.dataFifo.doutEmpty = 0#1 ∧ rA.1.a2a.wr.respEmpty = 1#1 ∧
      WrQuiet rA.1.a2a ∧ ApbIdle rA.1.apb ∧ rA.2.penable = 0#1 := by
    dsimp only [rA]; rw [hpA.2.2.2.2.1, hpA.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrQuiet, ApbIdle,
      h1, hRd1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hF, hPs, hPe, hmAwv, hmWv, hmWd, hRd.2.2.2.2.2.2.2.1]
  rcases hStepA with ⟨aRd, aCe, aWp, aHt, aWb, aWd, aWde, aRe,
    ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨aF, aPs, aPe⟩, oAPe⟩
  have hpB := bio_pTick_props base rA.1 0#32
  have hOutB : (axi2AhbOutSpec rA.1.a2a).awready = 1#1 ∧
      (axi2AhbOutSpec rA.1.a2a).bvalid = 0#1 ∧ (axi2AhbOutSpec rA.1.a2a).rvalid = 0#1 := by
    simp [axi2AhbOutSpec, aCe, aRd, aRe, q4]
  have hWrB := bio_cdcWr_step_eq base rA.1 (bioPTickIn 0#32)
    (.mActive (some (addr, 0#3)) none) (.mActive none none)
    hWrA (cdcWr_stepOk_of_bv0 rA.1 _ rfl rfl hOutB.2.1)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, bioPTickIn, hOutB.1, hOutB.2.1])
  have hRdB := cdcRd_idle_stay base rA.1 (bioPTickIn 0#32) rfl rfl rfl hRdA hOutB.2.2
  have hmAwv' : rA.1.cdc.wr.mDom.m_axil_awvalid_reg = 1#1 := hWrA.2.2.2.2.2.2.2.2.1.1
  have hmAwa' : rA.1.cdc.wr.mDom.m_axil_awaddr_reg = addr := hWrA.2.2.2.2.2.2.2.2.1.2.1
  have hmWv' : rA.1.cdc.wr.mDom.m_axil_wvalid_reg = 0#1 := hWrA.2.2.2.2.2.2.2.2.2.1
  have hmArv' : rA.1.cdc.rd.mDom.m_axil_arvalid_reg = 0#1 := hRdA.2.2.2.2.2.2.2.1
  have hStepB : WrBodyStart (stepBioChannel base rA.1 (bioPTickIn 0#32)).1.a2a
      (stepBioChannel base rA.1 (bioPTickIn 0#32)).1.apb addr wdata ∧
      (stepBioChannel base rA.1 (bioPTickIn 0#32)).2.penable = 0#1 := by
    rw [hpB.2.2.2.2.1, hpB.2.2.2.2.2.1, hpB.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrBodyStart, WrQuiet,
      ApbIdle, aRd, aCe, aWp, aHt, aWb, aWd, aWde, aRe, q1, q2, q3, q4, q5, q6, q7,
      aF, aPs, aPe, hmAwv', hmAwa', hmWv', hmArv', hAl]
  exact ⟨hWrB, hRdB, hStepB.1,
    by dsimp only [rA]; rw [hpA.2.2.2.2.2.2.1]; exact hWr.2.2.2.2.2.1,
    isApbAccess_of_penable0 oAPe,
    by dsimp only [rB]; rw [hpB.2.2.2.2.2.2.1]; exact hWrA.2.2.2.2.2.1,
    isApbAccess_of_penable0 hStepB.2⟩
private theorem bio_wr_tail (base : BitVec 24) (st1 : BioChanState)
    (outsPre : List BioChanOut) (addr wdata : BitVec 32)
    (hRange : ahb2ApbInRange base addr = true)
    (hWr1 : CdcWrInv 0#2 st1.cdc.wr (.mActive none none))
    (hRd1 : CdcRdInv 0#2 st1.cdc.rd (.idle none))
    (hStart : WrBodyStart st1.a2a st1.apb addr wdata)
    (hPre : ∀ o ∈ outsPre, o.s.b.valid = 0#1 ∧ isApbAccess o = false)
    (rBody rFin : BioChanState × List BioChanOut)
    (hRBody : rBody = runBioChan base st1 bioWrBodyIns)
    (hRFin : rFin = runBioChan base rBody.1 bioWrFinIns) :
    apbAccessEvents ((outsPre ++ rBody.2) ++ rFin.2) = [(1#1, addr.extractLsb' 0 12, wdata)] ∧
    (∀ o ∈ outsPre ++ rBody.2, o.s.b.valid = 0#1) ∧
    (∃ o ∈ rFin.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
    (∀ o ∈ rFin.2, isApbAccess o = false) ∧ BioChanIdleInv rFin.1 := by
  have hBody := bio_wr_exec_body6 base st1 addr wdata hRange hWr1 hRd1 hStart
  dsimp only at hBody; rw [← hRBody] at hBody
  rcases hBody with ⟨hBwr, hBrd, hBa, hBp, hBev, hBbv⟩
  have hFin := bio_wr_finish base rBody.1 hBwr hBrd hBa hBp
  dsimp only at hFin; rw [← hRFin] at hFin
  rcases hFin with ⟨hIdleEnd, hDeliv, hFinNoAcc⟩
  have hNoPre : outsPre.filter isApbAccess = [] := by
    rw [List.filter_eq_nil_iff]; intro o ho; simp [(hPre o ho).2]
  have hNoFin : rFin.2.filter isApbAccess = [] := by
    rw [List.filter_eq_nil_iff]; intro o ho; simp [hFinNoAcc o ho]
  refine ⟨?_, ?_, hDeliv, hFinNoAcc, hIdleEnd⟩
  · dsimp only [apbAccessEvents] at hBev ⊢
    simp only [List.filter_append, hNoPre, hNoFin, List.nil_append, List.append_nil]; exact hBev
  · intro o ho; simp only [List.mem_append] at ho
    rcases ho with h1 | h2 <;> first | exact (hPre o h1).1 | exact hBbv o h2

/-- **Full Two-Clock Single-Channel AXI4-Lite → BIO APB Write Refinement (`2,842` FF):**
Starting from ANY quiescent `BioChanIdleInv st0` (BOTH `cmd.read = 0` and `cmd.read = 1`,
arbitrary unreset `fifo[0..30]` RAMs, arbitrary `base : BitVec 24`), for ANY aligned 32-bit
`addr` targeting `[base, base+0x1000)`, ANY `wdata : BitVec 32`, and ANY `wstrb : BitVec 4`
(M2: `wstrb` is ignored by `axi2ahb`), there exists a finite two-clock schedule `insPre ++ insPost`
such that:
1. **Exact Single APB Write ACCESS:** `apbAccessEvents (outsPre ++ outsPost) =
   [(1#1, addr[11:0], wdata)]` (zero drop, zero duplication, zero fabrication).
2. **ZERO Early `BVALID`:** `s.b.valid = 0#1` on EVERY cycle of `outsPre` (strictly including
   APB SETUP and APB ACCESS), and `s.b.valid = 1#1 ∧ s.b.resp = 0#2` is delivered on `sys_clk`
   strictly inside `outsPost` (after APB ACCESS completes), with zero further APB ACCESS cycles.
3. **Exact Return to Idle:** `BioChanIdleInv stEnd`. -/
theorem bioChannel_write_refines_apb (base : BitVec 24) (st0 : BioChanState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4)
    (hInv : BioChanIdleInv st0) (hRange : ahb2ApbInRange base addr = true)
    (hAl : addr.extractLsb' 0 1 = 0#1) :
    ∃ (insPre insPost : List BioChanIn),
      let rPre  := runBioChan base st0 insPre
      let rPost := runBioChan base rPre.1 insPost
      apbAccessEvents (rPre.2 ++ rPost.2) = [(1#1, addr.extractLsb' 0 12, wdata)] ∧
      (∀ o ∈ rPre.2, o.s.b.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
      (∀ o ∈ rPost.2, isApbAccess o = false) ∧
      BioChanIdleInv rPost.1 := by
  have hL := bio_wr_launch base st0 addr wdata wstrb hInv
  have hRdCases : (runBioChan base st0 (bioWrLaunchIns addr wdata wstrb)).1.a2a.cmd.read = 0#1 ∨
      (runBioChan base st0 (bioWrLaunchIns addr wdata wstrb)).1.a2a.cmd.read = 1#1 := by
    generalize (runBioChan base st0 (bioWrLaunchIns addr wdata wstrb)).1.a2a.cmd.read = b
    revert b; decide
  let P : BioChanState × List BioChanOut → BioChanState × List BioChanOut → Prop :=
    fun rPre rPost =>
      apbAccessEvents (rPre.2 ++ rPost.2) = [(1#1, addr.extractLsb' 0 12, wdata)] ∧
      (∀ o ∈ rPre.2, o.s.b.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
      (∀ o ∈ rPost.2, isApbAccess o = false) ∧ BioChanIdleInv rPost.1
  rcases hRdCases with hRd0 | hRd1
  · refine ⟨(bioWrLaunchIns addr wdata wstrb ++ [bioPTickIn 0#32]) ++ bioWrBodyIns,
      bioWrFinIns, runBioChan_chain4 base st0 _ _ _ _ P ?_⟩
    intro rLv hRL rAcc hRA rBody hRBody rFin hRFin
    dsimp only at hL; rw [← hRL] at hL hRd0
    rcases hL with ⟨hLwr, hLrd, hLa2a, _, hLP, hLouts⟩
    have hStep := bio_wr_accept_rd0 base rLv.1 addr wdata wstrb hAl hLwr hLrd hLa2a hRd0 hLP
    dsimp only at hStep; rw [runBioChan_singleton] at hRA; dsimp only at hRA
    generalize hrA : stepBioChannel base rLv.1 (bioPTickIn 0#32) = rAv at hRA hStep
    rcases hStep with ⟨hWrA, hRdA, hStart, oBv, oAcc⟩
    have hR2eq : rAcc.1 = rAv.1 ∧ rAcc.2 = [rAv.2] := by rw [hRA]; exact ⟨rfl, rfl⟩
    rw [hR2eq.1] at hRBody
    refine bio_wr_tail base rAv.1 (rLv.2 ++ rAcc.2) addr wdata hRange hWrA hRdA hStart ?_
      rBody rFin hRBody hRFin
    intro o ho; rw [hR2eq.2] at ho; simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with h1 | rfl | hNil <;>
      first | exact hLouts o h1 | exact ⟨oBv, oAcc⟩ | cases hNil
  · refine ⟨(bioWrLaunchIns addr wdata wstrb ++ [bioPTickIn 0#32, bioPTickIn 0#32]) ++
      bioWrBodyIns, bioWrFinIns, runBioChan_chain4 base st0 _ _ _ _ P ?_⟩
    intro rLv hRL rAcc hRA rBody hRBody rFin hRFin
    dsimp only at hL; rw [← hRL] at hL hRd1
    rcases hL with ⟨hLwr, hLrd, hLa2a, _, hLP, hLouts⟩
    have hStep := bio_wr_accept_rd1 base rLv.1 addr wdata wstrb hAl hLwr hLrd hLa2a hRd1 hLP
    dsimp only at hStep; rw [runBioChan_pair] at hRA; dsimp only at hRA
    generalize hrA : stepBioChannel base rLv.1 (bioPTickIn 0#32) = rAv at hRA hStep
    generalize hrB : stepBioChannel base rAv.1 (bioPTickIn 0#32) = rBv at hRA hStep
    rcases hStep with ⟨hWrB, hRdB, hStart, oABv, oAAcc, oBBv, oBAcc⟩
    have hR2eq : rAcc.1 = rBv.1 ∧ rAcc.2 = [rAv.2, rBv.2] := by rw [hRA]; exact ⟨rfl, rfl⟩
    rw [hR2eq.1] at hRBody
    refine bio_wr_tail base rBv.1 (rLv.2 ++ rAcc.2) addr wdata hRange hWrB hRdB hStart ?_
      rBody rFin hRBody hRFin
    intro o ho; rw [hR2eq.2] at ho; simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with h1 | rfl | rfl | hNil <;>
      first | exact hLouts o h1 | exact ⟨oABv, oAAcc⟩ | exact ⟨oBBv, oBAcc⟩ | cases hNil

-- Read Phase 1+2 (`bioRdLaunchIns`): `idle none → mArWait addr 0#3`
private theorem bio_rd_launch (base : BitVec 24) (st0 : BioChanState) (addr : BitVec 32)
    (hInv : BioChanIdleInv st0) :
    let res := runBioChan base st0 (bioRdLaunchIns addr)
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 res.1.cdc.rd (.mArWait addr 0#3) ∧
    Axi2AhbIdleInv res.1.a2a ∧ res.1.a2a.cmd.read = st0.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    (∀ o ∈ res.2, o.s.r.valid = 0#1 ∧ isApbAccess o = false) := by
  rcases hInv with ⟨⟨hWr0, hRd0⟩, hA2a0, hF0, hPs0, hPe0⟩
  have hP0i : ApbIdle st0.apb := ⟨hF0, hPs0, hPe0⟩
  dsimp only [bioRdLaunchIns, bioRdIdleS]
  rw [runBioChan_cons_eq]
  generalize hr0 : stepBioChannel base st0 (bioSysTickIn (axilRdReq addr)) = r0
  have ⟨hWr0', hRd0', hA0, hP0, hR0, hAcc0⟩ := rd_step_s base st0 (axilRdReq addr) (.idle none)
    (.captured addr 0#3) rfl rfl hWr0 hRd0 hA2a0 hP0i
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, axilRdReq])
  rw [hr0] at hWr0' hRd0' hA0 hP0 hR0 hAcc0
  rw [runBioChan_cons_eq]
  generalize hr1 : stepBioChannel base r0.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r1
  have ⟨hWr1', hRd1', hA1, hP1, hR1, hAcc1⟩ := rd_step_s base r0.1 (axilIdleReq 0#1 1#1)
    (.captured addr 0#3) (.reqProp addr 0#3) rfl rfl hWr0' hRd0' (hA0 ▸ hA2a0) (hP0 ▸ hP0i)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, axilIdleReq])
  rw [hr1] at hWr1' hRd1' hA1 hP1 hR1 hAcc1
  have hS1 : r1.1.cdc.rd.mDom.s_flag_sync_reg_1 = 0#1 ∧
      r1.1.cdc.rd.mDom.s_flag_sync_reg_2 = 0#1 := by
    have h1 := (bio_sysTick_props base r0.1 (axilIdleReq 0#1 1#1)).2.2.2.1
    have h0 := (bio_sysTick_props base st0 (axilRdReq addr)).2.2.2.1
    rw [hr1] at h1; rw [hr0] at h0; rw [h1, h0]; exact hRd0.2.2.2.2.2.2.2.2.2.1.1 rfl
  rw [runBioChan_cons_eq]; generalize hr2 : stepBioChannel base r1.1 (bioPTickIn 0#32) = r2
  have ⟨hWr2', hRd2', hA2, hA2rd, hP2, hR2, hAcc2⟩ := rd_step_p base r1.1 (.reqProp addr 0#3)
    (.reqProp addr 0#3) hWr1' hRd1' (hA1 ▸ hA0 ▸ hA2a0) ((hP1.trans hP0) ▸ hP0i)
    hRd1'.2.2.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, CdcRd.syncTap, hS1.2])
  rw [hr2] at hWr2' hRd2' hA2 hA2rd hP2 hR2 hAcc2
  have hS2 : r2.1.cdc.rd.mDom.s_flag_sync_reg_1 = 1#1 ∧
      r2.1.cdc.rd.mDom.s_flag_sync_reg_2 = 0#1 := by
    have h := (bio_pTick_props base r1.1 0#32).2.2.2.1; rw [hr2] at h; rw [h]
    simp [rdMNext, hRd1'.2.2.1, hS1.1]
  rw [runBioChan_cons_eq]; generalize hr3 : stepBioChannel base r2.1 (bioPTickIn 0#32) = r3
  have ⟨hWr3', hRd3', hA3, hA3rd, hP3, hR3, hAcc3⟩ := rd_step_p base r2.1 (.reqProp addr 0#3)
    (.reqProp addr 0#3) hWr2' hRd2' hA2 hP2 hRd2'.2.2.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, CdcRd.syncTap, hS2.2])
  rw [hr3] at hWr3' hRd3' hA3 hA3rd hP3 hR3 hAcc3
  have hS3 : r3.1.cdc.rd.mDom.s_flag_sync_reg_2 = 1#1 := by
    have h := (bio_pTick_props base r2.1 0#32).2.2.2.1; rw [hr3] at h; rw [h]; simp [rdMNext, hS2.1]
  rw [runBioChan_cons_eq]; generalize hr4 : stepBioChannel base r3.1 (bioPTickIn 0#32) = r4
  rw [runBioChan_nil_eq]; dsimp only
  have ⟨hWr4', hRd4', hA4, hA4rd, hP4, hR4, hAcc4⟩ := rd_step_p base r3.1 (.reqProp addr 0#3)
    (.mArWait addr 0#3) hWr3' hRd3' hA3 hP3 hRd3'.2.2.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, CdcRd.syncTap, hS3])
  rw [hr4] at hWr4' hRd4' hA4 hA4rd hP4 hR4 hAcc4
  refine ⟨hWr4', hRd4', hA4, by rw [hA4rd, hA3rd, hA2rd, hA1, hA0], hP4, ?_⟩
  intro o ho; simp only [List.mem_cons] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | hNil
  · exact ⟨by rw [hR0]; exact hRd0.2.2.2.2.1, hAcc0⟩
  · exact ⟨by rw [hR1]; exact hRd0'.2.2.2.2.2.2.1, hAcc1⟩
  · exact ⟨by rw [hR2]; exact hRd1'.2.2.2.2.2.2.1, hAcc2⟩
  · exact ⟨by rw [hR3]; exact hRd2'.2.2.2.2.2.2.1, hAcc3⟩
  · exact ⟨by rw [hR4]; exact hRd3'.2.2.2.2.2.2.1, hAcc4⟩
  · cases hNil

-- Read Phase 4 (`bioRdFinIns`): delivers `s.r.valid = 1, rdata = prdataVal, rresp = 0` → idle!
private theorem bio_rd_finish (base : BitVec 24) (st0 : BioChanState) (prdataVal : BitVec 32)
    (hWr0 : CdcWrInv 0#2 st0.cdc.wr (.idle none))
    (hRd0 : CdcRdInv 0#2 st0.cdc.rd (.mRGot prdataVal 0#2))
    (hA2a0 : Axi2AhbIdleInv st0.a2a) (hApb0 : ApbIdle st0.apb) :
    let res := runBioChan base st0 bioRdFinIns
    BioChanIdleInv res.1 ∧
    (∃ o ∈ res.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
    (∀ o ∈ res.2, isApbAccess o = false) := by
  dsimp only [bioRdFinIns, bioRdIdleS]
  rw [runBioChan_cons_eq]; generalize hr0 : stepBioChannel base st0 (bioPTickIn 0#32) = r0
  have ⟨p0w, hr0d, p0a, _, p0p, _, p0acc⟩ := rd_step_p base st0 (.mRGot prdataVal 0#2)
    (.rspProp prdataVal 0#2) hWr0 hRd0 hA2a0 hApb0 hRd0.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn])
  rw [hr0] at p0w hr0d p0a p0p p0acc
  have hms0 : r0.1.cdc.rd.sDom.m_flag_sync_reg_1 = 0#1 ∧
      r0.1.cdc.rd.sDom.m_flag_sync_reg_2 = 0#1 := by
    have h := (bio_pTick_props base st0 0#32).2.2.1; rw [hr0] at h; rw [h]
    exact hRd0.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  rw [runBioChan_cons_eq]
  generalize hr1 : stepBioChannel base r0.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r1
  have ⟨s1w, hr1d, s1a, s1p, _, s1acc⟩ := rd_step_s base r0.1 (axilIdleReq 0#1 1#1)
    (.rspProp prdataVal 0#2) (.rspProp prdataVal 0#2) rfl rfl p0w hr0d p0a p0p
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, CdcRd.syncTap, hms0.2])
  rw [hr1] at s1w hr1d s1a s1p s1acc
  have hms1 : r1.1.cdc.rd.sDom.m_flag_sync_reg_1 = 1#1 ∧
      r1.1.cdc.rd.sDom.m_flag_sync_reg_2 = 0#1 := by
    have h := (bio_sysTick_props base r0.1 (axilIdleReq 0#1 1#1)).2.2.1; rw [hr1] at h; rw [h]
    simp [rdSNext, hr0d.2.2.2.2.2.2.1, hms0.1]
  rw [runBioChan_cons_eq]
  generalize hr2 : stepBioChannel base r1.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r2
  have ⟨s2w, hr2d, s2a, s2p, _, s2acc⟩ := rd_step_s base r1.1 (axilIdleReq 0#1 1#1)
    (.rspProp prdataVal 0#2) (.rspProp prdataVal 0#2) rfl rfl s1w hr1d (s1a ▸ p0a) (s1p ▸ p0p)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, CdcRd.syncTap, hms1.2])
  rw [hr2] at s2w hr2d s2a s2p s2acc
  have hms2 : r2.1.cdc.rd.sDom.m_flag_sync_reg_2 = 1#1 := by
    have h := (bio_sysTick_props base r1.1 (axilIdleReq 0#1 1#1)).2.2.1; rw [hr2] at h; rw [h]
    simp [rdSNext, hms1.1]
  rw [runBioChan_cons_eq]
  generalize hr3 : stepBioChannel base r2.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r3
  have ⟨s3w, hr3d, s3a, s3p, _, s3acc⟩ := rd_step_s base r2.1 (axilIdleReq 0#1 1#1)
    (.rspProp prdataVal 0#2) (.reqClr (some (prdataVal, 0#2))) rfl rfl s2w hr2d
    (s2a ▸ s1a ▸ p0a) (s2p ▸ s1p ▸ p0p)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, CdcRd.syncTap, hms2])
  rw [hr3] at s3w hr3d s3a s3p s3acc
  rw [runBioChan_cons_eq]
  generalize hr4 : stepBioChannel base r3.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r4
  have ⟨s4w, hr4d, s4a, s4p, s4r, s4acc⟩ := rd_step_s base r3.1 (axilIdleReq 0#1 1#1)
    (.reqClr (some (prdataVal, 0#2))) (.reqClr none) rfl rfl s3w hr3d
    (s3a ▸ s2a ▸ s1a ▸ p0a) (s3p ▸ s2p ▸ s1p ▸ p0p)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, axilIdleReq])
  rw [hr4] at s4w hr4d s4a s4p s4r s4acc
  have hss4 : r4.1.cdc.rd.mDom.s_flag_sync_reg_1 = 1#1 ∧
      r4.1.cdc.rd.mDom.s_flag_sync_reg_2 = 1#1 := by
    have h4 := (bio_sysTick_props base r3.1 (axilIdleReq 0#1 1#1)).2.2.2.1
    have h3 := (bio_sysTick_props base r2.1 (axilIdleReq 0#1 1#1)).2.2.2.1
    have h2 := (bio_sysTick_props base r1.1 (axilIdleReq 0#1 1#1)).2.2.2.1
    have h1 := (bio_sysTick_props base r0.1 (axilIdleReq 0#1 1#1)).2.2.2.1
    rw [hr4] at h4; rw [hr3] at h3; rw [hr2] at h2; rw [hr1] at h1; rw [h4, h3, h2, h1]
    exact hr0d.2.2.2.2.2.2.2.2.2.2.2.1.1 rfl
  rw [runBioChan_cons_eq]; generalize hr5 : stepBioChannel base r4.1 (bioPTickIn 0#32) = r5
  have ⟨p5w, hr5d, p5a, _, p5p, _, p5acc⟩ := rd_step_p base r4.1 (.reqClr none) (.reqClr none)
    s4w hr4d (s4a ▸ s3a ▸ s2a ▸ s1a ▸ p0a) ((s4p.trans (s3p.trans (s2p.trans s1p))) ▸ p0p)
    hr4d.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, CdcRd.syncTap, hss4.2])
  rw [hr5] at p5w hr5d p5a p5p p5acc
  have hss5 : r5.1.cdc.rd.mDom.s_flag_sync_reg_1 = 0#1 ∧
      r5.1.cdc.rd.mDom.s_flag_sync_reg_2 = 1#1 := by
    have h := (bio_pTick_props base r4.1 0#32).2.2.2.1; rw [hr5] at h; rw [h]
    simp [rdMNext, hr4d.2.2.1, hss4.1]
  rw [runBioChan_cons_eq]; generalize hr6 : stepBioChannel base r5.1 (bioPTickIn 0#32) = r6
  have ⟨p6w, hr6d, p6a, _, p6p, _, p6acc⟩ := rd_step_p base r5.1 (.reqClr none) (.reqClr none)
    p5w hr5d p5a p5p hr5d.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, CdcRd.syncTap, hss5.2])
  rw [hr6] at p6w hr6d p6a p6p p6acc
  have hss6 : r6.1.cdc.rd.mDom.s_flag_sync_reg_2 = 0#1 := by
    have h := (bio_pTick_props base r5.1 0#32).2.2.2.1; rw [hr6] at h; rw [h]
    simp [rdMNext, hss5.1]
  rw [runBioChan_cons_eq]; generalize hr7 : stepBioChannel base r6.1 (bioPTickIn 0#32) = r7
  have ⟨p7w, hr7d, p7a, _, p7p, _, p7acc⟩ := rd_step_p base r6.1 (.reqClr none) (.rspClr none)
    p6w hr6d p6a p6p hr6d.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, CdcRd.syncTap, hss6])
  rw [hr7] at p7w hr7d p7a p7p p7acc
  have hms7 : r7.1.cdc.rd.sDom.m_flag_sync_reg_1 = 1#1 ∧
      r7.1.cdc.rd.sDom.m_flag_sync_reg_2 = 1#1 := by
    have h7 := (bio_pTick_props base r6.1 0#32).2.2.1
    have h6 := (bio_pTick_props base r5.1 0#32).2.2.1
    have h5 := (bio_pTick_props base r4.1 0#32).2.2.1
    rw [hr7] at h7; rw [hr6] at h6; rw [hr5] at h5; rw [h7, h6, h5]
    exact hr4d.2.2.2.2.2.2.2.2.2.2.1 rfl
  rw [runBioChan_cons_eq]
  generalize hr8 : stepBioChannel base r7.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r8
  have ⟨s8w, hr8d, s8a, s8p, _, s8acc⟩ := rd_step_s base r7.1 (axilIdleReq 0#1 1#1) (.rspClr none)
    (.rspClr none) rfl rfl p7w hr7d p7a p7p
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, CdcRd.syncTap, hms7.2])
  rw [hr8] at s8w hr8d s8a s8p s8acc
  have hms8 : r8.1.cdc.rd.sDom.m_flag_sync_reg_1 = 0#1 ∧
      r8.1.cdc.rd.sDom.m_flag_sync_reg_2 = 1#1 := by
    have h := (bio_sysTick_props base r7.1 (axilIdleReq 0#1 1#1)).2.2.1; rw [hr8] at h; rw [h]
    simp [rdSNext, hr7d.2.2.2.2.2.2.1, hms7.1]
  rw [runBioChan_cons_eq]
  generalize hr9 : stepBioChannel base r8.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r9
  have ⟨s9w, hr9d, s9a, s9p, _, s9acc⟩ := rd_step_s base r8.1 (axilIdleReq 0#1 1#1) (.rspClr none)
    (.rspClr none) rfl rfl s8w hr8d (s8a ▸ p7a) (s8p ▸ p7p)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, CdcRd.syncTap, hms8.2])
  rw [hr9] at s9w hr9d s9a s9p s9acc
  have hms9 : r9.1.cdc.rd.sDom.m_flag_sync_reg_2 = 0#1 := by
    have h := (bio_sysTick_props base r8.1 (axilIdleReq 0#1 1#1)).2.2.1; rw [hr9] at h; rw [h]
    simp [rdSNext, hms8.1]
  rw [runBioChan_cons_eq]
  generalize hr10 : stepBioChannel base r9.1 (bioSysTickIn (axilIdleReq 0#1 1#1)) = r10
  rw [runBioChan_nil_eq]; dsimp only
  have ⟨s10w, hr10d, s10a, s10p, _, s10acc⟩ := rd_step_s base r9.1 (axilIdleReq 0#1 1#1)
    (.rspClr none) (.idle none) rfl rfl s9w hr9d (s9a ▸ s8a ▸ p7a) (s9p ▸ s8p ▸ p7p)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioSysTickIn, CdcRd.syncTap, hms9])
  rw [hr10] at s10w hr10d s10a s10p s10acc
  have hP10 : ApbIdle r10.1.apb := (s10p.trans (s9p.trans s8p)) ▸ p7p
  refine ⟨⟨⟨s10w, hr10d⟩, s10a ▸ s9a ▸ s8a ▸ p7a, hP10.1, hP10.2.1, hP10.2.2⟩,
    ⟨r4.2, by simp only [List.mem_cons, true_or, or_true], by rw [s4r]; exact hr3d.2.2.2.2.1⟩, ?_⟩
  intro o ho; simp only [List.mem_cons] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hNil <;>
    first | assumption | cases hNil
private theorem bio_rd_keep_mRWait (base : BitVec 24) (s : BioChanState) (pr : BitVec 32)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd .mRWait)
    (hBv0 : (axi2AhbOutSpec s.a2a).bvalid = 0#1) (hRv0 : (axi2AhbOutSpec s.a2a).rvalid = 0#1) :
    let r := stepBioChannel base s (bioPTickIn pr)
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd .mRWait ∧
    (cdcOut r.1.cdc).m = (cdcOut s.cdc).m ∧ r.2.s.r.valid = 0#1 := by
  have hp := bio_pTick_props base s pr
  have hW' := cdcWr_idle_stay base s (bioPTickIn pr) rfl rfl rfl rfl hW hBv0
  have hR' := bio_cdcRd_step_eq base s (bioPTickIn pr) .mRWait .mRWait hR
    (cdcRd_stepOk_of_rv0 s _ rfl rfl hRv0)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, hRv0])
  have hMEq : (cdcOut (stepBioChannel base s (bioPTickIn pr)).1.cdc).m = (cdcOut s.cdc).m := by
    dsimp only [cdcOut, cdcOutOf, wrOut, rdOut]; rw [hp.2.1, hp.2.2.2.1]
    rcases hW with ⟨⟨_, _, wcm3, wcm4⟩, _, wsFl, _, _, _, wmSt, wmFl, wmAw, wmW, wSL, _⟩
    rcases hR with ⟨⟨_, _, rcm3, rcm4⟩, _, rsFl, _, _, rmSt, rmFl, rmAr, rmR, rSH, _⟩
    have ⟨ws1, ws2⟩ := wSL.1 rfl; have ⟨rs1, rs2⟩ := rSH.1 rfl
    simp [wrMNext, rdMNext, CdcWr.syncTap, cdcWrInOf, cdcRdInOf, bioChanCdcIn, bioPTickIn,
      wcm3, wcm4, wsFl, wmSt, wmFl, wmAw, wmW, ws1, ws2, hBv0,
      rcm3, rcm4, rsFl, rmSt, rmFl, rmAr, rmR, rs1, rs2, hRv0]
    generalize s.cdc.wr.mDom.m_axil_bvalid_reg = bv; revert bv; decide
  exact ⟨hW', hR', hMEq, by rw [hp.2.2.2.2.2.2.1]; exact hR.2.2.2.2.1⟩
private theorem bio_rd_body_step (base : BitVec 24) (s : BioChanState)
    (stA : Axi2AhbState) (stP : Ahb2ApbState) (mReq : AxilReq) (pr : BitVec 32)
    (hL : s.a2a = stA ∧ s.apb = stP ∧ (cdcOut s.cdc).m = mReq)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd .mRWait)
    (hBv : (stepPBridge base stA stP mReq pr).2.2.1.bvalid = 0#1)
    (hRv : (stepPBridge base stA stP mReq pr).2.2.1.rvalid = 0#1) :
    let r := stepBioChannel base s (bioPTickIn pr)
    let pb := stepPBridge base stA stP mReq pr
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd .mRWait ∧
    (r.1.a2a = pb.1 ∧ r.1.apb = pb.2.1 ∧ (cdcOut r.1.cdc).m = mReq) ∧
    r.2.s.r.valid = 0#1 ∧ r.2.paddr = pb.2.2.2.paddr ∧ r.2.psel = pb.2.2.2.psel ∧
    r.2.penable = pb.2.2.2.penable ∧ r.2.pwrite = pb.2.2.2.pwrite := by
  have hp := bio_pTick_props base s pr
  have hPb : stepPBridge base s.a2a s.apb (cdcOut s.cdc).m pr =
      stepPBridge base stA stP mReq pr := by rw [hL.1, hL.2.1, hL.2.2]
  have hOutEq : (axi2AhbOutSpec s.a2a).bvalid = 0#1 ∧ (axi2AhbOutSpec s.a2a).rvalid = 0#1 := by
    rw [hL.1]
    have hEq : (stepPBridge base stA stP mReq pr).2.2.1 = axi2AhbOutSpec stA := by
      dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact ⟨hEq ▸ hBv, hEq ▸ hRv⟩
  have hk := bio_rd_keep_mRWait base s pr hW hR hOutEq.1 hOutEq.2
  exact ⟨hk.1, hk.2.1,
    ⟨hp.2.2.2.2.1.trans (congrArg Prod.fst hPb),
     hp.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb), hk.2.2.1.trans hL.2.2⟩,
    hk.2.2.2,
    hp.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.paddr) hPb),
    hp.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.psel) hPb),
    hp.2.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.penable) hPb),
    hp.2.2.2.2.2.2.2.2.2.2.2.trans (congrArg (fun x => x.2.2.2.pwrite) hPb)⟩
private theorem bio_rd_exec_body7 (base : BitVec 24) (st1 : BioChanState)
    (addr prdataVal : BitVec 32) (hRange : ahb2ApbInRange base addr = true)
    (hWr1 : CdcWrInv 0#2 st1.cdc.wr (.idle none))
    (hRd1 : CdcRdInv 0#2 st1.cdc.rd .mRWait)
    (hStart : RdBodyStart st1.a2a st1.apb addr) :
    let res := runBioChan base st1 (bioRdBodyIns prdataVal)
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧
    CdcRdInv 0#2 res.1.cdc.rd (.mRGot prdataVal 0#2) ∧
    Axi2AhbIdleInv res.1.a2a ∧ ApbIdle res.1.apb ∧
    apbAccessAddrEvents res.2 = [(0#1, addr.extractLsb' 0 12)] ∧
    (∀ o ∈ res.2, o.s.r.valid = 0#1) := by
  dsimp only [bioRdBodyIns]
  let mReq := (cdcOut st1.cdc).m
  have hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1 :=
    ⟨hWr1.2.2.2.2.2.2.2.2.1, hWr1.2.2.2.2.2.2.2.2.2.1, hRd1.2.2.2.2.2.2.2.1⟩
  have hRrdy : mReq.rready = 1#1 := by
    dsimp only [mReq, cdcOut, cdcOutOf, rdOut]; rw [hRd1.2.2.2.2.2.2.2.2.1]; decide
  have hBody := pBridge_read_body_7cyc base st1.a2a st1.apb mReq addr prdataVal
    0#32 0#32 0#32 0#32 0#32 0#32 hRange hNo hRrdy hStart
  let pb1 := stepPBridge base st1.a2a st1.apb mReq 0#32
  let pb2 := stepPBridge base pb1.1 pb1.2.1 mReq 0#32
  let pb3 := stepPBridge base pb2.1 pb2.2.1 mReq 0#32
  let pb4 := stepPBridge base pb3.1 pb3.2.1 mReq prdataVal
  let pb5 := stepPBridge base pb4.1 pb4.2.1 mReq 0#32
  let pb6 := stepPBridge base pb5.1 pb5.2.1 mReq 0#32
  let pb7 := stepPBridge base pb6.1 pb6.2.1 mReq 0#32
  rcases hBody with ⟨b1v, b1r, b1e, b2v, b2r, b2e, b3v, b3r, _, b3e, _, _, b4v, b4r, b4s, b4e,
    b4w, b4a, b5v, b5r, b5e, b6v, b6r, b6e, b7v, b7r, b7d, b7rr, _, b7e, hIdle7, hP7⟩
  rw [runBioChan_cons_eq]; generalize hr1 : stepBioChannel base st1 (bioPTickIn 0#32) = r1
  have ⟨w1, rd1, hL1, rv1, _, _, e1, _⟩ :=
    bio_rd_body_step base st1 st1.a2a st1.apb mReq 0#32 ⟨rfl, rfl, rfl⟩ hWr1 hRd1 b1v b1r
  rw [hr1] at w1 rd1 hL1 rv1 e1
  rw [runBioChan_cons_eq]; generalize hr2 : stepBioChannel base r1.1 (bioPTickIn 0#32) = r2
  have ⟨w2, rd2, hL2, rv2, _, _, e2, _⟩ :=
    bio_rd_body_step base r1.1 pb1.1 pb1.2.1 mReq 0#32 hL1 w1 rd1 b2v b2r
  rw [hr2] at w2 rd2 hL2 rv2 e2
  rw [runBioChan_cons_eq]; generalize hr3 : stepBioChannel base r2.1 (bioPTickIn 0#32) = r3
  have ⟨w3, rd3, hL3, rv3, _, _, e3, _⟩ :=
    bio_rd_body_step base r2.1 pb2.1 pb2.2.1 mReq 0#32 hL2 w2 rd2 b3v b3r
  rw [hr3] at w3 rd3 hL3 rv3 e3
  rw [runBioChan_cons_eq]; generalize hr4 : stepBioChannel base r3.1 (bioPTickIn prdataVal) = r4
  have ⟨w4, rd4, hL4, rv4, pa4, ps4, e4, pw4⟩ :=
    bio_rd_body_step base r3.1 pb3.1 pb3.2.1 mReq prdataVal hL3 w3 rd3 b4v b4r
  rw [hr4] at w4 rd4 hL4 rv4 pa4 ps4 e4 pw4
  rw [runBioChan_cons_eq]; generalize hr5 : stepBioChannel base r4.1 (bioPTickIn 0#32) = r5
  have ⟨w5, rd5, hL5, rv5, _, _, e5, _⟩ :=
    bio_rd_body_step base r4.1 pb4.1 pb4.2.1 mReq 0#32 hL4 w4 rd4 b5v b5r
  rw [hr5] at w5 rd5 hL5 rv5 e5
  rw [runBioChan_cons_eq]; generalize hr6 : stepBioChannel base r5.1 (bioPTickIn 0#32) = r6
  have ⟨w6, rd6, hL6, rv6, _, _, e6, _⟩ :=
    bio_rd_body_step base r5.1 pb5.1 pb5.2.1 mReq 0#32 hL5 w5 rd5 b6v b6r
  rw [hr6] at w6 rd6 hL6 rv6 e6
  rw [runBioChan_cons_eq]; generalize hr7 : stepBioChannel base r6.1 (bioPTickIn 0#32) = r7
  rw [runBioChan_nil_eq]; dsimp only
  have hp7 := bio_pTick_props base r6.1 0#32; rw [hr7] at hp7
  have hPb7 : stepPBridge base r6.1.a2a r6.1.apb (cdcOut r6.1.cdc).m 0#32 = pb7 := by
    rw [hL6.1, hL6.2.1, hL6.2.2]
  have hOut7 : (axi2AhbOutSpec r6.1.a2a).bvalid = 0#1 ∧ (axi2AhbOutSpec r6.1.a2a).rvalid = 1#1 ∧
      (axi2AhbOutSpec r6.1.a2a).rdata = prdataVal ∧ (axi2AhbOutSpec r6.1.a2a).rresp = 0#2 := by
    rw [hL6.1]
    have hEq : pb7.2.2.1 = axi2AhbOutSpec pb6.1 := by
      dsimp only [pb7, stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact ⟨hEq ▸ b7v, hEq ▸ b7r, hEq ▸ b7d, hEq ▸ b7rr⟩
  have hWr7 := cdcWr_idle_stay base r6.1 (bioPTickIn 0#32) rfl rfl rfl rfl w6 hOut7.1
  rw [hr7] at hWr7
  have hRd7 : CdcRdInv 0#2 r7.1.cdc.rd (.mRGot prdataVal 0#2) := by
    have hOk7 : RdStepOk 0#2 r6.1.cdc.rd (cdcRdInOf (bioChanCdcIn r6.1 (bioPTickIn 0#32))) :=
      ⟨rfl, rfl, rfl, fun h _ => by rw [rd6.2.2.2.2.2.2.2.1] at h; cases h⟩
    have h := bio_cdcRd_step_eq base r6.1 (bioPTickIn 0#32) .mRWait (.mRGot prdataVal 0#2)
      rd6 hOk7 (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn,
        hOut7.2.1, hOut7.2.2.1, hOut7.2.2.2])
    rwa [hr7] at h
  have ha1 := isApbAccess_of_penable0 (e1.trans b1e)
  have ha2 := isApbAccess_of_penable0 (e2.trans b2e)
  have ha3 := isApbAccess_of_penable0 (e3.trans b3e)
  have ha4 := isApbAccess_of_eq1 (ps4.trans b4s) (e4.trans b4e)
  have ha5 := isApbAccess_of_penable0 (e5.trans b5e)
  have ha6 := isApbAccess_of_penable0 (e6.trans b6e)
  have ha7 := isApbAccess_of_penable0
    (hp7.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.2.2.2.penable) hPb7).trans b7e))
  have hEv4 : (r4.2.pwrite, r4.2.paddr) = (0#1, addr.extractLsb' 0 12) :=
    Prod.ext (pw4.trans b4w) (pa4.trans b4a)
  refine ⟨hWr7, hRd7, (hp7.2.2.2.2.1.trans (congrArg Prod.fst hPb7)) ▸ hIdle7,
    (hp7.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb7)) ▸ hP7,
    by simp [apbAccessAddrEvents, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hEv4], ?_⟩
  intro o ho; simp only [List.mem_cons] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hNil <;>
    first | exact rv1 | exact rv2 | exact rv3 | exact rv4 | exact rv5 | exact rv6 |
      (rw [hp7.2.2.2.2.2.2.1]; exact rd6.2.2.2.2.1) | cases hNil
private theorem bio_rd_accept_rd1 (base : BitVec 24) (st : BioChanState)
    (addr : BitVec 32) (hAl : addr.extractLsb' 0 1 = 0#1)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.idle none))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.mArWait addr 0#3))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd1 : st.a2a.cmd.read = 1#1) (hP : ApbIdle st.apb) :
    let r := stepBioChannel base st (bioPTickIn 0#32)
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd .mRWait ∧
    RdBodyStart r.1.a2a r.1.apb addr ∧ r.2.s.r.valid = 0#1 ∧ isApbAccess r.2 = false := by
  have hp := bio_pTick_props base st 0#32
  rcases hA2a with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hP with ⟨hF, hPs, hPe⟩
  have hOut : (axi2AhbOutSpec st.a2a).arready = 1#1 ∧ (axi2AhbOutSpec st.a2a).bvalid = 0#1 ∧
      (axi2AhbOutSpec st.a2a).rvalid = 0#1 := by simp [axi2AhbOutSpec, h1, hRd1, h9, h10]
  have hWr' := cdcWr_idle_stay base st (bioPTickIn 0#32) rfl rfl rfl rfl hWr hOut.2.1
  have hRd' := bio_cdcRd_step_eq base st (bioPTickIn 0#32) (.mArWait addr 0#3) .mRWait hRd
    (cdcRd_stepOk_of_rv0 st _ rfl rfl hOut.2.2)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, hOut.1, hOut.2.2])
  have hStep : RdBodyStart (stepBioChannel base st (bioPTickIn 0#32)).1.a2a
      (stepBioChannel base st (bioPTickIn 0#32)).1.apb addr ∧
      (stepBioChannel base st (bioPTickIn 0#32)).2.penable = 0#1 := by
    rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdBodyStart, RdQuiet,
      ApbIdle, h1, hRd1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hF, hPs, hPe,
      hWr.2.2.2.2.2.2.2.2.1, hWr.2.2.2.2.2.2.2.2.2.1, hRd.2.2.2.2.2.2.2.1,
      hRd.2.2.2.2.2.2.2.2.1, hAl]
  exact ⟨hWr', hRd', hStep.1, by rw [hp.2.2.2.2.2.2.1]; exact hRd.2.2.2.2.1,
    isApbAccess_of_penable0 hStep.2⟩
private theorem bio_rd_accept_rd0 (base : BitVec 24) (st : BioChanState)
    (addr : BitVec 32) (hAl : addr.extractLsb' 0 1 = 0#1)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.idle none))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.mArWait addr 0#3))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd0 : st.a2a.cmd.read = 0#1) (hP : ApbIdle st.apb) :
    let rA := stepBioChannel base st (bioPTickIn 0#32)
    let rB := stepBioChannel base rA.1 (bioPTickIn 0#32)
    CdcWrInv 0#2 rB.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 rB.1.cdc.rd .mRWait ∧
    RdBodyStart rB.1.a2a rB.1.apb addr ∧
    rA.2.s.r.valid = 0#1 ∧ isApbAccess rA.2 = false ∧
    rB.2.s.r.valid = 0#1 ∧ isApbAccess rB.2 = false := by
  intro rA rB
  have hpA := bio_pTick_props base st 0#32
  rcases hA2a with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hP with ⟨hF, hPs, hPe⟩
  have hOutA : (axi2AhbOutSpec st.a2a).arready = 0#1 ∧ (axi2AhbOutSpec st.a2a).bvalid = 0#1 ∧
      (axi2AhbOutSpec st.a2a).rvalid = 0#1 := by simp [axi2AhbOutSpec, h1, hRd0, h9, h10]
  have hWrA := cdcWr_idle_stay base st (bioPTickIn 0#32) rfl rfl rfl rfl hWr hOutA.2.1
  have hRdA := bio_cdcRd_step_eq base st (bioPTickIn 0#32) (.mArWait addr 0#3) (.mArWait addr 0#3)
    hRd (cdcRd_stepOk_of_rv0 st _ rfl rfl hOutA.2.2)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, bioPTickIn, hOutA.1])
  have hStepA : Axi2AhbIdleInv rA.1.a2a ∧ rA.1.a2a.cmd.read = 1#1 ∧ ApbIdle rA.1.apb ∧
      rA.2.penable = 0#1 := by
    dsimp only [rA]; rw [hpA.2.2.2.2.1, hpA.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, Axi2AhbIdleInv,
      ApbIdle, h1, hRd0, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hF, hPs, hPe,
      hWr.2.2.2.2.2.2.2.2.1, hWr.2.2.2.2.2.2.2.2.2.1, hRd.2.2.2.2.2.2.2.1]
  have ⟨hWrB, hRdB, hStartB, oBRv, oBAcc⟩ :=
    bio_rd_accept_rd1 base rA.1 addr hAl hWrA hRdA hStepA.1 hStepA.2.1 hStepA.2.2.1
  exact ⟨hWrB, hRdB, hStartB,
    by dsimp only [rA]; rw [hpA.2.2.2.2.2.2.1]; exact hRd.2.2.2.2.1,
    isApbAccess_of_penable0 hStepA.2.2.2, oBRv, oBAcc⟩
private theorem bio_rd_tail (base : BitVec 24) (st1 : BioChanState)
    (outsPre : List BioChanOut) (addr prdataVal : BitVec 32)
    (hRange : ahb2ApbInRange base addr = true)
    (hWr1 : CdcWrInv 0#2 st1.cdc.wr (.idle none)) (hRd1 : CdcRdInv 0#2 st1.cdc.rd .mRWait)
    (hStart : RdBodyStart st1.a2a st1.apb addr)
    (hPre : ∀ o ∈ outsPre, o.s.r.valid = 0#1 ∧ isApbAccess o = false)
    (rBody rFin : BioChanState × List BioChanOut)
    (hRBody : rBody = runBioChan base st1 (bioRdBodyIns prdataVal))
    (hRFin : rFin = runBioChan base rBody.1 bioRdFinIns) :
    apbAccessAddrEvents ((outsPre ++ rBody.2) ++ rFin.2) = [(0#1, addr.extractLsb' 0 12)] ∧
    (∀ o ∈ outsPre ++ rBody.2, o.s.r.valid = 0#1) ∧
    (∃ o ∈ rFin.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
    (∀ o ∈ rFin.2, isApbAccess o = false) ∧ BioChanIdleInv rFin.1 := by
  have hBody := bio_rd_exec_body7 base st1 addr prdataVal hRange hWr1 hRd1 hStart
  dsimp only at hBody; rw [← hRBody] at hBody
  rcases hBody with ⟨hBwr, hBrd, hBa, hBp, hBev, hBrv⟩
  have hFin := bio_rd_finish base rBody.1 prdataVal hBwr hBrd hBa hBp
  dsimp only at hFin; rw [← hRFin] at hFin
  rcases hFin with ⟨hIdleEnd, hDeliv, hFinNoAcc⟩
  have hNoPre : outsPre.filter isApbAccess = [] := by
    rw [List.filter_eq_nil_iff]; intro o ho; simp [(hPre o ho).2]
  have hNoFin : rFin.2.filter isApbAccess = [] := by
    rw [List.filter_eq_nil_iff]; intro o ho; simp [hFinNoAcc o ho]
  refine ⟨?_, ?_, hDeliv, hFinNoAcc, hIdleEnd⟩
  · dsimp only [apbAccessAddrEvents] at hBev ⊢
    simp only [List.filter_append, hNoPre, hNoFin, List.nil_append, List.append_nil]; exact hBev
  · intro o ho; simp only [List.mem_append] at ho
    rcases ho with h1 | h2 <;> first | exact (hPre o h1).1 | exact hBrv o h2

/-- **Full Two-Clock Single-Channel AXI4-Lite → BIO APB Read Refinement (`2,842` FF):**
Starting from ANY quiescent `BioChanIdleInv st0` (BOTH `cmd.read = 1` and `cmd.read = 0`,
arbitrary unreset `fifo[0..30]` RAMs, arbitrary `base : BitVec 24`), for ANY aligned 32-bit
`addr` targeting `[base, base+0x1000)` and ANY APB slave read data `prdataVal : BitVec 32`, there
exists a finite two-clock schedule `insPre ++ insPost` such that:
1. **Exact Single APB Read ACCESS:** `apbAccessAddrEvents (outsPre ++ outsPost) =
   [(0#1, addr[11:0])]` (even despite quirk M3's phantom `psel = 1, penable = 0`!).
2. **Exact Ordering & Data Integrity:** `s.r.valid = 0#1` on EVERY cycle of `outsPre` (including
   APB SETUP and APB ACCESS), and `s.r.valid = 1#1 ∧ s.r.data = prdataVal ∧ s.r.resp = 0#2` is
   delivered on `sys_clk` strictly inside `outsPost`, with zero further APB ACCESS cycles.
3. **Exact Return to Idle:** `BioChanIdleInv stEnd`. -/
theorem bioChannel_read_refines_apb (base : BitVec 24) (st0 : BioChanState)
    (addr prdataVal : BitVec 32)
    (hInv : BioChanIdleInv st0) (hRange : ahb2ApbInRange base addr = true)
    (hAl : addr.extractLsb' 0 1 = 0#1) :
    ∃ (insPre insPost : List BioChanIn),
      let rPre  := runBioChan base st0 insPre
      let rPost := runBioChan base rPre.1 insPost
      apbAccessAddrEvents (rPre.2 ++ rPost.2) = [(0#1, addr.extractLsb' 0 12)] ∧
      (∀ o ∈ rPre.2, o.s.r.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
      (∀ o ∈ rPost.2, isApbAccess o = false) ∧
      BioChanIdleInv rPost.1 := by
  have hL := bio_rd_launch base st0 addr hInv
  have hRdCases : (runBioChan base st0 (bioRdLaunchIns addr)).1.a2a.cmd.read = 0#1 ∨
      (runBioChan base st0 (bioRdLaunchIns addr)).1.a2a.cmd.read = 1#1 := by
    generalize (runBioChan base st0 (bioRdLaunchIns addr)).1.a2a.cmd.read = b; revert b; decide
  let P : BioChanState × List BioChanOut → BioChanState × List BioChanOut → Prop :=
    fun rPre rPost =>
      apbAccessAddrEvents (rPre.2 ++ rPost.2) = [(0#1, addr.extractLsb' 0 12)] ∧
      (∀ o ∈ rPre.2, o.s.r.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
      (∀ o ∈ rPost.2, isApbAccess o = false) ∧ BioChanIdleInv rPost.1
  rcases hRdCases with hRd0 | hRd1
  · refine ⟨(bioRdLaunchIns addr ++ [bioPTickIn 0#32, bioPTickIn 0#32]) ++
      bioRdBodyIns prdataVal, bioRdFinIns, runBioChan_chain4 base st0 _ _ _ _ P ?_⟩
    intro rLv hRL rAcc hRA rBody hRBody rFin hRFin
    dsimp only at hL; rw [← hRL] at hL hRd0
    rcases hL with ⟨hLwr, hLrd, hLa2a, _, hLP, hLouts⟩
    have hStep := bio_rd_accept_rd0 base rLv.1 addr hAl hLwr hLrd hLa2a hRd0 hLP
    dsimp only at hStep; rw [runBioChan_pair] at hRA; dsimp only at hRA
    generalize hrA : stepBioChannel base rLv.1 (bioPTickIn 0#32) = rAv at hRA hStep
    generalize hrB : stepBioChannel base rAv.1 (bioPTickIn 0#32) = rBv at hRA hStep
    rcases hStep with ⟨hWrB, hRdB, hStart, oARv, oAAcc, oBRv, oBAcc⟩
    have hR2eq : rAcc.1 = rBv.1 ∧ rAcc.2 = [rAv.2, rBv.2] := by rw [hRA]; exact ⟨rfl, rfl⟩
    rw [hR2eq.1] at hRBody
    refine bio_rd_tail base rBv.1 (rLv.2 ++ rAcc.2) addr prdataVal hRange hWrB hRdB hStart ?_
      rBody rFin hRBody hRFin
    intro o ho; rw [hR2eq.2] at ho; simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with h1 | rfl | rfl | hNil <;>
      first | exact hLouts o h1 | exact ⟨oARv, oAAcc⟩ | exact ⟨oBRv, oBAcc⟩ | cases hNil
  · refine ⟨(bioRdLaunchIns addr ++ [bioPTickIn 0#32]) ++ bioRdBodyIns prdataVal,
      bioRdFinIns, runBioChan_chain4 base st0 _ _ _ _ P ?_⟩
    intro rLv hRL rAcc hRA rBody hRBody rFin hRFin
    dsimp only at hL; rw [← hRL] at hL hRd1
    rcases hL with ⟨hLwr, hLrd, hLa2a, _, hLP, hLouts⟩
    have hStep := bio_rd_accept_rd1 base rLv.1 addr hAl hLwr hLrd hLa2a hRd1 hLP
    dsimp only at hStep; rw [runBioChan_singleton] at hRA; dsimp only at hRA
    generalize hrA : stepBioChannel base rLv.1 (bioPTickIn 0#32) = rAv at hRA hStep
    rcases hStep with ⟨hWrA, hRdA, hStart, oRv, oAcc⟩
    have hR2eq : rAcc.1 = rAv.1 ∧ rAcc.2 = [rAv.2] := by rw [hRA]; exact ⟨rfl, rfl⟩
    rw [hR2eq.1] at hRBody
    refine bio_rd_tail base rAv.1 (rLv.2 ++ rAcc.2) addr prdataVal hRange hWrA hRdA hStart ?_
      rBody rFin hRBody hRFin
    intro o ho; rw [hR2eq.2] at ho; simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with h1 | rfl | hNil <;>
      first | exact hLouts o h1 | exact ⟨oRv, oAcc⟩ | cases hNil

end

/-! ## 6. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel.qBioChannel_wf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qBioChannel_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel.bioChannel_reset_reaches_inv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioChannel_reset_reaches_inv

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel.bioChannel_write_refines_apb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioChannel_write_refines_apb

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel.bioChannel_read_refines_apb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioChannel_read_refines_apb

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
