/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO 1×2 AXI4-Lite Write Crossbar (`axil_crossbar_wr`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr`)

Quartz model of `axil_crossbar_wr.v` specialised to `/axil_demux/axil_crossbar_wr_inst`:
- `S_COUNT = 1`, `M_COUNT = 2`, `DATA_WIDTH = 32`, `ADDR_WIDTH = 32`, `STRB_WIDTH = 4`
- `S_ACCEPT = 16`, `M_ISSUE = {16, 16}` (`FIFO_ADDR_WIDTH = 5`; `m_ifaces_{0,1}__fifo_select[31:0]`
  unread for `S_COUNT = 1` and removed by synthesis: 32 FF × 2 = 64 FF removed)
- `M_BASE_ADDR = {32'h6000_0000, 32'h4000_0000}`, `M_ADDR_WIDTH = {32'd29, 32'd29}`
- `S_AW_REG_TYPE = 0`, `S_W_REG_TYPE = 0`, `S_B_REG_TYPE = 1` (`4` FF)
- `M_AW_REG_TYPE = {1, 1}`, `M_W_REG_TYPE = {2, 2}`, `M_B_REG_TYPE = {0, 0}` (`112` FF each)

## State Reconciliation (`356` FF exact)
- Local `s_ifaces_0`: `80` FF FIFO + `3` FF W-routing (`w_select_reg`, `w_drop_reg`,
  `w_select_valid_reg`) = `83` FF
- Local `m_ifaces_{0,1}`: `2 × (13 FF FIFO + 3 FF W-routing)` = `32` FF
  - Total local FF: `83 + 32 = 115` FF (matches `ff_inventory.txt` line 433)
- Sub-instances:
  - `s_ifaces_0__addr_inst`: `7` FF (`CrossbarAddrWrState`)
  - `s_ifaces_0__reg_inst`: `4` FF (`AxilBSimpleSliceState`)
  - `m_ifaces_{0,1}__a_arb_inst`: `2 × 3 = 6` FF (`Arbiter1State`, sync reset)
  - `m_ifaces_{0,1}__reg_inst`: `2 × 112 = 224` FF (`AxilRegWrMState`)
- Total subtree: `115 + 7 + 4 + 6 + 224 = 356` FF (exact match with `ff_inventory.txt`).

## Reset Style
- `m{0,1}.wCtl.w_select_new_reg` (`2` FF): **asynchronous active-high `rst` SET to `1`**
  (`SDFSNQOPPSBD`, matching `axil_crossbar_wr.v` line 506).
- `m{0,1}.arb` (`6` FF): **synchronous active-high `rst` CLEAR to `0`**.
- All other `348` FF: **asynchronous active-high `rst` CLEAR to `0`**.

## Silicon Errata (R95 P0-10 & P0-11): Fabricated Write Crossbar Hazards
Both hazards exist verbatim in Baochip-1x's upstream RTL (`axil_crossbar_wr.v:339,357`) and
fabricated gate-level netlist (`bio_netlist_redacted.v`):
1. **R95 P0-10 (`axil_crossbar_wr.v:357`, netlist `U190`/`U191`/`U214`/`U142`)**:
   `int_axil_bready` omits `&& !b_decerr`, so under pipelined mapped + unmapped writes silicon
   can spuriously assert `m{0,1}.bready = 1` and pop a pipelined master B response during a
   `DECERR` beat (`qCrossbarWr_decerr_bready_erratum`).
2. **R95 P0-11 (`axil_crossbar_wr.v:339`, netlist `U188`/`U275`/`U276`/`U19`/`U13`/`U11`/`U277`)**:
   `int_s_axil_wready` omits `&& w_select_valid_reg`, so under a pipelined mapped `AW2` arriving
   behind a delayed unmapped `AW1`/`W1`, silicon can assert `s.wready = 1` while
   `sWCtl.w_select_valid_reg = 0 && sWCtl.w_drop_reg = 0`, silently dropping `W2`
   (`qCrossbarWr_wready_ungated_erratum`).
Baochip-1x BIO is immune to both because `/prv_axil` (`picorv32_axi_adapter`) is
single-outstanding (`CrossbarWrConservation.qCrossbarWr_single_outstanding_immune`, discharged in
closed loop by `AdapterCrossbarBridge.qAdapterCrossbar_discharges_single_outstanding_immunity`).
Both erratum witnesses below are concrete multi-cycle traces proved reachable from
`crossbarWrResetState`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. Reset Constants & Per-Master / Top Write Crossbar Steppers -/

/-- Reset state of `CrossbarWrMasterWState`: `w_select_new_reg = 1`, others `0`. -/
@[expose] def wrMasterWResetState : CrossbarWrMasterWState :=
  { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }

/-- Per-master write interface step (`m_ifaces[n]`, `131` FF = `13` fifo + `3` wCtl + `3` arb +
`112` reg). -/
@[expose] def stepCrossbarWrMaster {var fn}
    (rst : QExpr var fn .bool)
    (sAw : QExpr var fn AxilAddr.qtype)
    (sW : QExpr var fn AxilW.qtype)
    (intAwValid intWValid intBReady : QExpr var fn .bool)
    (mRsp : QExpr var fn AxilWrRsp.qtype)
    (st : QExpr var fn CrossbarWrMasterState.qtype) :
    QEExpr var fn (.pair CrossbarWrMasterState.qtype (.pair (.pair .bool .bool) AxilWrReq.qtype)) :=
  let wCtlRstQ : CrossbarWrMasterWState.qtype.interp := wrMasterWResetState.toQ
  (quartz|
    let s := $st
    let mr := $mRsp
    let aGrant := s.arb.grant_reg
    let aGval  := s.arb.grant_valid_reg
    let aGenc  := s.arb.grant_encoded_reg
    let awRdyMux := s.reg.aw.s_axil_aready_reg
    let wRdyMux  := s.reg.w.s_axil_wready_reg
    let awValMux := $intAwValid && aGval
    let intAwRdy := !aGenc && aGval && awRdyMux
    let wValMux  := $intWValid && s.wCtl.w_select_valid_reg
    let intWRdy  := !s.wCtl.w_select_reg && s.wCtl.w_select_valid_reg && wRdyMux
    let aAck     := aGrant && $intAwValid && awRdyMux
    let loadWs   := aGval && !s.wCtl.w_select_valid_reg && s.wCtl.w_select_new_reg
    let wsValNext := if loadWs then true
                     else (s.wCtl.w_select_valid_reg && !(wValMux && wRdyMux))
    let wsNewNext := if loadWs then false
                     else (s.wCtl.w_select_new_reg || !aGval || aAck)
    let wsSelNext := if loadWs then aGenc else s.wCtl.w_select_reg
    let aReq := $intAwValid && !aGrant && !s.fifo.fifo_half_full_reg && !wsValNext
    let fifoWrEn := awValMux && awRdyMux && aGval
    let fifoRdEn := mr.b.valid && $intBReady
    let fifoNext := $stepMasterFifo($rst, fifoWrEn, fifoRdEn, s.fifo)
    let wCtlNext : CrossbarWrMasterWState :=
      if $rst then const(wCtlRstQ)
      else { w_select_reg := wsSelNext
           , w_select_valid_reg := wsValNext
           , w_select_new_reg := wsNewNext }
    let arbRes := $stepArbiter1(s.arb,
      { rst := $rst, request := aReq, acknowledge := aAck : Arbiter1In })
    let awIn : AxilAddr := { addr := ($sAw).addr, prot := ($sAw).prot, valid := awValMux }
    let wIn  : AxilW    := { data := ($sW).data,  strb := ($sW).strb,  valid := wValMux }
    let awRes := $stepAddrSimpleSlice($rst, awIn, mr.awready, s.reg.aw)
    let wRes  := $stepWSkidSlice($rst, wIn, mr.wready, s.reg.w)
    let stNext : CrossbarWrMasterState :=
      { fifo := fifoNext, wCtl := wCtlNext, arb := arbRes.1,
        reg := { aw := awRes.1, w := wRes.1 } }
    let mReqOut : AxilWrReq := { aw := (awRes.2).2, w := (wRes.2).2, bready := $intBReady }
    (stNext, ((intAwRdy, intWRdy), mReqOut)))

/-- Single-cycle step of the 1×2 AXI4-Lite write crossbar (`356` FF). -/
@[expose] def stepCrossbarWr {var fn}
    (st : QExpr var fn CrossbarWrState.qtype)
    (inp : QExpr var fn CrossbarWrIn.qtype) :
    QEExpr var fn (.pair CrossbarWrState.qtype CrossbarWrOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let aSel := s.sAddr.m_select_reg
    let aVal := s.sAddr.m_axil_avalid_reg
    let intAwVal0 := aVal && !aSel
    let intAwVal1 := aVal && aSel
    let wFwd := i.s.w.valid && s.sWCtl.w_select_valid_reg && !s.sWCtl.w_drop_reg
    let intWVal0 := wFwd && !s.sWCtl.w_select_reg
    let intWVal1 := wFwd && s.sWCtl.w_select_reg
    let bSel := s.sFifo.fifo_rd_select_reg
    let bDec := s.sFifo.fifo_rd_decerr_reg
    let bVal := s.sFifo.fifo_rd_valid_reg
    let mBRdyMux := s.sReg.m_axil_bready_reg
    let bRespMux := if bDec then 0b11#2
                    else if bSel then i.m1.b.resp else i.m0.b.resp
    let bValMux  := (if bDec then true
                     else if bSel then i.m1.b.valid else i.m0.b.valid) && bVal
    let intBRdy0 := bVal && mBRdyMux && !bSel
    let intBRdy1 := bVal && mBRdyMux && bSel
    let fifoRdEn := bValMux && mBRdyMux && bVal
    let fifoWrEn := s.sAddr.m_rc_valid_reg && !s.sFifo.fifo_half_full_reg
    let m0Res := $stepCrossbarWrMaster(i.rst, i.s.aw, i.s.w, intAwVal0, intWVal0, intBRdy0,
      i.m0, s.m0)
    let m1Res := $stepCrossbarWrMaster(i.rst, i.s.aw, i.s.w, intAwVal1, intWVal1, intBRdy1,
      i.m1, s.m1)
    let mAreRdy := if aSel then ((m1Res.2).1).1 else ((m0Res.2).1).1
    let sWReady := (if s.sWCtl.w_select_reg then ((m1Res.2).1).2 else ((m0Res.2).1).2) ||
                   s.sWCtl.w_drop_reg
    let wBeat   := i.s.w.valid && sWReady
    let wcLoad  := s.sAddr.m_wc_valid_reg && !s.sWCtl.w_select_valid_reg
    let sWCtlNext : CrossbarWrSlaveWState :=
      if i.rst then default
      else
        { w_select_reg       := if wcLoad then s.sAddr.m_select_reg else s.sWCtl.w_select_reg
        , w_drop_reg         := if wcLoad then s.sAddr.m_decerr_reg
                                else (s.sWCtl.w_drop_reg && !wBeat)
        , w_select_valid_reg := if wcLoad then true
                                else (s.sWCtl.w_select_valid_reg && !wBeat) }
    let addrIn : CrossbarAddrIn :=
      { rst := i.rst, s_axil_a := i.s.aw, m_axil_aready := mAreRdy,
        m_wc_ready := !s.sWCtl.w_select_valid_reg,
        m_rc_ready := !s.sFifo.fifo_half_full_reg }
    let sAddrRes := $stepCrossbarAddrWr(s.sAddr, addrIn)
    let sFifoNext :=
      $stepSlaveRespFifo(i.rst, fifoWrEn, s.sAddr.m_select_reg, s.sAddr.m_decerr_reg,
        fifoRdEn, s.sFifo)
    let bMuxIn : AxilB := { resp := bRespMux, valid := bValMux }
    let sRegRes := $stepBSimpleSlice(i.rst, bMuxIn, i.s.bready, s.sReg)
    let stNext : CrossbarWrState :=
      { sFifo := sFifoNext, sAddr := sAddrRes.1, sWCtl := sWCtlNext, sReg := sRegRes.1,
        m0 := m0Res.1, m1 := m1Res.1 }
    let outVal : CrossbarWrOut :=
      { s := { awready := (sAddrRes.2).s_axil_aready, wready := sWReady, b := (sRegRes.2).2 }
      , m0 := (m0Res.2).2, m1 := (m1Res.2).2 }
    (stNext, outVal))

/-- Standalone `QSeqModule` for `/axil_demux/axil_crossbar_wr_inst` (`356` FF). -/
@[expose] def qCrossbarWr :
    QSeqModule CrossbarWrIn.qtype CrossbarWrState.qtype CrossbarWrOut.qtype :=
  mkSeq "axil_crossbar_wr_1x2" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepCrossbarWr(st, inp))

/-! ## 2. Reset State, Well-Formedness & Exact Flop Count (`<= std3`) -/

/-- Canonical reset state of `CrossbarWrMasterState` (`131` FF; `w_select_new_reg = 1`). -/
@[expose] def crossbarWrMasterResetState : CrossbarWrMasterState :=
  { fifo := masterFifoResetState
  , wCtl := wrMasterWResetState
  , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
  , reg  := { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := 0#32,
                      m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 }
            , w  := { s_axil_wready_reg := 0#1, m_axil_wdata_reg := 0#32,
                      m_axil_wstrb_reg := 0#4, m_axil_wvalid_reg := 0#1,
                      temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
                      temp_m_axil_wvalid_reg := 0#1 } } }

/-- Canonical reset state of `qCrossbarWr` (`m{0,1}.wCtl.w_select_new_reg = 1`,
other `354` FF = `0`). -/
@[expose] def crossbarWrResetState : CrossbarWrState :=
  { sFifo := slaveRespFifoResetState
  , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
               m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1,
               m_rc_valid_reg := 0#1 }
  , sWCtl := { w_select_reg := 0#1, w_drop_reg := 0#1, w_select_valid_reg := 0#1 }
  , sReg  := { m_axil_bready_reg := 0#1, s_axil_bresp_reg := 0#2, s_axil_bvalid_reg := 0#1 }
  , m0    := crossbarWrMasterResetState
  , m1    := crossbarWrMasterResetState }

/-- Exact silicon async-reset overlay for `CrossbarWrState` (`348` async-clear + `2` async-set
`w_select_new_reg = 1` + `6` preserved sync-reset-only arbiter flops). -/
@[expose] def crossbarWrAsyncRst {var fn}
    (st : QExpr var fn CrossbarWrState.qtype) : QEExpr var fn CrossbarWrState.qtype :=
  let wCtlRstQ : CrossbarWrMasterWState.qtype.interp := wrMasterWResetState.toQ
  (quartz|
    let s := $st
    let clr : CrossbarWrState := default
    { clr with
      m0 := { clr.m0 with wCtl := const(wCtlRstQ), arb := s.m0.arb }
    , m1 := { clr.m1 with wCtl := const(wCtlRstQ), arb := s.m1.arb } })

/-- PHOAS well-formedness certificate for `qCrossbarWr` (`<= std3`). -/
theorem qCrossbarWr_wf : qCrossbarWr.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-- Exact state bitwidth & zero-padding proof for `qCrossbarWr` (`356` FF). -/
theorem qCrossbarWr_dims :
    CrossbarWrState.qtype.size = 356 ∧
    CrossbarWrState.qtype.hasNoPadding = true ∧
    CrossbarSlaveRespFifoState.qtype.size +
      CrossbarWrSlaveWState.qtype.size +
      2 * (CrossbarMasterFifoState.qtype.size + CrossbarWrMasterWState.qtype.size) = 115 ∧
    CrossbarSlaveRespFifoState.qtype.size +
      CrossbarAddrWrState.qtype.size +
      CrossbarWrSlaveWState.qtype.size +
      AxilBSimpleSliceState.qtype.size +
      2 * CrossbarWrMasterState.qtype.size = 356 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. Pure Functional Step Specification (`<= std3`) -/

/-- Pure Lean specification of `stepCrossbarWrMaster`. -/
@[expose] def crossbarWrMasterSpec (rst : BitVec 1) (sAw : AxilAddr) (sW : AxilW)
    (intAwValid intWValid intBReady : BitVec 1) (mRsp : AxilWrRsp)
    (st : CrossbarWrMasterState) : CrossbarWrMasterState × (BitVec 1 × BitVec 1) × AxilWrReq :=
  let aGrant := st.arb.grant_reg == 1#1
  let aGval  := st.arb.grant_valid_reg == 1#1
  let aGenc  := st.arb.grant_encoded_reg == 1#1
  let awRdyMux := st.reg.aw.s_axil_aready_reg == 1#1
  let wRdyMux  := st.reg.w.s_axil_wready_reg == 1#1
  let iAw := intAwValid == 1#1
  let iW  := intWValid == 1#1
  let awValMux := iAw && aGval
  let intAwRdy := !aGenc && aGval && awRdyMux
  let wValMux  := iW && (st.wCtl.w_select_valid_reg == 1#1)
  let intWRdy  := (st.wCtl.w_select_reg == 0#1) && (st.wCtl.w_select_valid_reg == 1#1) && wRdyMux
  let aAck     := aGrant && iAw && awRdyMux
  let loadWs   := aGval && (st.wCtl.w_select_valid_reg == 0#1) && (st.wCtl.w_select_new_reg == 1#1)
  let wsValNext := if loadWs then true
                   else (st.wCtl.w_select_valid_reg == 1#1) && !(wValMux && wRdyMux)
  let wsNewNext := if loadWs then false
                   else (st.wCtl.w_select_new_reg == 1#1) || !aGval || aAck
  let wsSelNext := if loadWs then st.arb.grant_encoded_reg else st.wCtl.w_select_reg
  let aReq := iAw && !aGrant && (st.fifo.fifo_half_full_reg == 0#1) && !wsValNext
  let fifoWrEn := awValMux && awRdyMux && aGval
  let fifoRdEn := (mRsp.b.valid == 1#1) && (intBReady == 1#1)
  let fifoNext := masterFifoSpec rst (BitVec.ofBool fifoWrEn) (BitVec.ofBool fifoRdEn) st.fifo
  let wCtlNext : CrossbarWrMasterWState :=
    if rst == 1#1 then wrMasterWResetState
    else { w_select_reg := wsSelNext
         , w_select_valid_reg := BitVec.ofBool wsValNext
         , w_select_new_reg := BitVec.ofBool wsNewNext }
  let arbNext := (arbiter1StepSpec st.arb
    { rst := rst, request := BitVec.ofBool aReq, acknowledge := BitVec.ofBool aAck }).1
  let (awRegNext, _, mAwOut) := addrSimpleSliceSpec rst
    { addr := sAw.addr, prot := sAw.prot, valid := BitVec.ofBool awValMux } mRsp.awready st.reg.aw
  let (wRegNext, _, mWOut) := wSkidSliceSpec rst
    { data := sW.data, strb := sW.strb, valid := BitVec.ofBool wValMux } mRsp.wready st.reg.w
  ({ fifo := fifoNext, wCtl := wCtlNext, arb := arbNext,
     reg := { aw := awRegNext, w := wRegNext } },
   (BitVec.ofBool intAwRdy, BitVec.ofBool intWRdy),
   { aw := mAwOut, w := mWOut, bready := intBReady })

/-- Pure Lean specification of one `qCrossbarWr` cycle (`356` FF). -/
@[expose] def crossbarWrStepSpec (st : CrossbarWrState) (inp : CrossbarWrIn) :
    CrossbarWrState × CrossbarWrOut :=
  let aSel := st.sAddr.m_select_reg == 1#1
  let aVal := st.sAddr.m_axil_avalid_reg == 1#1
  let intAwVal0 := BitVec.ofBool (aVal && !aSel)
  let intAwVal1 := BitVec.ofBool (aVal && aSel)
  let wFwd := (inp.s.w.valid == 1#1) && (st.sWCtl.w_select_valid_reg == 1#1) &&
              (st.sWCtl.w_drop_reg == 0#1)
  let intWVal0 := BitVec.ofBool (wFwd && (st.sWCtl.w_select_reg == 0#1))
  let intWVal1 := BitVec.ofBool (wFwd && (st.sWCtl.w_select_reg == 1#1))
  let bSel := st.sFifo.fifo_rd_select_reg == 1#1
  let bDec := st.sFifo.fifo_rd_decerr_reg == 1#1
  let bVal := st.sFifo.fifo_rd_valid_reg == 1#1
  let mBRdyMux := st.sReg.m_axil_bready_reg == 1#1
  let bRespMux := if bDec then 0b11#2
                  else if bSel then inp.m1.b.resp else inp.m0.b.resp
  let bValMux  := (if bDec then true
                   else if bSel then inp.m1.b.valid == 1#1 else inp.m0.b.valid == 1#1) && bVal
  let intBRdy0 := BitVec.ofBool (bVal && mBRdyMux && !bSel)
  let intBRdy1 := BitVec.ofBool (bVal && mBRdyMux && bSel)
  let fifoRdEn := BitVec.ofBool (bValMux && mBRdyMux && bVal)
  let fifoWrEn := BitVec.ofBool
    ((st.sAddr.m_rc_valid_reg == 1#1) && (st.sFifo.fifo_half_full_reg == 0#1))
  let (m0Next, (intAwRdy0, intWRdy0), m0Out) :=
    crossbarWrMasterSpec inp.rst inp.s.aw inp.s.w intAwVal0 intWVal0 intBRdy0 inp.m0 st.m0
  let (m1Next, (intAwRdy1, intWRdy1), m1Out) :=
    crossbarWrMasterSpec inp.rst inp.s.aw inp.s.w intAwVal1 intWVal1 intBRdy1 inp.m1 st.m1
  let mAreRdy := if aSel then intAwRdy1 else intAwRdy0
  let sWReady := BitVec.ofBool
    (((if st.sWCtl.w_select_reg == 1#1 then intWRdy1 else intWRdy0) == 1#1) ||
     (st.sWCtl.w_drop_reg == 1#1))
  let wBeat := (inp.s.w.valid == 1#1) && (sWReady == 1#1)
  let wcLoad := (st.sAddr.m_wc_valid_reg == 1#1) && (st.sWCtl.w_select_valid_reg == 0#1)
  let sWCtlNext : CrossbarWrSlaveWState :=
    if inp.rst == 1#1 then
      { w_select_reg := 0#1, w_drop_reg := 0#1, w_select_valid_reg := 0#1 }
    else
      { w_select_reg := if wcLoad then st.sAddr.m_select_reg else st.sWCtl.w_select_reg
      , w_drop_reg := if wcLoad then st.sAddr.m_decerr_reg
                      else BitVec.ofBool ((st.sWCtl.w_drop_reg == 1#1) && !wBeat)
      , w_select_valid_reg := if wcLoad then 1#1
                              else BitVec.ofBool ((st.sWCtl.w_select_valid_reg == 1#1) && !wBeat) }
  let addrIn : CrossbarAddrIn :=
    { rst := inp.rst, s_axil_a := inp.s.aw, m_axil_aready := mAreRdy,
      m_wc_ready := BitVec.ofBool (st.sWCtl.w_select_valid_reg == 0#1),
      m_rc_ready := BitVec.ofBool (st.sFifo.fifo_half_full_reg == 0#1) }
  let (sAddrNext, sAddrOut) := crossbarAddrWrSpec st.sAddr addrIn
  let sFifoNext := slaveRespFifoSpec inp.rst fifoWrEn st.sAddr.m_select_reg st.sAddr.m_decerr_reg
    fifoRdEn st.sFifo
  let bMuxIn : AxilB := { resp := bRespMux, valid := BitVec.ofBool bValMux }
  let (sRegNext, _, sBOut) := bSimpleSliceSpec inp.rst bMuxIn inp.s.bready st.sReg
  ({ sFifo := sFifoNext, sAddr := sAddrNext, sWCtl := sWCtlNext, sReg := sRegNext,
     m0 := m0Next, m1 := m1Next },
   { s := { awready := sAddrOut.s_axil_aready, wready := sWReady, b := sBOut }
   , m0 := m0Out, m1 := m1Out })

/-! ## 4. Exact Step-Equivalence Theorems (`<= std3`) -/

private theorem bv1_and_spec (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a == 1#1) && (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_or_spec (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a == 1#1) || (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_isZero_spec (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = BitVec.ofBool (!(a == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

/-- Arbitrary-`QExpr` wrapper for `stepWSkidSlice`. -/
theorem stepWSkidSlice_interp
    (rstE : QExpr QType.interp QType.interpFn .bool)
    (sWE : QExpr QType.interp QType.interpFn AxilW.qtype)
    (mReadyE : QExpr QType.interp QType.interpFn .bool)
    (stE : QExpr QType.interp QType.interpFn AxilWSkidSliceState.qtype) :
    (stepWSkidSlice rstE sWE mReadyE stE).interp =
      let p := wSkidSliceSpec rstE.interp (AxilW.ofQ sWE.interp) mReadyE.interp
                 (AxilWSkidSliceState.ofQ stE.interp)
      (p.1.toQ, (p.2.1, p.2.2.toQ)) := by
  have h := stepWSkidSlice_eq rstE.interp (AxilW.ofQ sWE.interp) mReadyE.interp
    (AxilWSkidSliceState.ofQ stE.interp)
  rw [AxilW.toQ_ofQ, AxilWSkidSliceState.toQ_ofQ] at h
  have h1 := congrArg (fun p => AxilWSkidSliceState.toQ p.1) h
  have h21 := congrArg (fun p => p.2.1) h
  have h22 := congrArg (fun p => AxilW.toQ p.2.2) h
  simp only [AxilWSkidSliceState.toQ_ofQ, AxilW.toQ_ofQ] at h1 h21 h22
  exact Prod.ext h1 (Prod.ext h21 h22)

/-- Arbitrary-`QExpr` wrapper for `stepBSimpleSlice`. -/
theorem stepBSimpleSlice_interp
    (rstE : QExpr QType.interp QType.interpFn .bool)
    (mBE : QExpr QType.interp QType.interpFn AxilB.qtype)
    (sReadyE : QExpr QType.interp QType.interpFn .bool)
    (stE : QExpr QType.interp QType.interpFn AxilBSimpleSliceState.qtype) :
    (stepBSimpleSlice rstE mBE sReadyE stE).interp =
      let p := bSimpleSliceSpec rstE.interp (AxilB.ofQ mBE.interp) sReadyE.interp
                 (AxilBSimpleSliceState.ofQ stE.interp)
      (p.1.toQ, (p.2.1, p.2.2.toQ)) := by
  have h := stepBSimpleSlice_eq rstE.interp (AxilB.ofQ mBE.interp) sReadyE.interp
    (AxilBSimpleSliceState.ofQ stE.interp)
  rw [AxilB.toQ_ofQ, AxilBSimpleSliceState.toQ_ofQ] at h
  have h1 := congrArg (fun p => AxilBSimpleSliceState.toQ p.1) h
  have h21 := congrArg (fun p => p.2.1) h
  have h22 := congrArg (fun p => AxilB.toQ p.2.2) h
  simp only [AxilBSimpleSliceState.toQ_ofQ, AxilB.toQ_ofQ] at h1 h21 h22
  exact Prod.ext h1 (Prod.ext h21 h22)

/-- Arbitrary-`QExpr` wrapper for `stepCrossbarAddrWr`. -/
theorem stepCrossbarAddrWr_interp
    (stE : QExpr QType.interp QType.interpFn CrossbarAddrWrState.qtype)
    (inpE : QExpr QType.interp QType.interpFn CrossbarAddrIn.qtype) :
    (stepCrossbarAddrWr stE inpE).interp =
      let p := crossbarAddrWrSpec (CrossbarAddrWrState.ofQ stE.interp)
                 (CrossbarAddrIn.ofQ inpE.interp)
      (p.1.toQ, p.2.toQ) := by
  have h := qCrossbarAddrWr_step_eq
    (CrossbarAddrWrState.ofQ stE.interp) (CrossbarAddrIn.ofQ inpE.interp)
  rw [CrossbarAddrWrState.toQ_ofQ, CrossbarAddrIn.toQ_ofQ] at h
  have h1 := congrArg (fun p => CrossbarAddrWrState.toQ p.1) h
  have h2 := congrArg (fun p => CrossbarAddrOut.toQ p.2) h
  simp only [CrossbarAddrWrState.toQ_ofQ, CrossbarAddrOut.toQ_ofQ] at h1 h2
  exact Prod.ext h1 h2

/-- Exact step equivalence for `stepCrossbarWrMaster` (`131` FF). -/
theorem stepCrossbarWrMaster_eq (rst : BitVec 1) (sAw : AxilAddr) (sW : AxilW)
    (intAwValid intWValid intBReady : BitVec 1) (mRsp : AxilWrRsp)
    (st : CrossbarWrMasterState) :
    (stepCrossbarWrMaster (.const rst) (.const sAw.toQ) (.const sW.toQ)
      (.const intAwValid) (.const intWValid) (.const intBReady)
      (.const mRsp.toQ) (.const st.toQ)).interp =
      let p := crossbarWrMasterSpec rst sAw sW intAwValid intWValid intBReady mRsp st
      (p.1.toQ, ((p.2.1.1, p.2.1.2), p.2.2.toQ)) := by
  rcases st with ⟨fifo, ⟨ws, wsv, wsn⟩, ⟨ag, agv, age⟩, ⟨awReg, wReg⟩⟩
  rcases sAw with ⟨saa, sap, sav⟩
  rcases sW with ⟨swd, sws, swv⟩
  rcases mRsp with ⟨mawr, mwr, ⟨mbr, mbv⟩⟩
  dsimp only [stepCrossbarWrMaster]
  refine qLet (P := fun x => x = _) (fun s hs =>
    qLet (P := fun x => x = _) (fun mr hmr =>
    qLet (P := fun x => x = _) (fun aGrant haGrant =>
    qLet (P := fun x => x = _) (fun aGval haGval =>
    qLet (P := fun x => x = _) (fun aGenc haGenc =>
    qLet (P := fun x => x = _) (fun awRdyMux hawRdy =>
    qLet (P := fun x => x = _) (fun wRdyMux hwRdy =>
    qLet (P := fun x => x = _) (fun awValMux hawVal =>
    qLet (P := fun x => x = _) (fun intAwRdy hintAwRdy =>
    qLet (P := fun x => x = _) (fun wValMux hwVal =>
    qLet (P := fun x => x = _) (fun intWRdy hintWRdy =>
    qLet (P := fun x => x = _) (fun aAck haAck =>
    qLet (P := fun x => x = _) (fun loadWs hloadWs =>
    qLet (P := fun x => x = _) (fun wsValNext hwsValNext =>
    qLet (P := fun x => x = _) (fun wsNewNext hwsNewNext =>
    qLet (P := fun x => x = _) (fun wsSelNext hwsSelNext =>
    qLet (P := fun x => x = _) (fun aReq haReq =>
    qLet (P := fun x => x = _) (fun fifoWrEn hfw =>
    qLet (P := fun x => x = _) (fun fifoRdEn hfr =>
    qBind (P := fun x => x = _) (fun fifoNext hfifoNext =>
    qBind (P := fun x => x = _) (fun wCtlNext hwCtlNext =>
    qBind (P := fun x => x = _) (fun arbRes harbRes =>
    qBind (P := fun x => x = _) (fun awIn hawIn =>
    qBind (P := fun x => x = _) (fun wIn hwIn =>
    qBind (P := fun x => x = _) (fun awRes hawRes =>
    qBind (P := fun x => x = _) (fun wRes hwRes =>
    qBind (P := fun x => x = _) (fun stNext hstNext =>
    qBind (P := fun x => x = _) (fun mReqOut hmReqOut => ?_))))))))))))))))))))))))))))
  subst s; subst mr
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarWrMasterState.toQ, Arbiter1State.toQ, AxilRegWrMState.toQ,
    AxilAddrSimpleSliceState.toQ, AxilWSkidSliceState.toQ, CrossbarWrMasterWState.toQ,
    CrossbarMasterFifoState.toQ, AxilWrRsp.toQ, AxilB.toQ] at haGrant haGval haGenc hawRdy hwRdy
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarWrMasterState.toQ, Arbiter1State.toQ, AxilRegWrMState.toQ,
    AxilAddrSimpleSliceState.toQ, AxilWSkidSliceState.toQ, CrossbarWrMasterWState.toQ,
    CrossbarMasterFifoState.toQ, AxilWrRsp.toQ, AxilB.toQ] at hawVal hintAwRdy hwVal hintWRdy
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarWrMasterState.toQ, Arbiter1State.toQ, AxilRegWrMState.toQ,
    AxilAddrSimpleSliceState.toQ, AxilWSkidSliceState.toQ, CrossbarWrMasterWState.toQ,
    CrossbarMasterFifoState.toQ, AxilWrRsp.toQ, AxilB.toQ] at haAck hloadWs hwsValNext hwsNewNext
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarWrMasterState.toQ, Arbiter1State.toQ, AxilRegWrMState.toQ,
    AxilAddrSimpleSliceState.toQ, AxilWSkidSliceState.toQ, CrossbarWrMasterWState.toQ,
    CrossbarMasterFifoState.toQ, AxilWrRsp.toQ, AxilB.toQ] at hwsSelNext haReq hfw hfr
  simp only [bv1_and_spec] at hawVal
  simp only [bv1_and_spec, bv1_isZero_spec,
    bv1_ofBool_eq_one] at hintAwRdy hwVal hintWRdy haAck hloadWs
  simp only [bv1_ne_zero_eq_beq1, bv1_and_spec, bv1_or_spec, bv1_isZero_spec,
    bv1_ofBool_eq_one] at hwsValNext hwsNewNext hwsSelNext haReq hfw hfr
  subst aGrant; subst aGval; subst aGenc; subst awRdyMux; subst wRdyMux
  have hAwV : awValMux = BitVec.ofBool ((intAwValid == 1#1) && (agv == 1#1)) := by
    rw [hawVal]
  have hIntAw : intAwRdy = BitVec.ofBool
      (!(age == 1#1) && (agv == 1#1) && (awReg.s_axil_aready_reg == 1#1)) := by
    rw [hintAwRdy]; simp [Bool.and_assoc]
  have hWV : wValMux = BitVec.ofBool ((intWValid == 1#1) && (wsv == 1#1)) := by
    rw [hwVal]
  have hIntW : intWRdy = BitVec.ofBool
      ((ws == 0#1) && (wsv == 1#1) && (wReg.s_axil_wready_reg == 1#1)) := by
    rw [hintWRdy]; rcases bv1_cases ws with rfl | rfl <;> simp
  have hAckEq : aAck = BitVec.ofBool
      ((ag == 1#1) && (intAwValid == 1#1) && (awReg.s_axil_aready_reg == 1#1)) := by
    rw [haAck]; simp [Bool.and_assoc]
  have hLoadEq : loadWs = BitVec.ofBool ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) := by
    rw [hloadWs]; rcases bv1_cases wsv with rfl | rfl <;> simp
  have hWsValEq : wsValNext = BitVec.ofBool
      (if ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) = true then true
       else (wsv == 1#1) && !(((intWValid == 1#1) && (wsv == 1#1)) &&
              (wReg.s_axil_wready_reg == 1#1))) := by
    rw [hwsValNext, hLoadEq, hWV]
    rcases bv1_cases agv with rfl | rfl <;> rcases bv1_cases wsv with rfl | rfl <;>
      rcases bv1_cases wsn with rfl | rfl <;> (simp [bv1_ofBool_eq_one] <;> rfl)
  have hWsNewEq : wsNewNext = BitVec.ofBool
      (if ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) = true then false
       else (wsn == 1#1) || !(agv == 1#1) ||
            ((ag == 1#1) && (intAwValid == 1#1) && (awReg.s_axil_aready_reg == 1#1))) := by
    rw [hwsNewNext, hLoadEq, hAckEq]
    rcases bv1_cases agv with rfl | rfl <;> rcases bv1_cases wsv with rfl | rfl <;>
      rcases bv1_cases wsn with rfl | rfl <;> (simp [bv1_ofBool_eq_one] <;> rfl)
  have hWsSelEq : wsSelNext =
      if ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) = true then age else ws := by
    rw [hwsSelNext, hLoadEq]; simp [bv1_ofBool_eq_one]
  have hReqEq : aReq = BitVec.ofBool
      ((intAwValid == 1#1) && !(ag == 1#1) && (fifo.fifo_half_full_reg == 0#1) &&
       !(if ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) = true then true
         else (wsv == 1#1) && !(((intWValid == 1#1) && (wsv == 1#1)) &&
                (wReg.s_axil_wready_reg == 1#1)))) := by
    rw [haReq, hWsValEq]
    rcases bv1_cases fifo.fifo_half_full_reg with h | h <;>
      simp [h, bv1_ofBool_eq_one, Bool.and_assoc]
  have hFwEq : fifoWrEn = BitVec.ofBool
      (((intAwValid == 1#1) && (agv == 1#1)) && (awReg.s_axil_aready_reg == 1#1) &&
       (agv == 1#1)) := by
    rw [hfw, hAwV]; simp [bv1_ofBool_eq_one, Bool.and_assoc]
  have hFrEq : fifoRdEn = BitVec.ofBool ((mbv == 1#1) && (intBReady == 1#1)) := by
    rw [hfr]
  subst hAwV; subst hIntAw; subst hWV; subst hIntW; subst hAckEq; subst hLoadEq
  subst hWsValEq; subst hWsNewEq; subst hWsSelEq; subst hReqEq; subst hFwEq; subst hFrEq
  rw [stepMasterFifo_interp] at hfifoNext
  simp only [qeexpr_interp_bind] at harbRes
  rw [stepArbiter1_interp] at harbRes
  rw [stepAddrSimpleSlice_interp] at hawRes
  rw [stepWSkidSlice_interp] at hwRes
  simp only [QExpr.interp, QPath.get, QType.structGetAt, CrossbarWrMasterState.toQ,
    CrossbarMasterFifoState.ofQ_toQ, Arbiter1State.ofQ_toQ, AxilRegWrMState.toQ,
    AxilAddrSimpleSliceState.ofQ_toQ, AxilWSkidSliceState.ofQ_toQ,
    AxilWrRsp.toQ] at hfifoNext harbRes hawRes hwRes
  have hAwInOf : AxilAddr.ofQ awIn =
      { addr := saa, prot := sap
      , valid := BitVec.ofBool ((intAwValid == 1#1) && (agv == 1#1)) } := by
    rw [hawIn]; rfl
  have hWInOf : AxilW.ofQ wIn =
      { data := swd, strb := sws
      , valid := BitVec.ofBool ((intWValid == 1#1) && (wsv == 1#1)) } := by
    rw [hwIn]; rfl
  rw [hAwInOf] at hawRes
  rw [hWInOf] at hwRes
  have hWCtlEq : wCtlNext =
      (if rst == 1#1 then wrMasterWResetState
       else { w_select_reg := if ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) = true
                              then age else ws
            , w_select_valid_reg := BitVec.ofBool
                (if ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) = true then true
                 else (wsv == 1#1) && !(((intWValid == 1#1) && (wsv == 1#1)) &&
                        (wReg.s_axil_wready_reg == 1#1)))
            , w_select_new_reg := BitVec.ofBool
                (if ((agv == 1#1) && (wsv == 0#1) && (wsn == 1#1)) = true then false
                 else (wsn == 1#1) || !(agv == 1#1) ||
                      ((ag == 1#1) && (intAwValid == 1#1) &&
                       (awReg.s_axil_aready_reg == 1#1))) }).toQ := by
    rw [hwCtlNext]; rcases bv1_cases rst with rfl | rfl <;> rfl
  subst hfifoNext; subst hWCtlEq; subst harbRes; subst hawRes; subst hwRes
  subst hstNext; subst hmReqOut
  rfl

/-- Arbitrary-`QExpr` wrapper for `stepCrossbarWrMaster_eq`. -/
theorem stepCrossbarWrMaster_interp
    (rstE : QExpr QType.interp QType.interpFn .bool)
    (sAwE : QExpr QType.interp QType.interpFn AxilAddr.qtype)
    (sWE : QExpr QType.interp QType.interpFn AxilW.qtype)
    (intAwValidE intWValidE intBReadyE : QExpr QType.interp QType.interpFn .bool)
    (mRspE : QExpr QType.interp QType.interpFn AxilWrRsp.qtype)
    (stE : QExpr QType.interp QType.interpFn CrossbarWrMasterState.qtype) :
    (stepCrossbarWrMaster rstE sAwE sWE intAwValidE intWValidE intBReadyE mRspE stE).interp =
      let p := crossbarWrMasterSpec rstE.interp (AxilAddr.ofQ sAwE.interp)
                 (AxilW.ofQ sWE.interp) intAwValidE.interp intWValidE.interp intBReadyE.interp
                 (AxilWrRsp.ofQ mRspE.interp) (CrossbarWrMasterState.ofQ stE.interp)
      (p.1.toQ, ((p.2.1.1, p.2.1.2), p.2.2.toQ)) := by
  have h := stepCrossbarWrMaster_eq rstE.interp (AxilAddr.ofQ sAwE.interp)
    (AxilW.ofQ sWE.interp) intAwValidE.interp intWValidE.interp intBReadyE.interp
    (AxilWrRsp.ofQ mRspE.interp) (CrossbarWrMasterState.ofQ stE.interp)
  rw [AxilAddr.toQ_ofQ, AxilW.toQ_ofQ, AxilWrRsp.toQ_ofQ, CrossbarWrMasterState.toQ_ofQ] at h
  exact h

/-- Exact single-step equivalence between `qCrossbarWr.stepFn` and `crossbarWrStepSpec`. -/
theorem qCrossbarWr_step_eq (st : CrossbarWrState) (inp : CrossbarWrIn) :
    let res := qCrossbarWr.stepFn st.toQ inp.toQ
    (CrossbarWrState.ofQ res.1, CrossbarWrOut.ofQ res.2) = crossbarWrStepSpec st inp := by
  have hQ : qCrossbarWr.stepFn st.toQ inp.toQ =
      let p := crossbarWrStepSpec st inp; (p.1.toQ, p.2.toQ) := by
    rcases st with ⟨sFifo, sAddr, sWCtl, sReg, m0, m1⟩
    rcases inp with ⟨rst, ⟨sAw, sW, sBr⟩, m0In, m1In⟩
    dsimp only [qCrossbarWr, mkSeq, qseq_stepFn_eq, QFns.interp, stepCrossbarWr]
    refine qLet (P := fun x => x = _) (fun st0 hst0 =>
      qLet (P := fun x => x = _) (fun inp0 hinp0 =>
      qLet (P := fun x => x = _) (fun s hs =>
      qLet (P := fun x => x = _) (fun i hi =>
      qLet (P := fun x => x = _) (fun aSel haSel =>
      qLet (P := fun x => x = _) (fun aVal haVal =>
      qLet (P := fun x => x = _) (fun intAwVal0 hintAwVal0 =>
      qLet (P := fun x => x = _) (fun intAwVal1 hintAwVal1 =>
      qLet (P := fun x => x = _) (fun wFwd hwFwd =>
      qLet (P := fun x => x = _) (fun intWVal0 hintWVal0 =>
      qLet (P := fun x => x = _) (fun intWVal1 hintWVal1 =>
      qLet (P := fun x => x = _) (fun bSel hbSel =>
      qLet (P := fun x => x = _) (fun bDec hbDec =>
      qLet (P := fun x => x = _) (fun bVal hbVal =>
      qLet (P := fun x => x = _) (fun mBRdyMux hmBRdy =>
      qLet (P := fun x => x = _) (fun bRespMux hbResp =>
      qLet (P := fun x => x = _) (fun bValMux hbValM =>
      qLet (P := fun x => x = _) (fun intBRdy0 hintBRdy0 =>
      qLet (P := fun x => x = _) (fun intBRdy1 hintBRdy1 =>
      qLet (P := fun x => x = _) (fun fifoRdEn hfr =>
      qLet (P := fun x => x = _) (fun fifoWrEn hfw =>
      qBind (P := fun x => x = _) (fun m0Res hm0Res =>
      qBind (P := fun x => x = _) (fun m1Res hm1Res =>
      qLet (P := fun x => x = _) (fun mAreRdy hmAreRdy =>
      qLet (P := fun x => x = _) (fun sWReady hsWReady =>
      qLet (P := fun x => x = _) (fun wBeat hwBeat =>
      qLet (P := fun x => x = _) (fun wcLoad hwcLoad =>
      qBind (P := fun x => x = _) (fun sWCtlNext hsWCtlNext =>
      qBind (P := fun x => x = _) (fun addrIn haddrIn =>
      qBind (P := fun x => x = _) (fun sAddrRes hsAddrRes =>
      qBind (P := fun x => x = _) (fun sFifoNext hsFifoNext =>
      qBind (P := fun x => x = _) (fun bMuxIn hbMuxIn =>
      qBind (P := fun x => x = _) (fun sRegRes hsRegRes =>
      qBind (P := fun x => x = _) (fun stNext hstNext =>
      qBind (P := fun x => x = _) (fun outVal houtVal =>
        ?_)))))))))))))))))))))))))))))))))))
    dsimp only [QExpr.interp, QPath.get] at hst0 hinp0
    subst st0; subst inp0; subst s; subst i
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
      CrossbarWrState.toQ, CrossbarWrIn.toQ, CrossbarAddrWrState.toQ, CrossbarWrSlaveWState.toQ,
      CrossbarSlaveRespFifoState.toQ, AxilWrReq.toQ, AxilW.toQ, AxilBSimpleSliceState.toQ,
      AxilWrRsp.toQ, AxilB.toQ] at haSel haVal hintAwVal0 hintAwVal1 hwFwd hintWVal0 hintWVal1
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
      CrossbarWrState.toQ, CrossbarWrIn.toQ, CrossbarAddrWrState.toQ, CrossbarWrSlaveWState.toQ,
      CrossbarSlaveRespFifoState.toQ, AxilWrReq.toQ, AxilW.toQ, AxilBSimpleSliceState.toQ,
      AxilWrRsp.toQ, AxilB.toQ] at hbSel hbDec hbVal hmBRdy hbResp hbValM hintBRdy0 hintBRdy1
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
      CrossbarWrState.toQ, CrossbarWrIn.toQ, CrossbarAddrWrState.toQ, CrossbarWrSlaveWState.toQ,
      CrossbarSlaveRespFifoState.toQ, AxilWrReq.toQ, AxilW.toQ, AxilBSimpleSliceState.toQ,
      AxilWrRsp.toQ, AxilB.toQ] at hfr hfw
    simp only [bv1_and_spec, bv1_isZero_spec] at hintAwVal0 hintAwVal1 hwFwd hintWVal0 hintWVal1
    simp only [bv1_ne_zero_eq_beq1, bv1_and_spec, bv1_isZero_spec,
      bv1_ofBool_eq_one] at hbResp hbValM hintBRdy0 hintBRdy1 hfr hfw
    subst aSel; subst aVal; subst bSel; subst bDec; subst bVal; subst mBRdyMux
    have hAw0 : intAwVal0 = BitVec.ofBool
        ((sAddr.m_axil_avalid_reg == 1#1) && !(sAddr.m_select_reg == 1#1)) := by
      rw [hintAwVal0]; simp [bv1_ofBool_eq_one]
    have hAw1 : intAwVal1 = BitVec.ofBool
        ((sAddr.m_axil_avalid_reg == 1#1) && (sAddr.m_select_reg == 1#1)) := by
      rw [hintAwVal1]
    have hWFwdEq : wFwd = BitVec.ofBool
        ((sW.valid == 1#1) && (sWCtl.w_select_valid_reg == 1#1) && (sWCtl.w_drop_reg == 0#1)) := by
      rw [hwFwd]; rcases bv1_cases sWCtl.w_drop_reg with h | h <;>
        simp [h, bv1_ofBool_eq_one]
    have hW0 : intWVal0 = BitVec.ofBool
        (((sW.valid == 1#1) && (sWCtl.w_select_valid_reg == 1#1) && (sWCtl.w_drop_reg == 0#1)) &&
         (sWCtl.w_select_reg == 0#1)) := by
      rw [hintWVal0, hWFwdEq]; rcases bv1_cases sWCtl.w_select_reg with h | h <;>
        simp [h, bv1_ofBool_eq_one]
    have hW1 : intWVal1 = BitVec.ofBool
        (((sW.valid == 1#1) && (sWCtl.w_select_valid_reg == 1#1) && (sWCtl.w_drop_reg == 0#1)) &&
         (sWCtl.w_select_reg == 1#1)) := by
      rw [hintWVal1, hWFwdEq]; simp [bv1_ofBool_eq_one]
    have hBvM : bValMux = BitVec.ofBool
        ((if (sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (sFifo.fifo_rd_select_reg == 1#1) = true
               then m1In.b.valid == 1#1 else m0In.b.valid == 1#1) &&
         (sFifo.fifo_rd_valid_reg == 1#1)) := by
      rw [hbValM]
      rcases bv1_cases sFifo.fifo_rd_decerr_reg with h | h <;>
        rcases bv1_cases sFifo.fifo_rd_select_reg with h2 | h2 <;>
        (simp [h, h2] <;> rfl)
    have hBr0 : intBRdy0 = BitVec.ofBool
        ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_bready_reg == 1#1) &&
         !(sFifo.fifo_rd_select_reg == 1#1)) := by
      rw [hintBRdy0]; simp [Bool.and_assoc]
    have hBr1 : intBRdy1 = BitVec.ofBool
        ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_bready_reg == 1#1) &&
         (sFifo.fifo_rd_select_reg == 1#1)) := by
      rw [hintBRdy1]; simp [Bool.and_assoc]
    have hFrEq : fifoRdEn = BitVec.ofBool
        (((if (sFifo.fifo_rd_decerr_reg == 1#1) = true then true
           else if (sFifo.fifo_rd_select_reg == 1#1) = true
                then m1In.b.valid == 1#1 else m0In.b.valid == 1#1) &&
          (sFifo.fifo_rd_valid_reg == 1#1)) &&
         (sReg.m_axil_bready_reg == 1#1) && (sFifo.fifo_rd_valid_reg == 1#1)) := by
      rw [hfr, hBvM]; simp [bv1_ofBool_eq_one, Bool.and_assoc]
    have hFwEq : fifoWrEn = BitVec.ofBool
        ((sAddr.m_rc_valid_reg == 1#1) && (sFifo.fifo_half_full_reg == 0#1)) := by
      rw [hfw]; rcases bv1_cases sFifo.fifo_half_full_reg with h | h <;> simp [h]
    subst hAw0; subst hAw1; subst hWFwdEq; subst hW0; subst hW1
    subst hbResp; subst hBvM; subst hBr0; subst hBr1; subst hFrEq; subst hFwEq
    rw [stepCrossbarWrMaster_interp] at hm0Res hm1Res
    rw [stepCrossbarAddrWr_interp] at hsAddrRes
    rw [stepSlaveRespFifo_interp] at hsFifoNext
    rw [stepBSimpleSlice_interp] at hsRegRes
    simp only [QExpr.interp, QPath.get, QType.structGetAt, CrossbarWrState.toQ,
      CrossbarWrIn.toQ, AxilWrReq.toQ, AxilAddr.ofQ_toQ, AxilW.ofQ_toQ, AxilWrRsp.ofQ_toQ,
      CrossbarWrMasterState.ofQ_toQ] at hm0Res hm1Res
    simp only [QExpr.interp, QPath.get, QType.structGetAt, CrossbarWrState.toQ,
      CrossbarWrIn.toQ, CrossbarSlaveRespFifoState.ofQ_toQ, AxilBSimpleSliceState.ofQ_toQ,
      CrossbarAddrWrState.ofQ_toQ] at hsAddrRes hsFifoNext hsRegRes
    simp only [CrossbarAddrWrState.toQ] at hsFifoNext
    subst hm0Res; subst hm1Res
    let m0P := crossbarWrMasterSpec rst sAw sW
      (BitVec.ofBool ((sAddr.m_axil_avalid_reg == 1#1) && !(sAddr.m_select_reg == 1#1)))
      (BitVec.ofBool (((sW.valid == 1#1) && (sWCtl.w_select_valid_reg == 1#1) &&
        (sWCtl.w_drop_reg == 0#1)) && (sWCtl.w_select_reg == 0#1)))
      (BitVec.ofBool ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_bready_reg == 1#1) &&
        !(sFifo.fifo_rd_select_reg == 1#1)))
      m0In m0
    let m1P := crossbarWrMasterSpec rst sAw sW
      (BitVec.ofBool ((sAddr.m_axil_avalid_reg == 1#1) && (sAddr.m_select_reg == 1#1)))
      (BitVec.ofBool (((sW.valid == 1#1) && (sWCtl.w_select_valid_reg == 1#1) &&
        (sWCtl.w_drop_reg == 0#1)) && (sWCtl.w_select_reg == 1#1)))
      (BitVec.ofBool ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_bready_reg == 1#1) &&
        (sFifo.fifo_rd_select_reg == 1#1)))
      m1In m1
    have hAreEq : mAreRdy =
        if (sAddr.m_select_reg == 1#1) = true then m1P.2.1.1 else m0P.2.1.1 := by
      rw [hmAreRdy]; simp only [QExpr.interp, QPath.get, bv1_ne_zero_eq_beq1]; rfl
    let sWReadyV := BitVec.ofBool
      (((if (sWCtl.w_select_reg == 1#1) = true then m1P.2.1.2 else m0P.2.1.2) == 1#1) ||
       (sWCtl.w_drop_reg == 1#1))
    have hSWREq : sWReady = sWReadyV := by
      rw [hsWReady]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QBinop.interp, CrossbarWrState.toQ,
        CrossbarWrSlaveWState.toQ]
      simp only [bv1_ne_zero_eq_beq1, bv1_or_spec]
      rfl
    have hWBeatEq : wBeat = BitVec.ofBool ((sW.valid == 1#1) && (sWReadyV == 1#1)) := by
      rw [hwBeat, hSWREq]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QBinop.interp, CrossbarWrIn.toQ,
        AxilWrReq.toQ, AxilW.toQ]
      simp only [bv1_and_spec]
    have hWcLdEq : wcLoad = BitVec.ofBool
        ((sAddr.m_wc_valid_reg == 1#1) && (sWCtl.w_select_valid_reg == 0#1)) := by
      rw [hwcLoad]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
        CrossbarWrState.toQ, CrossbarAddrWrState.toQ, CrossbarWrSlaveWState.toQ]
      simp only [bv1_and_spec, bv1_isZero_spec, bv1_ofBool_eq_one]
      rcases bv1_cases sWCtl.w_select_valid_reg with h | h <;> simp [h]
    subst hAreEq; subst hSWREq; subst hWBeatEq; subst hWcLdEq
    have hSWCtlEq : sWCtlNext =
        (if rst == 1#1 then
           { w_select_reg := 0#1, w_drop_reg := 0#1, w_select_valid_reg := 0#1 }
         else
           { w_select_reg := if ((sAddr.m_wc_valid_reg == 1#1) &&
                                 (sWCtl.w_select_valid_reg == 0#1)) = true
                             then sAddr.m_select_reg else sWCtl.w_select_reg
           , w_drop_reg := if ((sAddr.m_wc_valid_reg == 1#1) &&
                               (sWCtl.w_select_valid_reg == 0#1)) = true
                           then sAddr.m_decerr_reg
                           else BitVec.ofBool ((sWCtl.w_drop_reg == 1#1) &&
                             !((sW.valid == 1#1) && (sWReadyV == 1#1)))
           , w_select_valid_reg := if ((sAddr.m_wc_valid_reg == 1#1) &&
                                       (sWCtl.w_select_valid_reg == 0#1)) = true
                                   then 1#1
                                   else BitVec.ofBool ((sWCtl.w_select_valid_reg == 1#1) &&
                                     !((sW.valid == 1#1) && (sWReadyV == 1#1))) :
             CrossbarWrSlaveWState }).toQ := by
      rw [hsWCtlNext]
      rcases bv1_cases rst with rfl | rfl
      · dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt,
          QUnop.interp, QBinop.interp, CrossbarWrState.toQ, CrossbarWrIn.toQ,
          CrossbarAddrWrState.toQ, CrossbarWrSlaveWState.toQ]
        simp only [bv1_ne_zero_eq_beq1, bv1_and_spec, bv1_isZero_spec, bv1_ofBool_eq_one]
        by_cases hLd : ((sAddr.m_wc_valid_reg == 1#1) && (sWCtl.w_select_valid_reg == 0#1)) = true
        · simp only [hLd, ↓reduceIte]; rfl
        · simp only [hLd, Bool.false_eq_true, ↓reduceIte]; rfl
      · rfl
    have hAddrInOf : CrossbarAddrIn.ofQ addrIn =
        { rst := rst, s_axil_a := sAw
        , m_axil_aready := if (sAddr.m_select_reg == 1#1) = true then m1P.2.1.1 else m0P.2.1.1
        , m_wc_ready := BitVec.ofBool (sWCtl.w_select_valid_reg == 0#1)
        , m_rc_ready := BitVec.ofBool (sFifo.fifo_half_full_reg == 0#1) } := by
      rw [haddrIn]; rfl
    have hBMuxOf : AxilB.ofQ bMuxIn =
        { resp := if (sFifo.fifo_rd_decerr_reg == 1#1) = true then 3#2
                  else if (sFifo.fifo_rd_select_reg == 1#1) = true then m1In.b.resp else m0In.b.resp
        , valid := BitVec.ofBool
            ((if (sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if (sFifo.fifo_rd_select_reg == 1#1) = true
                   then m1In.b.valid == 1#1 else m0In.b.valid == 1#1) &&
             (sFifo.fifo_rd_valid_reg == 1#1)) } := by
      rw [hbMuxIn]; rfl
    rw [hAddrInOf] at hsAddrRes
    rw [hBMuxOf] at hsRegRes
    subst hSWCtlEq; subst hsAddrRes; subst hsFifoNext; subst hsRegRes
    subst hstNext; subst houtVal
    rfl
  dsimp only
  rw [hQ]
  simp only [CrossbarWrState.ofQ_toQ, CrossbarWrOut.ofQ_toQ]

/-! ## 5. All-Trace Write Address/Data Routing & BDMA Isolation Theorems (`<= std3`) -/

/-- Standard AXI4-Lite slave AW channel stability: while `rst = 0`, `s.aw.valid = 1`, and
`s.awready = 0`, the master holds `s.aw.valid = 1` and `s.aw.addr` unchanged on the next cycle. -/
@[expose] def axilWrAddrStable (s0 : CrossbarWrState) (inputs : Nat → CrossbarWrIn) : Prop :=
  ∀ k, (inputs k).rst = 0#1 →
    (inputs k).s.aw.valid = 1#1 →
    (CrossbarWrOut.ofQ (qCrossbarWr.outAt s0.toQ (fun i => (inputs i).toQ) k)).s.awready = 0#1 →
    (inputs (k + 1)).s.aw.valid = 1#1 ∧ (inputs (k + 1)).s.aw.addr = (inputs k).s.aw.addr

/-- Inductive write routing isolation invariant for `qCrossbarWr`. -/
@[expose] def crossbarWrIsoInv (st : CrossbarWrState) (curAw : AxilAddr) : Prop :=
  (st.m0.reg.aw.m_axil_avalid_reg = 1#1 → inPeriWindow st.m0.reg.aw.m_axil_aaddr_reg = true) ∧
  (st.m1.reg.aw.m_axil_avalid_reg = 1#1 → inMemWindow st.m1.reg.aw.m_axil_aaddr_reg = true) ∧
  (st.sAddr.m_axil_avalid_reg = 1#1 →
    st.sAddr.state_reg = 1#1 ∧
    st.sAddr.s_axil_aready_reg = 0#1 ∧
    curAw.valid = 1#1 ∧
    (st.sAddr.m_select_reg = 0#1 → inPeriWindow curAw.addr = true) ∧
    (st.sAddr.m_select_reg = 1#1 → inMemWindow curAw.addr = true))

/-- Single-step preservation of `crossbarWrIsoInv` under AXI4-Lite AW stability. -/
theorem crossbarWrIsoInv_step (st : CrossbarWrState) (inp nextInp : CrossbarWrIn)
    (hInv : crossbarWrIsoInv st inp.s.aw)
    (hStable : inp.rst = 0#1 → inp.s.aw.valid = 1#1 → st.sAddr.s_axil_aready_reg = 0#1 →
      nextInp.s.aw.valid = 1#1 ∧ nextInp.s.aw.addr = inp.s.aw.addr) :
    crossbarWrIsoInv (crossbarWrStepSpec st inp).1 nextInp.s.aw := by
  have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  rcases hInv with ⟨hM0, hM1, hSA⟩
  rcases bv1_cases inp.rst with hRst | hRst
  · refine ⟨?_, ?_, ?_⟩
    · intro hv
      simp only [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst] at hv ⊢
      rcases bv1_cases st.m0.reg.aw.s_axil_aready_reg with hSr | hSr
      · simp only [hSr] at hv ⊢
        rcases bv1_cases inp.m0.awready with hMr | hMr
        · simp only [hMr] at hv ⊢; exact hM0 hv
        · simp [hMr] at hv
      · simp only [hSr] at hv ⊢
        have hAv : st.sAddr.m_axil_avalid_reg = 1#1 ∧ st.sAddr.m_select_reg = 0#1 := by
          rcases bv1_cases st.sAddr.m_axil_avalid_reg with ha | ha <;>
            rcases bv1_cases st.sAddr.m_select_reg with hs | hs <;>
            rcases bv1_cases st.m0.arb.grant_valid_reg with hg | hg <;>
            simp_all
        exact (hSA hAv.1).2.2.2.1 hAv.2
    · intro hv
      simp only [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst] at hv ⊢
      rcases bv1_cases st.m1.reg.aw.s_axil_aready_reg with hSr | hSr
      · simp only [hSr] at hv ⊢
        rcases bv1_cases inp.m1.awready with hMr | hMr
        · simp only [hMr] at hv ⊢; exact hM1 hv
        · simp [hMr] at hv
      · simp only [hSr] at hv ⊢
        have hAv : st.sAddr.m_axil_avalid_reg = 1#1 ∧ st.sAddr.m_select_reg = 1#1 := by
          rcases bv1_cases st.sAddr.m_axil_avalid_reg with ha | ha <;>
            rcases bv1_cases st.sAddr.m_select_reg with hs | hs <;>
            rcases bv1_cases st.m1.arb.grant_valid_reg with hg | hg <;>
            simp_all
        exact (hSA hAv.1).2.2.2.2 hAv.2
    · intro hv
      simp only [crossbarWrStepSpec, crossbarAddrWrSpec, hRst] at hv ⊢
      by_cases hTrig :
          ((!(st.sAddr.state_reg == 1#1) && (inp.s.aw.valid == 1#1) &&
            (st.sAddr.s_axil_aready_reg == 0#1)) = true)
      · have hInIdle : st.sAddr.state_reg = 0#1 := by
          rcases bv1_cases st.sAddr.state_reg with h | h <;> simp_all
        have hAwV : inp.s.aw.valid = 1#1 := by
          rcases bv1_cases inp.s.aw.valid with h | h <;> simp_all
        have hAwR : st.sAddr.s_axil_aready_reg = 0#1 := by
          rcases bv1_cases st.sAddr.s_axil_aready_reg with h | h <;> simp_all
        have hStab := hStable hRst hAwV hAwR
        simp only [hInIdle, hAwV, hAwR, h01, Bool.false_eq_true, Bool.not_false, Bool.true_and,
          Bool.false_and, beq_self_eq_true, ↓reduceIte, bv1_ofBool_true, bv1_ofBool_false] at hv ⊢
        have hHit : (inPeriWindow inp.s.aw.addr || inMemWindow inp.s.aw.addr) = true := by
          cases h1 : inPeriWindow inp.s.aw.addr <;> cases h2 : inMemWindow inp.s.aw.addr <;>
            simp_all
        refine ⟨trivial, trivial, hStab.1, ?_, ?_⟩
        · intro hSel
          rw [hStab.2]
          cases hM : inMemWindow inp.s.aw.addr <;> cases hP : inPeriWindow inp.s.aw.addr <;>
            simp_all
        · intro hSel
          rw [hStab.2]
          cases hM : inMemWindow inp.s.aw.addr <;> cases hP : inPeriWindow inp.s.aw.addr <;>
            simp_all
      · simp only [hTrig, h01, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        have hPrevAv : st.sAddr.m_axil_avalid_reg = 1#1 := by
          rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h <;> simp_all
        have hCur := hSA hPrevAv
        have hStab := hStable hRst hCur.2.2.1 hCur.2.1
        have hHold : ((st.sAddr.m_axil_avalid_reg == 1#1) &&
            ((if (st.sAddr.m_select_reg == 1#1) = true then
                (crossbarWrMasterSpec 0#1 inp.s.aw inp.s.w
                  (BitVec.ofBool ((st.sAddr.m_axil_avalid_reg == 1#1) &&
                    (st.sAddr.m_select_reg == 1#1)))
                  (BitVec.ofBool (((inp.s.w.valid == 1#1) &&
                    (st.sWCtl.w_select_valid_reg == 1#1) && (st.sWCtl.w_drop_reg == 0#1)) &&
                    (st.sWCtl.w_select_reg == 1#1)))
                  (BitVec.ofBool ((st.sFifo.fifo_rd_valid_reg == 1#1) &&
                    (st.sReg.m_axil_bready_reg == 1#1) && (st.sFifo.fifo_rd_select_reg == 1#1)))
                  inp.m1 st.m1).2.1.1
              else
                (crossbarWrMasterSpec 0#1 inp.s.aw inp.s.w
                  (BitVec.ofBool ((st.sAddr.m_axil_avalid_reg == 1#1) &&
                    !(st.sAddr.m_select_reg == 1#1)))
                  (BitVec.ofBool (((inp.s.w.valid == 1#1) &&
                    (st.sWCtl.w_select_valid_reg == 1#1) && (st.sWCtl.w_drop_reg == 0#1)) &&
                    (st.sWCtl.w_select_reg == 0#1)))
                  (BitVec.ofBool ((st.sFifo.fifo_rd_valid_reg == 1#1) &&
                    (st.sReg.m_axil_bready_reg == 1#1) && !(st.sFifo.fifo_rd_select_reg == 1#1)))
                  inp.m0 st.m0).2.1.1) == 0#1)) = true :=
          (bv1_ofBool_eq_one_iff _).mp hv
        simp only [hCur.1, hHold, Bool.not_true, Bool.false_and, Bool.not_false,
          ↓reduceIte, beq_self_eq_true, bv1_ofBool_true]
        refine ⟨trivial, rfl, hStab.1, ?_, ?_⟩
        · intro hSel; rw [hStab.2]; exact hCur.2.2.2.1 hSel
        · intro hSel; rw [hStab.2]; exact hCur.2.2.2.2 hSel
  · refine ⟨?_, ?_, ?_⟩
    · intro hv; simp [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst] at hv
    · intro hv; simp [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst] at hv
    · intro hv; simp [crossbarWrStepSpec, crossbarAddrWrSpec, hRst] at hv

/-- **All-Trace Write Crossbar Window Isolation Theorem (`<= std3`)**:
Starting from `crossbarWrResetState`, for ANY AXI4-Lite-stable input sequence
`inputs : Nat → CrossbarWrIn`, at EVERY cycle `t : Nat`:
1. Every valid write address forwarded to `m0` (`peri_axil`) has `inPeriWindow addr = true`
   (`0x4000_0000/29`) and NEVER lies in `mem_axil` (`0x6000_0000/29`).
2. Every valid write address forwarded to `m1` (`mem_axil`) has `inMemWindow addr = true`
   (`0x6000_0000/29`) and NEVER lies in `peri_axil` (`0x4000_0000/29`). -/
theorem qCrossbarWr_window_isolation_trace (inputs : Nat → CrossbarWrIn)
    (hStable : axilWrAddrStable crossbarWrResetState inputs) (t : Nat) :
    let out := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t)
    (out.m0.aw.valid = 1#1 → inPeriWindow out.m0.aw.addr = true) ∧
    (out.m1.aw.valid = 1#1 → inMemWindow out.m1.aw.addr = true) ∧
    (out.m0.aw.valid = 1#1 → inMemWindow out.m0.aw.addr = false) ∧
    (out.m1.aw.valid = 1#1 → inPeriWindow out.m1.aw.addr = false) := by
  have hInv : ∀ k, crossbarWrIsoInv
      (CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k))
      (inputs k).s.aw := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarWrState.ofQ_toQ]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide)⟩
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      let curSt := CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m)
      have hStep := qCrossbarWr_step_eq curSt (inputs m)
      have hToQ : curSt.toQ =
          qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m :=
        CrossbarWrState.toQ_ofQ _
      have hFst : CrossbarWrState.ofQ (qCrossbarWr.stepFn
          (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m)
          (inputs m).toQ).1 = (crossbarWrStepSpec curSt (inputs m)).1 := by
        rw [← hToQ]; exact congrArg Prod.fst hStep
      have hSnd : CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
          (fun i => (inputs i).toQ) m) = (crossbarWrStepSpec curSt (inputs m)).2 := by
        simp only [qseq_outAt_eq]; rw [← hToQ]; exact congrArg Prod.snd hStep
      rw [hFst]
      refine crossbarWrIsoInv_step curSt (inputs m) (inputs (m + 1)) ih ?_
      intro hRst hVal hAwR
      apply hStable m hRst hVal
      rw [hSnd]
      exact hAwR
  have hCur := hInv t
  let st := CrossbarWrState.ofQ
    (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t)
  have hStep := qCrossbarWr_step_eq st (inputs t)
  have hToQ : st.toQ =
      qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t :=
    CrossbarWrState.toQ_ofQ _
  have hOutEq : CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t) =
      (crossbarWrStepSpec st (inputs t)).2 := by
    simp only [qseq_outAt_eq]; rw [← hToQ]; exact congrArg Prod.snd hStep
  dsimp only
  rw [hOutEq]
  simp only [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec]
  refine ⟨hCur.1, hCur.2.1, ?_, ?_⟩
  · intro hv
    have hp := hCur.1 hv
    cases hm : inMemWindow st.m0.reg.aw.m_axil_aaddr_reg
    · rfl
    · exact absurd ⟨hp, hm⟩ (window_disjoint _)
  · intro hv
    have hm := hCur.2.1 hv
    cases hp : inPeriWindow st.m1.reg.aw.m_axil_aaddr_reg
    · rfl
    · exact absurd ⟨hp, hm⟩ (window_disjoint _)

/-- Inductive invariant for master-0 suppression (BOTH `AW` and `W`) when no slave write targets
`peri_axil`. -/
@[expose] def crossbarWrNoPeriInv (st : CrossbarWrState) : Prop :=
  (st.sAddr.m_axil_avalid_reg = 1#1 → st.sAddr.m_select_reg = 1#1) ∧
  st.m0.arb.grant_valid_reg = 0#1 ∧
  st.m0.wCtl.w_select_valid_reg = 0#1 ∧
  st.m0.reg.aw.m_axil_avalid_reg = 0#1 ∧
  st.m0.reg.w.m_axil_wvalid_reg = 0#1 ∧
  st.m0.reg.w.temp_m_axil_wvalid_reg = 0#1

/-- Inductive invariant for master-1 suppression (BOTH `AW` and `W`) when no slave write targets
`mem_axil`. -/
@[expose] def crossbarWrNoMemInv (st : CrossbarWrState) : Prop :=
  (st.sAddr.m_axil_avalid_reg = 1#1 → st.sAddr.m_select_reg = 0#1) ∧
  st.m1.arb.grant_valid_reg = 0#1 ∧
  st.m1.wCtl.w_select_valid_reg = 0#1 ∧
  st.m1.reg.aw.m_axil_avalid_reg = 0#1 ∧
  st.m1.reg.w.m_axil_wvalid_reg = 0#1 ∧
  st.m1.reg.w.temp_m_axil_wvalid_reg = 0#1

/-- Unconditional all-trace master-0 write suppression: if no valid write targets `peri_axil`,
BOTH `m0.aw.valid = 0` AND `m0.w.valid = 0` at EVERY cycle `t`. -/
theorem qCrossbarWr_no_peri_trace (inputs : Nat → CrossbarWrIn)
    (hNoPeri : ∀ k, (inputs k).s.aw.valid = 1#1 → inPeriWindow (inputs k).s.aw.addr = false)
    (t : Nat) :
    let out := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t)
    out.m0.aw.valid = 0#1 ∧ out.m0.w.valid = 0#1 := by
  have hInv : ∀ k, crossbarWrNoPeriInv
      (CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)) := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarWrState.ofQ_toQ]
      exact ⟨fun h => absurd h (by decide), rfl, rfl, rfl, rfl, rfl⟩
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      generalize hStEq : CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m) = st at ih
      have hToQ : st.toQ =
          qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m := by
        rw [← hStEq, CrossbarWrState.toQ_ofQ]
      have hStep := congrArg Prod.fst (qCrossbarWr_step_eq st (inputs m))
      dsimp only at hStep
      rw [← hToQ, hStep]
      rcases ih with ⟨hSA, hArb, hWsV, hAw, hW, hWT⟩
      have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
      have hInt0 :
          ((st.sAddr.m_axil_avalid_reg == 1#1) && !(st.sAddr.m_select_reg == 1#1)) = false := by
        rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h
        · simp [h]
        · simp [h, hSA h]
      rcases bv1_cases (inputs m).rst with hRst | hRst
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hv
          simp only [crossbarWrStepSpec, crossbarAddrWrSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢
          by_cases hTrig :
              ((!(st.sAddr.state_reg == 1#1) && ((inputs m).s.aw.valid == 1#1) &&
                (st.sAddr.s_axil_aready_reg == 0#1)) = true)
          · have hV : (inputs m).s.aw.valid = 1#1 := by
              rcases bv1_cases (inputs m).s.aw.valid with h | h <;> simp_all
            have hNP := hNoPeri m hV
            simp only [hTrig, hNP, Bool.false_or, ↓reduceIte] at hv ⊢
            cases hM : inMemWindow (inputs m).s.aw.addr <;> simp_all
          · simp only [hTrig] at hv ⊢
            have hPrev : st.sAddr.m_axil_avalid_reg = 1#1 := by
              rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h <;> simp_all
            exact hSA hPrev
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, arbiter1StepSpec, hRst, hInt0, hArb]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, hRst, hArb, hWsV]
        · simp only [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst, h01,
            hInt0, hArb, hAw, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false, ↓reduceIte]
          rcases bv1_cases st.m0.reg.aw.s_axil_aready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m0.awready with hMr | hMr <;> simp [hSr, hMr]
        · simp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst, h01,
            hWsV, hW, hWT, Bool.and_false, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false,
            ↓reduceIte]
          rcases bv1_cases st.m0.reg.w.s_axil_wready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m0.wready with hMr | hMr <;> simp [hSr, hMr]
        · simp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst, h01,
            hWsV, hW, hWT, Bool.and_false, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false,
            ↓reduceIte]
          rcases bv1_cases st.m0.reg.w.s_axil_wready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m0.wready with hMr | hMr <;> simp [hSr, hMr]
      · refine ⟨fun hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [crossbarWrStepSpec, crossbarAddrWrSpec, hRst] at hv
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, arbiter1StepSpec, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, wrMasterWResetState, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst]
  have hCur := hInv t
  generalize hStEq : CrossbarWrState.ofQ
    (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t) = st at hCur
  have hToQ : st.toQ =
      qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t := by
    rw [← hStEq, CrossbarWrState.toQ_ofQ]
  have hOut := congrArg Prod.snd (qCrossbarWr_step_eq st (inputs t))
  dsimp only at hOut ⊢
  simp only [qseq_outAt_eq]
  rw [← hToQ, hOut]
  exact ⟨hCur.2.2.2.1, hCur.2.2.2.2.1⟩

/-- Unconditional all-trace master-1 write suppression: if no valid write targets `mem_axil`,
BOTH `m1.aw.valid = 0` AND `m1.w.valid = 0` at EVERY cycle `t`. -/
theorem qCrossbarWr_no_mem_trace (inputs : Nat → CrossbarWrIn)
    (hNoMem : ∀ k, (inputs k).s.aw.valid = 1#1 → inMemWindow (inputs k).s.aw.addr = false)
    (t : Nat) :
    let out := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t)
    out.m1.aw.valid = 0#1 ∧ out.m1.w.valid = 0#1 := by
  have hInv : ∀ k, crossbarWrNoMemInv
      (CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)) := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarWrState.ofQ_toQ]
      exact ⟨fun h => absurd h (by decide), rfl, rfl, rfl, rfl, rfl⟩
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      generalize hStEq : CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m) = st at ih
      have hToQ : st.toQ =
          qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m := by
        rw [← hStEq, CrossbarWrState.toQ_ofQ]
      have hStep := congrArg Prod.fst (qCrossbarWr_step_eq st (inputs m))
      dsimp only at hStep
      rw [← hToQ, hStep]
      rcases ih with ⟨hSA, hArb, hWsV, hAw, hW, hWT⟩
      have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
      have hInt1 :
          ((st.sAddr.m_axil_avalid_reg == 1#1) && (st.sAddr.m_select_reg == 1#1)) = false := by
        rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h
        · simp [h]
        · simp [h, hSA h]
      rcases bv1_cases (inputs m).rst with hRst | hRst
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hv
          simp only [crossbarWrStepSpec, crossbarAddrWrSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢
          by_cases hTrig :
              ((!(st.sAddr.state_reg == 1#1) && ((inputs m).s.aw.valid == 1#1) &&
                (st.sAddr.s_axil_aready_reg == 0#1)) = true)
          · have hV : (inputs m).s.aw.valid = 1#1 := by
              rcases bv1_cases (inputs m).s.aw.valid with h | h <;> simp_all
            have hNM := hNoMem m hV
            simp only [hTrig, hNM, Bool.or_false, ↓reduceIte] at hv ⊢
            cases hP : inPeriWindow (inputs m).s.aw.addr <;> simp_all
          · simp only [hTrig] at hv ⊢
            have hPrev : st.sAddr.m_axil_avalid_reg = 1#1 := by
              rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h <;> simp_all
            exact hSA hPrev
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, arbiter1StepSpec, hRst, hInt1, hArb]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, hRst, hArb, hWsV]
        · simp only [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst, h01,
            hInt1, hArb, hAw, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false, ↓reduceIte]
          rcases bv1_cases st.m1.reg.aw.s_axil_aready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m1.awready with hMr | hMr <;> simp [hSr, hMr]
        · simp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst, h01,
            hWsV, hW, hWT, Bool.and_false, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false,
            ↓reduceIte]
          rcases bv1_cases st.m1.reg.w.s_axil_wready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m1.wready with hMr | hMr <;> simp [hSr, hMr]
        · simp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst, h01,
            hWsV, hW, hWT, Bool.and_false, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false,
            ↓reduceIte]
          rcases bv1_cases st.m1.reg.w.s_axil_wready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m1.wready with hMr | hMr <;> simp [hSr, hMr]
      · refine ⟨fun hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [crossbarWrStepSpec, crossbarAddrWrSpec, hRst] at hv
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, arbiter1StepSpec, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, wrMasterWResetState, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, addrSimpleSliceSpec, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst]
        · simp [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, hRst]
  have hCur := hInv t
  generalize hStEq : CrossbarWrState.ofQ
    (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t) = st at hCur
  have hToQ : st.toQ =
      qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t := by
    rw [← hStEq, CrossbarWrState.toQ_ofQ]
  have hOut := congrArg Prod.snd (qCrossbarWr_step_eq st (inputs t))
  dsimp only at hOut ⊢
  simp only [qseq_outAt_eq]
  rw [← hToQ, hOut]
  exact ⟨hCur.2.2.2.1, hCur.2.2.2.2.1⟩

/-- **Unconditional All-Trace Unmapped Write DECERR Safety (`<= std3`)**:
If every valid write address lies outside both windows (`inAnyWindow addr = false`), then for
EVERY cycle `t : Nat` (regardless of `bready`, `wvalid`, or master signals):
1. Neither master EVER sees a valid `AW` or `W` beat (`m0.aw.valid = m0.w.valid = m1.aw.valid =
   m1.w.valid = 0`).
2. EVERY write response returned to the slave carries `bresp = axilRespDecerr` (`2'b11`). -/
theorem qCrossbarWr_unmapped_decerr_trace (inputs : Nat → CrossbarWrIn)
    (hUnmapped : ∀ k, (inputs k).s.aw.valid = 1#1 → inAnyWindow (inputs k).s.aw.addr = false)
    (t : Nat) :
    let out := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t)
    out.m0.aw.valid = 0#1 ∧ out.m0.w.valid = 0#1 ∧
    out.m1.aw.valid = 0#1 ∧ out.m1.w.valid = 0#1 ∧
    (out.s.b.valid = 1#1 → out.s.b.resp = axilRespDecerr) := by
  have hNoPeri : ∀ k, (inputs k).s.aw.valid = 1#1 → inPeriWindow (inputs k).s.aw.addr = false := by
    intro k hv
    have hu := hUnmapped k hv
    simp only [inAnyWindow, Bool.or_eq_false_iff] at hu
    exact hu.1
  have hNoMem : ∀ k, (inputs k).s.aw.valid = 1#1 → inMemWindow (inputs k).s.aw.addr = false := by
    intro k hv
    have hu := hUnmapped k hv
    simp only [inAnyWindow, Bool.or_eq_false_iff] at hu
    exact hu.2
  let P (st : CrossbarWrState) : Prop :=
    (st.sAddr.m_rc_valid_reg = 1#1 → st.sAddr.m_decerr_reg = 1#1) ∧
    (∀ i : Nat, i < 32 →
      (∃ d : Nat, d < (st.sFifo.fifo_wr_ptr_reg - st.sFifo.fifo_rd_ptr_reg).toNat ∧
        ((st.sFifo.fifo_rd_ptr_reg + BitVec.ofNat 6 d).extractLsb' 0 5).toNat = i) →
      st.sFifo.fifo_decerr.getD 0#1 i = 1#1) ∧
    (st.sFifo.fifo_rd_valid_reg = 1#1 → st.sFifo.fifo_rd_decerr_reg = 1#1) ∧
    (st.sReg.s_axil_bvalid_reg = 1#1 → st.sReg.s_axil_bresp_reg = axilRespDecerr)
  have hP : ∀ k, P (CrossbarWrState.ofQ
      (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)) := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarWrState.ofQ_toQ]
      refine ⟨fun h => absurd h (by decide), ?_, fun h => absurd h (by decide),
              fun h => absurd h (by decide)⟩
      intro i _ ⟨d, hd, _⟩
      change d < (0#6 - 0#6).toNat at hd
      simp at hd
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      generalize hStEq : CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m) = st at ih
      have hToQ : st.toQ =
          qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m := by
        rw [← hStEq, CrossbarWrState.toQ_ofQ]
      have hStep := congrArg Prod.fst (qCrossbarWr_step_eq st (inputs m))
      dsimp only at hStep
      rw [← hToQ, hStep]
      rcases ih with ⟨hRc, hFifoArr, hRdDec, hSReg⟩
      have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
      rcases bv1_cases (inputs m).rst with hRst | hRst
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro hv
          simp only [crossbarWrStepSpec, crossbarAddrWrSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢
          by_cases hTrig :
              ((!(st.sAddr.state_reg == 1#1) && ((inputs m).s.aw.valid == 1#1) &&
                (st.sAddr.s_axil_aready_reg == 0#1)) = true)
          · have hV : (inputs m).s.aw.valid = 1#1 := by
              rcases bv1_cases (inputs m).s.aw.valid with h | h <;> simp_all
            simp [hTrig, hNoPeri m hV, hNoMem m hV]
          · simp only [hTrig] at hv ⊢
            have hPrev : st.sAddr.m_rc_valid_reg = 1#1 := by
              rcases bv1_cases st.sAddr.m_rc_valid_reg with h | h <;> simp_all
            exact hRc hPrev
        · intro i hi ⟨d, hd, hidx⟩
          simp only [crossbarWrStepSpec, slaveRespFifoSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte, bv1_ofBool_eq_one] at hd hidx ⊢
          generalize hWrDef : ((st.sAddr.m_rc_valid_reg == 1#1) &&
            (st.sFifo.fifo_half_full_reg == 0#1)) = wrEn at hd ⊢
          generalize hPopDef : ((st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) &&
            ((st.sFifo.fifo_rd_valid_reg == 0#1) ||
             (((if (st.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if (st.sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
               (st.sFifo.fifo_rd_valid_reg == 1#1)) &&
              (st.sReg.m_axil_bready_reg == 1#1) &&
              (st.sFifo.fifo_rd_valid_reg == 1#1)))) = doPop at hd hidx
          cases wrEn
          · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
            apply hFifoArr i hi
            cases doPop
            · simp only [Bool.false_eq_true, ↓reduceIte] at hd hidx
              exact ⟨d, hd, hidx⟩
            · simp only [↓reduceIte] at hd hidx
              have hNe : st.sFifo.fifo_rd_ptr_reg ≠ st.sFifo.fifo_wr_ptr_reg := by
                have hneB : (st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) = true := by
                  cases h1 : (st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) <;>
                    simp_all
                simpa [bne_iff_ne] using hneB
              have hPos := bv6_sub_pos hNe
              rw [bv6_sub_add1_toNat hNe] at hd
              refine ⟨d + 1, by omega, ?_⟩
              rw [bv6_rp_add_succ]; exact hidx
          · have hRcV : st.sAddr.m_rc_valid_reg = 1#1 := by
              rcases bv1_cases st.sAddr.m_rc_valid_reg with h | h <;> simp_all
            have hDec1 : st.sAddr.m_decerr_reg = 1#1 := hRc hRcV
            simp only [↓reduceIte] at hd ⊢
            by_cases hEqIdx : (st.sFifo.fifo_wr_ptr_reg.extractLsb' 0 5).toNat = i
            · subst hEqIdx
              rw [qvec_getD_modify_same 0#1 st.sFifo.fifo_decerr _ _ hi]
              exact hDec1
            · rw [qvec_getD_modify_ne 0#1 st.sFifo.fifo_decerr _ _ _ hEqIdx]
              have hOld : ∃ d0 : Nat,
                  d0 < (st.sFifo.fifo_wr_ptr_reg - st.sFifo.fifo_rd_ptr_reg).toNat ∧
                  ((st.sFifo.fifo_rd_ptr_reg + BitVec.ofNat 6 d0).extractLsb' 0 5).toNat = i := by
                cases doPop
                · simp only [Bool.false_eq_true, ↓reduceIte] at hd hidx
                  have hDiffLe := bv6_add1_sub_le st.sFifo.fifo_wr_ptr_reg st.sFifo.fifo_rd_ptr_reg
                  by_cases hLast : d = (st.sFifo.fifo_wr_ptr_reg - st.sFifo.fifo_rd_ptr_reg).toNat
                  · subst hLast
                    rw [bv6_rp_add_diff] at hidx
                    exact absurd hidx hEqIdx
                  · exact ⟨d, by omega, hidx⟩
                · simp only [↓reduceIte] at hd hidx
                  have hNe : st.sFifo.fifo_rd_ptr_reg ≠ st.sFifo.fifo_wr_ptr_reg := by
                    have hneB : (st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) = true := by
                      cases h1 : (st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) <;>
                        simp_all
                    simpa [bne_iff_ne] using hneB
                  have hPos := bv6_sub_pos hNe
                  rw [bv6_add1_sub_add1] at hd
                  by_cases hLast :
                      d + 1 = (st.sFifo.fifo_wr_ptr_reg - st.sFifo.fifo_rd_ptr_reg).toNat
                  · rw [bv6_rp_add1_add_diff_sub1 hLast] at hidx
                    exact absurd hidx hEqIdx
                  · refine ⟨d + 1, by omega, ?_⟩
                    rw [bv6_rp_add_succ]; exact hidx
              exact hFifoArr i hi hOld
        · intro hv
          simp only [crossbarWrStepSpec, slaveRespFifoSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte, bv1_ofBool_eq_one] at hv ⊢
          generalize hPopDef : ((st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) &&
            ((st.sFifo.fifo_rd_valid_reg == 0#1) ||
             (((if (st.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if (st.sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
               (st.sFifo.fifo_rd_valid_reg == 1#1)) &&
              (st.sReg.m_axil_bready_reg == 1#1) &&
              (st.sFifo.fifo_rd_valid_reg == 1#1)))) = doPop at hv ⊢
          cases doPop
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
            have hPrev : st.sFifo.fifo_rd_valid_reg = 1#1 := by
              rcases bv1_cases st.sFifo.fifo_rd_valid_reg with h | h <;> simp_all
            exact hRdDec hPrev
          · simp only [↓reduceIte]
            have hNe : st.sFifo.fifo_rd_ptr_reg ≠ st.sFifo.fifo_wr_ptr_reg := by
              have hneB : (st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) = true := by
                cases h1 : (st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) <;> simp_all
              simpa [bne_iff_ne] using hneB
            have hPos := bv6_sub_pos hNe
            refine hFifoArr (st.sFifo.fifo_rd_ptr_reg.extractLsb' 0 5).toNat
              (st.sFifo.fifo_rd_ptr_reg.extractLsb' 0 5).isLt ⟨0, hPos, by simp⟩
        · intro hv
          simp only [crossbarWrStepSpec, bSimpleSliceSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢
          rcases bv1_cases st.sReg.m_axil_bready_reg with hMr | hMr
          · simp only [hMr, h01, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            rcases bv1_cases (inputs m).s.bready with hSr | hSr
            · simp only [hSr, h01, Bool.false_eq_true, ↓reduceIte] at hv; exact hSReg hv
            · simp [hSr] at hv
          · simp only [hMr, beq_self_eq_true, ↓reduceIte] at hv ⊢
            have hBv : st.sFifo.fifo_rd_valid_reg = 1#1 := by
              rcases bv1_cases st.sFifo.fifo_rd_valid_reg with h | h <;> simp_all
            have hDec := hRdDec hBv
            simp [hDec, axilRespDecerr]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro hv; simp [crossbarWrStepSpec, crossbarAddrWrSpec, hRst] at hv
        · intro i _ ⟨d, hd, _⟩
          simp only [crossbarWrStepSpec, slaveRespFifoSpec, hRst] at hd
          change d < (0#6 - 0#6).toNat at hd
          simp at hd
        · intro hv
          simp only [crossbarWrStepSpec, slaveRespFifoSpec, hRst,
            beq_self_eq_true, ↓reduceIte] at hv
          exact absurd hv (by decide)
        · intro hv; simp [crossbarWrStepSpec, bSimpleSliceSpec, hRst] at hv
  have hM0 := qCrossbarWr_no_peri_trace inputs hNoPeri t
  have hM1 := qCrossbarWr_no_mem_trace inputs hNoMem t
  refine ⟨hM0.1, hM0.2, hM1.1, hM1.2, ?_⟩
  have hCur := hP t
  generalize hStEq : CrossbarWrState.ofQ
    (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t) = st at hCur
  have hToQ : st.toQ =
      qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t := by
    rw [← hStEq, CrossbarWrState.toQ_ofQ]
  have hOut := congrArg Prod.snd (qCrossbarWr_step_eq st (inputs t))
  dsimp only at hOut
  simp only [qseq_outAt_eq]
  rw [← hToQ, hOut]
  exact hCur.2.2.2

/-! ## 6. Symbolic Single-Transaction Forwarding & Non-Vacuity Witnesses (`<= std3`) -/

/-- Helper: execute `n` cycles of `crossbarWrStepSpec`. -/
@[expose] def crossbarWrRun (s0 : CrossbarWrState) (inputs : Nat → CrossbarWrIn) :
    Nat → CrossbarWrState
  | 0 => s0
  | n + 1 => (crossbarWrStepSpec (crossbarWrRun s0 inputs n) (inputs n)).1

/-- Exact correspondence between `qCrossbarWr.stateAt` and `crossbarWrRun`. -/
theorem qCrossbarWr_stateAt_eq_run (s0 : CrossbarWrState) (inputs : Nat → CrossbarWrIn) (n : Nat) :
    CrossbarWrState.ofQ (qCrossbarWr.stateAt s0.toQ (fun i => (inputs i).toQ) n) =
      crossbarWrRun s0 inputs n := by
  induction n with
  | zero => simp [qseq_stateAt_zero, crossbarWrRun, CrossbarWrState.ofQ_toQ]
  | succ k ih =>
    simp only [qseq_stateAt_succ, crossbarWrRun]
    have hToQ : (crossbarWrRun s0 inputs k).toQ =
        qCrossbarWr.stateAt s0.toQ (fun i => (inputs i).toQ) k := by
      rw [← ih, CrossbarWrState.toQ_ofQ]
    have hStep := congrArg Prod.fst (qCrossbarWr_step_eq (crossbarWrRun s0 inputs k) (inputs k))
    dsimp only at hStep
    rw [← hToQ, hStep]

/-- **Mapped Peripheral Write Forwarding Witness (`0x4000_0000/29`)**:
For any symbolic `addr` in `inPeriWindow`, `prot`, `wdata`, `wstrb`, `bresp`, a single write is
forwarded on BOTH `AW` and `W` to Master 0 (`m0`), NEVER asserts `m1.aw.valid` or `m1.w.valid`,
and returns `m0`'s `bresp` on `s.b`. -/
theorem qCrossbarWr_peri_txn_forwards (addr : BitVec 32) (prot : BitVec 3)
    (wdata : BitVec 32) (wstrb : BitVec 4) (bresp : BitVec 2)
    (hPeri : inPeriWindow addr = true) :
    let idleIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
              , w  := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := addr, prot := prot, valid := 1#1 }
              , w  := { data := wdata, strb := wstrb, valid := 1#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let rspIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := addr, prot := prot, valid := 0#1 }
              , w  := { data := wdata, strb := wstrb, valid := 1#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := bresp, valid := 1#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarWrIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 3 then reqIn
      else if k == 4 then rspIn
      else idleIn
    let outAt (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    (outAt 4).s.awready = 1#1 ∧
    (outAt 4).m0.aw = { addr := addr, prot := prot, valid := 1#1 } ∧
    (outAt 5).m0.w = { data := wdata, strb := wstrb, valid := 1#1 } ∧
    (∀ k, (outAt k).m1.aw.valid = 0#1 ∧ (outAt k).m1.w.valid = 0#1) ∧
    (outAt 5).s.b = { resp := bresp, valid := 1#1 } := by
  have hNotMem : inMemWindow addr = false := by
    cases hm : inMemWindow addr
    · rfl
    · exact absurd ⟨hPeri, hm⟩ (window_disjoint addr)
  intro idleIn reqIn rspIn inputs outAt
  have hOutEq : ∀ k, outAt k = (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs k)
      (inputs k)).2 := by
    intro k
    have hR := qCrossbarWr_stateAt_eq_run crossbarWrResetState inputs k
    have hToQ : (crossbarWrRun crossbarWrResetState inputs k).toQ =
        qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hR, CrossbarWrState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarWr_step_eq (crossbarWrRun crossbarWrResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarWrOut.ofQ (qCrossbarWr.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  have hNoMem : ∀ k, (inputs k).s.aw.valid = 1#1 → inMemWindow (inputs k).s.aw.addr = false := by
    intro k hv
    by_cases h0 : k = 0
    · subst h0; simp [inputs, idleIn] at hv
    · by_cases h3 : k ≤ 3
      · simp [inputs, h0, h3, reqIn, hNotMem]
      · by_cases h4 : k = 4
        · subst h4; simp [inputs, rspIn] at hv
        · simp [inputs, h0, h3, h4, idleIn] at hv
  let st1 : CrossbarWrState :=
    { crossbarWrResetState with
      sReg := { crossbarWrResetState.sReg with m_axil_bready_reg := 1#1 }
    , m0   := { crossbarWrMasterResetState with
                reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 }
                       , w  := { crossbarWrMasterResetState.reg.w with
                                 s_axil_wready_reg := 1#1 } } }
    , m1   := { crossbarWrMasterResetState with
                reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 }
                       , w  := { crossbarWrMasterResetState.reg.w with
                                 s_axil_wready_reg := 1#1 } } } }
  let mRegLatched : AxilRegWrMState :=
    { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
              m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 }
    , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wdata, m_axil_wstrb_reg := wstrb,
              m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
              temp_m_axil_wvalid_reg := 0#1 } }
  let st2 : CrossbarWrState :=
    { st1 with
      sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_wc_valid_reg := 1#1,
                 m_rc_valid_reg := 1#1 }
    , m0    := { st1.m0 with reg := mRegLatched }
    , m1    := { st1.m1 with reg := mRegLatched } }
  let st3 : CrossbarWrState :=
    { st2 with
      sFifo := { slaveRespFifoResetState with fifo_wr_ptr_reg := 1#6 }
    , sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1,
                 m_rc_valid_reg := 0#1 }
    , sWCtl := { w_select_reg := 0#1, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
    , m0    := { st2.m0 with
                 arb := { grant_reg := 1#1, grant_valid_reg := 1#1, grant_encoded_reg := 0#1 } } }
  let st4 : CrossbarWrState :=
    { st3 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6, fifo_rd_valid_reg := 1#1 }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1,
                 m_rc_valid_reg := 0#1 }
    , m0    := { fifo := { masterFifoResetState with fifo_wr_ptr_reg := 1#6 }
               , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 1#1, w_select_new_reg := 0#1 }
               , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
               , reg  := { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr,
                                   m_axil_aprot_reg := prot, m_axil_avalid_reg := 1#1 }
                         , w  := mRegLatched.w } } }
  have hG := bv6_fifo_ground_extracts
  have hi0 : inputs 0 = idleIn := rfl
  have hi1 : inputs 1 = reqIn := rfl
  have hi2 : inputs 2 = reqIn := rfl
  have hi3 : inputs 3 = reqIn := rfl
  have hi4 : inputs 4 = rspIn := rfl
  have h1 : crossbarWrRun crossbarWrResetState inputs 1 = st1 := by
    change (crossbarWrStepSpec crossbarWrResetState (inputs 0)).1 = st1
    rw [hi0]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, idleIn, crossbarWrResetState, crossbarWrMasterResetState,
      wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h2 : crossbarWrRun crossbarWrResetState inputs 2 = st2 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 1) (inputs 1)).1 = st2
    rw [h1, hi1]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, reqIn, crossbarWrResetState, crossbarWrMasterResetState,
      wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG, hPeri, hNotMem]; rfl
  have h3 : crossbarWrRun crossbarWrResetState inputs 3 = st3 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 2) (inputs 2)).1 = st3
    rw [h2, hi2]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, st3, reqIn, crossbarWrResetState,
      crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState]
    simp only [hG]; rfl
  have h4 : crossbarWrRun crossbarWrResetState inputs 4 = st4 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 3) (inputs 3)).1 = st4
    rw [h3, hi3]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, st3, st4, reqIn, crossbarWrResetState,
      crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState]
    simp only [hG]; rfl
  have h5 : (crossbarWrRun crossbarWrResetState inputs 5).m0.reg.w =
      { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wdata, m_axil_wstrb_reg := wstrb,
        m_axil_wvalid_reg := 1#1, temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
        temp_m_axil_wvalid_reg := 0#1 } ∧
      (crossbarWrRun crossbarWrResetState inputs 5).sReg =
      { m_axil_bready_reg := 0#1, s_axil_bresp_reg := bresp, s_axil_bvalid_reg := 1#1 } := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 4)
              (inputs 4)).1.m0.reg.w = _ ∧
           (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 4)
              (inputs 4)).1.sReg = _
    rw [h4, hi4]; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, fun k => qCrossbarWr_no_mem_trace inputs hNoMem k, ?_⟩
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 5]; simp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, h5.1]
  · rw [hOutEq 5]; simp only [crossbarWrStepSpec, bSimpleSliceSpec, h5.2]

/-- **Mapped Memory Write Forwarding Witness (`0x6000_0000/29`)**:
For any symbolic `addr` in `inMemWindow`, `prot`, `wdata`, `wstrb`, `bresp`, a single write is
forwarded on BOTH `AW` and `W` to Master 1 (`m1`), NEVER asserts `m0.aw.valid` or `m0.w.valid`,
and returns `m1`'s `bresp` on `s.b`. -/
theorem qCrossbarWr_mem_txn_forwards (addr : BitVec 32) (prot : BitVec 3)
    (wdata : BitVec 32) (wstrb : BitVec 4) (bresp : BitVec 2)
    (hMem : inMemWindow addr = true) :
    let idleIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
              , w  := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := addr, prot := prot, valid := 1#1 }
              , w  := { data := wdata, strb := wstrb, valid := 1#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let rspIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := addr, prot := prot, valid := 0#1 }
              , w  := { data := wdata, strb := wstrb, valid := 1#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := bresp, valid := 1#1 } } }
    let inputs : Nat → CrossbarWrIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 3 then reqIn
      else if k == 4 then rspIn
      else idleIn
    let outAt (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    (outAt 4).s.awready = 1#1 ∧
    (outAt 4).m1.aw = { addr := addr, prot := prot, valid := 1#1 } ∧
    (outAt 5).m1.w = { data := wdata, strb := wstrb, valid := 1#1 } ∧
    (∀ k, (outAt k).m0.aw.valid = 0#1 ∧ (outAt k).m0.w.valid = 0#1) ∧
    (outAt 5).s.b = { resp := bresp, valid := 1#1 } := by
  have hNotPeri : inPeriWindow addr = false := by
    cases hp : inPeriWindow addr
    · rfl
    · exact absurd ⟨hp, hMem⟩ (window_disjoint addr)
  intro idleIn reqIn rspIn inputs outAt
  have hOutEq : ∀ k, outAt k = (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs k)
      (inputs k)).2 := by
    intro k
    have hR := qCrossbarWr_stateAt_eq_run crossbarWrResetState inputs k
    have hToQ : (crossbarWrRun crossbarWrResetState inputs k).toQ =
        qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hR, CrossbarWrState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarWr_step_eq (crossbarWrRun crossbarWrResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarWrOut.ofQ (qCrossbarWr.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  have hNoPeri : ∀ k, (inputs k).s.aw.valid = 1#1 → inPeriWindow (inputs k).s.aw.addr = false := by
    intro k hv
    by_cases h0 : k = 0
    · subst h0; simp [inputs, idleIn] at hv
    · by_cases h3 : k ≤ 3
      · simp [inputs, h0, h3, reqIn, hNotPeri]
      · by_cases h4 : k = 4
        · subst h4; simp [inputs, rspIn] at hv
        · simp [inputs, h0, h3, h4, idleIn] at hv
  let st1 : CrossbarWrState :=
    { crossbarWrResetState with
      sReg := { crossbarWrResetState.sReg with m_axil_bready_reg := 1#1 }
    , m0   := { crossbarWrMasterResetState with
                reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 }
                       , w  := { crossbarWrMasterResetState.reg.w with
                                 s_axil_wready_reg := 1#1 } } }
    , m1   := { crossbarWrMasterResetState with
                reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 }
                       , w  := { crossbarWrMasterResetState.reg.w with
                                 s_axil_wready_reg := 1#1 } } } }
  let mRegLatched : AxilRegWrMState :=
    { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
              m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 }
    , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wdata, m_axil_wstrb_reg := wstrb,
              m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
              temp_m_axil_wvalid_reg := 0#1 } }
  let st2 : CrossbarWrState :=
    { st1 with
      sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 1#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_wc_valid_reg := 1#1,
                 m_rc_valid_reg := 1#1 }
    , m0    := { st1.m0 with reg := mRegLatched }
    , m1    := { st1.m1 with reg := mRegLatched } }
  let st3 : CrossbarWrState :=
    { st2 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6
               , fifo_select := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1) }
    , sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 1#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1,
                 m_rc_valid_reg := 0#1 }
    , sWCtl := { w_select_reg := 1#1, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
    , m1    := { st2.m1 with
                 arb := { grant_reg := 1#1, grant_valid_reg := 1#1, grant_encoded_reg := 0#1 } } }
  let st4 : CrossbarWrState :=
    { st3 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6
               , fifo_select := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1)
               , fifo_rd_select_reg := 1#1, fifo_rd_valid_reg := 1#1 }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1, m_select_reg := 1#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1,
                 m_rc_valid_reg := 0#1 }
    , m1    := { fifo := { masterFifoResetState with fifo_wr_ptr_reg := 1#6 }
               , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 1#1, w_select_new_reg := 0#1 }
               , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
               , reg  := { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr,
                                   m_axil_aprot_reg := prot, m_axil_avalid_reg := 1#1 }
                         , w  := mRegLatched.w } } }
  have hG := bv6_fifo_ground_extracts
  have hi0 : inputs 0 = idleIn := rfl
  have hi1 : inputs 1 = reqIn := rfl
  have hi2 : inputs 2 = reqIn := rfl
  have hi3 : inputs 3 = reqIn := rfl
  have hi4 : inputs 4 = rspIn := rfl
  have h1 : crossbarWrRun crossbarWrResetState inputs 1 = st1 := by
    change (crossbarWrStepSpec crossbarWrResetState (inputs 0)).1 = st1
    rw [hi0]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, idleIn, crossbarWrResetState, crossbarWrMasterResetState,
      wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h2 : crossbarWrRun crossbarWrResetState inputs 2 = st2 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 1) (inputs 1)).1 = st2
    rw [h1, hi1]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, reqIn, crossbarWrResetState, crossbarWrMasterResetState,
      wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG, hNotPeri, hMem]; rfl
  have h3 : crossbarWrRun crossbarWrResetState inputs 3 = st3 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 2) (inputs 2)).1 = st3
    rw [h2, hi2]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, st3, reqIn, crossbarWrResetState,
      crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState]
    simp only [hG]; rfl
  have h4 : crossbarWrRun crossbarWrResetState inputs 4 = st4 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 3) (inputs 3)).1 = st4
    rw [h3, hi3]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, st3, st4, reqIn, crossbarWrResetState,
      crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState]
    simp only [hG]; rfl
  have h5 : (crossbarWrRun crossbarWrResetState inputs 5).m1.reg.w =
      { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wdata, m_axil_wstrb_reg := wstrb,
        m_axil_wvalid_reg := 1#1, temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
        temp_m_axil_wvalid_reg := 0#1 } ∧
      (crossbarWrRun crossbarWrResetState inputs 5).sReg =
      { m_axil_bready_reg := 0#1, s_axil_bresp_reg := bresp, s_axil_bvalid_reg := 1#1 } := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 4)
              (inputs 4)).1.m1.reg.w = _ ∧
           (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 4)
              (inputs 4)).1.sReg = _
    rw [h4, hi4]; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, fun k => qCrossbarWr_no_peri_trace inputs hNoPeri k, ?_⟩
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 5]; simp only [crossbarWrStepSpec, crossbarWrMasterSpec, wSkidSliceSpec, h5.1]
  · rw [hOutEq 5]; simp only [crossbarWrStepSpec, bSimpleSliceSpec, h5.2]

/-- **Unmapped Write DECERR Witness**:
For any symbolic `addr` outside both windows (`inAnyWindow addr = false`), a write is accepted
on both `AW` and `W` (locally dropped), NEVER asserts `AW` or `W` valid on either `m0` or `m1`,
and returns `s.b = { resp := axilRespDecerr, valid := 1 }`. -/
theorem qCrossbarWr_unmapped_txn_decerr (addr : BitVec 32) (prot : BitVec 3)
    (wdata : BitVec 32) (wstrb : BitVec 4)
    (hUnmapped : inAnyWindow addr = false) :
    let idleIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
              , w  := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarWrIn :=
      { rst := 0#1
      , s  := { aw := { addr := addr, prot := prot, valid := 1#1 }
              , w  := { data := wdata, strb := wstrb, valid := 1#1 }, bready := 1#1 }
      , m0 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1 := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarWrIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 2 then reqIn
      else idleIn
    let outAt (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    (outAt 3).s.awready = 1#1 ∧
    (outAt 3).s.wready = 1#1 ∧
    (∀ k, (outAt k).m0.aw.valid = 0#1 ∧ (outAt k).m0.w.valid = 0#1 ∧
          (outAt k).m1.aw.valid = 0#1 ∧ (outAt k).m1.w.valid = 0#1) ∧
    (outAt 5).s.b = { resp := axilRespDecerr, valid := 1#1 } := by
  have hUnm : inPeriWindow addr = false ∧ inMemWindow addr = false := by
    simpa [inAnyWindow, Bool.or_eq_false_iff] using hUnmapped
  intro idleIn reqIn inputs outAt
  have hOutEq : ∀ k, outAt k = (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs k)
      (inputs k)).2 := by
    intro k
    have hR := qCrossbarWr_stateAt_eq_run crossbarWrResetState inputs k
    have hToQ : (crossbarWrRun crossbarWrResetState inputs k).toQ =
        qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hR, CrossbarWrState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarWr_step_eq (crossbarWrRun crossbarWrResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarWrOut.ofQ (qCrossbarWr.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  have hAllUnm : ∀ k, (inputs k).s.aw.valid = 1#1 → inAnyWindow (inputs k).s.aw.addr = false := by
    intro k hv
    by_cases h0 : k = 0
    · subst h0; simp [inputs, idleIn] at hv
    · by_cases h2 : k ≤ 2
      · simp [inputs, h0, h2, reqIn, hUnmapped]
      · simp [inputs, h0, h2, idleIn] at hv
  let st1 : CrossbarWrState :=
    { crossbarWrResetState with
      sReg := { crossbarWrResetState.sReg with m_axil_bready_reg := 1#1 }
    , m0   := { crossbarWrMasterResetState with
                reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 }
                       , w  := { crossbarWrMasterResetState.reg.w with
                                 s_axil_wready_reg := 1#1 } } }
    , m1   := { crossbarWrMasterResetState with
                reg := { aw := { crossbarWrMasterResetState.reg.aw with s_axil_aready_reg := 1#1 }
                       , w  := { crossbarWrMasterResetState.reg.w with
                                 s_axil_wready_reg := 1#1 } } } }
  let mRegLatched : AxilRegWrMState :=
    { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
              m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 }
    , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wdata, m_axil_wstrb_reg := wstrb,
              m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
              temp_m_axil_wvalid_reg := 0#1 } }
  let st2 : CrossbarWrState :=
    { st1 with
      sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 1#1, m_wc_valid_reg := 1#1,
                 m_rc_valid_reg := 1#1 }
    , m0    := { st1.m0 with reg := mRegLatched }
    , m1    := { st1.m1 with reg := mRegLatched } }
  let st3 : CrossbarWrState :=
    { st2 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6
               , fifo_decerr := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1) }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                 m_rc_valid_reg := 0#1 }
    , sWCtl := { w_select_reg := 0#1, w_drop_reg := 1#1, w_select_valid_reg := 1#1 } }
  let st4 : CrossbarWrState :=
    { st1 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6
               , fifo_decerr := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1)
               , fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 1#1 }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 1#1, m_wc_valid_reg := 0#1,
                 m_rc_valid_reg := 0#1 }
    , sWCtl := { w_select_reg := 0#1, w_drop_reg := 1#1, w_select_valid_reg := 1#1 } }
  have hG := bv6_fifo_ground_extracts
  have hi0 : inputs 0 = idleIn := rfl
  have hi1 : inputs 1 = reqIn := rfl
  have hi2 : inputs 2 = reqIn := rfl
  have hi3 : inputs 3 = idleIn := rfl
  have hi4 : inputs 4 = idleIn := rfl
  have h1 : crossbarWrRun crossbarWrResetState inputs 1 = st1 := by
    change (crossbarWrStepSpec crossbarWrResetState (inputs 0)).1 = st1
    rw [hi0]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, idleIn, crossbarWrResetState, crossbarWrMasterResetState,
      wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h2 : crossbarWrRun crossbarWrResetState inputs 2 = st2 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 1) (inputs 1)).1 = st2
    rw [h1, hi1]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, reqIn, crossbarWrResetState, crossbarWrMasterResetState,
      wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG, hUnm.1, hUnm.2]; rfl
  have h3 : crossbarWrRun crossbarWrResetState inputs 3 = st3 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 2) (inputs 2)).1 = st3
    rw [h2, hi2]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, st3, reqIn, crossbarWrResetState,
      crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState]
    simp only [hG]; rfl
  have h4 : crossbarWrRun crossbarWrResetState inputs 4 = st4 := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 3) (inputs 3)).1 = st4
    rw [h3, hi3]
    dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec, wSkidSliceSpec,
      bSimpleSliceSpec, st1, st2, st3, st4, idleIn, crossbarWrResetState,
      crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
      masterFifoResetState]
    simp only [hG]; rfl
  have h5 : (crossbarWrRun crossbarWrResetState inputs 5).sReg =
      { m_axil_bready_reg := 0#1, s_axil_bresp_reg := axilRespDecerr,
        s_axil_bvalid_reg := 1#1 } := by
    change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 4) (inputs 4)).1.sReg = _
    rw [h4, hi4]; rfl
  refine ⟨?_, ?_, fun k =>
    let h := qCrossbarWr_unmapped_decerr_trace inputs hAllUnm k
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ?_⟩
  · rw [hOutEq 3, h3]; rfl
  · rw [hOutEq 3, h3]; rfl
  · rw [hOutEq 5]; simp only [crossbarWrStepSpec, bSimpleSliceSpec, h5]

/-! ## 7. End-to-End 1-Request-Yields-1-Response Conservation (`<= std3`) -/

/-- Pre-accepted write-request credit (`0` or `1`) held inside `sAddr` after pushing into `sFifo`
and before completing the `s.aw` handshake on `s_axil_aready = 1`. -/
@[expose] def preAcceptedWr (sa : CrossbarAddrWrState) : Nat :=
  (if sa.state_reg = 1#1 ∧ sa.m_rc_valid_reg = 0#1 then 1 else 0) +
  (if sa.s_axil_aready_reg = 1#1 then 1 else 0)

/-- Number of buffered write responses held in `sReg` (`0` or `1`). -/
@[expose] def sRegWrCount (sr : AxilBSimpleSliceState) : Nat :=
  if sr.s_axil_bvalid_reg = 1#1 then 1 else 0

private theorem preAcceptedWr_step (sa : CrossbarAddrWrState) (sAw : AxilAddr)
    (mAreRdy mWcRdy mRcRdy : BitVec 1)
    (hIdle : sa.state_reg = 0#1 →
      sa.m_rc_valid_reg = 0#1 ∧ sa.m_wc_valid_reg = 0#1 ∧ sa.m_axil_avalid_reg = 0#1)
    (hBusy : sa.state_reg = 1#1 → sa.s_axil_aready_reg = 0#1)
    (hAct : sa.state_reg = 1#1 ∨ sa.s_axil_aready_reg = 1#1 → sAw.valid = 1#1) :
    let res := crossbarAddrWrSpec sa
      { rst := 0#1, s_axil_a := sAw, m_axil_aready := mAreRdy,
        m_wc_ready := mWcRdy, m_rc_ready := mRcRdy }
    (res.1.state_reg = 0#1 →
      res.1.m_rc_valid_reg = 0#1 ∧ res.1.m_wc_valid_reg = 0#1 ∧
      res.1.m_axil_avalid_reg = 0#1) ∧
    (res.1.state_reg = 1#1 → res.1.s_axil_aready_reg = 0#1) ∧
    (preAcceptedWr res.1 +
      (if sAw.valid = 1#1 ∧ sa.s_axil_aready_reg = 1#1 then 1 else 0) =
     preAcceptedWr sa +
      (if sa.m_rc_valid_reg = 1#1 ∧ mRcRdy = 1#1 then 1 else 0)) := by
  rcases sa with ⟨st, ardy, sel, aval, dec, wcv, rcv⟩
  rcases sAw with ⟨addr, prot, av⟩
  rcases bv1_cases st with rfl | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := hIdle rfl
    rcases bv1_cases ardy with rfl | rfl <;> rcases bv1_cases av with rfl | rfl <;>
      cases hP : inPeriWindow addr <;> cases hM : inMemWindow addr <;>
      simp_all [crossbarAddrWrSpec, preAcceptedWr]
  · have hAr0 := hBusy rfl
    have hAv1 := hAct (Or.inl rfl)
    subst hAr0; subst hAv1
    rcases bv1_cases aval with rfl | rfl <;> rcases bv1_cases wcv with rfl | rfl <;>
      rcases bv1_cases rcv with rfl | rfl <;> rcases bv1_cases mAreRdy with rfl | rfl <;>
      rcases bv1_cases mWcRdy with rfl | rfl <;> rcases bv1_cases mRcRdy with rfl | rfl <;>
      simp [crossbarAddrWrSpec, preAcceptedWr]

private theorem sRegWrCount_step (sr : AxilBSimpleSliceState) (bIn : AxilB) (sBReady : BitVec 1)
    (hInv : simpleSliceInv sr.m_axil_bready_reg sr.s_axil_bvalid_reg) :
    let res := bSimpleSliceSpec 0#1 bIn sBReady sr
    simpleSliceInv res.1.m_axil_bready_reg res.1.s_axil_bvalid_reg ∧
    sRegWrCount res.1 + (if sr.s_axil_bvalid_reg = 1#1 ∧ sBReady = 1#1 then 1 else 0) =
      sRegWrCount sr + (if bIn.valid = 1#1 ∧ sr.m_axil_bready_reg = 1#1 then 1 else 0) := by
  rcases sr with ⟨mr, sb, sv⟩
  rcases bIn with ⟨br, bv⟩
  simp only [simpleSliceInv] at hInv
  rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
    rcases bv1_cases bv with rfl | rfl <;> rcases bv1_cases sBReady with rfl | rfl <;>
    simp_all [bSimpleSliceSpec, simpleSliceInv, sRegWrCount]

/-- **All-Trace Write 1-Request-Yields-1-Response Conservation (`<= std3`, unconditional on
`s.bready`)**:
Starting from `crossbarWrResetState`, over ANY AXI4-Lite-stable write sequence with `rst = 0`
(and ARBITRARY `s.bready` backpressure), at EVERY cycle `t : Nat`:
1. `sFifo` NEVER overflows (`(wr_ptr - rd_ptr).toNat ≤ 17 < 32`, proved purely from the
   registered `fifo_half_full_reg` backpressure).
2. Exact 1-to-1 conservation holds across the entire write crossbar (`sAddr + sFifo + sReg`):
   `#(accepted s.aw handshakes) + preAcceptedWr = sFifoCount + sRegWrCount + #(delivered s.b)`. -/
theorem qCrossbarWr_req_rsp_conservation_trace (inputs : Nat → CrossbarWrIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hStable : axilWrAddrStable crossbarWrResetState inputs)
    (t : Nat) :
    let st (k : Nat) := CrossbarWrState.ofQ
      (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    let out (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    ((st t).sFifo.fifo_wr_ptr_reg - (st t).sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    countHandshakes (fun k => (inputs k).s.aw.valid == 1#1 && (out k).s.awready == 1#1) t +
      preAcceptedWr (st t).sAddr =
      sFifoCount (st t).sFifo + sRegWrCount (st t).sReg +
      countHandshakes (fun k => (out k).s.b.valid == 1#1 && (inputs k).s.bready == 1#1) t := by
  let st (k : Nat) := CrossbarWrState.ofQ
    (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
  let out (k : Nat) := CrossbarWrOut.ofQ
    (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
  have hInv : ∀ k,
      ((st k).sAddr.state_reg = 0#1 →
        (st k).sAddr.m_rc_valid_reg = 0#1 ∧ (st k).sAddr.m_wc_valid_reg = 0#1 ∧
        (st k).sAddr.m_axil_avalid_reg = 0#1) ∧
      ((st k).sAddr.state_reg = 1#1 → (st k).sAddr.s_axil_aready_reg = 0#1) ∧
      (((st k).sAddr.state_reg = 1#1 ∨ (st k).sAddr.s_axil_aready_reg = 1#1) →
        (inputs k).s.aw.valid = 1#1) ∧
      ((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
      (((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat = 17 →
        (st k).sFifo.fifo_half_full_reg = 1#1) ∧
      simpleSliceInv (st k).sReg.m_axil_bready_reg (st k).sReg.s_axil_bvalid_reg ∧
      countHandshakes (fun i => (inputs i).s.aw.valid == 1#1 && (out i).s.awready == 1#1) k +
        preAcceptedWr (st k).sAddr =
        sFifoCount (st k).sFifo + sRegWrCount (st k).sReg +
        countHandshakes (fun i => (out i).s.b.valid == 1#1 && (inputs i).s.bready == 1#1) k := by
    intro k
    induction k with
    | zero =>
      simp only [st, qseq_stateAt_zero, CrossbarWrState.ofQ_toQ, crossbarWrResetState,
        slaveRespFifoResetState, simpleSliceInv, countHandshakes, preAcceptedWr, sFifoCount,
        sRegWrCount]
      refine ⟨fun _ => ⟨trivial, trivial, trivial⟩, fun h => absurd h (by decide),
        fun h => by rcases h with h | h <;> exact absurd h (by decide),
        by decide, fun h => absurd h (by decide),
        fun h => absurd h.1 (by decide), by decide⟩
    | succ m ih =>
      rcases ih with ⟨hIdle, hBusy, hAct, hBound, hHf, hSimp, hBal⟩
      have hToQ : (st m).toQ =
          qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m := by
        simp only [st, CrossbarWrState.toQ_ofQ]
      have hStepAll := qCrossbarWr_step_eq (st m) (inputs m)
      have hStNext : st (m + 1) = (crossbarWrStepSpec (st m) (inputs m)).1 := by
        have h1 := congrArg Prod.fst hStepAll
        dsimp only [st] at h1 ⊢
        simp only [qseq_stateAt_succ]
        rw [← hToQ]; exact h1
      have hOutCur : out m = (crossbarWrStepSpec (st m) (inputs m)).2 := by
        have h2 := congrArg Prod.snd hStepAll
        dsimp only [out] at h2 ⊢
        simp only [qseq_outAt_eq]
        rw [← hToQ]; exact h2
      have hRstM := hNoRst m
      have hWrGate : BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)) = 1#1 →
          (st m).sFifo.fifo_half_full_reg = 0#1 := by
        intro hw
        rcases bv1_cases (st m).sFifo.fifo_half_full_reg with h | h
        · exact h
        · simp [h] at hw
      have hNoOv := slaveRespFifo_noOverflow_step
        (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)))
        (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
        (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.b.valid == 1#1
          else (inputs m).m0.b.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo hBound hHf hWrGate
      have hFifoBal := slaveRespFifo_count_step
        (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)))
        (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
        (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.b.valid == 1#1
          else (inputs m).m0.b.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo (by omega)
      have hAddrBal := preAcceptedWr_step (st m).sAddr (inputs m).s.aw
        (if ((st m).sAddr.m_select_reg == 1#1) = true then
          (crossbarWrMasterSpec 0#1 (inputs m).s.aw (inputs m).s.w
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              ((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (((((inputs m).s.w.valid == 1#1) &&
              ((st m).sWCtl.w_select_valid_reg == 1#1)) && ((st m).sWCtl.w_drop_reg == 0#1)) &&
              ((st m).sWCtl.w_select_reg == 1#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m1 (st m).m1).2.1.1
         else
          (crossbarWrMasterSpec 0#1 (inputs m).s.aw (inputs m).s.w
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              !((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (((((inputs m).s.w.valid == 1#1) &&
              ((st m).sWCtl.w_select_valid_reg == 1#1)) && ((st m).sWCtl.w_drop_reg == 0#1)) &&
              ((st m).sWCtl.w_select_reg == 0#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) && !((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m0 (st m).m0).2.1.1)
        (BitVec.ofBool ((st m).sWCtl.w_select_valid_reg == 0#1))
        (BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1))
        hIdle hBusy hAct
      have hRegBal := sRegWrCount_step (st m).sReg
        { resp := if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then 3#2
                  else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                       then (inputs m).m1.b.resp else (inputs m).m0.b.resp
        , valid := BitVec.ofBool
            ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
             ((st m).sFifo.fifo_rd_valid_reg == 1#1)) }
        (inputs m).s.bready hSimp
      have hActNext : (st (m + 1)).sAddr.state_reg = 1#1 ∨
          (st (m + 1)).sAddr.s_axil_aready_reg = 1#1 → (inputs (m + 1)).s.aw.valid = 1#1 := by
        intro hN
        rw [hStNext] at hN
        have hAwReadyEq : (out m).s.awready = (st m).sAddr.s_axil_aready_reg := by
          rw [hOutCur]; rfl
        rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
        · obtain ⟨hRc0, hWc0, hAv0⟩ := hIdle hS0
          rcases bv1_cases (st m).sAddr.s_axil_aready_reg with hR0 | hR1
          · rcases bv1_cases (inputs m).s.aw.valid with hV0 | hV1
            · simp [crossbarWrStepSpec, crossbarAddrWrSpec, hRstM,
                hS0, hR0, hRc0, hWc0, hAv0, hV0] at hN
            · exact (hStable m hRstM hV1 (by rw [hAwReadyEq, hR0])).1
          · simp [crossbarWrStepSpec, crossbarAddrWrSpec, hRstM,
              hS0, hR1, hRc0, hWc0, hAv0] at hN
        · have hR0 := hBusy hS1
          have hV1 := hAct (Or.inl hS1)
          exact (hStable m hRstM hV1 (by rw [hAwReadyEq, hR0])).1
      have hFwIff :
          (if BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
              ((st m).sFifo.fifo_half_full_reg == 0#1)) = 1#1 then (1 : Nat) else 0) =
          (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
              BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
        rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h1 | h1 <;>
          rcases bv1_cases (st m).sFifo.fifo_half_full_reg with h2 | h2 <;> simp [h1, h2]
      have hFrIff :
          (if BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
              (st m).sFifo.fifo_rd_valid_reg = 1#1 then (1 : Nat) else 0) =
          (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
              (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
        rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h1 | h1 <;>
          rcases bv1_cases (st m).sReg.m_axil_bready_reg with h2 | h2 <;>
          cases hX : (if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                 then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) <;>
          simp [h1, h2]
      have hAccIff :
          (if (((inputs m).s.aw.valid == 1#1) && ((out m).s.awready == 1#1)) = true
           then (1 : Nat) else 0) =
          (if (inputs m).s.aw.valid = 1#1 ∧ (st m).sAddr.s_axil_aready_reg = 1#1
           then 1 else 0) := by
        rw [hOutCur]; dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec]
        rcases bv1_cases (inputs m).s.aw.valid with h1 | h1 <;>
          rcases bv1_cases (st m).sAddr.s_axil_aready_reg with h2 | h2 <;> simp [h1, h2]
      have hRspIff :
          (if (((out m).s.b.valid == 1#1) && ((inputs m).s.bready == 1#1)) = true
           then (1 : Nat) else 0) =
          (if (st m).sReg.s_axil_bvalid_reg = 1#1 ∧ (inputs m).s.bready = 1#1
           then 1 else 0) := by
        rw [hOutCur]; dsimp only [crossbarWrStepSpec, bSimpleSliceSpec]
        rcases bv1_cases (st m).sReg.s_axil_bvalid_reg with h1 | h1 <;>
          rcases bv1_cases (inputs m).s.bready with h2 | h2 <;> simp [h1, h2]
      refine ⟨?_, ?_, hActNext, ?_, ?_, ?_, ?_⟩
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hAddrBal.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hAddrBal.2.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hNoOv.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hNoOv.2
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hRegBal.1
      · have hA' : preAcceptedWr (st (m + 1)).sAddr +
            (if (inputs m).s.aw.valid = 1#1 ∧ (st m).sAddr.s_axil_aready_reg = 1#1 then 1 else 0) =
            preAcceptedWr (st m).sAddr +
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
          rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hAddrBal.2.2
        have hF' : sFifoCount (st (m + 1)).sFifo +
            (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) =
            sFifoCount (st m).sFifo +
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
          rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]
          have hF := hFifoBal
          dsimp only [sFifoCount] at hF ⊢
          rw [hFwIff, hFrIff] at hF
          exact hF
        have hR' : sRegWrCount (st (m + 1)).sReg +
            (if (st m).sReg.s_axil_bvalid_reg = 1#1 ∧ (inputs m).s.bready = 1#1 then 1 else 0) =
            sRegWrCount (st m).sReg +
            (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
          rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hRegBal.2
        simp only [countHandshakes]
        rw [hAccIff, hRspIff]
        omega
  exact ⟨(hInv t).2.2.2.1, (hInv t).2.2.2.2.2.2⟩

/-- **Reachable-From-Reset Fabricated Silicon Erratum Witness (R95 P0-10,
`axil_crossbar_wr.v:357`, `<= std3`)**:
Starting directly from `crossbarWrResetState` with `s.bready = 1` on EVERY cycle, issuing 3
pipelined writes — mapped `AW1`/`W1` (`0x4000_0000` → `m0`), unmapped `AW2`/`W2` (`0x2000_0000`
→ `DECERR`, retaining `m_select_reg = 0`), and mapped `AW3`/`W3` (`0x4000_0000` → `m0`) —
reaches cycle `12` with `sFifo` holding `AW2`'s synthetic `DECERR` head (`fifo_rd_valid_reg = 1,
fifo_rd_decerr_reg = 1, fifo_rd_select_reg = 0`) while `m0.fifo` still holds `AW3`
(`wr_ptr = 2, rd_ptr = 1`). When `m0` responds to `AW3` on cycle `12`, fabricated silicon
`qCrossbarWr` spuriously asserts `out.m0.bready = 1` and pops `m0.fifo`
(`fifo_rd_ptr_reg : 1 → 2`) even as `sReg` latches `AW2`'s synthetic `DECERR`. -/
theorem qCrossbarWr_decerr_bready_erratum :
    let mkIn (awv : BitVec 1) (addr : BitVec 32) (wv m0bv : BitVec 1) : CrossbarWrIn :=
      { rst := 0#1
      , s   := { aw := { addr := addr, prot := 0#3, valid := awv }
               , w  := { data := 0x11111111#32, strb := 0xF#4, valid := wv }, bready := 1#1 }
      , m0  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := m0bv } }
      , m1  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarWrIn := fun k =>
      if k ≤ 3 then mkIn 1#1 0x40000000#32 1#1 0#1
      else if k ≤ 6 then mkIn 1#1 0x20000000#32 1#1 0#1
      else if k ≤ 9 then mkIn 1#1 0x40000000#32 1#1 0#1
      else if k == 10 then mkIn 1#1 0x40000000#32 1#1 1#1
      else if k == 11 then mkIn 0#1 0#32 0#1 0#1
      else if k == 12 then mkIn 0#1 0#32 0#1 1#1
      else mkIn 0#1 0#32 0#1 0#1
    let stAt (k : Nat) := CrossbarWrState.ofQ
      (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    let outAt (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    (stAt 12).sFifo.fifo_rd_valid_reg = 1#1 ∧
    (stAt 12).sFifo.fifo_rd_decerr_reg = 1#1 ∧
    (stAt 12).m0.fifo.fifo_wr_ptr_reg = 2#6 ∧
    (stAt 12).m0.fifo.fifo_rd_ptr_reg = 1#6 ∧
    (outAt 12).m0.bready = 1#1 ∧
    (stAt 13).m0.fifo.fifo_rd_ptr_reg = 2#6 ∧
    (stAt 13).sReg.s_axil_bvalid_reg = 1#1 ∧
    (stAt 13).sReg.s_axil_bresp_reg = axilRespDecerr := by
  intro mkIn inputs stAt outAt
  let v0 : QVec (BitVec 1) 32 := QVec.replicate 32 0#1
  let vD1 := v0.modify 1 (fun _ => 1#1)
  let mkM (wr rd : BitVec 6) (g wv wn ar av : BitVec 1) (aa : BitVec 32)
      (wmv : BitVec 1) (wd : BitVec 32) (ws : BitVec 4) : CrossbarWrMasterState :=
    { fifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_half_full_reg := 0#1 }
    , wCtl := { w_select_reg := 0#1, w_select_valid_reg := wv, w_select_new_reg := wn }
    , arb  := { grant_reg := g, grant_valid_reg := g, grant_encoded_reg := 0#1 }
    , reg  :=
        { aw := { s_axil_aready_reg := ar, m_axil_aaddr_reg := aa,
                  m_axil_aprot_reg := 0#3, m_axil_avalid_reg := av }
        , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wd, m_axil_wstrb_reg := ws,
                  m_axil_wvalid_reg := wmv, temp_m_axil_wdata_reg := 0#32,
                  temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } } }
  let mkS (st ardy av dec wcv rcv : BitVec 1)
      (wr rd : BitVec 6) (rdec rv : BitVec 1) (vd : QVec (BitVec 1) 32)
      (swd swv bm bv : BitVec 1) (br : BitVec 2)
      (m0 m1 : CrossbarWrMasterState) : CrossbarWrState :=
    { sAddr := { state_reg := st, s_axil_aready_reg := ardy, m_select_reg := 0#1,
                 m_axil_avalid_reg := av, m_decerr_reg := dec,
                 m_wc_valid_reg := wcv, m_rc_valid_reg := rcv }
    , sFifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_select := v0,
                 fifo_decerr := vd, fifo_rd_select_reg := 0#1, fifo_rd_decerr_reg := rdec,
                 fifo_rd_valid_reg := rv, fifo_half_full_reg := 0#1 }
    , sWCtl := { w_select_reg := 0#1, w_drop_reg := swd, w_select_valid_reg := swv }
    , sReg  := { m_axil_bready_reg := bm, s_axil_bresp_reg := br, s_axil_bvalid_reg := bv }
    , m0 := m0, m1 := m1 }
  have hG :
      ((0#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((0#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((1#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((1#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((1#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((1#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((2#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((2#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((2#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((2#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((3#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((3#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((3#6 - 2#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((3#6 - 2#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((0#6 : BitVec 6).extractLsb' 0 5).toNat = 0 ∧
      ((1#6 : BitVec 6).extractLsb' 0 5).toNat = 1 ∧
      ((2#6 : BitVec 6).extractLsb' 0 5).toNat = 2 ∧
      inPeriWindow 0x40000000#32 = true ∧ inMemWindow 0x40000000#32 = false ∧
      inPeriWindow 0x20000000#32 = false ∧ inMemWindow 0x20000000#32 = false ∧
      inPeriWindow 0#32 = false ∧ inMemWindow 0#32 = false := by decide
  have hMod0 : v0.modify 0 (fun _ => 0#1) = v0 := rfl
  have hMod2 : vD1.modify 2 (fun _ => 0#1) = vD1 := rfl
  let exp : Nat → CrossbarWrState
    | 0  => crossbarWrResetState
    | 1  => mkS 1#1 0#1 1#1 0#1 1#1 1#1 0#6 0#6 0#1 0#1 v0 0#1 0#1 1#1 0#1 0#2
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
    | 2  => mkS 1#1 0#1 1#1 0#1 0#1 0#1 1#6 0#6 0#1 0#1 v0 0#1 1#1 1#1 0#1 0#2
              (mkM 0#6 0#6 1#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
    | 3  => mkS 0#1 1#1 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 v0 0#1 1#1 1#1 0#1 0#2
              (mkM 1#6 0#6 0#1 1#1 0#1 0#1 1#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
    | 4  => mkS 0#1 0#1 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 v0 0#1 0#1 1#1 0#1 0#2
              (mkM 1#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 1#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
    | 5  => mkS 1#1 0#1 0#1 1#1 1#1 1#1 1#6 1#6 0#1 1#1 v0 0#1 0#1 1#1 0#1 0#2
              (mkM 1#6 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#1 0x11111111#32 0xF#4)
    | 6  => mkS 0#1 1#1 0#1 1#1 0#1 0#1 2#6 1#6 0#1 1#1 vD1 1#1 1#1 1#1 0#1 0#2
              (mkM 1#6 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#1 0x11111111#32 0xF#4)
    | 7  => mkS 0#1 0#1 0#1 1#1 0#1 0#1 2#6 1#6 0#1 1#1 vD1 0#1 0#1 1#1 0#1 0#2
              (mkM 1#6 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#1 0x11111111#32 0xF#4)
    | 8  => mkS 1#1 0#1 1#1 0#1 1#1 1#1 2#6 1#6 0#1 1#1 vD1 0#1 0#1 1#1 0#1 0#2
              (mkM 1#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
    | 9  => mkS 1#1 0#1 1#1 0#1 0#1 0#1 3#6 1#6 0#1 1#1 vD1 0#1 1#1 1#1 0#1 0#2
              (mkM 1#6 0#6 1#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
    | 10 => mkS 0#1 1#1 0#1 0#1 0#1 0#1 3#6 1#6 0#1 1#1 vD1 0#1 1#1 1#1 0#1 0#2
              (mkM 2#6 0#6 0#1 1#1 0#1 0#1 1#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
    | 11 => mkS 0#1 0#1 0#1 0#1 0#1 0#1 3#6 2#6 1#1 1#1 vD1 0#1 0#1 0#1 1#1 0#2
              (mkM 2#6 1#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 1#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0x11111111#32 0xF#4)
    | 12 => mkS 0#1 0#1 0#1 0#1 0#1 0#1 3#6 2#6 1#1 1#1 vD1 0#1 0#1 1#1 0#1 0#2
              (mkM 2#6 1#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0x11111111#32 0xF#4)
    | _  => mkS 0#1 0#1 0#1 0#1 0#1 0#1 3#6 3#6 0#1 1#1 vD1 0#1 0#1 0#1 1#1 axilRespDecerr
              (mkM 2#6 2#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0x11111111#32 0xF#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0x11111111#32 0xF#4)
  have hRun : ∀ k ≤ 13, crossbarWrRun crossbarWrResetState inputs k = exp k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < 13 := Nat.lt_of_succ_le hk
      change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs m) (inputs m)).1 = _
      rw [ih (Nat.le_of_lt hm)]
      match m, hm with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
      | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
        dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
          slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
          bSimpleSliceSpec, wSkidSliceSpec, crossbarWrResetState, crossbarWrMasterResetState,
          wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState,
          exp, inputs, mkIn, mkS, mkM]
        simp only [hG, hMod0, hMod2]; rfl
  have hSt : ∀ k, stAt k = crossbarWrRun crossbarWrResetState inputs k :=
    fun k => qCrossbarWr_stateAt_eq_run crossbarWrResetState inputs k
  have hOut12 : outAt 12 =
      (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 12) (inputs 12)).2 := by
    have hToQ : (crossbarWrRun crossbarWrResetState inputs 12).toQ =
        qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) 12 := by
      rw [← hSt 12, CrossbarWrState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarWr_step_eq (crossbarWrRun crossbarWrResetState inputs 12) (inputs 12))
    dsimp only at hS
    change CrossbarWrOut.ofQ (qCrossbarWr.outAt _ _ 12) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  rw [hSt 12, hSt 13, hOut12, hRun 12 (by decide), hRun 13 (by decide)]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Reachable-From-Reset Fabricated Silicon Erratum Witness (R95 P0-11,
`axil_crossbar_wr.v:339`, `<= std3`)**:
Starting directly from `crossbarWrResetState`, issuing an unmapped `AW1` (`0x2000_0000`) with
delayed `W1` followed by a pipelined mapped `AW2` (`0x4000_0000` → `m0`) reaches cycle `6` with
`sWCtl = (sel=0, drop=0, valid=0)` while `m0.wCtl = (sel=0, valid=1, new=0)` and
`m0.reg.w.s_axil_wready_reg = 1`. When `W2` (`0x22222222`) arrives on cycle `6`, fabricated
silicon `qCrossbarWr` spuriously asserts `out.s.wready = 1` while forwarding `wvalid = 0` to
BOTH masters — silently dropping `W2` and leaving `m0.wCtl.w_select_valid_reg = 1` stuck waiting
for the dropped beat. -/
theorem qCrossbarWr_wready_ungated_erratum :
    let mkIn (awv : BitVec 1) (addr : BitVec 32) (wv : BitVec 1) (wdata : BitVec 32) :
        CrossbarWrIn :=
      { rst := 0#1
      , s   := { aw := { addr := addr, prot := 0#3, valid := awv }
               , w  := { data := wdata, strb := 0xF#4, valid := wv }, bready := 1#1 }
      , m0  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarWrIn := fun k =>
      if k ≤ 2 then mkIn 1#1 0x20000000#32 0#1 0#32
      else if k ≤ 4 then mkIn 1#1 0x40000000#32 0#1 0#32
      else if k == 5 then mkIn 1#1 0x40000000#32 1#1 0x11111111#32
      else if k == 6 then mkIn 1#1 0x40000000#32 1#1 0x22222222#32
      else mkIn 0#1 0#32 0#1 0#32
    let stAt (k : Nat) := CrossbarWrState.ofQ
      (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    let outAt (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    (stAt 6).sWCtl.w_select_valid_reg = 0#1 ∧
    (stAt 6).sWCtl.w_drop_reg = 0#1 ∧
    (stAt 6).m0.wCtl.w_select_valid_reg = 1#1 ∧
    (outAt 6).s.wready = 1#1 ∧
    (stAt 7).m0.reg.w.m_axil_wvalid_reg = 0#1 ∧
    (stAt 7).m1.reg.w.m_axil_wvalid_reg = 0#1 ∧
    (stAt 7).m0.wCtl.w_select_valid_reg = 1#1 := by
  intro mkIn inputs stAt outAt
  let v0 : QVec (BitVec 1) 32 := QVec.replicate 32 0#1
  let vD0 := v0.modify 0 (fun _ => 1#1)
  let mkM (wr : BitVec 6) (g wv wn ar av : BitVec 1) (aa wd : BitVec 32) (ws : BitVec 4) :
      CrossbarWrMasterState :=
    { fifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := 0#6, fifo_half_full_reg := 0#1 }
    , wCtl := { w_select_reg := 0#1, w_select_valid_reg := wv, w_select_new_reg := wn }
    , arb  := { grant_reg := g, grant_valid_reg := g, grant_encoded_reg := 0#1 }
    , reg  :=
        { aw := { s_axil_aready_reg := ar, m_axil_aaddr_reg := aa,
                  m_axil_aprot_reg := 0#3, m_axil_avalid_reg := av }
        , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wd, m_axil_wstrb_reg := ws,
                  m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32,
                  temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } } }
  let mkS (st ardy av dec wcv rcv : BitVec 1)
      (wr rd : BitVec 6) (rdec rv : BitVec 1) (vd : QVec (BitVec 1) 32)
      (swd swv bm bv : BitVec 1) (br : BitVec 2)
      (m0 m1 : CrossbarWrMasterState) : CrossbarWrState :=
    { sAddr := { state_reg := st, s_axil_aready_reg := ardy, m_select_reg := 0#1,
                 m_axil_avalid_reg := av, m_decerr_reg := dec,
                 m_wc_valid_reg := wcv, m_rc_valid_reg := rcv }
    , sFifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_select := v0,
                 fifo_decerr := vd, fifo_rd_select_reg := 0#1, fifo_rd_decerr_reg := rdec,
                 fifo_rd_valid_reg := rv, fifo_half_full_reg := 0#1 }
    , sWCtl := { w_select_reg := 0#1, w_drop_reg := swd, w_select_valid_reg := swv }
    , sReg  := { m_axil_bready_reg := bm, s_axil_bresp_reg := br, s_axil_bvalid_reg := bv }
    , m0 := m0, m1 := m1 }
  have hG :
      ((0#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((0#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((1#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((1#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((1#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((1#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((2#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((2#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((2#6 - 2#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((2#6 - 2#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((0#6 : BitVec 6).extractLsb' 0 5).toNat = 0 ∧
      ((1#6 : BitVec 6).extractLsb' 0 5).toNat = 1 ∧
      inPeriWindow 0x40000000#32 = true ∧ inMemWindow 0x40000000#32 = false ∧
      inPeriWindow 0x20000000#32 = false ∧ inMemWindow 0x20000000#32 = false := by decide
  have hMod0 : v0.modify 0 (fun _ => 0#1) = v0 := rfl
  have hMod1 : v0.modify 1 (fun _ => 0#1) = v0 := rfl
  have hModD1 : vD0.modify 1 (fun _ => 0#1) = vD0 := rfl
  let exp : Nat → CrossbarWrState
    | 0 => crossbarWrResetState
    | 1 => mkS 1#1 0#1 0#1 1#1 1#1 1#1 0#6 0#6 0#1 0#1 v0 0#1 0#1 1#1 0#1 0#2
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#32 0#4)
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#32 0#4)
    | 2 => mkS 0#1 1#1 0#1 1#1 0#1 0#1 1#6 0#6 0#1 0#1 vD0 1#1 1#1 1#1 0#1 0#2
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#32 0xF#4)
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#32 0xF#4)
    | 3 => mkS 0#1 0#1 0#1 1#1 0#1 0#1 1#6 1#6 1#1 1#1 vD0 1#1 1#1 1#1 0#1 0#2
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#32 0xF#4)
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x20000000#32 0#32 0xF#4)
    | 4 => mkS 1#1 0#1 1#1 0#1 1#1 1#1 1#6 1#6 1#1 0#1 vD0 1#1 1#1 0#1 1#1 axilRespDecerr
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#32 0xF#4)
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#32 0xF#4)
    | 5 => mkS 1#1 0#1 1#1 0#1 1#1 0#1 2#6 1#6 1#1 0#1 vD0 1#1 1#1 1#1 0#1 axilRespDecerr
             (mkM 0#6 1#1 0#1 1#1 1#1 0#1 0x40000000#32 0#32 0xF#4)
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#32 0xF#4)
    | 6 => mkS 1#1 0#1 0#1 0#1 1#1 0#1 2#6 2#6 0#1 1#1 vD0 0#1 0#1 1#1 0#1 axilRespDecerr
             (mkM 1#6 0#1 1#1 0#1 0#1 1#1 0x40000000#32 0x11111111#32 0xF#4)
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0x11111111#32 0xF#4)
    | _ => mkS 0#1 1#1 0#1 0#1 0#1 0#1 2#6 2#6 0#1 1#1 vD0 0#1 1#1 1#1 0#1 0#2
             (mkM 1#6 0#1 1#1 1#1 1#1 0#1 0x40000000#32 0x22222222#32 0xF#4)
             (mkM 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0x22222222#32 0xF#4)
  have hRun : ∀ k ≤ 7, crossbarWrRun crossbarWrResetState inputs k = exp k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < 7 := Nat.lt_of_succ_le hk
      change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs m) (inputs m)).1 = _
      rw [ih (Nat.le_of_lt hm)]
      match m, hm with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
        dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
          slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
          bSimpleSliceSpec, wSkidSliceSpec, crossbarWrResetState, crossbarWrMasterResetState,
          wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState,
          exp, inputs, mkIn, mkS, mkM]
        simp only [hG, hMod0, hMod1, hModD1]; rfl
  have hSt : ∀ k, stAt k = crossbarWrRun crossbarWrResetState inputs k :=
    fun k => qCrossbarWr_stateAt_eq_run crossbarWrResetState inputs k
  have hOut6 : outAt 6 =
      (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs 6) (inputs 6)).2 := by
    have hToQ : (crossbarWrRun crossbarWrResetState inputs 6).toQ =
        qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) 6 := by
      rw [← hSt 6, CrossbarWrState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarWr_step_eq (crossbarWrRun crossbarWrResetState inputs 6) (inputs 6))
    dsimp only at hS
    change CrossbarWrOut.ofQ (qCrossbarWr.outAt _ _ 6) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  rw [hSt 6, hSt 7, hOut6, hRun 6 (by decide), hRun 7 (by decide)]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
